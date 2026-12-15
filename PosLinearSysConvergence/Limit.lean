/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
module

public import PosLinearSysConvergence.SignPattern
public import PosLinearSysConvergence.PerronFrobenius
public import Mathlib.Analysis.SpecialFunctions.Exp
import PosLinearSysConvergence.Modes
import Mathlib.Tactic

/-!
# The leading term of the exponential of a Metzler matrix, and the limit for a positive state

For a Metzler matrix `A` with at least one row, and `μ` its spectral abscissa:

* `Metzler.exists_leading_term` (`lem:the-leading-term-of-e-bt` of the text): there are `k` and a
  nonzero nonnegative matrix `L` with `e^{At} / (t^k e^{μ t}) → L` and `A L = μ L`.
* `Metzler.exp_smul_mulVec_pos_of_pos`, `Metzler.tendsto_normalized_of_pos`
  (`lem:the-limit-for-a-positive-state`): for a positive vector `z`, `e^{At} z` stays positive, and
  `e^{At} z / ∑ᵢ (e^{At} z)ᵢ` tends to a nonnegative eigenvector of `A` associated with `μ`, with
  entries summing to `1`.

Nothing about the eigenvalues is assumed: the Perron–Frobenius theorem supplies it.
-/

open Matrix NormedSpace Filter Topology
open Spectrum (specAbscissa)

namespace PosSys

variable {n : Type*} [Fintype n] [DecidableEq n]

section Support

/-!
### Supporting lemmas

None of these is public. They hold for every real matrix `B` for which `e^{Bt} / (t^k e^{μ t})`
tends to a matrix `L`.
-/

/-- `e^{Bs} L = e^{μ s} L`, for every real `s`. -/
theorem exp_smul_mul_leading {B : Matrix n n ℝ} {μ : ℝ} {k : ℕ} {L : Matrix n n ℝ}
    (hL : ∀ a b, Tendsto (fun t : ℝ => (exp (t • B)) a b / (t ^ k * Real.exp (μ * t))) atTop
      (𝓝 (L a b))) (s : ℝ) : exp (s • B) * L = Real.exp (μ * s) • L := by
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  -- the left side as a limit
  have h1 : Tendsto (fun t : ℝ => ∑ c, (exp (s • B)) a c *
      ((exp (t • B)) c b / (t ^ k * Real.exp (μ * t)))) atTop
      (𝓝 (∑ c, (exp (s • B)) a c * L c b)) :=
    tendsto_finsetSum _ fun c _ => (hL c b).const_mul _
  -- the right side as a limit
  have hshift : Tendsto (fun t : ℝ => s + t) atTop atTop :=
    tendsto_atTop_add_const_left atTop s tendsto_id
  have h2 : Tendsto (fun t : ℝ => (exp ((s + t) • B)) a b /
      ((s + t) ^ k * Real.exp (μ * (s + t)))) atTop (𝓝 (L a b)) := (hL a b).comp hshift
  have hratio : Tendsto (fun t : ℝ => (s + t) / t) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := s) (f := (atTop : Filter ℝ))).div_atTop tendsto_id
    have h' : Tendsto (fun t : ℝ => s / t + 1) atTop (𝓝 (0 + 1)) := h.add tendsto_const_nhds
    rw [zero_add] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp
  have h3 : Tendsto (fun t : ℝ => ((s + t) / t) ^ k * Real.exp (μ * s)) atTop
      (𝓝 (1 ^ k * Real.exp (μ * s))) := (hratio.pow k).mul_const _
  have h4 := h3.mul h2
  -- the two functions agree for large `t`
  have heq : ∀ᶠ t : ℝ in atTop,
      ((s + t) / t) ^ k * Real.exp (μ * s) *
        ((exp ((s + t) • B)) a b / ((s + t) ^ k * Real.exp (μ * (s + t)))) =
      ∑ c, (exp (s • B)) a c * ((exp (t • B)) c b / (t ^ k * Real.exp (μ * t))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-s)] with t ht hts
    have hst : s + t ≠ 0 := by linarith
    have ht' : t ≠ 0 := ht.ne'
    have hsum : (exp ((s + t) • B)) a b = ∑ c, (exp (s • B)) a c * (exp (t • B)) c b := by
      rw [exp_add_smul, Matrix.mul_apply]
    have hsum' : ∑ c, (exp (s • B)) a c * ((exp (t • B)) c b / (t ^ k * Real.exp (μ * t))) =
        (exp ((s + t) • B)) a b / (t ^ k * Real.exp (μ * t)) := by
      rw [hsum, Finset.sum_div]
      exact Finset.sum_congr rfl fun c _ => by rw [mul_div_assoc]
    rw [hsum', mul_add, Real.exp_add, div_pow]
    field_simp
  have h5 := tendsto_nhds_unique (h4.congr' heq) h1
  rw [← h5, one_pow, one_mul]

/-- `B L = μ L`: differentiate `e^{Bs} L = e^{μ s} L` at `s = 0`. -/
theorem mul_leading_eq {B : Matrix n n ℝ} {μ : ℝ} {k : ℕ} {L : Matrix n n ℝ}
    (hL : ∀ a b, Tendsto (fun t : ℝ => (exp (t • B)) a b / (t ^ k * Real.exp (μ * t))) atTop
      (𝓝 (L a b))) : B * L = μ • L := by
  ext a b
  have hd1 : HasDerivAt (fun s : ℝ => (exp (s • B) * L) a b) ((B * L) a b) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun c (_ : c ∈ Finset.univ) =>
      (hasDerivAt_exp_smul_apply B 0 a c).mul_const (L c b)
    rw [exp_zero_smul, mul_one] at h
    exact h
  have hd2 : HasDerivAt (fun s : ℝ => (Real.exp (μ * s) • L) a b) ((μ • L) a b) 0 := by
    have h : HasDerivAt (fun s : ℝ => Real.exp (μ * s)) (Real.exp (μ * 0) * (μ * 1)) 0 :=
      (Real.hasDerivAt_exp (μ * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul μ)
    rw [mul_zero, Real.exp_zero, one_mul, mul_one] at h
    exact h.mul_const (L a b)
  have hfun : (fun s : ℝ => (exp (s • B) * L) a b) = fun s : ℝ => (Real.exp (μ * s) • L) a b :=
    funext fun s => by rw [exp_smul_mul_leading hL s]
  rw [hfun] at hd1
  exact hd1.unique hd2

end Support

/-- `lem:the-leading-term-of-e-bt`. Let `A` be a Metzler matrix and `μ` its spectral abscissa.
Then there are `k` and a nonzero nonnegative matrix `L` with
`e^{At} / (t^k e^{μ t}) → L` as `t → ∞`, and `A L = μ L`. -/
public theorem Metzler.exists_leading_term [Nonempty n] (M : Metzler n) :
    let μ := specAbscissa M.toComplex
    ∃ (k : ℕ) (L : Matrix n n ℝ), L ≠ 0 ∧ (∀ a b, 0 ≤ L a b) ∧ M.toMatrix * L = μ • L ∧
      ∀ a b, Tendsto (fun t : ℝ => (exp (t • M.toMatrix)) a b / (t ^ k * Real.exp (μ * t))) atTop
        (𝓝 (L a b)) := by
  -- By Perron–Frobenius, `μ` is an eigenvalue of `A`, and every other eigenvalue has real part
  -- strictly less than `μ`.
  obtain ⟨-, ⟨e, he⟩, -, hdom⟩ := M.PerronFrobenius
  have hμ : ((specAbscissa M.toComplex : ℝ) : ℂ) ∈ spectrum ℂ M.toComplex := by
    rw [← he]
    exact e.toComplex.val_mem_spectrum
  -- Hence `e^{At}` has a leading term `L ≠ 0`.
  obtain ⟨k, L, hL0, hL⟩ := exists_leading_term_real M.toMatrix _ hμ hdom
  refine ⟨k, L, hL0, fun a b => ?_, mul_leading_eq hL, hL⟩
  -- `L ≥ 0`, because `e^{At} ≥ 0` for `t ≥ 0`.
  refine ge_of_tendsto (hL a b) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact div_nonneg (M.exp_smul_apply_nonneg ht a b)
    (mul_nonneg (pow_nonneg ht k) (Real.exp_pos _).le)

/-- `lem:the-limit-for-a-positive-state`, first part: if `z` is positive, then `e^{At} z` is
positive for every `t ≥ 0`. -/
public theorem Metzler.exp_smul_mulVec_pos_of_pos (M : Metzler n) {z : n → ℝ}
    (hz : ∀ i, 0 < z i) {t : ℝ} (ht : 0 ≤ t) (i : n) : 0 < (exp (t • M.toMatrix) *ᵥ z) i := by
  -- the diagonal entry of `e^{At}` is positive, and the other entries are nonnegative
  have hdiag : 0 < (exp (t • M.toMatrix)) i i := by
    rcases ht.eq_or_lt with rfl | hpos
    · rw [exp_zero_smul, Matrix.one_apply_eq]
      exact one_pos
    · exact M.exp_smul_apply_pos hpos (Metzler.Reachable.refl M i)
  exact lt_of_lt_of_le (mul_pos hdiag (hz i))
    (Finset.single_le_sum (f := fun j => (exp (t • M.toMatrix)) i j * z j)
      (fun j _ => mul_nonneg (M.exp_smul_apply_nonneg ht i j) (hz j).le) (Finset.mem_univ i))

/-- `lem:the-limit-for-a-positive-state`, second part. Let `A` be a Metzler matrix, `μ` its
spectral abscissa, and `z` a positive vector. Then `e^{At} z / ∑ᵢ (e^{At} z)ᵢ` tends, as `t → ∞`,
to a nonnegative eigenvector of `A` associated with `μ`, whose entries sum to `1`. -/
public theorem Metzler.tendsto_normalized_of_pos [Nonempty n] (M : Metzler n) {z : n → ℝ}
    (hz : ∀ i, 0 < z i) :
    ∃ q : EigPair.NonnegVec M.toMatrix, q.val = specAbscissa M.toComplex ∧ ∑ i, q.vec i = 1 ∧
      Tendsto (fun t : ℝ => (∑ i, (exp (t • M.toMatrix) *ᵥ z) i)⁻¹ • (exp (t • M.toMatrix) *ᵥ z))
        atTop (𝓝 q.vec) := by
  -- The leading term `L` of `e^{At}`: `L` is nonzero nonnegative, and `A L = μ L`.
  obtain ⟨k, L, hL0, hLnn, hAL, hL⟩ := M.exists_leading_term
  -- `v = L z` is nonnegative,
  obtain ⟨v, hv⟩ : ∃ v : n → ℝ, v = L *ᵥ z := ⟨_, rfl⟩
  have hv0 : ∀ a, 0 ≤ v a := fun a => by
    rw [hv]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hLnn a b) (hz b).le
  -- its entries have a positive sum, because `L ≠ 0` and `z` is positive,
  have hvpos : 0 < ∑ a, v a := by
    obtain ⟨a, b, hab⟩ : ∃ a b, L a b ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hL0 (Matrix.ext h)
    have hLab : 0 < L a b := lt_of_le_of_ne (hLnn a b) (Ne.symm hab)
    have hva : 0 < v a := by
      rw [hv]
      exact lt_of_lt_of_le (mul_pos hLab (hz b))
        (Finset.single_le_sum (f := fun b => L a b * z b)
          (fun b _ => mul_nonneg (hLnn a b) (hz b).le) (Finset.mem_univ b))
    exact lt_of_lt_of_le hva
      (Finset.single_le_sum (f := v) (fun a _ => hv0 a) (Finset.mem_univ a))
  -- and `A v = μ v`.
  have hAv : M.toMatrix *ᵥ v = specAbscissa M.toComplex • v := by
    rw [hv, Matrix.mulVec_mulVec, hAL, Matrix.smul_mulVec]
  -- `e^{At} z / (t^k e^{μ t}) → v`, entry by entry and for the sum of the entries.
  have hcoord : ∀ a, Tendsto (fun t : ℝ => (exp (t • M.toMatrix) *ᵥ z) a /
      (t ^ k * Real.exp (specAbscissa M.toComplex * t))) atTop (𝓝 (v a)) := by
    intro a
    have h := tendsto_finsetSum Finset.univ fun b (_ : b ∈ Finset.univ) =>
      (hL a b).mul_const (z b)
    rw [hv]
    refine h.congr fun t => ?_
    rw [Matrix.mulVec, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hsumlim : Tendsto (fun t : ℝ => (∑ a, (exp (t • M.toMatrix) *ᵥ z) a) /
      (t ^ k * Real.exp (specAbscissa M.toComplex * t))) atTop (𝓝 (∑ a, v a)) := by
    have h := tendsto_finsetSum Finset.univ fun a (_ : a ∈ Finset.univ) => hcoord a
    refine h.congr fun t => ?_
    rw [Finset.sum_div]
  -- Dividing the two limits gives the limit of the normalized vector, `v / ∑ᵢ vᵢ`.
  have hquot : ∀ a, Tendsto (fun t : ℝ => (∑ i, (exp (t • M.toMatrix) *ᵥ z) i)⁻¹ *
      (exp (t • M.toMatrix) *ᵥ z) a) atTop (𝓝 (v a / ∑ i, v i)) := by
    intro a
    have h := (hcoord a).div hsumlim hvpos.ne'
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hD : t ^ k * Real.exp (specAbscissa M.toComplex * t) ≠ 0 :=
      (mul_pos (pow_pos ht k) (Real.exp_pos _)).ne'
    rw [Pi.div_apply, div_div_div_cancel_right₀ hD, div_eq_inv_mul]
  -- `q = v / ∑ᵢ vᵢ` is a nonnegative eigenvector of `A` associated with `μ`.
  have hqsum : ∑ a, v a / ∑ i, v i = 1 := by
    rw [← Finset.sum_div, div_self hvpos.ne']
  have hq0 : (0 : n → ℝ) ≤ fun a => v a / ∑ i, v i := fun a => div_nonneg (hv0 a) hvpos.le
  have hqne : (fun a => v a / ∑ i, v i) ≠ 0 := by
    intro h
    have h0 : ∑ a, v a / ∑ i, v i = 0 :=
      Finset.sum_eq_zero fun a _ => congrFun h a
    rw [hqsum] at h0
    exact one_ne_zero h0
  have hAq : M.toMatrix *ᵥ (fun a => v a / ∑ i, v i) =
      specAbscissa M.toComplex • fun a => v a / ∑ i, v i := by
    have hq : (fun a => v a / ∑ i, v i) = (∑ i, v i)⁻¹ • v := by
      funext a
      rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hq, Matrix.mulVec_smul, hAv, smul_comm]
  refine ⟨{ val := specAbscissa M.toComplex, vec := fun a => v a / ∑ i, v i,
            vec_nonzero_nonneg := lt_of_le_of_ne hq0 hqne.symm, mulVec_eq := hAq },
    rfl, hqsum, ?_⟩
  rw [tendsto_pi_nhds]
  intro a
  refine (hquot a).congr fun t => ?_
  simp only [Pi.smul_apply, smul_eq_mul]

end PosSys
