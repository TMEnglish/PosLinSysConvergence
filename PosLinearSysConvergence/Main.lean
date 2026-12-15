/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
import PosLinearSysConvergence.Positivity
import PosLinearSysConvergence.Modes
import PosLinearSysConvergence.PerronFrobenius

/-!
# `thm:main`

The main results. Throughout, `M` is a Metzler matrix.

* `PosLinearSys.main_theorem`: if a function `x` has the derivative `M x(t)` at every real `t`,
  and `x(0)` is nonnegative and nonzero, then `x(t) = e^{Mt} x(0)` is nonnegative and nonzero for
  every `t ≥ 0`, and `x(t) / ∑ᵢ xᵢ(t)` converges, as `t → ∞`, to a nonnegative eigenvector of `M`.
* `PosLinearSys.exists_system`: such a function `x` exists, from every nonnegative, nonzero
  initial state.
* `PosLinearSys.tendsto_normalized_solution`: the detailed result on which `main_theorem` rests.
  It is stated for a function with `x(t) = e^{Mt} x₀` for every `t ≥ 0`, and gives the sign
  pattern of `x(t)`, the eigenvalue, and the limit.

The supporting results, in the order of the file:

* the limit for a Metzler matrix `B`: `leading_nonneg`, `exp_smul_mul_leading`, `mul_leading_eq`,
  `tendsto_normalized_of_pos` (with `exists_leading_term_real` of `Modes.lean`);
* the sign pattern of `e^{Mt} x₀`, and the reduced system: `exp_smul_mulVec_nonneg`,
  `exp_smul_mulVec_pos`, `exp_smul_mulVec_eq_zero`, `sum_exp_smul_mulVec_pos`,
  `restrict_exp_smul_mulVec`.
-/

namespace PosLinearSys

open Matrix NormedSpace Filter Topology
open PosSys

/-! ## Steps 4 and 5: the limit for a Metzler matrix `B` -/

section Reduced

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Step 4 (i): the limit matrix `L` is nonnegative. -/
theorem leading_nonneg {B : Matrix n n ℝ} (hB : IsMetzler B) {μ : ℝ} {k : ℕ} {L : Matrix n n ℝ}
    (hL : ∀ a b, Tendsto (fun t : ℝ => (exp (t • B)) a b / (t ^ k * Real.exp (μ * t))) atTop
      (𝓝 (L a b))) (a b : n) : 0 ≤ L a b := by
  refine ge_of_tendsto (hL a b) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact div_nonneg (exp_smul_apply_nonneg hB ht a b)
    (mul_nonneg (pow_nonneg ht k) (Real.exp_pos _).le)

/-- Step 4 (ii), equation (semigroup): `e^{Bs} L = e^{μ s} L`. (The text takes `s > 0`; the same
computation works for every real `s`.) -/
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

/-- Step 4 (ii), equation (eig): `B L = μ L`. -/
theorem mul_leading_eq {B : Matrix n n ℝ} {μ : ℝ} {k : ℕ} {L : Matrix n n ℝ}
    (hL : ∀ a b, Tendsto (fun t : ℝ => (exp (t • B)) a b / (t ^ k * Real.exp (μ * t))) atTop
      (𝓝 (L a b))) : B * L = μ • L := by
  ext a b
  -- differentiate `e^{Bs} L = e^{μ s} L` at `s = 0`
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

/-- **Steps 3–5** for a Metzler matrix `B` with dominant eigenvalue `μ`
(`lem:perron-frobenius-for-metzler-matrices`): if `y(t) = e^{Bt} y₀` is strictly positive at some
time `τ`, then `y(t) / ∑ᵢ yᵢ(t)` converges to a vector `q ≥ 0` with `∑ᵢ qᵢ = 1` and `B q = μ q`. -/
theorem tendsto_normalized_of_pos {B : Matrix n n ℝ} (hB : IsMetzler B) {μ : ℝ}
    (hμ : (μ : ℂ) ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ)))
    (hdom : ∀ lam ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ)), lam ≠ (μ : ℂ) → lam.re < μ)
    (y₀ : n → ℝ) {τ : ℝ} (hτ : ∀ i, 0 < (exp (τ • B) *ᵥ y₀) i) :
    ∃ q : n → ℝ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ B *ᵥ q = μ • q ∧
      Tendsto (fun t : ℝ => (∑ i, (exp (t • B) *ᵥ y₀) i)⁻¹ • (exp (t • B) *ᵥ y₀)) atTop
        (𝓝 q) := by
  -- Step 3: the leading term `L` of `e^{Bt}`; Step 4: `L ≥ 0` and `B L = μ L`
  obtain ⟨k, L, hL0, hL⟩ := exists_leading_term_real B μ hμ hdom
  have hLnn := leading_nonneg hB hL
  have hBL := mul_leading_eq hL
  -- Step 5: `z = y(τ)` and `v = L z`
  obtain ⟨z, hz⟩ : ∃ z : n → ℝ, z = exp (τ • B) *ᵥ y₀ := ⟨_, rfl⟩
  have hzpos : ∀ i, 0 < z i := fun i => by rw [hz]; exact hτ i
  obtain ⟨v, hv⟩ : ∃ v : n → ℝ, v = L *ᵥ z := ⟨_, rfl⟩
  have hv0 : ∀ a, 0 ≤ v a := fun a => by
    rw [hv]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hLnn a b) (hzpos b).le
  -- Step 4 (iii): `v ≠ 0`, in the form `∑ v > 0`
  have hvpos : 0 < ∑ a, v a := by
    obtain ⟨a, b, hab⟩ : ∃ a b, L a b ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hL0 (Matrix.ext h)
    have hLab : 0 < L a b := lt_of_le_of_ne (hLnn a b) (Ne.symm hab)
    have hva : 0 < v a := by
      rw [hv]
      exact lt_of_lt_of_le (mul_pos hLab (hzpos b))
        (Finset.single_le_sum (f := fun b => L a b * z b)
          (fun b _ => mul_nonneg (hLnn a b) (hzpos b).le) (Finset.mem_univ b))
    exact lt_of_lt_of_le hva
      (Finset.single_le_sum (f := v) (fun a _ => hv0 a) (Finset.mem_univ a))
  have hBv : B *ᵥ v = μ • v := by
    rw [hv, Matrix.mulVec_mulVec, hBL, Matrix.smul_mulVec]
  -- `y(τ + t) = e^{Bt} z`
  have hsemi : ∀ t : ℝ, exp ((t + τ) • B) *ᵥ y₀ = exp (t • B) *ᵥ z := by
    intro t
    rw [hz, Matrix.mulVec_mulVec, ← exp_add_smul]
  -- `y(τ + t) / (t^k e^{μ t}) → v`
  have hcoord : ∀ a, Tendsto (fun t : ℝ => (exp (t • B) *ᵥ z) a / (t ^ k * Real.exp (μ * t)))
      atTop (𝓝 (v a)) := by
    intro a
    have h := tendsto_finsetSum Finset.univ fun b (_ : b ∈ Finset.univ) =>
      (hL a b).mul_const (z b)
    rw [hv]
    refine h.congr fun t => ?_
    rw [Matrix.mulVec, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hsumlim : Tendsto (fun t : ℝ => (∑ a, (exp (t • B) *ᵥ z) a) /
      (t ^ k * Real.exp (μ * t))) atTop (𝓝 (∑ a, v a)) := by
    have h := tendsto_finsetSum Finset.univ fun a (_ : a ∈ Finset.univ) => hcoord a
    refine h.congr fun t => ?_
    rw [Finset.sum_div]
  -- dividing the two limits
  have hquot : ∀ a, Tendsto (fun t : ℝ => (∑ i, (exp (t • B) *ᵥ z) i)⁻¹ *
      (exp (t • B) *ᵥ z) a) atTop (𝓝 (v a / ∑ i, v i)) := by
    intro a
    have h := (hcoord a).div hsumlim hvpos.ne'
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hD : t ^ k * Real.exp (μ * t) ≠ 0 := (mul_pos (pow_pos ht k) (Real.exp_pos _)).ne'
    rw [Pi.div_apply, div_div_div_cancel_right₀ hD, div_eq_inv_mul]
  refine ⟨fun a => v a / ∑ i, v i, fun a => div_nonneg (hv0 a) hvpos.le, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hvpos.ne']
  · have hq : (fun a => v a / ∑ i, v i) = (∑ i, v i)⁻¹ • v := by
      funext a
      rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hq, Matrix.mulVec_smul, hBv, smul_comm]
  · -- shift time back by `τ`
    rw [tendsto_pi_nhds]
    intro a
    have h := (hquot a).comp (tendsto_atTop_add_const_right atTop (-τ) tendsto_id)
    refine h.congr fun t => ?_
    have ht : exp ((t + -τ) • B) *ᵥ z = exp (t • B) *ᵥ y₀ := by
      rw [← hsemi, neg_add_cancel_right]
    simp only [Function.comp_apply, id, Pi.smul_apply, smul_eq_mul, ht]

end Reduced

/-! ## Step 2: only the reachable indices matter -/

section Full

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {x₀ : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- A nonnegative, nonzero vector has a positive entry: the support `S` is not empty. -/
theorem exists_pos_of_nonneg_of_ne_zero (hx₀ : ∀ i, 0 ≤ x₀ i) (hne : x₀ ≠ 0) : ∃ j, 0 < x₀ j := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  exact ⟨j, lt_of_le_of_ne (hx₀ j) (Ne.symm hj)⟩

omit [DecidableEq ι] in
/-- A sum over the subtype of a finite set `R` is the full sum, for a function vanishing
outside `R`. -/
theorem sum_coe_eq_sum_of_eq_zero {R : Finset ι} {f : ι → ℝ} (hf : ∀ i ∉ R, f i = 0) :
    ∑ j : R, f j = ∑ i, f i := by
  rw [Finset.sum_coe_sort R f]
  exact Finset.sum_subset (Finset.subset_univ R) fun i _ hi => hf i hi

/-- If `M p = μ p` for a nonzero vector `p`, then `μ` is an eigenvalue of `M`. -/
theorem mem_spectrum_of_mulVec_eq_smul {μ : ℝ} {p : ι → ℝ} (hp : p ≠ 0) (h : M *ᵥ p = μ • p) :
    μ ∈ spectrum ℝ M := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, hp⟩
  rw [Matrix.toLin'_apply]
  exact h

/-- The solution `e^{Mt} x₀` is nonnegative for `t ≥ 0`. -/
theorem exp_smul_mulVec_nonneg (hM : IsMetzler M) (hx₀ : ∀ i, 0 ≤ x₀ i) {t : ℝ} (ht : 0 ≤ t)
    (i : ι) : 0 ≤ (exp (t • M) *ᵥ x₀) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (exp_smul_apply_nonneg hM ht i j) (hx₀ j)

/-- Step 2, equation (support): `xᵢ(t) > 0` for `t > 0` if `i ∈ R`. -/
theorem exp_smul_mulVec_pos (hM : IsMetzler M) (hx₀ : ∀ i, 0 ≤ x₀ i) {t : ℝ} (ht : 0 < t)
    {i : ι} (hi : i ∈ reachSet M x₀) : 0 < (exp (t • M) *ᵥ x₀) i := by
  obtain ⟨j, hj, hji⟩ := mem_reachSet.1 hi
  have hpos : 0 < (exp (t • M)) i j * x₀ j := mul_pos (exp_smul_apply_pos hM ht hji) hj
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun j => (exp (t • M)) i j * x₀ j)
      (fun j _ => mul_nonneg (exp_smul_apply_nonneg hM ht.le i j) (hx₀ j)) (Finset.mem_univ j))

/-- Step 2, equation (support): `xᵢ(t) = 0` if `i ∉ R`. -/
theorem exp_smul_mulVec_eq_zero (hM : IsMetzler M) (hx₀ : ∀ i, 0 ≤ x₀ i) (t : ℝ) {i : ι}
    (hi : i ∉ reachSet M x₀) : (exp (t • M) *ᵥ x₀) i = 0 := by
  change ∑ j, (exp (t • M)) i j * x₀ j = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : 0 < x₀ j
  · have hnr : ¬ Reachable M j i := fun h => hi (mem_reachSet.2 ⟨j, hj, h⟩)
    rw [exp_smul_apply_eq_zero hM t hnr, zero_mul]
  · have hzero : x₀ j = 0 := le_antisymm (not_lt.1 hj) (hx₀ j)
    rw [hzero, mul_zero]

/-- Step 2: the total `W(t) = ∑ᵢ xᵢ(t)` is positive for `t ≥ 0`. -/
theorem sum_exp_smul_mulVec_pos (hM : IsMetzler M) (hx₀ : ∀ i, 0 ≤ x₀ i) (hne : x₀ ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < ∑ i, (exp (t • M) *ᵥ x₀) i := by
  obtain ⟨j, hj⟩ := exists_pos_of_nonneg_of_ne_zero hx₀ hne
  have hjpos : 0 < (exp (t • M) *ᵥ x₀) j := by
    rcases ht.eq_or_lt with h0 | hpos
    · rw [← h0, exp_zero_smul, Matrix.one_mulVec]
      exact hj
    · exact exp_smul_mulVec_pos hM hx₀ hpos (mem_reachSet_of_pos hj)
  exact lt_of_lt_of_le hjpos
    (Finset.single_le_sum (f := fun i => (exp (t • M) *ᵥ x₀) i)
      (fun i _ => exp_smul_mulVec_nonneg hM hx₀ ht i) (Finset.mem_univ j))

/-- Step 2, the reduced system: `y(t) = x_R(t)` satisfies `ẏ = B y`, hence `y(t) = e^{Bt} y(0)`,
where `B = M_RR`. (This holds for every real `t`.) -/
theorem restrict_exp_smul_mulVec (hM : IsMetzler M) (hx₀ : ∀ i, 0 ≤ x₀ i) (t : ℝ)
    (i : reachSet M x₀) :
    (exp (t • M) *ᵥ x₀) i =
      (exp (t • reducedMatrix M x₀) *ᵥ fun j : reachSet M x₀ => x₀ j) i := by
  -- `ẏ = B y`, because `x_j ≡ 0` for `j ∉ R`
  have hy : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => fun i : reachSet M x₀ => (exp (s • M) *ᵥ x₀) i)
      (reducedMatrix M x₀ *ᵥ fun i : reachSet M x₀ => (exp (s • M) *ᵥ x₀) i) s := by
    intro s
    rw [hasDerivAt_pi]
    intro i
    have h := hasDerivAt_pi.1 (hasDerivAt_exp_smul_mulVec M x₀ s) i
    have heq : (M *ᵥ (exp (s • M) *ᵥ x₀)) i =
        (reducedMatrix M x₀ *ᵥ fun j : reachSet M x₀ => (exp (s • M) *ᵥ x₀) j) i := by
      change ∑ j, M i j * (exp (s • M) *ᵥ x₀) j =
        ∑ j : reachSet M x₀, M i j * (exp (s • M) *ᵥ x₀) j
      exact (sum_coe_eq_sum_of_eq_zero (f := fun j => M i j * (exp (s • M) *ᵥ x₀) j)
        fun j hj => by rw [exp_smul_mulVec_eq_zero hM hx₀ s hj, mul_zero]).symm
    rw [heq] at h
    exact h
  have hsol : (fun i : reachSet M x₀ => (exp (t • M) *ᵥ x₀) i) =
      exp (t • reducedMatrix M x₀) *ᵥ
        (fun i : reachSet M x₀ => (exp ((0 : ℝ) • M) *ᵥ x₀) i) :=
    eq_exp_smul_mulVec_of_hasDerivAt (reducedMatrix M x₀)
      (fun s : ℝ => fun i : reachSet M x₀ => (exp (s • M) *ᵥ x₀) i) hy t
  have h0 : (fun i : reachSet M x₀ => (exp ((0 : ℝ) • M) *ᵥ x₀) i) =
      fun j : reachSet M x₀ => x₀ j := by
    funext i
    rw [exp_zero_smul, Matrix.one_mulVec]
  rw [h0] at hsol
  exact congrFun hsol i

end Full

/-! ## `thm:main` -/

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The detailed result on which `main_theorem` rests: the sign pattern of `x(t)`, the eigenvalue
`μ`, and the limit of the normalized `x(t)`.

Hypotheses: `M` is a real square matrix with nonnegative off-diagonal entries (`IsMetzler M`); the
vector `x₀` is nonnegative and nonzero; and `x` is a function with `x t = exp (t • M) *ᵥ x₀`, in
the notation of the text `x(t) = e^{Mt} x₀`, for every `t ≥ 0` (`hx`). Nothing is assumed about a
derivative, and nothing about `x t` for `t < 0`.

Notation: `R = reachSet M x₀` is the set of indices reachable from the support of `x₀`, and
`B = reducedMatrix M x₀` is the principal submatrix `M_RR`. The total is `W(t) = ∑ᵢ xᵢ(t)` and
the vector of frequencies is `p(t) = W(t)⁻¹ • x(t)`.

Conclusions:

* (a) for every `t > 0`, `xᵢ(t) > 0` if `i ∈ R`; `xᵢ(t) = 0` for all `t ≥ 0` if `i ∉ R`; and
  `W(t) > 0` for all `t ≥ 0`;
* (b) there is a real number `μ` which is the largest real part of a (complex) eigenvalue of `B`
  and is itself an eigenvalue of `B`;
* (c) the limit `p* = lim_{t → ∞} p(t)` exists, and `p* ≥ 0`, `∑ᵢ p*ᵢ = 1`, `p*ᵢ = 0` for
  `i ∉ R`, and `M p* = μ p*`; in particular `μ` is an eigenvalue of `M`. -/
theorem tendsto_normalized_solution (M : Matrix ι ι ℝ) (hM : IsMetzler M) (x₀ : ι → ℝ)
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hne : x₀ ≠ 0) (x : ℝ → ι → ℝ)
    (hx : ∀ t : ℝ, 0 ≤ t → x t = exp (t • M) *ᵥ x₀) :
    ((∀ t : ℝ, 0 < t → ∀ i ∈ reachSet M x₀, 0 < x t i) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ i ∉ reachSet M x₀, x t i = 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 < ∑ i, x t i)) ∧
    ∃ μ : ℝ,
      (IsGreatest
          (Complex.re '' spectrum ℂ ((reducedMatrix M x₀).map (algebraMap ℝ ℂ))) μ ∧
        μ ∈ spectrum ℝ (reducedMatrix M x₀)) ∧
      ∃ p : ι → ℝ,
        Tendsto (fun t : ℝ => (∑ i, x t i)⁻¹ • x t) atTop (𝓝 p) ∧
          (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i ∉ reachSet M x₀, p i = 0) ∧
            M *ᵥ p = μ • p ∧ μ ∈ spectrum ℝ M := by
  refine ⟨⟨fun t ht i hi => ?_, fun t ht i hi => ?_, fun t ht => ?_⟩, ?_⟩
  -- part (a), by Step 2
  · rw [hx t ht.le]
    exact exp_smul_mulVec_pos hM hx₀ ht hi
  · rw [hx t ht]
    exact exp_smul_mulVec_eq_zero hM hx₀ t hi
  · rw [hx t ht]
    exact sum_exp_smul_mulVec_pos hM hx₀ hne ht
  -- parts (b) and (c)
  · obtain ⟨j₀, hj₀⟩ := exists_pos_of_nonneg_of_ne_zero hx₀ hne
    have : Nonempty (reachSet M x₀) := ⟨⟨j₀, mem_reachSet_of_pos hj₀⟩⟩
    have hB : IsMetzler (reducedMatrix M x₀) := hM.reducedMatrix x₀
    -- Step 3: `lem:perron-frobenius-for-metzler-matrices` for `B`, taken here from
    -- `PosSys.Metzler.PerronFrobenius`, gives `μ`, the spectral abscissa of `B`. It is an
    -- eigenvalue of `B`, and every other eigenvalue of `B` has real part strictly less than `μ`.
    obtain ⟨μ, hμR, hμ, hdom⟩ : ∃ μ : ℝ, μ ∈ spectrum ℝ (reducedMatrix M x₀) ∧
        (μ : ℂ) ∈ spectrum ℂ ((reducedMatrix M x₀).map (algebraMap ℝ ℂ)) ∧
        ∀ lam ∈ spectrum ℂ ((reducedMatrix M x₀).map (algebraMap ℝ ℂ)),
          lam ≠ (μ : ℂ) → lam.re < μ := by
      obtain ⟨h1, ⟨e, he⟩, -, h4⟩ :=
        (PosSys.Metzler.mk (reducedMatrix M x₀) hB).PerronFrobenius
      refine ⟨_, h1, ?_, h4⟩
      rw [← he]
      exact e.toComplex.val_mem_spectrum
    -- Hence `μ` is the greatest real part of an eigenvalue of `B`, which proves part (b).
    have hgreatest : IsGreatest
        (Complex.re '' spectrum ℂ ((reducedMatrix M x₀).map (algebraMap ℝ ℂ))) μ := by
      refine ⟨⟨(μ : ℂ), hμ, Complex.ofReal_re μ⟩, ?_⟩
      rintro _ ⟨lam, hlam, rfl⟩
      by_cases h : lam = (μ : ℂ)
      · rw [h, Complex.ofReal_re]
      · exact (hdom lam hlam h).le
    refine ⟨μ, ⟨hgreatest, hμR⟩, ?_⟩
    -- Step 2: the reduced system `y(t) = x_R(t) = e^{Bt} y(0)`, with `y(t) ≫ 0` for `t > 0`
    have hy : ∀ t : ℝ, 0 ≤ t → ∀ i : reachSet M x₀, (exp (t • M) *ᵥ x₀) i =
        (exp (t • reducedMatrix M x₀) *ᵥ fun j : reachSet M x₀ => x₀ j) i :=
      fun t _ i => restrict_exp_smul_mulVec hM hx₀ t i
    have hτ : ∀ i : reachSet M x₀,
        0 < (exp ((1 : ℝ) • reducedMatrix M x₀) *ᵥ fun j : reachSet M x₀ => x₀ j) i := by
      intro i
      rw [← hy 1 zero_le_one i]
      exact exp_smul_mulVec_pos hM hx₀ zero_lt_one i.2
    -- Steps 3–5: the limit `q` for the reduced system
    obtain ⟨q, hq0, hq1, hBq, hqlim⟩ := tendsto_normalized_of_pos hB hμ hdom _ hτ
    -- Step 6: back to the full system; `p*` is `q` on `R` and `0` elsewhere
    have hpdef : ∀ i (h : i ∈ reachSet M x₀),
        (fun i => if h : i ∈ reachSet M x₀ then q ⟨i, h⟩ else 0) i = q ⟨i, h⟩ := fun i h => by
      simp only [h, dite_true]
    have hpzero : ∀ i, i ∉ reachSet M x₀ →
        (fun i => if h : i ∈ reachSet M x₀ then q ⟨i, h⟩ else 0) i = 0 := fun i h => by
      simp only [h, dite_false]
    obtain ⟨p, hp⟩ : ∃ p : ι → ℝ,
        p = fun i => if h : i ∈ reachSet M x₀ then q ⟨i, h⟩ else 0 := ⟨_, rfl⟩
    rw [← hp] at hpdef hpzero
    have hpcoe : ∀ j : reachSet M x₀, p j = q j := fun j => hpdef j j.2
    -- `∑ p* = 1`
    have hpsum : ∑ i, p i = 1 := by
      rw [← sum_coe_eq_sum_of_eq_zero (R := reachSet M x₀) (f := p) hpzero, ← hq1]
      exact Finset.sum_congr rfl fun j _ => hpcoe j
    -- `M p* = μ p*`
    have hMp : M *ᵥ p = μ • p := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ reachSet M x₀
      · -- for `i ∈ R` this is `(B q)_i = μ q_i`
        have h1 : (M *ᵥ p) i = ∑ j : reachSet M x₀, M i j * p j :=
          (sum_coe_eq_sum_of_eq_zero (R := reachSet M x₀) (f := fun j => M i j * p j)
            fun j hj => by rw [hpzero j hj, mul_zero]).symm
        have h2 : ∑ j : reachSet M x₀, M i j * p j =
            (reducedMatrix M x₀ *ᵥ q) ⟨i, hi⟩ :=
          Finset.sum_congr rfl fun j _ => by rw [hpcoe j]; rfl
        rw [h1, h2, hBq, Pi.smul_apply, smul_eq_mul, hpdef i hi]
      · -- for `i ∉ R` both sides vanish, by equation (noarc)
        rw [hpzero i hi, mul_zero]
        change ∑ j, M i j * p j = 0
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j ∈ reachSet M x₀
        · rw [apply_eq_zero_of_mem_of_notMem hM hj hi, zero_mul]
        · rw [hpzero j hj, mul_zero]
    -- in particular `μ` is an eigenvalue of `M`, because `p* ≠ 0`
    have hpne : p ≠ 0 := by
      intro h
      rw [h] at hpsum
      simp at hpsum
    refine ⟨p, ?_, ?_, hpsum, hpzero, hMp, mem_spectrum_of_mulVec_eq_smul hpne hMp⟩
    · -- `p(t) → p*`
      rw [tendsto_pi_nhds]
      intro i
      by_cases hi : i ∈ reachSet M x₀
      · rw [hpdef i hi]
        have h := tendsto_pi_nhds.1 hqlim ⟨i, hi⟩
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [hx t ht]
        have hsum : ∑ j : reachSet M x₀,
            (exp (t • reducedMatrix M x₀) *ᵥ fun j : reachSet M x₀ => x₀ j) j =
            ∑ i, (exp (t • M) *ᵥ x₀) i := by
          rw [← sum_coe_eq_sum_of_eq_zero (R := reachSet M x₀)
            (f := fun i => (exp (t • M) *ᵥ x₀) i)
            fun i hi => exp_smul_mulVec_eq_zero hM hx₀ t hi]
          exact Finset.sum_congr rfl fun j _ => (hy t ht j).symm
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hsum, ← hy t ht ⟨i, hi⟩]
      · rw [hpzero i hi]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [hx t ht]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [exp_smul_mulVec_eq_zero hM hx₀ t hi, mul_zero]
    · -- `p* ≥ 0`
      intro i
      by_cases hi : i ∈ reachSet M x₀
      · rw [hpdef i hi]
        exact hq0 _
      · rw [hpzero i hi]

/-- **The main theorem.** Let `M` be a real square matrix with nonnegative off-diagonal entries
(`IsMetzler M`). Let `x` be a function with the derivative `M x(t)` at every real `t` (`hx`), that
is, `ẋ = M x`, whose value `x(0)` is nonnegative (`h0`) and nonzero (`hne`). Then:

* (a) for every `t ≥ 0`, `x(t) = e^{Mt} x(0)`, every entry of `x(t)` is nonnegative, and `x(t)` is
  not the zero vector;
* (b) there is a vector `p` such that `x(t) / ∑ᵢ xᵢ(t)` tends to `p` as `t → ∞`, every entry of
  `p` is nonnegative, `p` is not the zero vector, and `M p = μ p` for some real `μ`: `p` is an
  eigenvector of `M`.

The quotient is written `(∑ i, x t i)⁻¹ • x t`; by (a) the sum is positive for every `t ≥ 0`.
That a function `x` as in the hypotheses exists is `exists_system`. The proof is by
`eq_exp_smul_mulVec_of_hasDerivAt` and `tendsto_normalized_solution`. -/
theorem main_theorem (M : Matrix ι ι ℝ) (hM : IsMetzler M) (x : ℝ → ι → ℝ)
    (hx : ∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t)
    (h0 : ∀ i, 0 ≤ x 0 i) (hne : x 0 ≠ 0) :
    (∀ t : ℝ, 0 ≤ t → x t = exp (t • M) *ᵥ x 0 ∧ (∀ i, 0 ≤ x t i) ∧ x t ≠ 0) ∧
    ∃ p : ι → ℝ,
      Tendsto (fun t : ℝ => (∑ i, x t i)⁻¹ • x t) atTop (𝓝 p) ∧
        (∀ i, 0 ≤ p i) ∧ p ≠ 0 ∧ ∃ μ : ℝ, M *ᵥ p = μ • p := by
  -- `x(t) = e^{Mt} x(0)` for `t ≥ 0`, because `x` obeys the equation
  have hformula : ∀ t : ℝ, 0 ≤ t → x t = exp (t • M) *ᵥ x 0 := fun t _ =>
    eq_exp_smul_mulVec_of_hasDerivAt M x hx t
  -- everything else, from `tendsto_normalized_solution` with `x₀ = x(0)`
  obtain ⟨⟨hpos, hzero, hsum⟩, μ, -, p, hlim, hp0, hp1, -, hMp, -⟩ :=
    tendsto_normalized_solution M hM (x 0) h0 hne x hformula
  refine ⟨fun t ht => ⟨hformula t ht, fun i => ?_, fun h => ?_⟩,
    p, hlim, hp0, fun h => ?_, μ, hMp⟩
  · -- `x(t) ≥ 0`
    rcases ht.eq_or_lt with rfl | htpos
    · exact h0 i
    · by_cases hi : i ∈ reachSet M (x 0)
      · exact (hpos t htpos i hi).le
      · exact (hzero t ht i hi).ge
  · -- `x(t) ≠ 0`, because the total is positive
    have hs := hsum t ht
    rw [h] at hs
    simp at hs
  · -- `p ≠ 0`, because its entries sum to `1`
    rw [h] at hp1
    simp at hp1

omit [DecidableEq ι] in
/-- The system that `main_theorem` addresses exists: for a vector `x₀`, there is a function `x`
with `x(0) = x₀` and with the derivative `M x(t)` at every real `t`. So the hypotheses of
`main_theorem` can be met from every nonnegative, nonzero initial state `x₀`.

The hypotheses `_hM`, `_h0` and `_hne` are those of `main_theorem`. The proof does not use them,
which is what the underscores say: such a function exists for every `M` and every `x₀`. The
function in the proof is `t ↦ exp (t • M) *ᵥ x₀`. -/
theorem exists_system (M : Matrix ι ι ℝ) (_hM : IsMetzler M) (x₀ : ι → ℝ)
    (_h0 : ∀ i, 0 ≤ x₀ i) (_hne : x₀ ≠ 0) :
    ∃ x : ℝ → ι → ℝ,
      (x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t) := by
  classical
  have hx0 : exp ((0 : ℝ) • M) *ᵥ x₀ = x₀ := by rw [exp_zero_smul, Matrix.one_mulVec]
  exact ⟨fun t => exp (t • M) *ᵥ x₀, hx0, fun t => hasDerivAt_exp_smul_mulVec M x₀ t⟩

end Main

end PosLinearSys
