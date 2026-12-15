/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PosLinearSysConvergence.MetzlerMat
public import PosLinearSysConvergence.Eigenpair
public import PosLinearSysConvergence.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic

/-!
# The Perron–Frobenius theorem for nonnegative real matrices and for Metzler matrices

* `NonnegRealMatrix.PerronFrobenius` (`thm:perron-frobenius-for-nonnegative-matrices`): the
  spectral radius of a nonnegative matrix is an eigenvalue; it has a nonnegative eigenvector; and
  an eigenvalue with a positive eigenvector is the spectral radius.
* `Metzler.PerronFrobenius` (`thm:perron-frobenius-for-metzler-matrices`): the same three
  statements for a Metzler matrix and its spectral abscissa, and a fourth: every other eigenvalue
  has real part strictly less than the spectral abscissa.

The English statements and proofs are in `Perron-Frobenius.tex`.
-/

open Matrix
open Spectrum (specRadius specAbscissa)

namespace PosSys

variable {n : Type*} [Fintype n] [DecidableEq n]

section Support

/-!
### Supporting lemmas for `NonnegRealMatrix.PerronFrobenius`

None of these is public. A tag such as `lem:inverse-positivity-above-the-spectral-radius` names
the item of the English proof that the lemma carries.
-/

omit [DecidableEq n] in
/-- The set of nonnegative vectors whose entries sum to `1` is closed and bounded, hence
compact. -/
theorem isCompact_simplex : IsCompact {y : n → ℝ | 0 ≤ y ∧ ∑ i, y i = 1} := by
  have hclosed : IsClosed {y : n → ℝ | 0 ≤ y ∧ ∑ i, y i = 1} :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hsub : {y : n → ℝ | 0 ≤ y ∧ ∑ i, y i = 1} ⊆ Set.Icc 0 1 := by
    rintro y ⟨hy0, hy1⟩
    refine ⟨hy0, fun i => ?_⟩
    calc y i ≤ ∑ j, y j := Finset.single_le_sum (fun j _ => hy0 j) (Finset.mem_univ i)
      _ = 1 := hy1
  exact Metric.isCompact_of_isClosed_isBounded hclosed ((Metric.isBounded_Icc 0 1).subset hsub)

omit [DecidableEq n] in
/-- A nonnegative matrix preserves the entrywise order: if `u ≤ w`, then `A u ≤ A w`. -/
theorem NonnegRealMatrix.mulVec_le_mulVec (M : NonnegRealMatrix n) {u w : n → ℝ} (h : u ≤ w) :
    M.toMatrix *ᵥ u ≤ M.toMatrix *ᵥ w := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (M.nonneg i j)

open scoped Matrix.Norms.Operator in
/-- Lower bound for the spectral radius: if `A` is nonnegative, `v` is nonzero nonnegative and
`A v ≥ t v`, then `t ≤ ρ(A)`. -/
theorem NonnegRealMatrix.le_specRadius_of_smul_le_mulVec [Nonempty n] (M : NonnegRealMatrix n)
    {v : n → ℝ} (hv : 0 < v) {t : ℝ} (h : t • v ≤ M.toMatrix *ᵥ v) :
    t ≤ specRadius M.toComplex := by
  rcases le_or_gt t 0 with ht | ht
  · exact ht.trans (Spectrum.specRadius_nonneg _)
  -- (i) powers: `A ^ k v ≥ t ^ k v`
  have hpow : ∀ k : ℕ, t ^ k • v ≤ (M.toMatrix ^ k) *ᵥ v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc t ^ (k + 1) • v = t ^ k • (t • v) := by rw [pow_succ, mul_smul]
        _ ≤ t ^ k • (M.toMatrix *ᵥ v) := smul_le_smul_of_nonneg_left h (pow_nonneg ht.le k)
        _ = M.toMatrix *ᵥ (t ^ k • v) := (Matrix.mulVec_smul _ _ _).symm
        _ ≤ M.toMatrix *ᵥ ((M.toMatrix ^ k) *ᵥ v) := M.mulVec_le_mulVec ih
        _ = (M.toMatrix ^ (k + 1)) *ᵥ v := by rw [Matrix.mulVec_mulVec, ← pow_succ']
  -- (ii) the norm of a power; a real matrix and its complex copy have the same norm
  have hmapnorm : ∀ B : Matrix n n ℝ, ‖B.map (algebraMap ℝ ℂ)‖ = ‖B‖ := by
    intro B
    simp [Matrix.linfty_opNorm_def]
  have hpowmap : ∀ k : ℕ, M.toComplex ^ k = (M.toMatrix ^ k).map (algebraMap ℝ ℂ) := by
    intro k
    simpa [RingHom.mapMatrix_apply, Metzler.toComplex] using
      (map_pow (algebraMap ℝ ℂ).mapMatrix M.toMatrix k).symm
  have hnorm : ∀ k : ℕ, t ^ k ≤ ‖M.toComplex ^ k‖ := by
    intro k
    rw [hpowmap, hmapnorm]
    have h1 : ‖t ^ k • v‖ ≤ ‖(M.toMatrix ^ k) *ᵥ v‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      refine le_trans ?_ (norm_le_pi_norm _ i)
      have hi := hpow k i
      have h0 : 0 ≤ (t ^ k • v) i := by
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (pow_nonneg ht.le k) (hv.le i)
      rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hi)]
      exact hi
    have h2 := Matrix.linfty_opNorm_mulVec (M.toMatrix ^ k) v
    have h3 : ‖t ^ k • v‖ = t ^ k * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.le k)]
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv.ne'
    exact le_of_mul_le_mul_right (h3 ▸ h1.trans h2) hpos
  -- (iii) the limit: Gelfand's formula
  refine ge_of_tendsto (Spectrum.gelfand_formula M.toComplex) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  calc t = (t ^ k) ^ (k : ℝ)⁻¹ := by
        rw [Real.pow_rpow_inv_natCast ht.le (by omega)]
    _ ≤ ‖M.toComplex ^ k‖ ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg ht.le k) (hnorm k) (by positivity)

/-- `lem:inverse-positivity-above-the-spectral-radius`: if `A` is nonnegative, `t > ρ(A)` and
`t u - A u ≥ 0`, then `u ≥ 0`. -/
theorem NonnegRealMatrix.nonneg_of_nonneg_smul_sub_mulVec [Nonempty n] (M : NonnegRealMatrix n)
    {t : ℝ} (ht : specRadius M.toComplex < t) {u : n → ℝ} (hu : 0 ≤ t • u - M.toMatrix *ᵥ u) :
    0 ≤ u := by
  -- `w` is the negative part of `u`
  set w : n → ℝ := fun i => max (-u i) 0 with hw
  have hw0 : 0 ≤ w := fun i => le_max_right _ _
  have huw : -w ≤ u := fun i => by
    have : -u i ≤ w i := le_max_left _ _
    simp only [Pi.neg_apply]
    linarith
  have hAw : t • w ≤ M.toMatrix *ᵥ w := by
    intro i
    have hAw0 : 0 ≤ (M.toMatrix *ᵥ w) i := by
      have := M.mulVec_le_mulVec hw0 i
      simpa using this
    by_cases hi : 0 ≤ u i
    · have hwi : w i = 0 := max_eq_right (by linarith)
      simp only [Pi.smul_apply, smul_eq_mul, hwi, mul_zero]
      exact hAw0
    · have hwi : w i = -u i := max_eq_left (by linarith)
      have h1 : (M.toMatrix *ᵥ (-w)) i ≤ (M.toMatrix *ᵥ u) i := M.mulVec_le_mulVec huw i
      have h2 : 0 ≤ t * u i - (M.toMatrix *ᵥ u) i := by simpa using hu i
      have h3 : (M.toMatrix *ᵥ (-w)) i = -(M.toMatrix *ᵥ w) i := by simp [Matrix.mulVec_neg]
      simp only [Pi.smul_apply, smul_eq_mul, hwi]
      linarith
  by_contra hneg
  have hwne : w ≠ 0 := by
    intro hw'
    apply hneg
    intro i
    have h1 : -u i ≤ w i := le_max_left _ _
    have h2 : w i = 0 := congrFun hw' i
    simp only [Pi.zero_apply]
    linarith
  exact absurd (M.le_specRadius_of_smul_le_mulVec (lt_of_le_of_ne hw0 hwne.symm) hAw)
    (not_le.mpr ht)

/-- `lem:solvability-above-the-spectral-radius`: if `t > ρ(A)`, then `t u - A u = x` has a
solution `u` for every `x`. -/
theorem NonnegRealMatrix.exists_smul_sub_mulVec_eq [Nonempty n] (M : NonnegRealMatrix n) {t : ℝ}
    (ht : specRadius M.toComplex < t) (x : n → ℝ) : ∃ u : n → ℝ, t • u - M.toMatrix *ᵥ u = x := by
  set B : Matrix n n ℝ := t • (1 : Matrix n n ℝ) - M.toMatrix with hB
  have hBu : ∀ u : n → ℝ, B *ᵥ u = t • u - M.toMatrix *ᵥ u := fun u => by
    simp [hB, Matrix.sub_mulVec, Matrix.smul_mulVec]
  -- `u ↦ t u - A u` is injective: otherwise `t` would be an eigenvalue of `A`, of modulus
  -- above `ρ(A)`
  have hinj : Function.Injective B.mulVec := by
    rw [← Matrix.coe_mulVecLin]
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    by_contra hu0
    have h0 : t • u - M.toMatrix *ᵥ u = 0 := by
      rw [← hBu]
      simpa using hu
    let e : EigPair.Real M.toMatrix :=
      { val := t, vec := u, vec_ne_zero := hu0, mulVec_eq := (sub_eq_zero.1 h0).symm }
    have hle : ‖(t : ℂ)‖ ≤ specRadius M.toComplex :=
      Spectrum.mod_le_specRadius e.toComplex.val_mem_spectrum
    rw [Complex.norm_real, Real.norm_eq_abs] at hle
    exact absurd (ht.trans_le (le_abs_self t)) (not_lt.2 hle)
  -- an injective linear map from `ℝⁿ` to `ℝⁿ` is surjective
  have hsurj : Function.Surjective B.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  obtain ⟨u, hu⟩ := hsurj x
  exact ⟨u, by rw [← hBu]; exact hu⟩

/-- `lem:a-vector-stretched-by-at-least-the-spectral-radius`: if `A` is nonnegative, there is a
nonzero nonnegative `x` with `A x ≥ ρ(A) x`. -/
theorem NonnegRealMatrix.exists_specRadius_smul_le_mulVec [Nonempty n] (M : NonnegRealMatrix n) :
    ∃ x : n → ℝ, 0 < x ∧ specRadius M.toComplex • x ≤ M.toMatrix *ᵥ x := by
  -- an eigenvalue `μ` of largest modulus, and an eigenvector `z` for it
  obtain ⟨⟨μ, z, hz0, hz⟩, hμ⟩ :=
    EigPair.Complex.exists_of_exists_mem_spectrum (Spectrum.exists_mod_eq_specRadius M.toComplex)
  -- `x = |z|`
  refine ⟨fun i => ‖z i‖, ?_, fun i => ?_⟩
  · refine lt_of_le_of_ne (fun i => norm_nonneg _) fun h0 => hz0 ?_
    funext i
    have := congrFun h0 i
    simpa using this.symm
  · calc (specRadius M.toComplex • fun i => ‖z i‖) i = ‖μ * z i‖ := by
          rw [norm_mul, hμ]; rfl
      _ = ‖∑ j, (M.toMatrix i j : ℂ) * z j‖ := by
          have h := congrFun hz i
          rw [Pi.smul_apply, smul_eq_mul] at h
          rw [← h]; rfl
      _ ≤ ∑ j, M.toMatrix i j * ‖z j‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (M.nonneg i j)]
      _ = (M.toMatrix *ᵥ fun i => ‖z i‖) i := rfl

end Support

/-- Perron–Frobenius for nonnegative real matrices. -/
public theorem NonnegRealMatrix.PerronFrobenius [Nonempty n] (M : NonnegRealMatrix n) :
    let specRadiusM := specRadius M.toComplex
    specRadiusM ∈ spectrum ℝ M.toMatrix ∧
    (∃ e : EigPair.NonnegVec M.toMatrix, e.val = specRadiusM) ∧
    ∀ e : EigPair.PosVec M.toMatrix, e.val = specRadiusM := by
  -- In the comments, `A` stands for `M.toMatrix` and `ρ(A)` for `specRadius M.toComplex`.
  -- The first two conclusions.
  have h12 : specRadius M.toComplex ∈ spectrum ℝ M.toMatrix ∧
      ∃ e : EigPair.NonnegVec M.toMatrix, e.val = specRadius M.toComplex := by
    -- `Δ` is the set of nonnegative vectors whose entries sum to `1`.
    let Δ : Set (n → ℝ) := {y | 0 ≤ y ∧ ∑ i, y i = 1}
    have hΔ : ∀ y, y ∈ Δ ↔ 0 ≤ y ∧ ∑ i, y i = 1 := fun _ => Iff.rfl
    -- No vector in `Δ` is zero, so it suffices to find `y` in `Δ` with `A y = ρ(A) y`.
    suffices h : ∃ y ∈ Δ, M.toMatrix *ᵥ y = specRadius M.toComplex • y by
      obtain ⟨y, hy, hAy⟩ := h
      obtain ⟨hy0, hy1⟩ := (hΔ y).1 hy
      have hyne : y ≠ 0 := by
        rintro rfl
        simp at hy1
      let e : EigPair.NonnegVec M.toMatrix :=
        { val := specRadius M.toComplex, vec := y,
          vec_nonzero_nonneg := lt_of_le_of_ne hy0 hyne.symm, mulVec_eq := hAy }
      exact ⟨e.val_mem_spectrum, e, rfl⟩
    -- A nonzero nonnegative vector `x` with `A x ≥ ρ(A) x`, and `c = ∑ i, x i > 0`.
    obtain ⟨x, hx, hAx⟩ := M.exists_specRadius_smul_le_mulVec
    obtain ⟨hx0, i₀, hi₀⟩ := Pi.lt_def.1 hx
    set c : ℝ := ∑ i, x i with hc
    have hc0 : 0 < c := Finset.sum_pos' (fun i _ => hx0 i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    -- The constant `C = 1 + ‖x‖ / c` does not depend on `k`.
    set C : ℝ := 1 + ‖x‖ / c with hC
    have hC0 : 0 ≤ C := add_nonneg zero_le_one (div_nonneg (norm_nonneg x) hc0.le)
    -- (i) Scaled solutions: for every integer `k ≥ 1`, a vector `yk` in `Δ` with
    -- `‖A yk - ρ(A) yk‖ ≤ C / k`.
    have step_i : ∀ k : ℕ, 1 ≤ k →
        ∃ y ∈ Δ, ‖M.toMatrix *ᵥ y - specRadius M.toComplex • y‖ ≤ C / k := by
      intro k hk
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
      -- `t = ρ(A) + 1/k`
      set t : ℝ := specRadius M.toComplex + 1 / k with ht
      have hρt : specRadius M.toComplex < t := lt_add_of_pos_right _ (one_div_pos.2 hk0)
      -- A solution `u` of `t u - A u = x`. Since `x ≥ 0`, `u ≥ 0`.
      obtain ⟨u, hu⟩ := M.exists_smul_sub_mulVec_eq hρt x
      have hu0 : 0 ≤ u := M.nonneg_of_nonneg_smul_sub_mulVec hρt (by rw [hu]; exact hx0)
      have hAu : M.toMatrix *ᵥ u = t • u - x := by
        rw [← hu]; abel
      -- `u' = (1/k) u - x` satisfies `t u' - A u' = A x - ρ(A) x ≥ 0`, so `u' ≥ 0`,
      have hu' : 0 ≤ (1 / (k : ℝ)) • u - x := by
        refine M.nonneg_of_nonneg_smul_sub_mulVec hρt ?_
        have h : t • ((1 / (k : ℝ)) • u - x) - M.toMatrix *ᵥ ((1 / (k : ℝ)) • u - x)
            = M.toMatrix *ᵥ x - specRadius M.toComplex • x := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAu, ht]
          ext i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          field_simp
          ring
        rw [h]
        exact sub_nonneg.2 hAx
      -- that is, `u ≥ k x`.
      have hukx : ∀ i, k * x i ≤ u i := by
        intro i
        have h := hu' i
        simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
        have h' : x i ≤ u i / k := by
          rw [div_eq_inv_mul, ← one_div]; linarith
        exact (le_div_iff₀' hk0).1 h'
      -- Consequently `s = ∑ i, u i` satisfies `s ≥ k c > 0`.
      set s : ℝ := ∑ i, u i with hs
      have hskc : k * c ≤ s := by
        rw [hc, hs, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hukx i
      have hs0 : 0 < s := (mul_pos hk0 hc0).trans_le hskc
      -- `yk = u / s` belongs to `Δ`,
      set yk : n → ℝ := s⁻¹ • u with hyk
      have hykΔ : yk ∈ Δ := by
        refine (hΔ _).2 ⟨smul_nonneg (inv_nonneg.2 hs0.le) hu0, ?_⟩
        simp only [hyk, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_sum, ← hs, inv_mul_cancel₀ hs0.ne']
      refine ⟨yk, hykΔ, ?_⟩
      -- and `A yk - ρ(A) yk = -(1/s) x + (1/k) yk`.
      have hdiff : M.toMatrix *ᵥ yk - specRadius M.toComplex • yk
          = -(s⁻¹ • x) + (1 / (k : ℝ)) • yk := by
        rw [hyk, Matrix.mulVec_smul, hAu, ht]
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      -- Each entry of `yk` lies in `[0, 1]`, and `0 ≤ x i / s ≤ x i / (k c)` for every `i`.
      rw [hdiff, pi_norm_le_iff_of_nonneg (div_nonneg hC0 hk0.le)]
      intro i
      obtain ⟨hy0, hy1⟩ := (hΔ _).1 hykΔ
      have hyi0 : 0 ≤ yk i := hy0 i
      have hyi1 : yk i ≤ 1 :=
        (Finset.single_le_sum (fun j _ => hy0 j) (Finset.mem_univ i)).trans_eq hy1
      have hxi : x i ≤ ‖x‖ := (Real.norm_of_nonneg (hx0 i) ▸ norm_le_pi_norm x i)
      have hxs0 : 0 ≤ s⁻¹ * x i := mul_nonneg (inv_nonneg.2 hs0.le) (hx0 i)
      have hxs : s⁻¹ * x i ≤ ‖x‖ / (k * c) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul (inv_anti₀ (mul_pos hk0 hc0) hskc) hxi (hx0 i)
          (inv_nonneg.2 (mul_pos hk0 hc0).le)
      have hyk0 : 0 ≤ 1 / (k : ℝ) * yk i := mul_nonneg (one_div_pos.2 hk0).le hyi0
      have hyk1 : 1 / (k : ℝ) * yk i ≤ 1 / k :=
        mul_le_of_le_one_right (one_div_pos.2 hk0).le hyi1
      -- Hence `‖A yk - ρ(A) yk‖ ≤ ‖x‖ / (k c) + 1 / k = C / k`.
      have hsum : ‖x‖ / (k * c) + 1 / k = C / k := by
        rw [hC]
        field_simp
        ring
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      rw [← hsum, abs_le]
      constructor <;> linarith
    -- (ii) A minimizer. `Δ` is closed and bounded, and it is nonempty: it contains `y₁`.
    have hΔc : IsCompact Δ := isCompact_simplex
    obtain ⟨y₁, hy₁, -⟩ := step_i 1 le_rfl
    -- The function `g w = ‖A w - ρ(A) w‖` is continuous, so it attains a minimum on `Δ`, say
    -- at `y`.
    let g : (n → ℝ) → ℝ := fun w => ‖M.toMatrix *ᵥ w - specRadius M.toComplex • w‖
    have hg : Continuous g := by
      change Continuous fun w : n → ℝ => ‖M.toMatrix *ᵥ w - specRadius M.toComplex • w‖
      fun_prop
    obtain ⟨y, hy, hmin⟩ := hΔc.exists_isMinOn ⟨y₁, hy₁⟩ hg.continuousOn
    refine ⟨y, hy, ?_⟩
    -- By (i), `g y ≤ g yk ≤ C / k` for every integer `k ≥ 1`, which forces `g y = 0`.
    have hgy : ∀ k : ℕ, 1 ≤ k → g y ≤ C / k := by
      intro k hk
      obtain ⟨yk, hyk, hbound⟩ := step_i k hk
      exact (isMinOn_iff.1 hmin yk hyk).trans hbound
    have hzero : g y ≤ 0 :=
      ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat C)
        (Filter.eventually_atTop.2 ⟨1, hgy⟩)
    -- Therefore `A y = ρ(A) y`.
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hzero)
  -- The third conclusion.
  have h3 : ∀ e : EigPair.PosVec M.toMatrix, e.val = specRadius M.toComplex := by
    -- `λ = e.val` is an eigenvalue of `A` with the positive eigenvector `v = e.vec`.
    intro e
    -- Since `λ` is an eigenvalue of `A`, `λ ≤ |λ| ≤ ρ(A)`.
    have hle : e.val ≤ specRadius M.toComplex := by
      have h : ‖(e.val : ℂ)‖ ≤ specRadius M.toComplex :=
        Spectrum.mod_le_specRadius e.toComplex.val_mem_spectrum
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      exact (le_abs_self e.val).trans h
    -- The reverse inequality: a nonzero nonnegative vector `x` with `A x ≥ ρ(A) x`.
    have hge : specRadius M.toComplex ≤ e.val := by
      obtain ⟨x, hx, hAx⟩ := M.exists_specRadius_smul_le_mulVec
      obtain ⟨-, j₀, hj₀⟩ := Pi.lt_def.1 hx
      -- `m = max_j x j / v j`, and `i` is an index with `x i = m v i`.
      obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => x j / e.vec j)
        Finset.univ_nonempty
      set m : ℝ := x i / e.vec i
      have hxi : x i = m * e.vec i := (div_mul_cancel₀ _ (e.vec_pos i).ne').symm
      -- `m > 0` because `x` is nonzero nonnegative, and `x j ≤ m v j` for every index `j`.
      have hm0 : 0 < m := (div_pos hj₀ (e.vec_pos j₀)).trans_le (hi j₀ (Finset.mem_univ j₀))
      have hxle : x ≤ m • e.vec := fun j =>
        (div_le_iff₀ (e.vec_pos j)).1 (hi j (Finset.mem_univ j))
      -- Since the entries of `A` are nonnegative,
      -- `ρ(A) x i ≤ (A x) i ≤ m (A v) i = λ m v i = λ x i`.
      have hchain : specRadius M.toComplex * x i ≤ e.val * x i :=
        calc specRadius M.toComplex * x i ≤ (M.toMatrix *ᵥ x) i := hAx i
          _ ≤ (M.toMatrix *ᵥ (m • e.vec)) i := M.mulVec_le_mulVec hxle i
          _ = e.val * x i := by
              rw [Matrix.mulVec_smul, e.mulVec_eq, hxi]
              simp only [Pi.smul_apply, smul_eq_mul]
              ring
      -- Dividing by `x i = m v i > 0` gives `ρ(A) ≤ λ`.
      have hxi0 : 0 < x i := by
        rw [hxi]; exact mul_pos hm0 (e.vec_pos i)
      exact le_of_mul_le_mul_right hchain hxi0
    -- Hence `λ = ρ(A)`.
    exact le_antisymm hle hge
  exact ⟨h12.1, h12.2, h3⟩



/-- Perron–Frobenius for Metzler matrices. -/
public theorem Metzler.PerronFrobenius [Nonempty n] (M : Metzler n) :
    let specAbscissaM := specAbscissa M.toComplex
    specAbscissaM ∈ spectrum ℝ M.toMatrix ∧
    (∃ e : EigPair.NonnegVec M.toMatrix, e.val = specAbscissaM) ∧
    (∀ e : EigPair.PosVec M.toMatrix, e.val = specAbscissaM) ∧
    ∀ μ ∈ spectrum ℂ M.toComplex, μ ≠ (specAbscissaM : ℂ) → μ.re < specAbscissaM := by
  -- In the comments, `A` stands for `M.toMatrix`, `α(A)` for `specAbscissa M.toComplex`, `B` for
  -- `N.toMatrix` and `ρ(B)` for `specRadius N.toComplex`.
  -- (i) The matrix `B = A + c I` is nonnegative, where `c = ∑ i, |A i i|`. In `MetzlerMat` these
  -- are `M.shiftConst` and `M.shift`.
  obtain ⟨c, N, hN⟩ : ∃ (c : ℝ) (N : NonnegRealMatrix n), N.toMatrix = M.toMatrix + c • 1 :=
    ⟨M.shiftConst, M.shift, M.shift_toMatrix⟩
  -- (ii) The shift: `B v = A v + c v`, for real and for complex vectors `v`. So `A v = μ v`
  -- and `B v = (μ + c) v` are equivalent.
  have hshift : ∀ v : n → ℝ, N.toMatrix *ᵥ v = M.toMatrix *ᵥ v + c • v := fun v => by
    rw [hN, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hshiftC : ∀ z : n → ℂ, N.toComplex *ᵥ z = M.toComplex *ᵥ z + (c : ℂ) • z := fun z => by
    have hmap : N.toComplex = M.toComplex + (c : ℂ) • 1 := by
      ext i j
      by_cases h : i = j <;> simp [Metzler.toComplex, hN, h]
    rw [hmap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  -- (iii) An eigenvector. The theorem for nonnegative matrices, applied to `B`, gives a nonzero
  -- nonnegative `y` with `B y = ρ(B) y`. Hence `A y = r y`, where `r = ρ(B) - c`.
  obtain ⟨eB, heB⟩ := N.PerronFrobenius.2.1
  let eA : EigPair.NonnegVec M.toMatrix :=
    { val := specRadius N.toComplex - c, vec := eB.vec,
      vec_nonzero_nonneg := eB.vec_nonzero_nonneg,
      mulVec_eq := by
        have h := hshift eB.vec
        rw [eB.mulVec_eq, heB] at h
        rw [sub_smul, h, add_sub_cancel_right] }
  -- (iv) The spectral abscissa: `α(A) = r`. Let `μ` be an eigenvalue of `A`. By (ii), `μ + c`
  -- is an eigenvalue of `B`, so `|μ + c| ≤ ρ(B)`.
  have hmod : ∀ μ ∈ spectrum ℂ M.toComplex, ‖μ + (c : ℂ)‖ ≤ specRadius N.toComplex := by
    intro μ hμ
    obtain ⟨⟨ν, z, hz0, hz⟩, rfl⟩ := EigPair.Complex.exists_of_mem_spectrum hμ
    let eC : EigPair.Complex N.toComplex :=
      { val := ν + c, vec := z, vec_ne_zero := hz0,
        mulVec_eq := by rw [hshiftC, hz, add_smul] }
    exact Spectrum.mod_le_specRadius eC.val_mem_spectrum
  -- Since `c` is real, `Re μ + c = Re (μ + c) ≤ |μ + c| ≤ ρ(B)`, that is, `Re μ ≤ r`.
  have hre : ∀ μ ∈ spectrum ℂ M.toComplex, μ.re ≤ specRadius N.toComplex - c := by
    intro μ hμ
    have h := (Complex.re_le_norm (μ + (c : ℂ))).trans (hmod μ hμ)
    rw [Complex.add_re, Complex.ofReal_re] at h
    linarith
  have hα : specAbscissa M.toComplex = specRadius N.toComplex - c := by
    refine le_antisymm ?_ ?_
    · -- `α(A)` is the real part of an eigenvalue of `A`.
      obtain ⟨μ, hμ, hμre⟩ := Spectrum.exists_re_eq_specAbscissa M.toComplex
      rw [← hμre]
      exact hre μ hμ
    · -- By (iii), `r` is an eigenvalue of `A`, and `r` is its own real part.
      have h : ((specRadius N.toComplex - c : ℝ) : ℂ).re ≤ specAbscissa M.toComplex :=
        Spectrum.re_le_specAbscissa eA.toComplex.val_mem_spectrum
      rwa [Complex.ofReal_re] at h
  -- The first two conclusions: `y` is a nonzero nonnegative vector with `A y = α(A) y`.
  have h1 : specAbscissa M.toComplex ∈ spectrum ℝ M.toMatrix := by
    rw [hα]
    exact eA.val_mem_spectrum
  have h2 : ∃ e : EigPair.NonnegVec M.toMatrix, e.val = specAbscissa M.toComplex :=
    ⟨eA, hα.symm⟩
  -- The third conclusion: if `A v = λ v` with `v` positive, then `B v = (λ + c) v` by (ii), so
  -- `λ + c = ρ(B)` by the third conclusion of the theorem for nonnegative matrices.
  have h3 : ∀ e : EigPair.PosVec M.toMatrix, e.val = specAbscissa M.toComplex := by
    intro e
    have key : e.val + c = specRadius N.toComplex :=
      N.PerronFrobenius.2.2
        { val := e.val + c, vec := e.vec, vec_nonzero_nonneg := e.vec_nonzero_nonneg,
          vec_pos := e.vec_pos, mulVec_eq := by rw [hshift, e.mulVec_eq, add_smul] }
    rw [hα]
    linarith
  -- The fourth conclusion. Every eigenvalue of `A` has real part at most `α(A)`, so it suffices
  -- to show that an eigenvalue `μ` of `A` with `Re μ = α(A)` equals `α(A)`.
  have h4 : ∀ μ ∈ spectrum ℂ M.toComplex, μ ≠ ((specAbscissa M.toComplex : ℝ) : ℂ) →
      μ.re < specAbscissa M.toComplex := by
    intro μ hμ hne
    refine lt_of_le_of_ne (Spectrum.re_le_specAbscissa hμ) fun hμre => hne ?_
    -- By (iv), `ρ(B) = Re (μ + c) ≤ |μ + c| ≤ ρ(B)`, so the real part of `μ + c` equals its
    -- modulus.
    have hBre : (μ + (c : ℂ)).re = specRadius N.toComplex := by
      rw [Complex.add_re, Complex.ofReal_re, hμre, hα, sub_add_cancel]
    have habs : |(μ + (c : ℂ)).re| = ‖μ + (c : ℂ)‖ :=
      le_antisymm (Complex.abs_re_le_norm _)
        ((hmod μ hμ).trans (hBre.symm.le.trans (le_abs_self _)))
    -- Hence `μ + c` is real, and so is `μ`; that is, `μ = Re μ = α(A)`.
    have him : μ.im = 0 := by
      have h := Complex.abs_re_eq_norm.1 habs
      rwa [Complex.add_im, Complex.ofReal_im, add_zero] at h
    exact Complex.ext (by rw [Complex.ofReal_re, hμre]) (by rw [Complex.ofReal_im, him])
  exact ⟨h1, h2, h3, h4⟩

end PosSys
