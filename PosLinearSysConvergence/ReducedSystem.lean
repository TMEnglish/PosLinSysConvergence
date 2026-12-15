/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
module

public import PosLinearSysConvergence.SignPattern
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# The state on and off the reachable set, and the reduced system

For a Metzler matrix `A`, a nonnegative vector `x₀`, and the reachable set `R` of `A` from `x₀`:

* `Metzler.exp_smul_mulVec_nonneg`, `Metzler.exp_smul_mulVec_pos`,
  `Metzler.sum_exp_smul_mulVec_pos` (`lem:positivity-on-the-reachable-set` of the text):
  `e^{At} x₀` is nonnegative for `t ≥ 0`, positive on `R` for `t > 0`, and has a positive sum if
  `x₀ ≠ 0`.
* `Metzler.exp_smul_mulVec_eq_zero`, `Metzler.restrict_exp_smul_mulVec`
  (`lem:the-reduced-system`): `e^{At} x₀` vanishes outside `R`, and on `R` it is the state of the
  reduced system, `e^{Bt} y₀`, where `B` is the reduced matrix and `y₀` is `x₀` restricted to `R`.
-/

open Matrix NormedSpace

namespace PosSys

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A sum over the subtype of a finite set `R` is the full sum, for a function that vanishes
outside `R`. -/
public theorem sum_coe_eq_sum_of_eq_zero {R : Finset n} {f : n → ℝ} (hf : ∀ i ∉ R, f i = 0) :
    ∑ j : R, f j = ∑ i, f i := by
  rw [Finset.sum_coe_sort R f]
  exact Finset.sum_subset (Finset.subset_univ R) fun i _ hi => hf i hi

/-- `lem:positivity-on-the-reachable-set`: `e^{At} x₀ ≥ 0` for every `t ≥ 0`, if `x₀ ≥ 0`. -/
public theorem Metzler.exp_smul_mulVec_nonneg (M : Metzler n) {x₀ : n → ℝ} (hx₀ : 0 ≤ x₀) {t : ℝ}
    (ht : 0 ≤ t) (i : n) : 0 ≤ (exp (t • M.toMatrix) *ᵥ x₀) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (M.exp_smul_apply_nonneg ht i j) (hx₀ j)

/-- `lem:positivity-on-the-reachable-set`: for `t > 0`, `(e^{At} x₀) i > 0` for every `i` in the
reachable set of `A` from `x₀`. -/
public theorem Metzler.exp_smul_mulVec_pos (M : Metzler n) {x₀ : n → ℝ} (hx₀ : 0 ≤ x₀) {t : ℝ}
    (ht : 0 < t) {i : n} (hi : i ∈ M.reachSet x₀) : 0 < (exp (t • M.toMatrix) *ᵥ x₀) i := by
  obtain ⟨j, hj, hji⟩ := Metzler.mem_reachSet.1 hi
  have hpos : 0 < (exp (t • M.toMatrix)) i j * x₀ j := mul_pos (M.exp_smul_apply_pos ht hji) hj
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun j => (exp (t • M.toMatrix)) i j * x₀ j)
      (fun j _ => mul_nonneg (M.exp_smul_apply_nonneg ht.le i j) (hx₀ j)) (Finset.mem_univ j))

/-- `lem:the-reduced-system`, first part: `(e^{At} x₀) i = 0` for every `i` outside the reachable
set of `A` from `x₀`, for every real `t`. -/
public theorem Metzler.exp_smul_mulVec_eq_zero (M : Metzler n) {x₀ : n → ℝ} (hx₀ : 0 ≤ x₀)
    (t : ℝ) {i : n} (hi : i ∉ M.reachSet x₀) : (exp (t • M.toMatrix) *ᵥ x₀) i = 0 := by
  change ∑ j, (exp (t • M.toMatrix)) i j * x₀ j = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : 0 < x₀ j
  · have hnr : ¬ M.Reachable j i := fun h => hi (Metzler.mem_reachSet.2 ⟨j, hj, h⟩)
    rw [M.exp_smul_apply_eq_zero t hnr, zero_mul]
  · have hzero : x₀ j = 0 := le_antisymm (not_lt.1 hj) (hx₀ j)
    rw [hzero, mul_zero]

/-- `lem:positivity-on-the-reachable-set`: the entries of `e^{At} x₀` have a positive sum for
every `t ≥ 0`, if `x₀` is nonzero nonnegative. -/
public theorem Metzler.sum_exp_smul_mulVec_pos (M : Metzler n) {x₀ : n → ℝ} (hx₀ : 0 < x₀)
    {t : ℝ} (ht : 0 ≤ t) : 0 < ∑ i, (exp (t • M.toMatrix) *ᵥ x₀) i := by
  obtain ⟨hx₀', j, hj⟩ := Pi.lt_def.1 hx₀
  have hjpos : 0 < (exp (t • M.toMatrix) *ᵥ x₀) j := by
    rcases ht.eq_or_lt with h0 | hpos
    · rw [← h0, exp_zero_smul, Matrix.one_mulVec]
      exact hj
    · exact M.exp_smul_mulVec_pos hx₀' hpos (Metzler.mem_reachSet_of_pos hj)
  exact lt_of_lt_of_le hjpos
    (Finset.single_le_sum (f := fun i => (exp (t • M.toMatrix) *ᵥ x₀) i)
      (fun i _ => M.exp_smul_mulVec_nonneg hx₀' ht i) (Finset.mem_univ j))

/-- `lem:the-reduced-system`, second part: on the reachable set, `e^{At} x₀` is the state of the
reduced system. For `i` in the reachable set `R` and every real `t`,
`(e^{At} x₀) i = (e^{Bt} y₀) i`, where `B` is the reduced matrix and `y₀` is `x₀` restricted to
`R`. -/
public theorem Metzler.restrict_exp_smul_mulVec (M : Metzler n) {x₀ : n → ℝ} (hx₀ : 0 ≤ x₀)
    (t : ℝ) (i : M.reachSet x₀) :
    (exp (t • M.toMatrix) *ᵥ x₀) i =
      (exp (t • (M.reduced x₀).toMatrix) *ᵥ fun j : M.reachSet x₀ => x₀ j) i := by
  -- `y(s) = (e^{As} x₀)` restricted to `R` satisfies `ẏ = B y`, because `e^{As} x₀` vanishes
  -- outside `R`
  have hy : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => fun i : M.reachSet x₀ => (exp (s • M.toMatrix) *ᵥ x₀) i)
      ((M.reduced x₀).toMatrix *ᵥ fun i : M.reachSet x₀ => (exp (s • M.toMatrix) *ᵥ x₀) i)
      s := by
    intro s
    rw [hasDerivAt_pi]
    intro i
    have h := hasDerivAt_pi.1 (hasDerivAt_exp_smul_mulVec M.toMatrix x₀ s) i
    have heq : (M.toMatrix *ᵥ (exp (s • M.toMatrix) *ᵥ x₀)) i =
        ((M.reduced x₀).toMatrix *ᵥ
          fun j : M.reachSet x₀ => (exp (s • M.toMatrix) *ᵥ x₀) j) i := by
      change ∑ j, M.toMatrix i j * (exp (s • M.toMatrix) *ᵥ x₀) j =
        ∑ j : M.reachSet x₀, M.toMatrix i j * (exp (s • M.toMatrix) *ᵥ x₀) j
      exact (sum_coe_eq_sum_of_eq_zero
        (f := fun j => M.toMatrix i j * (exp (s • M.toMatrix) *ᵥ x₀) j)
        fun j hj => by rw [M.exp_smul_mulVec_eq_zero hx₀ s hj, mul_zero]).symm
    rw [heq] at h
    exact h
  -- so `y(t) = e^{Bt} y(0)`, and `y(0)` is `x₀` restricted to `R`
  have hsol : (fun i : M.reachSet x₀ => (exp (t • M.toMatrix) *ᵥ x₀) i) =
      exp (t • (M.reduced x₀).toMatrix) *ᵥ
        (fun i : M.reachSet x₀ => (exp ((0 : ℝ) • M.toMatrix) *ᵥ x₀) i) :=
    eq_exp_smul_mulVec_of_hasDerivAt (M.reduced x₀).toMatrix
      (fun s : ℝ => fun i : M.reachSet x₀ => (exp (s • M.toMatrix) *ᵥ x₀) i) hy t
  have h0 : (fun i : M.reachSet x₀ => (exp ((0 : ℝ) • M.toMatrix) *ᵥ x₀) i) =
      fun j : M.reachSet x₀ => x₀ j := by
    funext i
    rw [exp_zero_smul, Matrix.one_mulVec]
  rw [h0] at hsol
  exact congrFun hsol i

end PosSys
