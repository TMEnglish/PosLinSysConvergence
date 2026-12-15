/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
module

public import PosLinearSysConvergence.MatrixExp
public import PosLinearSysConvergence.Reachability
import Mathlib.Tactic

/-!
# The sign pattern of the exponential of a Metzler matrix

For a Metzler matrix `A` (`lem:the-sign-pattern-of-e-at` of the text):

* `Metzler.exp_smul_apply_nonneg`: `e^{At} ≥ 0` for `t ≥ 0`;
* `Metzler.exp_smul_apply_pos`, `Metzler.exp_smul_apply_eq_zero`,
  `Metzler.exp_smul_apply_pos_iff`: for `t > 0`, the entry `(i, j)` of `e^{At}` is positive
  exactly when `i` is reachable from `j`, and it is zero otherwise.

As in the text, the proof writes `e^{At} = e^{-ct} e^{Bt}` with the nonnegative matrix
`B = A + c I` of `M.shift`, and reads the sign off the power series of `e^{Bt}`.
-/

open Matrix NormedSpace

namespace PosSys

variable {n : Type*} [Fintype n] [DecidableEq n]

section Support

/-!
### Supporting lemmas

None of these is public. `B` stands for the nonnegative matrix `A + c I` of `M.shift`.
-/

/-- Every power of a nonnegative matrix is nonnegative. -/
theorem NonnegRealMatrix.pow_apply_nonneg (N : NonnegRealMatrix n) (k : ℕ) (i j : n) :
    0 ≤ (N.toMatrix ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (N.nonneg l j)

/-- `B` and `A` have the same off-diagonal entries. -/
theorem Metzler.shift_apply_of_ne (M : Metzler n) {i j : n} (hij : i ≠ j) :
    M.shift.toMatrix i j = M.toMatrix i j := by
  simp only [Metzler.shift_toMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
    smul_eq_mul, mul_zero, add_zero]

/-- If `i` is reachable from `j` in `A`, then `(B ^ k) i j > 0` for some `k`. -/
theorem Metzler.exists_shift_pow_apply_pos (M : Metzler n) {i j : n} (h : M.Reachable j i) :
    ∃ k : ℕ, 0 < (M.shift.toMatrix ^ k) i j := by
  unfold Metzler.Reachable at h
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @tail a b _ hab ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [pow_succ', Matrix.mul_apply]
    have hBba : 0 < M.shift.toMatrix b a := by
      rw [M.shift_apply_of_ne hab.1]
      exact hab.2
    have hpos : 0 < M.shift.toMatrix b a * (M.shift.toMatrix ^ k) a j := mul_pos hBba hk
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun l => M.shift.toMatrix b l * (M.shift.toMatrix ^ k) l j)
        (fun l _ => mul_nonneg (M.shift.nonneg b l) (M.shift.pow_apply_nonneg k l j))
        (Finset.mem_univ a))

/-- If `(B ^ k) i j ≠ 0` for some `k`, then `i` is reachable from `j` in `A`. -/
theorem Metzler.reachable_of_shift_pow_apply_ne_zero (M : Metzler n) (k : ℕ) {i j : n}
    (h : (M.shift.toMatrix ^ k) i j ≠ 0) : M.Reachable j i := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    by_cases hij : i = j
    · subst hij
      exact Metzler.Reachable.refl M i
    · simp [hij] at h
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : M.shift.toMatrix i l ≠ 0 := left_ne_zero_of_mul hl
    have h2 : (M.shift.toMatrix ^ k) l j ≠ 0 := right_ne_zero_of_mul hl
    have hjl : M.Reachable j l := ih h2
    by_cases hil : i = l
    · subst hil
      exact hjl
    · refine hjl.tail ⟨hil, ?_⟩
      rw [← M.shift_apply_of_ne hil]
      exact lt_of_le_of_ne (M.shift.nonneg i l) (Ne.symm h1)

/-- `e^{At} = e^{-ct} e^{Bt}`. -/
theorem Metzler.exp_smul_eq_shift (M : Metzler n) (t : ℝ) :
    exp (t • M.toMatrix) = Real.exp (-M.shiftConst * t) • exp (t • M.shift.toMatrix) :=
  PosSys.exp_smul_eq_shift M.toMatrix M.shiftConst t

end Support

/-- `lem:the-sign-pattern-of-e-at`: `e^{At} ≥ 0` for every `t ≥ 0`. -/
public theorem Metzler.exp_smul_apply_nonneg (M : Metzler n) {t : ℝ} (ht : 0 ≤ t) (i j : n) :
    0 ≤ (exp (t • M.toMatrix)) i j := by
  rw [M.exp_smul_eq_shift t, Matrix.smul_apply, smul_eq_mul]
  refine mul_nonneg (Real.exp_pos _).le ?_
  refine HasSum.nonneg (fun k => ?_) (hasSum_exp_smul_apply _ t i j)
  exact mul_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (pow_nonneg ht k))
    (M.shift.pow_apply_nonneg k i j)

/-- `lem:the-sign-pattern-of-e-at`: for `t > 0`, `(e^{At}) i j > 0` if `i` is reachable from `j`
in `A`. -/
public theorem Metzler.exp_smul_apply_pos (M : Metzler n) {t : ℝ} (ht : 0 < t) {i j : n}
    (h : M.Reachable j i) : 0 < (exp (t • M.toMatrix)) i j := by
  rw [M.exp_smul_eq_shift t, Matrix.smul_apply, smul_eq_mul]
  refine mul_pos (Real.exp_pos _) ?_
  obtain ⟨k, hk⟩ := M.exists_shift_pow_apply_pos h
  have hterm : ∀ l : ℕ, 0 ≤ ((l.factorial : ℝ)⁻¹ * t ^ l) * (M.shift.toMatrix ^ l) i j := fun l =>
    mul_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (pow_nonneg ht.le l))
      (M.shift.pow_apply_nonneg l i j)
  have hkpos : 0 < ((k.factorial : ℝ)⁻¹ * t ^ k) * (M.shift.toMatrix ^ k) i j :=
    mul_pos (mul_pos (inv_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos k))) (pow_pos ht k)) hk
  exact lt_of_lt_of_le hkpos
    (le_hasSum (hasSum_exp_smul_apply _ t i j) k fun l _ => hterm l)

/-- `lem:the-sign-pattern-of-e-at`: `(e^{At}) i j = 0` if `i` is not reachable from `j` in `A`.
This holds for every real `t`. -/
public theorem Metzler.exp_smul_apply_eq_zero (M : Metzler n) (t : ℝ) {i j : n}
    (h : ¬ M.Reachable j i) : (exp (t • M.toMatrix)) i j = 0 := by
  rw [M.exp_smul_eq_shift t, Matrix.smul_apply, smul_eq_mul]
  have hzero : ∀ k : ℕ, (M.shift.toMatrix ^ k) i j = 0 := by
    intro k
    by_contra hne
    exact h (M.reachable_of_shift_pow_apply_ne_zero k hne)
  have hsum := hasSum_exp_smul_apply M.shift.toMatrix t i j
  simp only [hzero, mul_zero] at hsum
  rw [hsum.unique hasSum_zero, mul_zero]

/-- `lem:the-sign-pattern-of-e-at`, as an equivalence: for `t > 0`, `(e^{At}) i j > 0` exactly when
`i` is reachable from `j` in `A`. -/
public theorem Metzler.exp_smul_apply_pos_iff (M : Metzler n) {t : ℝ} (ht : 0 < t) {i j : n} :
    0 < (exp (t • M.toMatrix)) i j ↔ M.Reachable j i := by
  refine ⟨fun h => ?_, M.exp_smul_apply_pos ht⟩
  by_contra hne
  rw [M.exp_smul_apply_eq_zero t hne] at h
  exact lt_irrefl 0 h

end PosSys
