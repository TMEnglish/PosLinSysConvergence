/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Linear systems as structures

Under construction
-/

open Matrix NormedSpace

namespace PosSys

/-- A linear system `(A, x)`: a real square matrix `A` and a function `x` of time with
`ẋ(t) = A x(t)` for all real `t`. -/
public structure LinSys (n : Type*) [Fintype n] where
  /-- The matrix of the system. -/
  A : Matrix n n ℝ
  /-- The state as a function of time. -/
  x : ℝ → n → ℝ
  /-- The differential equation holds at every real time. -/
  hasDerivAt : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t

/-- A linear system `(A, x)` in which `A` is Metzler. -/
public structure MetzlerSys (n : Type*) [Fintype n] extends LinSys n where
  /-- `A` is Metzler: its off-diagonal entries are nonnegative. -/
  nonneg_offDiag : ∀ i j, i ≠ j → 0 ≤ A i j

/-- A linear system `(A, x)` in which `A` is Metzler and `x 0` is nonzero nonnegative. -/
public structure NonzeroNonnegSys (n : Type*) [Fintype n] extends MetzlerSys n where
  /-- The initial state is nonzero nonnegative. -/
  init_nonzero_nonneg : 0 < x 0

/-- A linear system `(A, x)` in which `A` is nonnegative. -/
public structure NonnegMatrixSys (n : Type*) [Fintype n] extends MetzlerSys n where
  /-- The diagonal entries of `A` are nonnegative. With `nonneg_offDiag`, every entry of `A`
  is nonnegative. -/
  nonneg_diag : ∀ i, 0 ≤ A i i

variable {n : Type*} [Fintype n]

/-- The solution formula: `x(t) = exp(tA) x(0)` for every real `t`. -/
public theorem LinSys.solution_formula [DecidableEq n] (S : LinSys n) (t : ℝ) :
    S.x t = exp (t • S.A) *ᵥ S.x 0 := sorry

/-- Two linear systems with the same `A` and the same `x 0` are equal. -/
public theorem LinSys.eq_of_init_eq (S T : LinSys n) (hA : S.A = T.A) (h0 : S.x 0 = T.x 0) :
    S = T := sorry

/-- The state is nonzero nonnegative for all `t ≥ 0`. -/
public theorem NonzeroNonnegSys.state_nonzero_nonneg (S : NonzeroNonnegSys n) {t : ℝ}
    (ht : 0 ≤ t) : 0 < S.x t := sorry

/-- The total of the state is positive for all `t ≥ 0`. -/
public theorem NonzeroNonnegSys.sum_pos (S : NonzeroNonnegSys n) {t : ℝ} (ht : 0 ≤ t) :
    0 < ∑ i, S.x t i := sorry

end PosSys
