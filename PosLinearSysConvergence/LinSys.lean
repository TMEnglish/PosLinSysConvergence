/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Order.Pi
public import PosLinearSysConvergence.MatrixExp

/-!
# Linear systems as structures

* `LinSys A`: a function `x` of time with `ẋ(t) = A x(t)` at every real `t`. The matrix `A` is a
  parameter, so `S : LinSys A` reads "`S` is a solution of `ẋ = A x`".
* `NonzeroNonnegSys A`: a `LinSys A` whose initial state `x 0` is nonzero nonnegative.
* `LinSys.solution_formula`: `x(t) = e^{At} x(0)` for every real `t`
  (`prop:formula-for-the-state`).
* `LinSys.ext_of_init`: a system is determined by its matrix and its initial state.
* `LinSys.ofInit A x₀`: the system with the matrix `A` and the initial state `x₀`.
-/

open Matrix NormedSpace

namespace PosSys

variable {n : Type*} [Fintype n]

/-- A linear system with the matrix `A`: a function `x` of time with `ẋ(t) = A x(t)` at every real
`t`. The matrix is a parameter of the structure, so `S : LinSys A` reads "`S` is a solution of
`ẋ = A x`". -/
public structure LinSys (A : Matrix n n ℝ) where
  /-- The state as a function of time. -/
  x : ℝ → n → ℝ
  /-- The differential equation holds at every real time. -/
  hasDerivAt : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t

/-- A linear system with the matrix `A` whose initial state `x 0` is nonzero nonnegative. -/
public structure NonzeroNonnegSys (A : Matrix n n ℝ) extends LinSys A where
  /-- The initial state is nonzero nonnegative. -/
  init_nonzero_nonneg : 0 < x 0

variable [DecidableEq n] {A : Matrix n n ℝ}

/-- `prop:formula-for-the-state`: `x(t) = e^{At} x(0)` for every real `t`. -/
public theorem LinSys.solution_formula (S : LinSys A) (t : ℝ) : S.x t = exp (t • A) *ᵥ S.x 0 :=
  eq_exp_smul_mulVec_of_hasDerivAt A S.x S.hasDerivAt t

omit [DecidableEq n] in
/-- Uniqueness: two linear systems with the same matrix and the same initial state are equal. -/
public theorem LinSys.ext_of_init {S T : LinSys A} (h : S.x 0 = T.x 0) : S = T := by
  classical
  have hx : S.x = T.x := funext fun t => by
    rw [S.solution_formula t, T.solution_formula t, h]
  obtain ⟨x, hx'⟩ := S
  obtain ⟨y, hy'⟩ := T
  have hxy : x = y := hx
  subst hxy
  rfl

/-- Existence: the linear system with the matrix `A` and the initial state `x₀`. Its state is
`e^{At} x₀`. -/
@[expose] public noncomputable def LinSys.ofInit (A : Matrix n n ℝ) (x₀ : n → ℝ) : LinSys A where
  x := fun t => exp (t • A) *ᵥ x₀
  hasDerivAt := fun t => hasDerivAt_exp_smul_mulVec A x₀ t

/-- The system `LinSys.ofInit A x₀` starts at `x₀`. -/
public theorem LinSys.ofInit_x_zero (A : Matrix n n ℝ) (x₀ : n → ℝ) :
    (LinSys.ofInit A x₀).x 0 = x₀ := by
  change exp ((0 : ℝ) • A) *ᵥ x₀ = x₀
  rw [exp_zero_smul, Matrix.one_mulVec]

/-- Every linear system is the one built from its own initial state. -/
public theorem LinSys.eq_ofInit (S : LinSys A) : S = LinSys.ofInit A (S.x 0) :=
  LinSys.ext_of_init (LinSys.ofInit_x_zero A (S.x 0)).symm

end PosSys
