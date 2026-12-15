/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Metzler matrices and nonnegative real matrices

Under construction
-/

open Matrix

namespace PosSys


/-- A Metzler matrix: a real square matrix with nonnegative off-diagonal entries. -/
public structure Metzler (n : Type*) where
  /-- The underlying matrix. -/
  toMatrix : Matrix n n ℝ
  nonneg_offDiag : ∀ i j, i ≠ j → 0 ≤ toMatrix i j

/-- A nonnegative real matrix: a real square matrix whose entries are all nonnegative. -/
public structure NonnegRealMatrix (n : Type*) extends Metzler n where
  nonneg : ∀ i j, 0 ≤ toMatrix i j
  nonneg_offDiag := fun i j _ => nonneg i j

/-- The matrix, regarded as a complex matrix. -/
@[expose] public noncomputable def Metzler.toComplex {n : Type*} (M : Metzler n) :
  Matrix n n ℂ := M.toMatrix.map (algebraMap ℝ ℂ)

end PosSys
