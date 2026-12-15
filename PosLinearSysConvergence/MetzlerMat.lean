/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Metzler matrices and nonnegative real matrices

* `Metzler n`: a real square matrix with nonnegative off-diagonal entries
  (`def:metzler-matrix`). `NonnegRealMatrix n`: one with all entries nonnegative; it is a
  `Metzler n`.
* `Metzler.toComplex`: the matrix regarded as a complex matrix.
* `Metzler.submatrix`: a principal submatrix of a Metzler matrix, again a Metzler matrix.
* `Metzler.shiftConst` and `Metzler.shift`: the constant `c = ∑ i, |A i i|` and the nonnegative
  matrix `A + c I`.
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

/-- The principal submatrix of a Metzler matrix on a family of distinct indices is Metzler. -/
@[expose] public def Metzler.submatrix {n m : Type*} (M : Metzler n) (f : m → n)
    (hf : Function.Injective f) : Metzler m where
  toMatrix := M.toMatrix.submatrix f f
  nonneg_offDiag := fun i j hij => M.nonneg_offDiag (f i) (f j) fun h => hij (hf h)

section Shift

/-!
### The shift of a Metzler matrix to a nonnegative matrix

For a Metzler matrix `A` and `c = ∑ i, |A i i|`, the matrix `A + c I` is nonnegative.
-/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real number `c` for which `A + c I` is nonnegative: the sum of the absolute values of the
diagonal entries of `A`. -/
@[expose] public noncomputable def Metzler.shiftConst (M : Metzler n) : ℝ :=
  ∑ i, |M.toMatrix i i|

omit [DecidableEq n] in
/-- The constant `c` is nonnegative. -/
public theorem Metzler.shiftConst_nonneg (M : Metzler n) : 0 ≤ M.shiftConst :=
  Finset.sum_nonneg fun i _ => abs_nonneg (M.toMatrix i i)

/-- Every entry of `A + c I` is nonnegative. -/
public theorem Metzler.add_shiftConst_smul_one_nonneg (M : Metzler n) (i j : n) :
    0 ≤ (M.toMatrix + M.shiftConst • (1 : Matrix n n ℝ)) i j := by
  by_cases hij : i = j
  · subst hij
    have h1 : |M.toMatrix i i| ≤ M.shiftConst :=
      Finset.single_le_sum (f := fun k => |M.toMatrix k k|) (fun k _ => abs_nonneg _)
        (Finset.mem_univ i)
    have h2 := neg_abs_le (M.toMatrix i i)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith
  · simpa [Matrix.one_apply, hij] using M.nonneg_offDiag i j hij

/-- The nonnegative matrix `A + c I`, where `c` is `M.shiftConst`. -/
@[expose] public noncomputable def Metzler.shift (M : Metzler n) : NonnegRealMatrix n where
  toMatrix := M.toMatrix + M.shiftConst • (1 : Matrix n n ℝ)
  nonneg := M.add_shiftConst_smul_one_nonneg

/-- The matrix of `M.shift` is `A + c I`. -/
public theorem Metzler.shift_toMatrix (M : Metzler n) :
    M.shift.toMatrix = M.toMatrix + M.shiftConst • (1 : Matrix n n ℝ) := rfl

end Shift

end PosSys
