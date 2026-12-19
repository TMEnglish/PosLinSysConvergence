/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Order.Pi
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Eigenpairs of a square matrix

An eigenpair of a matrix `A` is an eigenvalue `val` together with an eigenvector `vec` for it,
held as one object.

* `EigPair.Abstract A`: an eigenpair over any field; `EigPair.Complex A` and `EigPair.Real A`:
  over `ℂ` and over `ℝ`.
* `EigPair.NonnegVec A` and `EigPair.PosVec A`: real eigenpairs whose vector is nonzero
  nonnegative, respectively positive. The eigenvalue is not constrained, and may be negative.
* `EigPair.Real.toComplex`: a real eigenpair of `A`, as an eigenpair of `A` regarded as a complex
  matrix.
* `val_mem_spectrum`, `exists_of_mem_spectrum`, `mem_spectrum_iff`,
  `exists_of_exists_mem_spectrum`: the passage between eigenpairs and Mathlib's `spectrum`.
* `Abstract.val_eq_sum_vec_mul_colSum`: if the entries of the eigenvector sum to `1`, then the
  eigenvalue is the sum of the column sums of `A`, weighted by the entries of the eigenvector.
-/

namespace EigPair

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {K : Type*} [Field K]

/-- A general eigenvector `vec` of `A`, with its eigenvalue `val`. -/
public structure Abstract (A : Matrix n n K) where
  val : K
  vec : n → K
  vec_ne_zero : vec ≠ 0
  mulVec_eq : A.mulVec vec = val • vec

/-- The eigenvalue of an eigenvector of `A` belongs to the spectrum of `A`. -/
public theorem Abstract.val_mem_spectrum {A : Matrix n n K} (e : Abstract A) :
    e.val ∈ spectrum K A := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨e.vec, e.vec_ne_zero, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  exact e.mulVec_eq.symm

/-- Every element of the spectrum of `A` is the eigenvalue of some eigenvector of `A`. -/
public theorem Abstract.exists_of_mem_spectrum {A : Matrix n n K} {μ : K}
    (h : μ ∈ spectrum K A) : ∃ e : Abstract A, e.val = μ := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at h
  obtain ⟨z, hz0, hz⟩ := h
  rw [Matrix.sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hz
  exact ⟨{ val := μ, vec := z, vec_ne_zero := hz0, mulVec_eq := hz.symm }, rfl⟩

/-- A scalar belongs to the spectrum of `A` if and only if it is the eigenvalue of some
eigenvector of `A`. -/
public theorem Abstract.mem_spectrum_iff {A : Matrix n n K} {μ : K} :
    μ ∈ spectrum K A ↔ ∃ e : Abstract A, e.val = μ :=
  ⟨Abstract.exists_of_mem_spectrum, fun ⟨e, he⟩ => he ▸ e.val_mem_spectrum⟩

/-- If some element of the spectrum of `A` has a property, then some eigenvector of `A` has an
eigenvalue with that property. -/
public theorem Abstract.exists_of_exists_mem_spectrum {A : Matrix n n K} {p : K → Prop}
    (h : ∃ μ ∈ spectrum K A, p μ) : ∃ e : Abstract A, p e.val :=
  let ⟨_, hμ, hp⟩ := h
  let ⟨e, he⟩ := Abstract.exists_of_mem_spectrum hμ
  ⟨e, he ▸ hp⟩

omit [DecidableEq n] in
/-- If the entries of an eigenvector `p` of `A` sum to `1`, then its eigenvalue is `∑ⱼ pⱼ mⱼ`,
where `mⱼ` is the `j`-th column sum of `A`. -/
public theorem Abstract.val_eq_sum_vec_mul_colSum {A : Matrix n n K} (e : Abstract A)
    (h : ∑ i, e.vec i = 1) : e.val = ∑ j, e.vec j * ∑ i, A i j := by
  -- Sum the entries of `A p = λ p`: the right side gives `λ`, the left side `∑ᵢ ∑ⱼ Aᵢⱼ pⱼ`.
  calc e.val = ∑ i, (e.val • e.vec) i := by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h, mul_one]
    _ = ∑ i, ∑ j, A i j * e.vec j := by
        rw [← e.mulVec_eq]
        rfl
    _ = ∑ j, e.vec j * ∑ i, A i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, mul_comm]


/-- A complex eigenvector `vec` of `A`, with its eigenvalue `val`. -/
public structure Complex (A : Matrix n n ℂ) extends Abstract A where

/-- Every element of the spectrum of a complex matrix `A` is the eigenvalue of some complex
eigenvector of `A`. -/
public theorem Complex.exists_of_mem_spectrum {A : Matrix n n ℂ} {μ : ℂ}
    (h : μ ∈ spectrum ℂ A) : ∃ c : Complex A, c.val = μ :=
  let ⟨e, he⟩ := Abstract.exists_of_mem_spectrum h; ⟨⟨e⟩, he⟩

/-- A complex number belongs to the spectrum of a complex matrix `A` if and only if it is the
eigenvalue of some complex eigenvector of `A`. -/
public theorem Complex.mem_spectrum_iff {A : Matrix n n ℂ} {μ : ℂ} :
    μ ∈ spectrum ℂ A ↔ ∃ c : Complex A, c.val = μ :=
  ⟨Complex.exists_of_mem_spectrum, fun ⟨c, hc⟩ => hc ▸ c.val_mem_spectrum⟩

/-- If some element of the spectrum of a complex matrix `A` has a property, then some complex
eigenvector of `A` has an eigenvalue with that property. -/
public theorem Complex.exists_of_exists_mem_spectrum {A : Matrix n n ℂ} {p : ℂ → Prop}
    (h : ∃ μ ∈ spectrum ℂ A, p μ) : ∃ c : Complex A, p c.val :=
  let ⟨e, he⟩ := Abstract.exists_of_exists_mem_spectrum h; ⟨⟨e⟩, he⟩

/-- A real eigenvector `vec` of `A`, with its eigenvalue `val`. -/
public structure Real (A : Matrix n n ℝ) extends Abstract A where

/-- A real eigenvector of `A`, with its eigenvalue, as a complex eigenvector of the complex
matrix that has the entries of `A`. -/
@[expose] public noncomputable def Real.toComplex {A : Matrix n n ℝ} (e : Real A) :
    Complex (A.map (algebraMap ℝ ℂ)) where
  val := (e.val : ℂ)
  vec := algebraMap ℝ ℂ ∘ e.vec
  vec_ne_zero := by
    intro h0
    apply e.vec_ne_zero
    funext i
    have := congrFun h0 i
    simpa using this
  mulVec_eq := by
    funext i
    rw [← RingHom.map_mulVec, e.mulVec_eq]
    simp

/-- A nonzero nonnegative eigenvector `vec` of `A`, with its eigenvalue `val`. -/
public structure NonnegVec (A : Matrix n n ℝ) extends Real A where
  vec_nonzero_nonneg : 0 < vec
  vec_ne_zero := vec_nonzero_nonneg.ne'

/-- A strictly positive eigenvector `vec` of `A`, with its eigenvalue `val`. -/
public structure PosVec (A : Matrix n n ℝ) extends NonnegVec A where
  vec_pos : ∀ i, 0 < vec i

end EigPair
