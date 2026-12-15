/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# The spectrum, spectral radius and spectral abscissa of a complex square matrix

For a complex square matrix `B` with at least one row:

* `Spectrum B`: its eigenvalues as a nonempty finite set, with the largest modulus (`radius`) and
  the largest real part (`abscissa`) of an eigenvalue; `Spectrum.of B` is the spectrum of `B`.
* `Spectrum.specRadius B` and `Spectrum.specAbscissa B`: the spectral radius and the spectral
  abscissa, as real numbers.
* `mod_le_specRadius`, `exists_mod_eq_specRadius`, `specRadius_nonneg`, `re_le_specAbscissa`,
  `exists_re_eq_specAbscissa`: what they mean, in terms of Mathlib's `spectrum ℂ B`.
* `Spectrum.gelfand_formula`: Gelfand's formula for `specRadius B`, in real numbers.
-/

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The spectrum of a complex square matrix `B`: its eigenvalues, the spectral radius and the
spectral abscissa. -/
public structure Spectrum (B : Matrix n n ℂ) where
  /-- The eigenvalues of `B`, as a nonempty finite set. -/
  eigenvalues : {s : Finset ℂ // s.Nonempty}
  /-- The eigenvalues are exactly the elements of Mathlib's spectrum of `B`. -/
  mem_iff : ∀ μ : ℂ, μ ∈ eigenvalues.val ↔ μ ∈ spectrum ℂ B
  /-- The spectral radius: the largest modulus of an eigenvalue. -/
  radius : ℝ
  /-- Every eigenvalue has modulus at most `radius`. -/
  mod_le_radius : ∀ μ ∈ eigenvalues.val, ‖μ‖ ≤ radius
  /-- Some eigenvalue has modulus exactly `radius`. -/
  exists_mod_eq_radius : ∃ μ ∈ eigenvalues.val, ‖μ‖ = radius
  /-- The spectral abscissa: the largest real part of an eigenvalue. -/
  abscissa : ℝ
  /-- Every eigenvalue has real part at most `abscissa`. -/
  re_le_abscissa : ∀ μ ∈ eigenvalues.val, μ.re ≤ abscissa
  /-- Some eigenvalue has real part exactly `abscissa`. -/
  exists_re_eq_abscissa : ∃ μ ∈ eigenvalues.val, μ.re = abscissa

namespace Spectrum

/-- The spectrum of a complex square matrix with at least one row. -/
public noncomputable def of (B : Matrix n n ℂ) : Spectrum B :=
  have h : B.finite_spectrum.toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty _).2 (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ B)
  { eigenvalues := ⟨B.finite_spectrum.toFinset, h⟩
    mem_iff := fun _ => Set.Finite.mem_toFinset _
    radius := (B.finite_spectrum.toFinset.image (‖·‖)).max' (h.image _)
    mod_le_radius := fun _ hμ => Finset.le_max' _ _ (Finset.mem_image_of_mem _ hμ)
    exists_mod_eq_radius := Finset.mem_image.1 (Finset.max'_mem _ _)
    abscissa := (B.finite_spectrum.toFinset.image Complex.re).max' (h.image _)
    re_le_abscissa := fun _ hμ => Finset.le_max' _ _ (Finset.mem_image_of_mem _ hμ)
    exists_re_eq_abscissa := Finset.mem_image.1 (Finset.max'_mem _ _) }

/-- The spectral radius of a complex square matrix with at least one row. -/
@[expose] public noncomputable def specRadius (B : Matrix n n ℂ) : ℝ :=
  (Spectrum.of B).radius

/-- The spectral abscissa of a complex square matrix with at least one row. -/
@[expose] public noncomputable def specAbscissa (B : Matrix n n ℂ) : ℝ :=
  (Spectrum.of B).abscissa

/-!
### `specRadius B` and `specAbscissa B` in terms of Mathlib's `spectrum ℂ B`

The fields of `Spectrum B` speak of its own finite set `eigenvalues`. These theorems say the same
of `specRadius B` and `specAbscissa B`, for the elements of Mathlib's `spectrum ℂ B`.
-/

/-- Every eigenvalue of `B` has modulus at most `specRadius B`. -/
public theorem mod_le_specRadius {B : Matrix n n ℂ} {μ : ℂ} (h : μ ∈ spectrum ℂ B) :
    ‖μ‖ ≤ specRadius B :=
  (Spectrum.of B).mod_le_radius μ (((Spectrum.of B).mem_iff μ).2 h)

/-- Some eigenvalue of `B` has modulus exactly `specRadius B`. -/
public theorem exists_mod_eq_specRadius (B : Matrix n n ℂ) :
    ∃ μ ∈ spectrum ℂ B, ‖μ‖ = specRadius B :=
  let ⟨μ, hμ, h⟩ := (Spectrum.of B).exists_mod_eq_radius
  ⟨μ, ((Spectrum.of B).mem_iff μ).1 hμ, h⟩

/-- The spectral radius is nonnegative. -/
public theorem specRadius_nonneg (B : Matrix n n ℂ) : 0 ≤ specRadius B :=
  let ⟨μ, _, h⟩ := exists_mod_eq_specRadius B
  (norm_nonneg μ).trans_eq h

/-- Every eigenvalue of `B` has real part at most `specAbscissa B`. -/
public theorem re_le_specAbscissa {B : Matrix n n ℂ} {μ : ℂ} (h : μ ∈ spectrum ℂ B) :
    μ.re ≤ specAbscissa B :=
  (Spectrum.of B).re_le_abscissa μ (((Spectrum.of B).mem_iff μ).2 h)

/-- Some eigenvalue of `B` has real part exactly `specAbscissa B`. -/
public theorem exists_re_eq_specAbscissa (B : Matrix n n ℂ) :
    ∃ μ ∈ spectrum ℂ B, μ.re = specAbscissa B :=
  let ⟨μ, hμ, h⟩ := (Spectrum.of B).exists_re_eq_abscissa
  ⟨μ, ((Spectrum.of B).mem_iff μ).1 hμ, h⟩

/-!
### Gelfand's formula

Mathlib states Gelfand's formula for its own spectral radius, a supremum in the extended
nonnegative reals. The crossing to `specRadius B` is made here, once, and the formula is stated
for `specRadius B` in real numbers.
-/

/-- Mathlib's spectral radius of `B` is `specRadius B`. Not public: it serves only to bring
Gelfand's formula over from Mathlib. -/
theorem spectralRadius_eq_ofReal_specRadius (B : Matrix n n ℂ) :
    spectralRadius ℂ B = ENNReal.ofReal (specRadius B) := by
  rw [spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun k hk => ?_) ?_
  · exact (ofReal_norm k).symm.trans_le (ENNReal.ofReal_le_ofReal (mod_le_specRadius hk))
  · obtain ⟨μ, hμmem, hμ⟩ := exists_mod_eq_specRadius B
    have h : ENNReal.ofReal (specRadius B) = (‖μ‖₊ : ENNReal) := by
      rw [← hμ]
      exact ofReal_norm μ
    rw [h]
    exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ B) => (‖k‖₊ : ENNReal)) μ hμmem

open scoped Matrix.Norms.Operator in
/-- **Gelfand's formula**: `‖B ^ k‖ ^ (1 / k)` tends to `specRadius B` as `k` tends to infinity.
The norm of a matrix is the one induced by the maximum norm of vectors
(`Matrix.Norms.Operator`). -/
public theorem gelfand_formula (B : Matrix n n ℂ) :
    Filter.Tendsto (fun k : ℕ => ‖B ^ k‖ ^ (k : ℝ)⁻¹) Filter.atTop (nhds (specRadius B)) := by
  have h := spectrum.spectralRadius_eq_gelfandRadius B
  rw [spectralRadius_eq_ofReal_specRadius] at h
  rw [(ENNReal.ofReal_eq_ofReal_iff (specRadius_nonneg B) (gelfandRadius_nonneg B)).1 h]
  exact tendsto_gelfandRadius B

end Spectrum
