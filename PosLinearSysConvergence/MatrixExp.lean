/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# The matrix exponential

Facts about `e^{At}` for a real or complex square matrix `A` (`lem:the-matrix-exponential` of the
text). Mathlib's matrix exponential is `NormedSpace.exp`, and `e^{At}` is written `exp (t • A)`.

* the derivative: `hasDerivAt_exp_smul`, `hasDerivAt_exp_smul_apply`, `hasDerivAt_exp_smul_mulVec`;
* uniqueness: `eq_exp_smul_mulVec_of_hasDerivAt` (a function with the derivative `A x(t)` at every
  real `t` is `e^{At} x(0)`);
* the semigroup law `exp_add_smul`, and `exp_zero_smul`;
* the shift by a multiple of the identity: `exp_smul_add_smul_one`, `exp_smul_eq_shift` (real) and
  `exp_smul_eq_cexp_smul` (complex);
* the entrywise power series `hasSum_exp_smul_apply`;
* the action on an eigenvector, `exp_smul_mulVec_of_mulVec_eq_smul`;
* from real to complex matrices: `exp_smul_map_ofReal`, `ofReal_exp_smul_apply`.

The statements do not mention a matrix norm; an operator norm is chosen inside the proofs where
Mathlib's lemmas need one.
-/

namespace PosSys

open Matrix NormedSpace Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Real matrices -/

/-- `lem:the-matrix-exponential:ode`: `d/dt e^{At} = A e^{At}`. -/
public theorem hasDerivAt_exp_smul (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A)) (A * exp (t • A)) t := by
  open scoped Matrix.Norms.Operator in
  exact hasDerivAt_exp_smul_const' A t

/-- `lem:the-matrix-exponential:ode`, entrywise. -/
public theorem hasDerivAt_exp_smul_apply (A : Matrix n n ℝ) (t : ℝ) (a b : n) :
    HasDerivAt (fun s : ℝ => (exp (s • A)) a b) ((A * exp (t • A)) a b) t :=
  hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_exp_smul A t) a) b

/-- `A` commutes with `e^{At}`. -/
public theorem commute_exp_smul (A : Matrix n n ℝ) (t : ℝ) : Commute A (exp (t • A)) :=
  ((Commute.refl A).smul_right t).exp_right

/-- `lem:the-matrix-exponential:ode` applied to a vector: `d/dt (e^{At} v) = A (e^{At} v)`. -/
public theorem hasDerivAt_exp_smul_mulVec (A : Matrix n n ℝ) (v : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A) *ᵥ v) (A *ᵥ (exp (t • A) *ᵥ v)) t := by
  rw [hasDerivAt_pi]
  intro a
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    fun b (_ : b ∈ Finset.univ) => (hasDerivAt_exp_smul_apply A t a b).mul_const (v b)
  rw [Matrix.mulVec_mulVec]
  exact h

/-- `lem:the-matrix-exponential:ode`: `e^{A·0} = I`. -/
public theorem exp_zero_smul (A : Matrix n n ℝ) : exp ((0 : ℝ) • A) = 1 := by
  rw [zero_smul, exp_zero]

/-- `lem:the-matrix-exponential:semigroup`: `e^{A(s+t)} = e^{As} e^{At}`. -/
public theorem exp_add_smul (A : Matrix n n ℝ) (s t : ℝ) :
    exp ((s + t) • A) = exp (s • A) * exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)

public theorem exp_smul_one_real (r : ℝ) :
    exp (r • (1 : Matrix n n ℝ)) = Real.exp r • (1 : Matrix n n ℝ) := by
  have h : algebraMap ℝ (Matrix n n ℝ) (exp r) = exp (algebraMap ℝ (Matrix n n ℝ) r) := by
    open scoped Matrix.Norms.Operator in
    exact algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix n n ℝ) r
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
  rw [← h, Real.exp_eq_exp_ℝ]

/-- `lem:the-matrix-exponential:shift`, for a real shift `c`: `e^{(A + cI)t} = e^{ct} e^{At}`. -/
public theorem exp_smul_add_smul_one (A : Matrix n n ℝ) (c t : ℝ) :
    exp (t • (A + c • (1 : Matrix n n ℝ))) = Real.exp (c * t) • exp (t • A) := by
  rw [smul_add, smul_smul,
    Matrix.exp_add_of_commute _ _ ((Commute.one_right (t • A)).smul_right (t * c)),
    exp_smul_one_real, mul_smul_comm, mul_one, mul_comm t c]

/-- `lem:the-matrix-exponential:shift`, read the other way: `e^{At} = e^{-ct} e^{(A + cI)t}`. -/
public theorem exp_smul_eq_shift (A : Matrix n n ℝ) (c t : ℝ) :
    exp (t • A) = Real.exp (-c * t) • exp (t • (A + c • (1 : Matrix n n ℝ))) := by
  have h := exp_smul_add_smul_one (A + c • (1 : Matrix n n ℝ)) (-c) t
  rwa [neg_smul, add_neg_cancel_right] at h

/-- The power series of `e^{At}`, entry by entry. -/
public theorem hasSum_exp_smul_apply (A : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * t ^ k) * (A ^ k) i j) ((exp (t • A)) i j) := by
  have hsum : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • A) ^ k) (exp (t • A)) := by
    open scoped Matrix.Norms.Operator in
    exact exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
  have h2 := hsum.map (Matrix.entryAddMonoidHom ℝ i j) (continuous_id.matrix_elem i j)
  have hfun : (⇑(Matrix.entryAddMonoidHom ℝ i j) ∘
      fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • A) ^ k) =
      fun k => ((k.factorial : ℝ)⁻¹ * t ^ k) * (A ^ k) i j := by
    funext k
    change (((k.factorial : ℝ)⁻¹) • (t • A) ^ k) i j = _
    rw [smul_pow, smul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [hfun] at h2
  exact h2

/-- Uniqueness: a function `x` with the derivative `A x(t)` at every real `t` is
`x t = e^{At} x(0)`, for every real `t`. (Compare `lem:the-matrix-exponential:unique` of the text,
which is stated for a solution on `[0, ∞)` with a one-sided derivative at `0`. Here the derivative
is the ordinary one, at every real `t`.) -/
public theorem eq_exp_smul_mulVec_of_hasDerivAt (A : Matrix n n ℝ) (x : ℝ → n → ℝ)
    (hx : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t) t) :
    ∀ t : ℝ, x t = exp (t • A) *ᵥ x 0 := by
  -- the vector field `y ↦ A y` is Lipschitz
  obtain ⟨K, hK⟩ : ∃ K : NNReal, LipschitzWith K (fun y : n → ℝ => A *ᵥ y) := by
    refine ⟨‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)‖₊, ?_⟩
    exact (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).lipschitzWith
  -- `t ↦ e^{At} x(0)` has the same derivative, and the same value at `0`
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (s • A) *ᵥ x 0)
      (A *ᵥ (exp (s • A) *ᵥ x 0)) s := fun s => hasDerivAt_exp_smul_mulVec A (x 0) s
  have h0 : x 0 = exp ((0 : ℝ) • A) *ᵥ x 0 := by
    rw [exp_zero_smul, Matrix.one_mulVec]
  -- so the two functions are equal, by uniqueness for `ẏ = A y` on the whole real line
  have heq : x = fun s : ℝ => exp (s • A) *ᵥ x 0 :=
    ODE_solution_unique_univ (v := fun _ y => A *ᵥ y) (s := fun _ => Set.univ) (t₀ := 0)
      (fun _ => hK.lipschitzOnWith) (fun s => ⟨hx s, Set.mem_univ _⟩)
      (fun s => ⟨hg s, Set.mem_univ _⟩) h0
  intro t
  exact congrFun heq t

/-! ### Complex matrices -/

public theorem exp_smul_one_complex (r : ℂ) :
    exp (r • (1 : Matrix n n ℂ)) = Complex.exp r • (1 : Matrix n n ℂ) := by
  have h : algebraMap ℂ (Matrix n n ℂ) (exp r) = exp (algebraMap ℂ (Matrix n n ℂ) r) := by
    open scoped Matrix.Norms.Operator in
    exact algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix n n ℂ) r
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
  rw [← h, Complex.exp_eq_exp_ℂ]

/-- `lem:the-matrix-exponential:shift`, for a complex shift: `e^{At} = e^{lam t} e^{(A - lam I)t}`.
-/
public theorem exp_smul_eq_cexp_smul (A : Matrix n n ℂ) (lam t : ℂ) :
    exp (t • A) = Complex.exp (lam * t) • exp (t • (A - lam • (1 : Matrix n n ℂ))) := by
  have h : t • A = t • (A - lam • (1 : Matrix n n ℂ)) + (t * lam) • (1 : Matrix n n ℂ) := by
    rw [smul_sub, smul_smul, sub_add_cancel]
  rw [h, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right (t * lam)),
    exp_smul_one_complex, mul_smul_comm, mul_one, mul_comm t lam]

/-- If `D ^ N` kills `v`, then `e^{Dt} v` is the finite sum `∑_{j<N} t^j / j! · D^j v`. -/
public theorem exp_smul_mulVec_of_pow_mulVec_eq_zero (D : Matrix n n ℂ) (v : n → ℂ) (N : ℕ)
    (h : (D ^ N) *ᵥ v = 0) (t : ℂ) :
    exp (t • D) *ᵥ v =
      ∑ j ∈ Finset.range N, ((j.factorial : ℂ)⁻¹ * t ^ j) • ((D ^ j) *ᵥ v) := by
  have hsum : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (t • D) ^ k) (exp (t • D)) := by
    open scoped Matrix.Norms.Operator in
    exact exp_series_hasSum_exp' (𝕂 := ℂ) (t • D)
  have hcont : Continuous (Matrix.mulVec.addMonoidHomLeft v : Matrix n n ℂ →+ n → ℂ) :=
    Continuous.matrix_mulVec continuous_id continuous_const
  have hsum' : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * t ^ k) • ((D ^ k) *ᵥ v))
      (exp (t • D) *ᵥ v) := by
    have h2 := hsum.map (Matrix.mulVec.addMonoidHomLeft v) hcont
    have hfun : ((Matrix.mulVec.addMonoidHomLeft v : Matrix n n ℂ →+ n → ℂ) ∘
        fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (t • D) ^ k) =
        fun k => ((k.factorial : ℂ)⁻¹ * t ^ k) • ((D ^ k) *ᵥ v) := by
      funext k
      change (((k.factorial : ℂ)⁻¹) • (t • D) ^ k) *ᵥ v = _
      rw [smul_pow, smul_smul, Matrix.smul_mulVec]
    rw [hfun] at h2
    exact h2
  have hzero : ∀ k ∉ Finset.range N,
      ((k.factorial : ℂ)⁻¹ * t ^ k) • ((D ^ k) *ᵥ v) = 0 := by
    intro k hk
    have hNk : N ≤ k := by simpa using hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNk
    have hDk : (D ^ (N + m)) *ᵥ v = 0 := by
      rw [add_comm, pow_add, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
    rw [hDk, smul_zero]
  exact hsum'.unique (hasSum_sum_of_ne_finset_zero hzero)

/-- `lem:the-matrix-exponential:eig`: if `A u = lam u` then `e^{At} u = e^{lam t} u`. -/
public theorem exp_smul_mulVec_of_mulVec_eq_smul (A : Matrix n n ℂ) {lam : ℂ} {u : n → ℂ}
    (hu : A *ᵥ u = lam • u) (t : ℂ) :
    exp (t • A) *ᵥ u = Complex.exp (lam * t) • u := by
  have h1 : ((A - lam • (1 : Matrix n n ℂ)) ^ 1) *ᵥ u = 0 := by
    rw [pow_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu, sub_self]
  rw [exp_smul_eq_cexp_smul A lam t, Matrix.smul_mulVec,
    exp_smul_mulVec_of_pow_mulVec_eq_zero _ u 1 h1 t]
  simp

/-! ### From real to complex matrices -/

/-- The entrywise inclusion `ℝ → ℂ` commutes with the matrix exponential. -/
public theorem exp_smul_map_ofReal (B : Matrix n n ℝ) (t : ℝ) :
    (exp (t • B)).map (algebraMap ℝ ℂ) = exp ((t : ℂ) • B.map (algebraMap ℝ ℂ)) := by
  have hcont : Continuous ((algebraMap ℝ ℂ).mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ) :=
    Continuous.matrix_map continuous_id Complex.continuous_ofReal
  have h : (algebraMap ℝ ℂ).mapMatrix (exp (t • B)) =
      exp ((algebraMap ℝ ℂ).mapMatrix (t • B)) := by
    open scoped Matrix.Norms.Operator in
    exact map_exp ((algebraMap ℝ ℂ).mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ) hcont (t • B)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at h
  rw [h]
  congr 1
  ext i j
  simp

/-- Entrywise form of `exp_smul_map_ofReal`. -/
public theorem ofReal_exp_smul_apply (B : Matrix n n ℝ) (t : ℝ) (a b : n) :
    (((exp (t • B)) a b : ℝ) : ℂ) = (exp ((t : ℂ) • B.map (algebraMap ℝ ℂ))) a b := by
  rw [← exp_smul_map_ofReal]
  rfl

end PosSys
