import Mathlib
import PosLinearSysConvergence

/-!
# The solution

This file repeats the definition and the statement of `Check/Challenge.lean` word for word, and
proves the statement from the library `PosLinearSysConvergence`: it puts the matrix and the
function into the library's structures, applies `PosSys.positivity_and_convergence`, and
unpacks the conclusion.

Running `lake comparator` at the root of the project (it reads `comparator.json`) checks that
`headline_theorem` has the same statement here as in the challenge, that its proof uses no axiom
other than `propext`, `Quot.sound` and `Classical.choice`, and that Lean's kernel accepts it.
-/

open Matrix NormedSpace Filter Topology

variable {ι : Type*}

/-- A real square matrix is *Metzler* if its off-diagonal entries are nonnegative. -/
def IsMetzler (M : Matrix ι ι ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 ≤ M i j

variable [Fintype ι] [DecidableEq ι]

/-- Positivity and convergence. Let `M` be a Metzler matrix, and let `x` have the derivative
`M x(t)` at every real `t`, with `x(0)` nonnegative and nonzero. Let `m j` be the `j`-th column
sum of `M`. Then:

* for every `t ≥ 0`, `x(t) = e^{Mt} x(0)`, every entry of `x(t)` is nonnegative, and `x(t)` is not
  the zero vector;
* `x(t) / ∑ᵢ xᵢ(t)` tends, as `t → ∞`, to a vector `p` that is nonnegative, is not the zero
  vector, and satisfies `M p = μ p` with `μ = ∑ᵢ pᵢ mᵢ`. -/
theorem headline_theorem (M : Matrix ι ι ℝ) (hM : IsMetzler M) (x : ℝ → ι → ℝ)
    (hx : ∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t)
    (h0 : ∀ i, 0 ≤ x 0 i) (hne : x 0 ≠ 0) :
    let m : ι → ℝ := fun j => ∑ i, M i j
    (∀ t : ℝ, 0 ≤ t → x t = exp (t • M) *ᵥ x 0 ∧ (∀ i, 0 ≤ x t i) ∧ x t ≠ 0) ∧
    ∃ p : ι → ℝ,
      Tendsto (fun t : ℝ => (∑ i, x t i)⁻¹ • x t) atTop (𝓝 p) ∧
        (∀ i, 0 ≤ p i) ∧ p ≠ 0 ∧ M *ᵥ p = (∑ i, p i * m i) • p := by
  -- In the terms of the library: `M` as a Metzler matrix, and `x` as a system with the matrix
  -- `M` whose initial state is nonzero nonnegative.
  let Mz : PosSys.Metzler ι := ⟨M, hM⟩
  let S : PosSys.NonzeroNonnegSys Mz.toMatrix :=
    { x := x, hasDerivAt := hx, init_nonzero_nonneg := lt_of_le_of_ne h0 (Ne.symm hne) }
  -- The library's headline result, `PosSys.positivity_and_convergence`, which follows
  -- from its main theorem `PosSys.reachability_and_convergence` alone.
  obtain ⟨h1, p, hval, hp⟩ := PosSys.positivity_and_convergence Mz S
  -- Unpacking: `0 < S.x t` says nonnegative and nonzero; `p` is an eigenpair of `M` whose
  -- vector is nonzero nonnegative, and `hval` gives its eigenvalue.
  exact ⟨fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.le, (h1 t ht).2.ne'⟩,
    p.vec, hp, p.vec_nonzero_nonneg.le, p.vec_nonzero_nonneg.ne', hval ▸ p.mulVec_eq⟩
