import Mathlib
import PosLinearSysConvergence

/-!
# The solution

This file repeats the definition and the statement of `Check/Challenge.lean` word for word, and
proves the statement from the library `PosLinearSysConvergence`.

Running `lake comparator` at the root of the project (it reads `comparator.json`) checks that
`main_theorem` has the same statement here as in the challenge, that its proof uses no axiom other
than `propext`, `Quot.sound` and `Classical.choice`, and that Lean's kernel accepts it.
-/

open Matrix NormedSpace Filter Topology

variable {ι : Type*}

/-- A real square matrix is *Metzler* if its off-diagonal entries are nonnegative. -/
def IsMetzler (M : Matrix ι ι ℝ) : Prop :=
  ∀ i j, i ≠ j → 0 ≤ M i j

variable [Fintype ι] [DecidableEq ι]

/-- Positivity and convergence. Let `M` be a Metzler matrix, and let `x` have the derivative
`M x(t)` at every real `t`, with `x(0)` nonnegative and nonzero. Then:

* for every `t ≥ 0`, `x(t) = e^{Mt} x(0)`, every entry of `x(t)` is nonnegative, and `x(t)` is not
  the zero vector;
* `x(t) / ∑ᵢ xᵢ(t)` tends, as `t → ∞`, to a vector `p` that is nonnegative, is not the zero
  vector, and satisfies `M p = μ p` for some real `μ`. -/
theorem main_theorem (M : Matrix ι ι ℝ) (hM : IsMetzler M) (x : ℝ → ι → ℝ)
    (hx : ∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t)
    (h0 : ∀ i, 0 ≤ x 0 i) (hne : x 0 ≠ 0) :
    (∀ t : ℝ, 0 ≤ t → x t = exp (t • M) *ᵥ x 0 ∧ (∀ i, 0 ≤ x t i) ∧ x t ≠ 0) ∧
    ∃ p : ι → ℝ,
      Tendsto (fun t : ℝ => (∑ i, x t i)⁻¹ • x t) atTop (𝓝 p) ∧
        (∀ i, 0 ≤ p i) ∧ p ≠ 0 ∧ ∃ μ : ℝ, M *ᵥ p = μ • p :=
  -- The library's own definition `PosLinearSys.IsMetzler` unfolds to the same proposition, and
  -- the library's theorem has this statement.
  PosLinearSys.main_theorem M hM x hx h0 hne
