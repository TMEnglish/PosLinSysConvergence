import Mathlib

/-!
# The challenge

This file states the main result in Lean and proves nothing: `sorry` stands in place of the proof.
It depends on Mathlib alone, and on nothing else in this repository.

The definition and the statement are those shown on the first page of the text,
`Positive linear system convergence.pdf`: the definition of a Metzler matrix
(`def:metzler-matrix`) and the proposition on positivity and convergence
(`prop:positivity-and-convergence`).

`Check/Solution.lean` repeats both and proves the statement from the library. The program
Comparator checks that the two statements are the same and that the proof is sound.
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
  sorry
