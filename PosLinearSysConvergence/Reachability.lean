/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Pi
public import PosLinearSysConvergence.MetzlerMat
import Mathlib.Tactic

/-!
# Reachability in a Metzler matrix

For a Metzler matrix `A` (`def:reachability` of the text):

* `M.Arc j i`: there is an arc from `j` to `i`, that is, `i ≠ j` and `A i j > 0`;
  `M.Reachable j i`: `i` is reachable from `j` along arcs.
* `M.reachSet x₀`: the indices reachable from the support of `x₀`. It is not empty if `x₀` is
  nonzero nonnegative (`Metzler.reachSet_nonempty`).
* `Metzler.apply_eq_zero_of_mem_of_notMem`: no arc leaves the reachable set
  (`lem:no-arc-leaves-the-reachable-set`).
* `M.reduced x₀`: the reduced matrix, the principal submatrix of `A` on the reachable set. It is a
  Metzler matrix.
-/

open Matrix

namespace PosSys

variable {n : Type*}

/-- `def:reachability`: there is an *arc* from `j` to `i` in `A` if `i ≠ j` and `A i j > 0`. -/
@[expose] public def Metzler.Arc (M : Metzler n) (j i : n) : Prop :=
  i ≠ j ∧ 0 < M.toMatrix i j

/-- `def:reachability`: `i` is *reachable from* `j` in `A` if `i = j` or there is a chain of arcs
leading from `j` to `i`. This is the reflexive-transitive closure of `M.Arc`. -/
@[expose] public def Metzler.Reachable (M : Metzler n) (j i : n) : Prop :=
  Relation.ReflTransGen M.Arc j i

/-- Every index is reachable from itself. -/
public theorem Metzler.Reachable.refl (M : Metzler n) (i : n) : M.Reachable i i :=
  Relation.ReflTransGen.refl

/-- Reachability extends along an arc. -/
public theorem Metzler.Reachable.tail {M : Metzler n} {j a b : n} (h : M.Reachable j a)
    (hab : M.Arc a b) : M.Reachable j b :=
  Relation.ReflTransGen.tail h hab

/-- Reachability is transitive. -/
public theorem Metzler.Reachable.trans {M : Metzler n} {j a b : n} (h : M.Reachable j a)
    (hab : M.Reachable a b) : M.Reachable j b :=
  Relation.ReflTransGen.trans h hab

section Fintype

variable [Fintype n]

open Classical in
/-- `def:reachability`: the reachable set of `A` from `x₀`, the set of indices reachable from some
index `j` with `x₀ j > 0`. -/
@[expose] public noncomputable def Metzler.reachSet (M : Metzler n) (x₀ : n → ℝ) : Finset n :=
  Finset.univ.filter fun i => ∃ j, 0 < x₀ j ∧ M.Reachable j i

/-- Membership in the reachable set. -/
public theorem Metzler.mem_reachSet {M : Metzler n} {x₀ : n → ℝ} {i : n} :
    i ∈ M.reachSet x₀ ↔ ∃ j, 0 < x₀ j ∧ M.Reachable j i := by
  simp [Metzler.reachSet]

/-- The support of `x₀` lies in the reachable set. -/
public theorem Metzler.mem_reachSet_of_pos {M : Metzler n} {x₀ : n → ℝ} {j : n} (hj : 0 < x₀ j) :
    j ∈ M.reachSet x₀ :=
  Metzler.mem_reachSet.2 ⟨j, hj, Metzler.Reachable.refl M j⟩

/-- The reachable set is closed under following arcs. -/
public theorem Metzler.mem_reachSet_of_arc {M : Metzler n} {x₀ : n → ℝ} {j i : n}
    (hj : j ∈ M.reachSet x₀) (h : M.Arc j i) : i ∈ M.reachSet x₀ := by
  obtain ⟨l, hl, hlj⟩ := Metzler.mem_reachSet.1 hj
  exact Metzler.mem_reachSet.2 ⟨l, hl, hlj.tail h⟩

/-- `lem:no-arc-leaves-the-reachable-set`: if `j` is in the reachable set and `i` is not, then
`A i j = 0`. -/
public theorem Metzler.apply_eq_zero_of_mem_of_notMem (M : Metzler n) {x₀ : n → ℝ} {i j : n}
    (hj : j ∈ M.reachSet x₀) (hi : i ∉ M.reachSet x₀) : M.toMatrix i j = 0 := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  by_contra hne
  have hpos : 0 < M.toMatrix i j := lt_of_le_of_ne (M.nonneg_offDiag i j hij) (Ne.symm hne)
  exact hi (Metzler.mem_reachSet_of_arc hj ⟨hij, hpos⟩)

/-- The reachable set from a nonzero nonnegative `x₀` is not empty. -/
public theorem Metzler.reachSet_nonempty (M : Metzler n) {x₀ : n → ℝ} (h : 0 < x₀) :
    (M.reachSet x₀).Nonempty := by
  obtain ⟨-, j, hj⟩ := Pi.lt_def.1 h
  exact ⟨j, Metzler.mem_reachSet_of_pos hj⟩

/-- `def:reachability`: the reduced matrix of `A` and `x₀`, the principal submatrix of `A` on the
reachable set. It is a Metzler matrix. -/
@[expose] public noncomputable def Metzler.reduced (M : Metzler n) (x₀ : n → ℝ) :
    Metzler (M.reachSet x₀) :=
  M.submatrix (fun i : M.reachSet x₀ => (i : n)) Subtype.val_injective

/-- The entries of the reduced matrix are entries of `A`. -/
public theorem Metzler.reduced_apply (M : Metzler n) (x₀ : n → ℝ) (i j : M.reachSet x₀) :
    (M.reduced x₀).toMatrix i j = M.toMatrix i j :=
  rfl

end Fintype

end PosSys
