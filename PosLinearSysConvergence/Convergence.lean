/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
module

public import PosLinearSysConvergence.LinSys
public import PosLinearSysConvergence.ReducedSystem
public import PosLinearSysConvergence.Limit
import Mathlib.Tactic

/-!
# Reachability, positivity and convergence for a positive linear system

The main results. Throughout, `M` is a Metzler matrix and `S : NonzeroNonnegSys M.toMatrix` is a
system `ẋ = A x` whose initial state is nonzero nonnegative.

* `reachability_and_convergence` (`prop:reachability-and-convergence` of the text), the
  main theorem: the formula for the state, its sign on and off the reachable set, the eigenvalue
  `μ` of the reduced matrix, and the limit of the normalized state, a nonnegative eigenvector `p`
  of `A` associated with `μ`, where `μ = ∑ᵢ pᵢ mᵢ` and `mⱼ` is the `j`-th column sum of `A`.
* `positivity_and_convergence` (`prop:headline`), the headline result:
  the state stays nonzero nonnegative, and the normalized state tends to a nonnegative eigenvector
  `p` of `A` associated with the eigenvalue `∑ᵢ pᵢ mᵢ`. It follows from the main theorem alone.
  `Check/Challenge.lean` states it in plain terms.
* `Metzler.nonempty_reachSet`: the reachable set from the initial state of such a system is not
  empty, as an instance.
-/

open Matrix NormedSpace Filter Topology
open Spectrum (specAbscissa)

namespace PosSys

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The reachable set from the initial state of a system whose initial state is nonzero
nonnegative has at least one index. Lean uses this on its own wherever the spectral abscissa of
the reduced matrix is mentioned. -/
public instance Metzler.nonempty_reachSet (M : Metzler n) (S : NonzeroNonnegSys M.toMatrix) :
    Nonempty (M.reachSet (S.x 0)) :=
  (M.reachSet_nonempty S.init_nonzero_nonneg).to_subtype

/-- **Reachability and convergence** (`prop:reachability-and-convergence`), the main theorem.

Let `A` be a Metzler matrix, and let `x` have the derivative `A x(t)` at every real `t`, with
`x(0)` nonzero nonnegative. Let `R` be the reachable set of `A` from `x(0)`, `μ` the spectral
abscissa of the reduced matrix, and `m j` the `j`-th column sum of `A`. Then:

* `x(t) = e^{At} x(0)` for every real `t`;
* `x(t) i > 0` for every `t > 0` and every `i` in `R`; `x(t) i = 0` for every `t ≥ 0` and every
  `i` outside `R`; and the entries of `x(t)` have a positive sum for every `t ≥ 0`;
* `μ` is an eigenvalue of the reduced matrix;
* `x(t) / ∑ᵢ x(t) i` tends, as `t → ∞`, to a nonnegative eigenvector `p` of `A` associated with
  `μ`, whose entries sum to `1` and vanish outside `R`; and `μ = ∑ᵢ p i * m i`. -/
public theorem reachability_and_convergence (M : Metzler n)
    (S : NonzeroNonnegSys M.toMatrix) :
    let R := M.reachSet (S.x 0)
    let μ := specAbscissa (M.reduced (S.x 0)).toComplex
    let m : n → ℝ := fun j => ∑ i, M.toMatrix i j
    (∀ t : ℝ, S.x t = exp (t • M.toMatrix) *ᵥ S.x 0) ∧
    (∀ t : ℝ, 0 < t → ∀ i ∈ R, 0 < S.x t i) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ i ∉ R, S.x t i = 0) ∧
    (∀ t : ℝ, 0 ≤ t → 0 < ∑ i, S.x t i) ∧
    μ ∈ spectrum ℝ (M.reduced (S.x 0)).toMatrix ∧
    ∃ p : EigPair.NonnegVec M.toMatrix, p.val = μ ∧ μ = ∑ i, p.vec i * m i ∧
      ∑ i, p.vec i = 1 ∧ (∀ i ∉ R, p.vec i = 0) ∧
      Tendsto (fun t : ℝ => (∑ i, S.x t i)⁻¹ • S.x t) atTop (𝓝 p.vec) := by
  -- In the comments, `x₀` stands for `S.x 0`, `R` for `M.reachSet (S.x 0)`, `B` for the reduced
  -- matrix `(M.reduced (S.x 0)).toMatrix`, and `μ` for its spectral abscissa.
  have hx₀ : (0 : n → ℝ) ≤ S.x 0 := S.init_nonzero_nonneg.le
  -- The formula for the state (`prop:formula-for-the-state`).
  have hformula : ∀ t : ℝ, S.x t = exp (t • M.toMatrix) *ᵥ S.x 0 := S.solution_formula
  -- The sign of the state (`lem:the-reduced-system`, `lem:positivity-on-the-reachable-set`).
  have hpos : ∀ t : ℝ, 0 < t → ∀ i ∈ M.reachSet (S.x 0), 0 < S.x t i := fun t ht i hi => by
    rw [hformula t]
    exact M.exp_smul_mulVec_pos hx₀ ht hi
  have hzero : ∀ t : ℝ, 0 ≤ t → ∀ i ∉ M.reachSet (S.x 0), S.x t i = 0 := fun t _ i hi => by
    rw [hformula t]
    exact M.exp_smul_mulVec_eq_zero hx₀ t hi
  have hsum : ∀ t : ℝ, 0 ≤ t → 0 < ∑ i, S.x t i := fun t ht => by
    rw [hformula t]
    exact M.sum_exp_smul_mulVec_pos S.init_nonzero_nonneg ht
  -- Perron–Frobenius for the reduced matrix: `μ` is an eigenvalue of `B`.
  have hμ : specAbscissa (M.reduced (S.x 0)).toComplex ∈
      spectrum ℝ (M.reduced (S.x 0)).toMatrix := (M.reduced (S.x 0)).PerronFrobenius.1
  -- The reduced system (`lem:the-reduced-system`): on `R`, `e^{At} x₀` is `e^{Bt} y₀`, where
  -- `y₀` is `x₀` restricted to `R`.
  have hy : ∀ (t : ℝ) (i : M.reachSet (S.x 0)), (exp (t • M.toMatrix) *ᵥ S.x 0) i =
      (exp (t • (M.reduced (S.x 0)).toMatrix) *ᵥ fun j : M.reachSet (S.x 0) => S.x 0 j) i :=
    fun t i => M.restrict_exp_smul_mulVec hx₀ t i
  -- `z = e^{B} y₀`, the reduced state at time `1`, is positive.
  obtain ⟨z, hz⟩ : ∃ z : M.reachSet (S.x 0) → ℝ,
      z = exp ((1 : ℝ) • (M.reduced (S.x 0)).toMatrix) *ᵥ
        fun j : M.reachSet (S.x 0) => S.x 0 j := ⟨_, rfl⟩
  have hzpos : ∀ i, 0 < z i := fun i => by
    rw [hz, ← hy 1 i]
    exact M.exp_smul_mulVec_pos hx₀ zero_lt_one i.property
  -- The limit for the positive state `z` (`lem:the-limit-for-a-positive-state`): a nonnegative
  -- eigenvector `q` of `B` associated with `μ`, with entries summing to `1`.
  obtain ⟨q, hqval, hq1, hqlim⟩ := (M.reduced (S.x 0)).tendsto_normalized_of_pos hzpos
  -- `e^{Bt} z = e^{B(t+1)} y₀`, so the normalized reduced state tends to `q` as well.
  have hsemi : ∀ t : ℝ, exp (t • (M.reduced (S.x 0)).toMatrix) *ᵥ z =
      exp ((t + 1) • (M.reduced (S.x 0)).toMatrix) *ᵥ
        fun j : M.reachSet (S.x 0) => S.x 0 j := by
    intro t
    rw [hz, Matrix.mulVec_mulVec, ← exp_add_smul]
  have hylim : Tendsto (fun t : ℝ =>
      (∑ i, (exp (t • (M.reduced (S.x 0)).toMatrix) *ᵥ
        fun j : M.reachSet (S.x 0) => S.x 0 j) i)⁻¹ •
      (exp (t • (M.reduced (S.x 0)).toMatrix) *ᵥ fun j : M.reachSet (S.x 0) => S.x 0 j))
      atTop (𝓝 q.vec) := by
    have h := hqlim.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
    refine h.congr fun t => ?_
    simp only [Function.comp_apply, id]
    rw [hsemi, neg_add_cancel_right]
  -- Back to the full system: `p` is `q` on `R` and `0` elsewhere.
  have hpdef : ∀ i (h : i ∈ M.reachSet (S.x 0)),
      (fun i => if h : i ∈ M.reachSet (S.x 0) then q.vec ⟨i, h⟩ else 0) i = q.vec ⟨i, h⟩ :=
    fun i h => by simp only [h, dite_true]
  have hpzero : ∀ i, i ∉ M.reachSet (S.x 0) →
      (fun i => if h : i ∈ M.reachSet (S.x 0) then q.vec ⟨i, h⟩ else 0) i = 0 :=
    fun i h => by simp only [h, dite_false]
  obtain ⟨p, hp⟩ : ∃ p : n → ℝ,
      p = fun i => if h : i ∈ M.reachSet (S.x 0) then q.vec ⟨i, h⟩ else 0 := ⟨_, rfl⟩
  rw [← hp] at hpdef hpzero
  have hpcoe : ∀ j : M.reachSet (S.x 0), p j = q.vec j := fun j => hpdef j j.property
  -- The entries of `p` sum to `1`.
  have hpsum : ∑ i, p i = 1 := by
    rw [← sum_coe_eq_sum_of_eq_zero (R := M.reachSet (S.x 0)) (f := p) hpzero, ← hq1]
    exact Finset.sum_congr rfl fun j _ => hpcoe j
  -- `A p = μ p`.
  have hMp : M.toMatrix *ᵥ p = q.val • p := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ M.reachSet (S.x 0)
    · -- for `i` in `R` this is `(B q) i = μ q i`
      have h1 : (M.toMatrix *ᵥ p) i = ∑ j : M.reachSet (S.x 0), M.toMatrix i j * p j :=
        (sum_coe_eq_sum_of_eq_zero (R := M.reachSet (S.x 0))
          (f := fun j => M.toMatrix i j * p j)
          fun j hj => by rw [hpzero j hj, mul_zero]).symm
      have h2 : ∑ j : M.reachSet (S.x 0), M.toMatrix i j * p j =
          ((M.reduced (S.x 0)).toMatrix *ᵥ q.vec) ⟨i, hi⟩ :=
        Finset.sum_congr rfl fun j _ => by rw [hpcoe j]; rfl
      rw [h1, h2, q.mulVec_eq, Pi.smul_apply, smul_eq_mul, hpdef i hi]
    · -- for `i` outside `R` both sides vanish, because no arc leaves `R`
      rw [hpzero i hi, mul_zero]
      change ∑ j, M.toMatrix i j * p j = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ M.reachSet (S.x 0)
      · rw [M.apply_eq_zero_of_mem_of_notMem hj hi, zero_mul]
      · rw [hpzero j hj, mul_zero]
  -- `p` is nonzero nonnegative.
  have hp0 : (0 : n → ℝ) ≤ p := by
    intro i
    change (0 : ℝ) ≤ p i
    by_cases hi : i ∈ M.reachSet (S.x 0)
    · rw [hpdef i hi]
      exact q.vec_nonzero_nonneg.le ⟨i, hi⟩
    · rw [hpzero i hi]
  have hpne : p ≠ 0 := by
    intro h
    rw [h] at hpsum
    simp at hpsum
  -- The normalized state tends to `p`.
  have hplim : Tendsto (fun t : ℝ => (∑ i, S.x t i)⁻¹ • S.x t) atTop (𝓝 p) := by
    rw [tendsto_pi_nhds]
    intro i
    by_cases hi : i ∈ M.reachSet (S.x 0)
    · rw [hpdef i hi]
      have h := tendsto_pi_nhds.1 hylim ⟨i, hi⟩
      refine h.congr fun t => ?_
      rw [hformula t]
      have hsum' : ∑ j : M.reachSet (S.x 0),
          (exp (t • (M.reduced (S.x 0)).toMatrix) *ᵥ
            fun j : M.reachSet (S.x 0) => S.x 0 j) j =
          ∑ i, (exp (t • M.toMatrix) *ᵥ S.x 0) i := by
        rw [← sum_coe_eq_sum_of_eq_zero (R := M.reachSet (S.x 0))
          (f := fun i => (exp (t • M.toMatrix) *ᵥ S.x 0) i)
          fun i hi => M.exp_smul_mulVec_eq_zero hx₀ t hi]
        exact Finset.sum_congr rfl fun j _ => (hy t j).symm
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hsum', ← hy t ⟨i, hi⟩]
    · rw [hpzero i hi]
      refine tendsto_const_nhds.congr fun t => ?_
      rw [hformula t]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [M.exp_smul_mulVec_eq_zero hx₀ t hi, mul_zero]
  -- The eigenvalue is `∑ᵢ pᵢ mᵢ`, because the entries of `p` sum to `1`.
  have hμm : q.val = ∑ i, p i * ∑ j, M.toMatrix j i :=
    (⟨q.val, p, hpne, hMp⟩ : EigPair.Abstract M.toMatrix).val_eq_sum_vec_mul_colSum hpsum
  exact ⟨hformula, hpos, hzero, hsum, hμ,
    { val := q.val, vec := p, vec_nonzero_nonneg := lt_of_le_of_ne hp0 hpne.symm,
      mulVec_eq := hMp }, hqval, hqval.symm.trans hμm, hpsum, hpzero, hplim⟩

/-- **Positivity and convergence** (`prop:headline`), the headline result.

Let `A` be a Metzler matrix, and let `x` have the derivative `A x(t)` at every real `t`, with
`x(0)` nonzero nonnegative. Let `m j` be the `j`-th column sum of `A`. Then `x(t) = e^{At} x(0)`
is nonzero nonnegative for every `t ≥ 0`, and `x(t) / ∑ᵢ x(t) i` tends, as `t → ∞`, to a
nonnegative eigenvector `p` of `A` associated with the eigenvalue `∑ᵢ p i * m i`.

This follows from `reachability_and_convergence` alone. -/
public theorem positivity_and_convergence (M : Metzler n)
    (S : NonzeroNonnegSys M.toMatrix) :
    let m : n → ℝ := fun j => ∑ i, M.toMatrix i j
    (∀ t : ℝ, 0 ≤ t → S.x t = exp (t • M.toMatrix) *ᵥ S.x 0 ∧ 0 < S.x t) ∧
    ∃ p : EigPair.NonnegVec M.toMatrix, p.val = ∑ i, p.vec i * m i ∧
      Tendsto (fun t : ℝ => (∑ i, S.x t i)⁻¹ • S.x t) atTop (𝓝 p.vec) := by
  obtain ⟨hformula, hpos, hzero, hsum, -, p, hval, hμm, -, -, hlim⟩ :=
    reachability_and_convergence M S
  refine ⟨fun t ht => ⟨hformula t, lt_of_le_of_ne (fun i => ?_) fun h => ?_⟩,
    p, hval.trans hμm, hlim⟩
  · -- `x(t) ≥ 0`: positive on the reachable set and zero outside it
    rcases ht.eq_or_lt with rfl | htpos
    · exact S.init_nonzero_nonneg.le i
    · by_cases hi : i ∈ M.reachSet (S.x 0)
      · exact (hpos t htpos i hi).le
      · exact (hzero t ht i hi).ge
  · -- `x(t) ≠ 0`: its entries have a positive sum
    have hs := hsum t ht
    rw [← h] at hs
    simp at hs

end PosSys
