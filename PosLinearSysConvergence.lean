/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
import PosLinearSysConvergence.Eigenpair
import PosLinearSysConvergence.Spectrum
import PosLinearSysConvergence.MetzlerMat
import PosLinearSysConvergence.MatrixExp
import PosLinearSysConvergence.LinSys
import PosLinearSysConvergence.Reachability
import PosLinearSysConvergence.SignPattern
import PosLinearSysConvergence.Modes
import PosLinearSysConvergence.PerronFrobenius
import PosLinearSysConvergence.Limit
import PosLinearSysConvergence.ReducedSystem
import PosLinearSysConvergence.Convergence

/-!
# Positive linear systems: convergence of the normalized solution

A Lean 4 formalization, on top of Mathlib. The main results are

* `PosSys.Metzler.reachability_and_convergence`, the main theorem, and
  `PosSys.Metzler.positivity_and_convergence`, the headline result, in `Convergence.lean`;
* `PosSys.NonnegRealMatrix.PerronFrobenius` and `PosSys.Metzler.PerronFrobenius`, in
  `PerronFrobenius.lean`.

The modules, each listed after those it depends on:

| Module | Content |
|---|---|
| `Eigenpair` | eigenpairs of a matrix, as structures |
| `Spectrum` | the spectral radius and the spectral abscissa of a complex matrix |
| `MetzlerMat` | Metzler matrices and nonnegative matrices, as structures; the shift `A + c I` |
| `MatrixExp` | the matrix exponential |
| `LinSys` | linear systems, as structures; the formula for the state |
| `Reachability` | arcs, the reachable set, the reduced matrix |
| `SignPattern` | the sign pattern of `e^{At}` for a Metzler matrix |
| `Modes` | `e^{At}` as a sum of modes; its leading term |
| `PerronFrobenius` | the Perron–Frobenius theorems |
| `Limit` | the leading term for a Metzler matrix; the limit for a positive state |
| `ReducedSystem` | the state on and off the reachable set; the reduced system |
| `Convergence` | the main theorem and the headline result |

`Check/Challenge.lean` states the headline result in terms of Mathlib alone, and
`Check/Solution.lean` proves that statement from this library; see `comparator.json`.
-/
