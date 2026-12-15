/-
Copyright (c) 2026 Thomas M. English. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas M. English
-/
import PosLinearSysConvergence.Defs
import PosLinearSysConvergence.MatrixExp
import PosLinearSysConvergence.Positivity
import PosLinearSysConvergence.Modes
import PosLinearSysConvergence.PerronFrobenius
import PosLinearSysConvergence.Main

/-!
# Convergence of the normalized solution of a positive linear system

Lean formalization of `thm:main` of the text, `Positive linear system convergence.tex`
("Convergence of the normalized solution in the positive linear system `ẋ = Mx`"): if `M` is a
Metzler matrix and the initial state is nonnegative and nonzero, then the normalized solution of
`ẋ = M x` converges to a nonnegative eigenvector of `M`.

The main statement is `PosLinearSys.tendsto_normalized_solution`, in
`PosLinearSysConvergence/Main.lean`. The files follow the text:

| File | Content |
|---|---|
| `Defs.lean` | Metzler matrices; `def:reachability` (`R`, `B = M_RR`) |
| `MatrixExp.lean` | `lem:the-matrix-exponential` |
| `Positivity.lean` | Step 1 (`e^{Mt} ≥ 0`; reachability decides which entries are positive) |
| `Modes.lean` | `lem:entries-of-the-matrix-exponential`; Step 3 (the leading term of `e^{Bt}`) |
| `PerronFrobenius.lean` | `lem:perron-frobenius-for-metzler-matrices` |
| `Main.lean` | Steps 2, 4, 5, 6 and `thm:main` |
-/
