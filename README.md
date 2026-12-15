# Convergence of the normalized solution in the positive linear system ẋ = Mx

A Lean 4 formalization, on top of Mathlib, of the following result.

> Let `M` be a real square matrix with nonnegative off-diagonal entries (a Metzler matrix), and
> let `x(t)` solve `ẋ = Mx` from a nonnegative, nonzero initial state. Then the normalized
> solution `x(t) / Σᵢ xᵢ(t)` converges to a nonnegative eigenvector of `M`. No irreducibility is
> assumed.

The library also proves Perron–Frobenius theorems for nonnegative matrices and for Metzler
matrices, on which the result rests.

## What is proved

All names are in the namespace `PosSys`.

* **The headline result**, `Metzler.positivity_and_convergence`: the state stays nonzero
  nonnegative, and the normalized state converges to a nonnegative eigenvector of `M`. It is
  stated a second time, in terms of Mathlib alone, as `main_theorem` in `Check/Challenge.lean`;
  that is the statement shown on the first page of the text.
* **The main theorem**, `Metzler.reachability_and_convergence`, from which the headline result
  follows. It adds: the formula `x(t) = e^{Mt} x(0)`; which entries of `x(t)` are positive and
  which are zero, in terms of the indices reachable from the support of `x(0)`; and the eigenvalue
  of the limit, which is the spectral abscissa of `M` restricted to the reachable indices.
* **Perron–Frobenius**, `NonnegRealMatrix.PerronFrobenius` and `Metzler.PerronFrobenius`. For a
  Metzler matrix: the spectral abscissa is an eigenvalue; it has a nonnegative eigenvector; an
  eigenvalue with a positive eigenvector is the spectral abscissa; and every other eigenvalue has
  real part strictly less than the spectral abscissa.

## Where things are

Each module is listed after those it depends on.

| File in `PosLinearSysConvergence/` | Content |
|---|---|
| `Eigenpair.lean` | eigenpairs of a matrix, as structures |
| `Spectrum.lean` | the spectral radius and the spectral abscissa of a complex matrix |
| `MetzlerMat.lean` | Metzler matrices and nonnegative matrices, as structures |
| `MatrixExp.lean` | the matrix exponential |
| `LinSys.lean` | linear systems, as structures; the formula for the state |
| `Reachability.lean` | arcs, the reachable set, the reduced matrix |
| `SignPattern.lean` | the sign pattern of `e^{Mt}` |
| `Modes.lean` | `e^{At}` as a sum of modes; its leading term |
| `PerronFrobenius.lean` | the Perron–Frobenius theorems |
| `Limit.lean` | the leading term for a Metzler matrix; the limit for a positive state |
| `ReducedSystem.lean` | the state on and off the reachable set; the reduced system |
| `Convergence.lean` | the main theorem and the headline result |

Outside the library:

| File | Content |
|---|---|
| `Check/Challenge.lean` | the headline result, stated with `sorry` in place of the proof; it depends on Mathlib alone |
| `Check/Solution.lean` | the same statement, proved from the library |
| `comparator.json` | settings for the comparison of the two |
| `Positive linear system convergence.tex`, `.pdf` | the text: the result and its proof in ordinary mathematical language |
| `Perron-Frobenius.tex`, `.pdf` | the Perron–Frobenius theorems and their proofs in ordinary mathematical language |

## The check with Comparator

A reader who wants to know what has been proved need only read `Check/Challenge.lean`: one
definition and one statement, in terms of Mathlib alone.

Comparator, in the form built into Lake (`lake comparator`), compiles the challenge and the
solution inside a sandbox. It checks that `main_theorem` has the same statement in both files,
that the proof uses no axiom other than `propext`, `Quot.sound` and `Classical.choice`, and that
Lean's kernel accepts it. With the option `--paranoid` it also runs five further proof checkers
that come with Lean: `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`.

The workflow `.github/workflows/comparator.yml` runs the comparison on Linux, with the sandbox on,
whenever a Lean file or a build setting changes, and verifies a checksum of the challenge. Its
outcome is shown here:

[![Comparator (sandboxed)](https://github.com/TMEnglish/PosLinSysConvergence/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/TMEnglish/PosLinSysConvergence/actions/workflows/comparator.yml)

The run can be repeated by anyone, on Linux with
[bubblewrap](https://github.com/containers/bubblewrap) installed:

```
lake exe cache get
lake comparator --paranoid
```

(Comparator's sandbox needs Linux; it is not available on macOS.)

## Building and checking

The project uses Lean 4.36.0 and Mathlib v4.36.0; the versions are fixed by `lean-toolchain` and
`lake-manifest.json`. With [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get    # download the compiled Mathlib (several gigabytes)
lake build            # compile and check the library
lake build Check      # compile the challenge and check its solution
```

The library and the solution build without `sorry`; the challenge uses `sorry` by design, in
place of the proof. To see which axioms the main theorem depends on, put

```lean
import PosLinearSysConvergence
#print axioms PosSys.Metzler.reachability_and_convergence
```

in a file `Axioms.lean` and run `lake env lean Axioms.lean`. The answer is `propext`,
`Classical.choice` and `Quot.sound`, the standard axioms of classical mathematics in Lean.

## The texts

`Positive linear system convergence` and `Perron-Frobenius` are drafts under revision. The Lean
files refer to their items by tag, such as `prop:reachability-and-convergence`.

The section on related work of the first text reports a search for earlier work. It was written by
Claude Fable 5.2 (Anthropic) and has not been validated by the author. The convergence may not be
new: that section reports that Mandl (1959, 1960) stated it in the language of Markov chains.

## Authorship and the use of AI

The author of this repository and of the accompanying texts is Thomas M. English, who alone is
responsible for them.

Claude Fable 5.2 (Anthropic), a large language model, wrote most of the Lean code of
`PosLinearSysConvergence` and the files of `Check`, the first drafts of the texts, and the
sections of the first text on the Lean formalization and on related work, under the author's
direction. The author designed the structures of the library and edited some of its files by hand.
The section "Use of artificial intelligence" of the first text gives the details.

## License

Copyright 2026 Thomas M. English. Released under the Apache License, Version 2.0; see `LICENSE`.
