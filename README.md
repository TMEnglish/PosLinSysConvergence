# Convergence of the normalized solution of the positive linear system ẋ = Mx

Lean formalization of the following headline proposition and a theorem from which it derives.

> Let `M` be a real square matrix with nonnegative off-diagonal entries (a Metzler matrix), and
> let `x(t)` solve `ẋ = Mx` from a nonzero nonnegative initial state. Then the normalized
> solution `x(t) / Σᵢ xᵢ(t)` converges to a nonnegative eigenvector `p` of `M`. The eigenvalue
> associated with `p` is `Σⱼ pⱼ mⱼ`, where `mⱼ` is the `j`-th column sum of `M`. It is not
> assumed that `M` is irreducible.

This is a straightforward corollary of Theorem 5.1 (with Remark 2.1) in:

> N. Champagnat and D. Villemonais (2026), "Quasi-stationary distributions in reducible state spaces."
> Advances in Applied Probability, 58(3), 956–992. DOI: 10.1017/apr.2025.10045 (published online
> December 2025; arXiv:2201.10151).

What matters here is that the headline proposition has been formalized faithfully, and that its
proof has been validated mechanically.

## The principal theorems that have been proven in Lean

Theorem names are in the namespace `PosSys`.

* **The headline result**, `positivity_and_convergence`: the state stays nonzero
  nonnegative, and the normalized state converges to a nonnegative eigenvector of `M`. It is
  stated a second time, in terms of Mathlib alone, as `main_theorem` in `Check/Challenge.lean`;
  that is the statement shown on the first page of the text.
* **The main theorem**, `reachability_and_convergence`, from which the headline result
  follows. It adds: the formula `x(t) = e^{Mt} x(0)`; which entries of `x(t)` are positive and
  which are zero, in terms of the indices reachable from the support of `x(0)`; and the eigenvalue
  of the limit, which is the spectral abscissa of `M` restricted to the reachable indices.

## Longstanding auxiliary theorems not yet provided by Mathlib

The repository's Lean library also provides Perron–Frobenius theorems, with no assumption of
irreducibility, for

* non-negative real matrices, `NonnegRealMatrix.PerronFrobenius`; and
* Metzler (essentially nonnegative) matrices, `Metzler.PerronFrobenius`.

The proofs of the principal theorems invoke these longstanding results, which are not provided by
the current stable release of Mathlib (v4.37.0). The repository author has verified that the Lean
statements of the theorems are faithful to the English statements.


## The Lean modules and their contents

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

## Proof validation using Comparator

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

## Building and checking the Lean library

The project uses Lean 4.37.0 and Mathlib v4.37.0; the versions are fixed by `lean-toolchain` and
`lake-manifest.json`. With [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get    # download the compiled Mathlib (several gigabytes)
lake build            # compile and check the library
lake build Check      # compile the challenge and check its solution
```

The library and the solution build without `sorry`; the challenge puts `sorry` in place of the
proof. To see which axioms the main theorem depends on, place

```lean
import PosLinearSysConvergence
#print axioms PosSys.reachability_and_convergence
```

in a file `Axioms.lean` and run `lake env lean Axioms.lean`. The only correct result is `propext`,
`Classical.choice` and `Quot.sound`, the standard axioms of classical mathematics in Lean.

## Reports on theorems and their formalizations

`Positive linear system convergence.tex` and `Perron-Frobenius.tex` are drafts under revision.
Corresponding PDF renderings are included in the repository. When finished, the reports will
clearly identify what the repository author has validated and what he has not. Comments in the
Lean files refer to items in the reports by their LaTeX tags, e.g.,
`prop:reachability-and-convergence`.

## Authorship and the use of artificial intelligence (AI)

The repository author, Thomas M. English (TME), has verified

* that the Lean statements of the principal theorems and the auxiliary Perron-Frobenius theorems
  are faithful to the English(-language) statements, and
* that the Lean proofs of the principal theorems have been validated mechanically.

The project is very much his, though the bulk of the repository content was generated by an AI,
Anthropic's Claude Fable 5.2, running in the Claude Code harness. A crucial aspect of the harness
is that it includes memory: Claude adapts over time by taking notes and later reading them.

The contributions of the author and Claude (Code) to the project are much more a matter of process
than of product. Note that the author has engaged in side discussions with other AIs throughout.
(*More to come.*)


**Origin of the English (quasi-formal) theorems.**
Interacting with an instance of Anthropic's Claude Fable 5.2 AI through a chat interface, TME
stated the headline theorem and provided a sound proof idea. Claude generated an apparent proof
of a theorem providing more details in the conclusion than requested. The headline theorem follows
easily from the more detailed theorem (now called the main theorem). Claude deviated from the proof
idea in one step, indicating that the change made the argument easier. It subsequently improved the
proof and its presentation by acting on feedback from OpenAI's ChatGPT 6.2 Astra (which included
a remark that the proof was clever), and then improved them further by acting on feedback from
Google's Gemini 4 Neon. TME read the feedback in each stage, and judged it to be sensible before
relaying it to Claude. The end product of the process was the starting point for a Lean
formalization project — TME's very first.

## License

Copyright 2026 Thomas M. English. Released under the Apache License, Version 2.0; see `LICENSE`.
