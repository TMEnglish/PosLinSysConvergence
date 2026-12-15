# Convergence of the normalized solution in the positive linear system ẋ = Mx

> **Note, 14 December 2026.** The library is being restructured, and the description below has
> not yet been brought up to date. Until it is, read it with these corrections:
>
> * **What is checked today.** `lake build` compiles the library without `sorry` and checks
>   `PosLinearSys.main_theorem` and `PosLinearSys.tendsto_normalized_solution` (in `Main.lean`),
>   and the Perron–Frobenius theorems `PosSys.NonnegRealMatrix.PerronFrobenius` and
>   `PosSys.Metzler.PerronFrobenius` (in `PerronFrobenius.lean`).
> * **The files.** `PerronFrobenius.lean` is a new module. It rests on three further new modules,
>   `Eigenpair.lean`, `Spectrum.lean` and `MetzlerMat.lean`, which the table below does not list.
>   `LinSys.lean` is under construction and is not part of the build.
> * **The check with Comparator.** `Check/Challenge.lean` states the result shown on the first
>   page of the text, with `sorry` in place of the proof, and depends on Mathlib alone.
>   `Check/Solution.lean` proves the same statement from the library. The workflow
>   `.github/workflows/comparator.yml` runs `lake comparator --paranoid` on the two, in a sandbox,
>   and the badge below shows its outcome.
> * **The independent check is not in this repository.** The folder `IndependentCheck/`, the
>   challenges written by two other models, their checksums and the second comparison described
>   below belong to an earlier version.
> * **The texts.** `Positive linear system convergence` and `Perron-Frobenius` are drafts under
>   revision. References below to numbered items of the text ("Theorem 2", "Section 4.9") follow
>   an earlier numbering.

A Lean 4 formalization, on top of Mathlib, of the following theorem.

> Let `M` be a real square matrix with nonnegative off-diagonal entries (a Metzler matrix), and
> let `x(t)` solve `ẋ = Mx` from a nonnegative, nonzero initial state. Then the normalized
> solution `x(t) / Σᵢ xᵢ(t)` converges to a nonnegative eigenvector of `M`. No irreducibility is
> assumed.

The precise statement, with the eigenvalue identified, is Theorem 2 of the accompanying text,
`Positive linear system convergence.tex` (compiled: `Positive linear system convergence.pdf`).
The text gives the proof in ordinary mathematical language. Its Section 4 explains how to read
the formal statement and where the formal proof differs from the text.

Appendix A of the text reports a search for earlier work. It was written by Claude Fable 5.2
(Anthropic) and has not been validated by the author. The convergence may not be
new: the appendix reports that Mandl (1959, 1960) stated it in the language of Markov chains.

## Where things are

The main theorem is `PosLinearSys.tendsto_normalized_solution`, in
`PosLinearSysConvergence/Main.lean`.

| File | Content |
|---|---|
| `PosLinearSysConvergence/Defs.lean` | Metzler matrices; Definition 1 (reachability, the set `R`, the matrix `B`) |
| `PosLinearSysConvergence/MatrixExp.lean` | Lemma 3 (the matrix exponential) |
| `PosLinearSysConvergence/Positivity.lean` | Step 1 (`e^{Mt} ≥ 0`; which entries are positive) |
| `PosLinearSysConvergence/Modes.lean` | Lemma 4 (entries of `e^{At}`); Step 3 |
| `PosLinearSysConvergence/PerronFrobenius.lean` | Lemma 5 (Perron–Frobenius for Metzler matrices) |
| `PosLinearSysConvergence/Main.lean` | Steps 2, 4, 5 and 6; Theorem 2 |
| `IndependentCheck/GivenText.tex` | The definitions and statements of the text, without proofs, as given to two other language models (see below) |
| `IndependentCheck/Prompt.md` | The request that accompanied that text |
| `IndependentCheck/ChallengeAstra.lean`, `ChallengeNeon.lean` | Theorem 2, Lemma 4 and Lemma 5 as each of the two models stated them in Lean, without proofs |
| `IndependentCheck/ReportAstra.md`, `ReportNeon.md` | Each model's report on its file: the decisions it made, and its objections to the text |
| `IndependentCheck/SolutionAstra.lean`, `SolutionNeon.lean` | The statements of each challenge, proved from the library |
| `comparator-astra.json`, `comparator-neon.json` | Settings for the comparison of each challenge with its solution |

## Building and checking

The project uses Lean 4.36.0 and Mathlib v4.36.0; the versions are fixed by `lean-toolchain` and
`lake-manifest.json`. With [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get    # download the compiled Mathlib (several gigabytes)
lake build            # compile and check the library
lake build IndependentCheck    # compile the challenges and check their solutions
```

The library and the two solutions build without `sorry`; the two challenges use `sorry` by
design, in place of the three proofs. To see which axioms the main theorem depends on, put

```lean
import PosLinearSysConvergence
#print axioms PosLinearSys.tendsto_normalized_solution
```

in a file `Check.lean` and run `lake env lean Check.lean`. The answer is `propext`,
`Classical.choice` and `Quot.sound`, the standard axioms of classical mathematics in Lean.

## Independent check

The results were also stated in Lean independently of this library, by two other language
models, and the library proves both independent versions too. Section 4.9 of the text describes
the check. In outline:

* ChatGPT-6.2 Astra (OpenAI) and Gemini 4 Neon (Google) were each given the same text,
  `IndependentCheck/GivenText.tex`, with the same request, `IndependentCheck/Prompt.md`. The
  text holds the definitions and the statements of the results, without proofs. Neither model
  was shown this library or the other's work, and neither had a Lean compiler.
* Each supplied Lean code that states Theorem 2, Lemma 4 and Lemma 5 with its own definitions
  and with `sorry` in place of each proof: `IndependentCheck/ChallengeAstra.lean` and
  `IndependentCheck/ChallengeNeon.lean`. Both files compile unchanged. Each model afterwards
  reported the SHA-256 checksum of its code, and it is the checksum of the file here.
* Each reported the decisions it had made where the text left Lean a choice, and its objections
  to the text: `IndependentCheck/ReportAstra.md` and `IndependentCheck/ReportNeon.md`.
  Section 4.9 discusses them.
* Claude Fable 5.2 read the three statements of each file against the text, clause by clause,
  and found them faithful to it.
* `IndependentCheck/SolutionAstra.lean` and `IndependentCheck/SolutionNeon.lean` repeat the
  definitions and statements of the respective challenge and prove the statements from the
  theorems of `PosLinearSysConvergence`. Each also proves that the hypotheses of the statements
  can be met, so that none of them holds vacuously.

The text given and the two challenges are kept unchanged. Their SHA-256 checksums are:

```
2df7475d0f4a4fcd5c81fccdf8133b6a30c1e60b434b0ffa37bca042be140df7  IndependentCheck/GivenText.tex
3f1e98b90e3b0f5370a76ec3b4e09a0b015ab2f7e7d59dc719740231145199b3  IndependentCheck/ChallengeAstra.lean
9c83409a5969b69fb6b0482849bbd251d4a4631a7fb8efcc9828908d0f671d71  IndependentCheck/ChallengeNeon.lean
```

Each challenge is compared with its solution by Comparator, in the form built into Lake
(`lake comparator`, Lake 5.0.0, Lean 4.36.0). Comparator compiles the challenge and the solution
inside a sandbox. It checks that each of `theorem_2`, `lemma_4` and `lemma_5` has the same
statement in both files, that the proofs use no axiom other than `propext`, `Quot.sound` and
`Classical.choice`, and that Lean's kernel accepts them. With the option `--paranoid` it also
runs five further proof checkers that come with Lean: `leanchecker-paranoid`, `lean4lean`,
`nanoda`, `con-leche` and `con-ron`.

The workflow `.github/workflows/comparator.yml` verifies the three checksums and runs both
comparisons on Linux, with the sandbox on, whenever a Lean file or a build setting changes, so
the latest run is always a run on the Lean files as they stand on the `main` branch. Its
outcome is shown here:

[![Comparator (sandboxed)](https://github.com/TMEnglish/PosLinSysConvergence/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/TMEnglish/PosLinSysConvergence/actions/workflows/comparator.yml)

The badge links to the list of all runs. GitHub keeps the log of a run only for a limited time,
but the run can be repeated by anyone, on Linux with
[bubblewrap](https://github.com/containers/bubblewrap) installed:

```
lake exe cache get
lake comparator --paranoid --config comparator-astra.json
lake comparator --paranoid --config comparator-neon.json
```

(Comparator's sandbox needs Linux; it is not available on macOS.)

## Authorship and the use of AI

The author of this repository and of the accompanying text is Thomas M. English, who alone is
responsible for them.

Claude Fable 5.2 (Anthropic), a large language model, wrote the Lean files of
`PosLinearSysConvergence`, `IndependentCheck/SolutionAstra.lean` and
`IndependentCheck/SolutionNeon.lean`, the first draft of the text, and its Section 4 and
Appendix A, under the author's direction. ChatGPT-6.2 Astra (OpenAI) wrote
`IndependentCheck/ChallengeAstra.lean` and `IndependentCheck/ReportAstra.md`, and Gemini 4 Neon
(Google) wrote `IndependentCheck/ChallengeNeon.lean` and `IndependentCheck/ReportNeon.md`. The
section "Use of artificial intelligence" of the text gives the details.

## License

Copyright 2026 Thomas M. English. Released under the Apache License, Version 2.0; see `LICENSE`.
