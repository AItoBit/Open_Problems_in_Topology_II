# Checking the chapter proofs

The chapter files are independent Lean 4 modules. Each accompanying note identifies the mathematical target and what remains to be proved. The files use Lean **4.24.0** and [Mathlib at f897ebc](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7).

## Reproduce the checks

From the repository root with Elan installed, run the following commands.

```bash
lake update
lake exe cache get
bash verify.sh
```

For a single file or a chapter directory, pass one or more paths relative to the project root. For example, the following command checks the Chapter 70 proof with the same axiom audit.

```bash
bash verify.sh "Part 09 - Invited Problems/70 - Cardinal sequences and universal spaces"
```

For a direct Lean invocation without the additional audit, use the following command.

```bash
lake env lean "Part 01 - General Topology/01 - Selected ordered space problems/DoubleArrow.lean"
```

The check script compiles a temporary copy of each file with a final command that inspects the transitive axiom dependencies of the local theorem declarations. It rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. This includes the axiom used for unfinished proofs. It also checks generated helper theorems, so the raw number of checked declarations is not a count of problems solved.

## Scope

All 71 chapter sources in the [verification record](CHECKS.md) passed both a direct Lean invocation with the theorem audit appended and individual calls to `bash verify.sh <path>` through Lake. Each source was matched to its checked copy by SHA-256. The script examines the local theorem declarations in each independent file, including generated helpers. It allows only the standard dependencies listed above.

The run used a locally built copy of the pinned Mathlib revision. A local manifest pointed Lake to that copy, which produced a warning about the dependency source changing from Git to a path. Downloading dependencies into a fresh online checkout was not tested. No GitHub Actions run is asserted here.

A successful check establishes the stated Lean propositions. It cannot certify that a chosen formulation captures every reading of a printed question. See [the results index](RESULTS.md) and the chapter notes for the hypotheses, external arguments and remaining work.
