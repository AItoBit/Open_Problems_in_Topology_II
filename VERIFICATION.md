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

The file-by-file checks used Lean with a local build of the pinned Mathlib revision on its search path. The repository script was also tested through Lake on Chapters 1 (DoubleArrow), 5, 9, 13, 29, 30, 38, 41, 55, 64, 68 and 70 using a local manifest pointing to that build. The dependency download commands were not tested from a fresh online checkout. The accompanying notes distinguish theorems checked in Lean from literature results, hypotheses of conditional proofs, and outstanding questions. A proof of a restricted case does not certify the full conjecture. The book’s printed margin labels can group several subquestions or refer to related formulations.
