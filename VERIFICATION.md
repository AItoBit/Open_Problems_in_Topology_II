# Checking the chapter proofs

The chapter files are independent Lean 4 modules. Each accompanying note identifies the mathematical target and what remains to be proved. The files use Lean **4.24.0** and [Mathlib at f897ebc](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7).

## Reproduce the checks

From the repository root with Elan installed, run the following commands.

```bash
lake update
lake exe cache get
bash verify.sh
```

For one file, use the direct command below after installing the dependencies.

```bash
lake env lean "Part 01 - General Topology/01 - Selected ordered space problems/DoubleArrow.lean"
```

The check script compiles a temporary copy of each file with a final command that inspects the transitive axiom dependencies of the local theorem declarations. It rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. This includes the axiom used for unfinished proofs. It also checks generated helper theorems, so the raw number of checked declarations is not a count of problems solved.

## Scope

The initial checks used the Lean executable with a matching local Mathlib build on its search path. The accompanying notes distinguish theorems checked in Lean from literature results, hypotheses of conditional proofs, and outstanding questions. A proof of a restricted case does not certify the full conjecture. The book’s printed margin labels can group several subquestions or refer to related formulations.
