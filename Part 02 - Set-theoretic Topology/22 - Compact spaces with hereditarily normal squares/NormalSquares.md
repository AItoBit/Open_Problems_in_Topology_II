# Compact spaces with hereditarily normal squares

Justin Tatch Moore, chapter 22 of *Open Problems in Topology II* (2007), pp. 197–200. See also the [author’s version](https://pi.math.cornell.edu/~justin/Ftp/Katetov_revisit.pdf). Question numbers here follow the book. All compacta below are Hausdorff. The file `NormalSquares.lean` uses the separated-pairs formulation of hereditary normality, `CompletelyNormalSpace`.

## Results by question

| Question | Lean result | Remaining issue |
|---|---|---|
| 1 (428), separability | A counterexample is hereditarily Lindelöf and **every** continuous map from it into a metrizable space has an infinite fibre. See `hereditarily_lindelof` and `infinite_fibre`. | Whether a counterexample exists. |
| 2 (429), a map of degree at most two | `q2_implies_q1` proves the chapter’s implication. The proof permits arbitrary finite fibres, with no common bound. A metrizable compactum satisfies Q2 via the identity. | Constructing a degree-two map from the square hypothesis alone. |
| 3 (430), existence of a Q-set or a Luzin set | `metric_iff_lindelof_pairs` and `uncountable_double_values` force a non-Lindelöf off-diagonal relation and uncountably many double values in the antecedent. | Extracting either special set. Moore’s Theorem 10 obtains a Luzin set with the extra Kunen-line quotient hypothesis. That hypothesis has not been derived here. |

These are partial results. The chapter discusses consistency from a positive solution of Katětov’s problem. The arguments here do not assume such a model.

## Why finite fibres suffice

**Katětov’s argument.** If the compactum is infinite, take an injective sequence and a cluster point $p$. Delete $p$ from the range to get a countable $A$ with $p\in\overline A\setminus A$. No convergent subsequence is needed. For any closed $C$, the sets $C\times A$ and $(X\setminus C)\times\{p\}$ are separated. Choose disjoint open neighbourhoods $U,V$ of them. For each $a\in A$ form the closed set $F_a=\{x:(x,a)\notin U\}$. These sets miss $C$. Every $x\notin C$ belongs to one of them because the vertical section of $V$ at $x$ meets $A$. Thus every open set is a countable union of compacta. Applying this to the union of any family of open sets yields a countable subfamily with the same union. Finite spaces are immediate.

**The fibre argument.** Fix a continuous map $f$ into a metrizable space. Inside any compact $K$, lift a countable dense subset of $f[K]$ and take the closure $C$ of the lift. The compact image $f[C]$ is closed, so $f[C]=f[K]$. Write $K\setminus C$ as a countable union of compact $K_i$ using the previous paragraph. For any finite fibre in $K$, its size in each $K_i$ drops by at least one since $C$ met the fibre.

For every natural number $n$, induction now produces a separable set containing all points whose fibre in $K$ has size at most $n$. Start with the empty set. At a successor step use $C$ together with the preceding stage applied to each $K_i$. When all fibres are finite, taking the union over $n$ gives separability. The use of hereditary normality in the first paragraph is essential to this proof.

## The off-diagonal test

Write $E_f=\{(x,z):f(x)=f(z),\ x\ne z\}$. If $X$ is metrizable, compactness makes $X^2$ second countable, so $E_f$ is Lindelöf. Conversely, for each continuous real function $g$, the open set where $g(x)\ne g(z)$ detects a family of distinct pairs. Urysohn separation gives a cover of $E_f$ by these sets. If $E_f$ is Lindelöf, a countable family $D$ suffices. The map $x\mapsto(f(x),(g(x))_{g\in D})$ is a continuous injection into a metrizable space, hence an embedding by compactness. This proves the equivalence even without hereditary normality or a bound on fibre sizes. For finite fibres, countably many multiple values would make $E_f$ countable. Under Q3 the set of double values is therefore uncountable.

## Verification

The 14 named theorems use only standard Lean foundations in the axiom audit. The module needs Mathlib and is self-contained with respect to the other chapters.
