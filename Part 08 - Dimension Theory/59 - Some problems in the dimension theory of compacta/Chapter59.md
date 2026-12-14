# Chapter 59 · Some problems in the dimension theory of compacta

Boris A. Pasynkov, *Open Problems in Topology II*, pp. 647–652. [Chapter59.lean](Chapter59.lean) treats the countable closed cover alternative in Question 5 and finite-support cases of Questions 7, 10 and 17. Here **strong Eberlein** follows the specific convention on p. 649, an embedding in a product of unit intervals with only finitely many nonzero coordinates at each point. The proofs allow arbitrary continuous real coordinates separating points with this support restriction.

## Homogeneity and dimension

**Question 5.** Suppose a nonempty compact Hausdorff space is homogeneous and a countable union of closed finite-dimensional subspaces. One of the closed pieces $C$ has nonempty interior by Baire. Write $\dim C\le n$. Finitely many homeomorphic translates of its interior cover $X$, say $k$ of them. Pull an arbitrary finite open cover back under each of the $k$ homeomorphisms, refine on $C$ with multiplicity at most $n+1$, intersect with the interior, and translate forward. The resulting open refinement covers $X$ and has multiplicity at most $k(n+1)$. Thus $X$ has finite covering dimension. This rules out the strongly countable-dimensional alternative in the usual closed-cover sense.

Theorem `finite_dim_of_homogeneous` verifies this with the finite-cover definition `DimLE`. Refinements use the original index set. This is equivalent to the usual definition, since one can group each refining member with a single original member containing it, without increasing multiplicity. The bound in Lean allows one spare unit because it suffices to prove finiteness.

**Questions 7 and 10.** Write $S(x)$ for the finite support of $x$. The condition $s\subseteq S(x)$ is open for any fixed finite $s$, so $|S(x)|\le n$ is closed. By Baire one such level has nonempty interior. Within the interior choose a point with maximal support size and require all its nonzero coordinates to remain nonzero. On the resulting nonempty open set the support is constant. The whole closed slice of points supported inside that finite set embeds into a finite-dimensional Euclidean space by coordinate projection. Thus the open set is second countable. In the homogeneous case finitely many translates cover the space, giving second countability and metrizability.

In the perfectly normal case every open subspace is Lindelöf by the countable closed decomposition of open sets. For each fixed $n$, cover the set of points of support size at least $n$ by the open sets $s\subseteq S(x)$ for $|s|=n$. Take a countable subcover. Every support of size exactly $n$ must itself occur among those countably many indices. Hence only countably many coordinates ever appear and the compact space is metrizable. Both metrizability proofs are checked in Lean. The usual coincidence theorem for compact metrizable spaces then gives $\dim=\operatorname{ind}=\operatorname{Ind}$, as recalled on p. 647.

## The subset inequality in Question 17

**Yes for the finite-support class.** Let $A$ be an arbitrary metrizable subspace, without a separability hypothesis. Assume $\dim X\le n$. In $A$ the exact support stratum $A_k=\{x:|S(x)|=k\}$ is the intersection of an open set and a closed set. Since $A$ is metrizable, each $A_k$ is a countable union of subsets closed in $A$.

For any $B\subseteq A_k$ the sets $B_s=\{x\in B:S(x)=s\}$, $|s|=k$, form a disjoint relatively open partition. Indeed, keeping all coordinates of $s$ nonzero suffices on this level. Each $B_s$ lies in the compact metrizable slice $C_s=\{x:S(x)\subseteq s\}$. This slice is closed in $X$, so $\dim C_s\le n$. The separable metric subspace theorem gives $\dim B_s\le n$. Refinements on the disjoint open pieces combine with the same multiplicity bound. This works even for an uncountable partition. Apply the countable closed sum theorem in the metrizable space $A$ to conclude $\dim A\le n$.

The proof of `strong_subset` checks the support decomposition, closed-subspace bound and combination of refinements. It takes two classical results as explicit arguments, `MetricSubspaceRule` and `ClosedSumRule`. See [Engelking, *Dimension Theory*](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/engelking.pdf) for separable metric dimension theory and [the covering dimension sum theorem](https://encyclopediaofmath.org/wiki/Dimension). Neither theorem is introduced as a Lean axiom. An infinite right-hand side makes the inequality immediate.

For the larger Corson class, a **separable** metrizable $A$ still satisfies the inequality. A countable dense subset uses only countably many coordinates. All remaining coordinates vanish on its closure by continuity. Thus $\overline A$ is a compact metrizable subspace and the same closed-subspace and separable metric arguments apply. This last observation is on paper.

## Scope of the 17 questions

| Question | Margin | Result or limitation |
|---|---|---|
| 1 | 1377 | General algebraically homogeneous case unresolved here. The chapter gives the almost metrizable group case. |
| 2 | 1378 | Same restriction for coset spaces. No classification of all eligible quotients here. |
| 3 | 1379 | The homogeneous finite-support case follows from metrizability above. Broader classes unresolved here. |
| 4 | 1380 | No transfinite small-inductive-dimension construction here. |
| 5 | 1381 | No example with a countable closed cover by finite-dimensional subspaces. Weak infinite-dimensionality alone remains untreated. |
| 6 | 1382 | General homogeneous Dugundji and strongly homogeneous cases unresolved here. |
| 7 | 1383 | Positive for homogeneous or perfectly normal compacta with finite supports. No claim for the other combinations. |
| 8 | 1384 | Unbounded large inductive dimension for fixed small inductive dimension unresolved here. |
| 9 | 1385 | Transfinite version unresolved here. |
| 10 | 1386 | Positive for homogeneous finite-support compacta. The other assumptions are not covered by this argument. |
| 11 | 1387 | Perfectly κ-normal case unresolved here. The chapter records the stronger hereditary assumption. |
| 12 | 1388 | General interval-product upper bound unresolved here. |
| 13 | 1389–1390 | No optimal gap estimate, including the first-countable case. |
| 14 | 1391 | No improvement to the indicated general product bound. |
| 15 | 1392 | No new example of strict inequality for the specified products. |
| 16 | 1393 | General paracompact product inequality unresolved here. |
| 17 | 1394 | Positive for strong Eberlein in the stated convention and for separable metrizable subspaces of Corson compacta. Nonseparable metrizable subsets of arbitrary Eberlein or Corson compacta remain outside this proof. |

The file prints the dependencies of its principal theorems. They use only propositional extensionality, classical choice and quotient soundness.
