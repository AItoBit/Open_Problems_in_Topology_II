# Reflection of topological properties to ℵ₁

Franklin D. Tall, chapter 28 of *Open Problems in Topology II* (2007), pp. 241–247. The formal module `Reflection.lean` proves statements about spaces in the ground universe. Forcing and consistency claims in the table come from the cited papers and the supplied chapter.

## Question ledger

| Question | Evidence and scope |
|---|---|
| 1 (508), collectionwise Hausdorffness | Yes under the countable chain condition, even without first countability (`problem1_ccc`). This includes separable spaces. Tall’s Proposition 3 and the example on p. 243 give conditional counterexamples to the general implication. |
| 2 (509), Hamburger’s question | For uncountable first-countable spaces passing the chapter’s size test, Lean proves metrizability under the countable chain condition (`problem2_ccc_exact`), including the separable case. A separate proof covers spaces whose non-isolated points form a discrete set of size at most ℵ₁. The nonreflecting stationary set example on p. 243 shows why the general assertion needs extra assumptions. [Strong downward Löwenheim–Skolem theorems for stationary logics III](https://fuchino.ddo.jp/papers/SDLS-III-x.pdf), §1, describes the consistency question. |
| 3 (510), normal Moore spaces and continuum ℵ₂ | No consistency or inconsistency proof here. Tall’s p. 242 discussion of spaces of size ℵ₁ leaves the unrestricted size issue. |
| 4 (511), preservation of nonmetrizability | A negative instance under the strong-limit and cardinal arithmetic hypotheses appears in Tall’s discussion of Proposition 3, p. 242. For uncountable first-countable spaces satisfying the countable chain condition, Proposition 2 combined with `problem2_ccc_exact` rules out such a change. |
| 5 (512), point-countable bases | `problem5_separable` proves the implication in ZFC for separable spaces. The consistency question with arbitrary density remains outside this proof. |
| 6 (513), cardinality with points Gδ | The first-countable Hausdorff case follows from `arhangelskii`. The general positive consistency question is not settled by this argument. Dow’s example below shows that the unrestricted inequality can fail. |
| 7 and 7′ (514), preservation of Lindelöfness and covering trees | [Dow, Theorem 1.3](https://webpages.charlotte.edu/adow/ptsGdelta.pdf) obtains a destructible zero-dimensional Hausdorff example under ♦*. Thus the universal preservation assertion can fail. The positive consistency alternative is separate. `CoverTree.succeeds_of_cover` proves the combinatorial property under an additional covering hypothesis. |
| 8 (515), first-countable Lindelöf T₁ | `problem8_iff` reduces a violation to the existence of a single sequence with more than continuum many distinct limits. Lean proves the Hausdorff case. Bounding the limit sets under T₁ alone remains. |
| 9 (516), Lindelöf subspaces | Literally false for a singleton. The intended question assumes uncountability. [Koszmider and Tall](https://www.math.utoronto.ca/tall/publications/52.pdf) give a consistent uncountable T₃ counterexample. Lean proves the positive result for hereditarily Lindelöf spaces and under CH for first-countable Hausdorff Lindelöf spaces. |

## Second countability reflects

Let $X$ be first countable. Fix a countable $D\subseteq X$ and countable local open bases $B(x,n)$. Suppose $X$ is not second countable. For each countable $A$, the family of basic sets based at members of $A$ fails to be a base. Choose a witness $x\in U$ with $U$ open and no such basic set refining $U$ at $x$. Form a countable $E(A)$ containing $D$, the point $x$, and one point outside $U$ from each of these basic sets containing $x$.

At each stage $a<\omega_1$ take $A$ to be the union of all earlier stages and set $P_a=E(A)$. Then $H=\bigcup_a P_a$ has cardinality at most $\aleph_1$. If $H$ were second countable, the traces of $B(y,n)$ for $y\in H$ would have a countable subfamily forming a base. Their centres all occur before a common countable stage $a$. The witnesses in $P_a$ ensure these traces still fail at that stage’s chosen point and neighbourhood. This contradiction proves `reflect_second_countability`.

For separable $X$, take $D$ dense. Every $H$ containing $D$ is separable. A point-countable base there is countable because each nonempty member meets $D$. This proves the separable case of Q5. For Q2 a separable metrizable subspace is second countable. The chapter uses size exactly $\aleph_1$. When $X$ is uncountable each smaller subspace extends to one of that size, and metrizability passes to subspaces.

Lean checks the exact-size reduction in `metrizable_of_exact_aleph_one` and the separation argument in `t3_of_countable_metrizable`. Two-point subspaces detect T₁. If regularity fails at $x\in U$, each $B(x,n)$ has a closure point $y_n$ outside $U$. Choose a sequence in $B(x,n)$ converging to $y_n$. The countable subspace consisting of $x$, the points $y_n$ and all sequence terms still violates regularity. Urysohn’s metrization theorem now gives `problem2_separable_exact`.

## The countable chain condition

Suppose every pairwise disjoint family of nonempty open sets is countable. For Q1, any uncountable closed discrete set would have a closed discrete subset of size $\aleph_1$. The hypothesis separates that subset by disjoint open neighbourhoods, a contradiction. Thus all closed discrete sets are countable and the hypothesis separates them.

For Q2 take any $H$ of size at most $\aleph_1$. For each pair of basic neighbourhoods centred in $H$ with nonempty intersection, add a point of the intersection. The enlarged set $K$ still has size at most $\aleph_1$, so it is metrizable. Any pairwise disjoint family of open subsets of $K$ meeting $H$ lifts to pairwise disjoint open sets in $X$. Indeed, refine each member at a point of $H$ by the trace of an ambient basic neighbourhood. Two such neighbourhoods cannot intersect, since their chosen intersection witness would belong to both traces. This is `reflect_open_separation`.

For each $r=1/(n+1)$ choose a maximal $r$-separated subset of $H$ in the metric of $K$. Its open balls of radius $r/2$ are pairwise disjoint in $K$, so the preceding argument makes this subset countable. The union over $n$ is dense in $H$. Hence every such $H$ is second countable. Reflection gives second countability of $X$, and the separation argument above finishes `problem2_ccc_exact`.

## How Q1 and Q2 are related

In any first-countable space, the at-most-$\aleph_1$ hypothesis of Q2 gives ambient separation of **every** discrete subset of size at most $\aleph_1$ (`problem2_implies_small_separation`). Apply the enlargement argument to the discrete subset and lift the disjoint metric balls obtained by shrinking isolating balls to half radius.

Suppose further that $X$ is T₁ and all points outside a discrete set $D$ are isolated. Then $X$ is metrizable exactly when $D$ has pairwise disjoint open neighbourhoods $U_a$. For the reverse implication, choose local open bases $W(a,n)\subseteq U_a$. Coordinate $n$ sends each point of $W(a,n)$ to $a$ and leaves all remaining points fixed. These maps into the discrete copy of $X$ are continuous. Their fibres refine every neighbourhood at points of $D$. At an isolated point outside $D$, some coordinate has a singleton fibre by T₁ and disjointness. This embeds $X$ into a countable product of metrizable discrete spaces.

Applying this construction to subspaces gives `split_small_metrizable_iff`. The two reflection implications coincide on this class (`split_reflection_iff`, using the at-most size convention). If $D$ itself has size at most $\aleph_1$, `problem2_small_discrete_remainder` gives metrizability under the exact-size hypothesis for uncountable $X$. The unrestricted reflection and consistency questions remain outside these proofs.

## Countable sets of neighbourhoods and limits

For Q8 let $\mathfrak c=2^{\aleph_0}$ and assume each sequence has at most $\mathfrak c$ limits. Close one point under two operations of countable arity with parameters from Baire space. One lists every possible limit of each sequence. The other chooses a point missed by a sequence of basic neighbourhoods whenever such a point exists. The resulting set $H$ has size at most $\mathfrak c$. In Lean every expression is a well-founded countably branching tree, and its finite paths together with their labels are encoded by a function on finite lists of naturals.

First countability makes $H$ closed because it contains all limits of its sequences. If $y\notin H$, choose a basic neighbourhood of each point of $H$ missing $y$ by T₁. Since $H$ is closed Lindelöf, a countable subfamily covers $H$. The second operation now puts a point missed by that family in $H$, a contradiction. This proves the reverse implication of `problem8_iff`. The forward implication is inclusion. In a Hausdorff space uniqueness of limits gives the premise immediately.

## Covering trees

Suppose $X$ is Lindelöf and is covered by at most $\aleph_1$ hereditarily Lindelöf sets. Schedule each set cofinally often in $\omega_1$, using a bijection of $\omega_1^2$ with $\omega_1$. At each successor move, select an open set containing a fresh point in the scheduled set if possible. Write $V$ for the union of all moves. For each scheduled $S$, the subspace $S\cap V$ is Lindelöf. Hence all of $S\cap V$ is covered before some countable stage. If any point of $S$ were still outside $V$, the next visit to $S$ after that stage would add a fresh point of $S\cap V$, a contradiction. Thus $V=X$. Lindelöfness of $X$ now truncates the successful play to a countable prefix.

Only successor labels are used, so adding Tall’s root and limit labels preserves the cover. The prefix can be extended by one move to accommodate the book’s strict restriction convention. This proves Q7′ in the stated class, including every Lindelöf space of size at most $\aleph_1$ by singleton pieces.

## Verification

The Lean file uses Mathlib. The axiom audit includes 44 named theorems, including three private lemmas, and uses only standard Lean foundations.
