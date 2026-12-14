# Reflection of topological properties to ℵ₁

Franklin D. Tall, chapter 28 of *Open Problems in Topology II* (2007), pp. 241–247. The formal module `Reflection.lean` proves statements about spaces in the ground universe. Forcing and consistency claims in the table come from the cited papers and the supplied chapter.

## Question ledger

| Question | Evidence and scope |
|---|---|
| 1 (508), collectionwise Hausdorffness | Yes for separable spaces, by the argument below. Tall’s Proposition 3 and the example on p. 243 give conditional counterexamples to the general implication. |
| 2 (509), Hamburger’s question | Yes for uncountable separable spaces. Lean proves second countability and the text completes metrizability. The nonreflecting stationary set example on p. 243 shows why the general assertion needs extra assumptions. [Strong downward Löwenheim–Skolem theorems for stationary logics III](https://fuchino.ddo.jp/papers/SDLS-III-x.pdf), §1, describes the consistency question. |
| 3 (510), normal Moore spaces and continuum ℵ₂ | No consistency or inconsistency proof here. Tall’s p. 242 discussion of spaces of size ℵ₁ leaves the unrestricted size issue. |
| 4 (511), preservation of nonmetrizability | A negative instance under the strong-limit and cardinal arithmetic hypotheses appears in Tall’s discussion of Proposition 3, p. 242. For uncountable separable first-countable spaces, Proposition 2 combined with our reduction rules out such a change. |
| 5 (512), point-countable bases | `problem5_separable` proves the implication in ZFC for separable spaces. The consistency question with arbitrary density remains outside this proof. |
| 6 (513), cardinality with points Gδ | The first-countable Hausdorff case follows from `arhangelskii`. The general positive consistency question is not settled by this argument. Dow’s example below shows that the unrestricted inequality can fail. |
| 7 and 7′ (514), preservation of Lindelöfness and covering trees | [Dow, Theorem 1.3](https://webpages.charlotte.edu/adow/ptsGdelta.pdf) obtains a destructible zero-dimensional Hausdorff example under ♦*. Thus the universal preservation assertion can fail. The positive consistency alternative is separate. `CoverTree.succeeds_of_cover` proves the combinatorial property under an additional covering hypothesis. |
| 8 (515), first-countable Lindelöf T₁ | `problem8_iff` reduces a violation to the existence of a single sequence with more than continuum many distinct limits. Lean proves the Hausdorff case. Bounding the limit sets under T₁ alone remains. |
| 9 (516), Lindelöf subspaces | Literally false for a singleton. The intended question assumes uncountability. [Koszmider and Tall](https://www.math.utoronto.ca/tall/publications/52.pdf) give a consistent uncountable T₃ counterexample. Lean proves the positive result for hereditarily Lindelöf spaces and under CH for first-countable Hausdorff Lindelöf spaces. |

## Second countability reflects

Let $X$ be first countable. Fix a countable $D\subseteq X$ and countable local open bases $B(x,n)$. Suppose $X$ is not second countable. For each countable $A$, the family of basic sets based at members of $A$ fails to be a base. Choose a witness $x\in U$ with $U$ open and no such basic set refining $U$ at $x$. Form a countable $E(A)$ containing $D$, the point $x$, and one point outside $U$ from each of these basic sets containing $x$.

At each stage $a<\omega_1$ take $A$ to be the union of all earlier stages and set $P_a=E(A)$. Then $H=\bigcup_a P_a$ has cardinality at most $\aleph_1$. If $H$ were second countable, the traces of $B(y,n)$ for $y\in H$ would have a countable subfamily forming a base. Their centres all occur before a common countable stage $a$. The witnesses in $P_a$ ensure these traces still fail at that stage’s chosen point and neighbourhood. This contradiction proves `reflect_second_countability`.

For separable $X$, take $D$ dense. Every $H$ containing $D$ is separable. A point-countable base there is countable because each nonempty member meets $D$. This proves the separable case of Q5. For Q2 a separable metrizable subspace is second countable. The chapter uses size exactly $\aleph_1$. When $X$ is uncountable each smaller subspace extends to one of that size, and metrizability passes to subspaces.

**The last step of Q2 in ordinary mathematics.** All countable subspaces are metrizable, so $X$ is T₁. If regularity fails at $x\in U$ with $U$ open, each $B(x,n)$ has a closure point $y_n$ outside $U$. By first countability choose a sequence in $B(x,n)$ converging to $y_n$. The countable subspace consisting of $x$, all $y_n$, and all terms of the sequences still violates regularity. This is impossible. Urysohn’s metrization theorem applies to the resulting regular T₁ second-countable space. Lean checks the second-countability step of Q2. For Q1, an uncountable closed discrete set would have a closed discrete subset of size $\aleph_1$. Its disjoint open neighbourhoods would each have to use a distinct member of $D$. Thus only countable closed discrete sets can occur and the hypothesis separates them.

## Countable sets of neighbourhoods and limits

For Q8 let $\mathfrak c=2^{\aleph_0}$ and assume each sequence has at most $\mathfrak c$ limits. Close one point under two operations of countable arity with parameters from Baire space. One lists every possible limit of each sequence. The other chooses a point missed by a sequence of basic neighbourhoods whenever such a point exists. The resulting set $H$ has size at most $\mathfrak c$. In Lean every expression is a well-founded countably branching tree, and its finite paths together with their labels are encoded by a function on finite lists of naturals.

First countability makes $H$ closed because it contains all limits of its sequences. If $y\notin H$, choose a basic neighbourhood of each point of $H$ missing $y$ by T₁. Since $H$ is closed Lindelöf, a countable subfamily covers $H$. The second operation now puts a point missed by that family in $H$, a contradiction. This proves the reverse implication of `problem8_iff`. The forward implication is inclusion. In a Hausdorff space uniqueness of limits gives the premise immediately.

## Covering trees

Suppose $X$ is Lindelöf and is covered by at most $\aleph_1$ hereditarily Lindelöf sets. Schedule each set cofinally often in $\omega_1$, using a bijection of $\omega_1^2$ with $\omega_1$. At each successor move, select an open set containing a fresh point in the scheduled set if possible. Write $V$ for the union of all moves. For each scheduled $S$, the subspace $S\cap V$ is Lindelöf. Hence all of $S\cap V$ is covered before some countable stage. If any point of $S$ were still outside $V$, the next visit to $S$ after that stage would add a fresh point of $S\cap V$, a contradiction. Thus $V=X$. Lindelöfness of $X$ now truncates the successful play to a countable prefix.

Only successor labels are used, so adding Tall’s root and limit labels preserves the cover. The prefix can be extended by one move to accommodate the book’s strict restriction convention. This proves Q7′ in the stated class, including every Lindelöf space of size at most $\aleph_1$ by singleton pieces.

## Verification

The Lean file uses Mathlib. The axiom audit includes 23 named theorems, including one private lemma, and uses only standard Lean foundations.
