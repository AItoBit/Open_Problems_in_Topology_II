# Chapter 53 · Tightness and t-equivalence

Oleg Okunev, *Open Problems in Topology II*, pp. 581–584. All spaces in the questions are Tychonoff. Tightness uses the least **infinite** cardinal convention.

## An internal test for Problems 6–8

Here is a proposed answer to all three requests, based on the finite-valued relation argument of [Okunev, *Tightness of compact spaces is preserved by the t-equivalence relation*, Theorem 1.1 and Propositions 1.2 and 1.6](https://dml.cz/handle/10338.dmlcz/119323). The test below uses only subspaces of the given space and real functions on them. Its definition does not quantify over compacta whose function space is homeomorphic to the given space. No claim of priority is made.

For a space $E$ consider the following data.

* Take a subspace $A\subseteq E$, a point $a\in A$, and a compact Hausdorff space $K$.
* Choose a separately continuous $F:K\times A\to\mathbb R$ with $F(k,a)=0$ for every $k$.
* Require that for every neighborhood $U$ of $a$ in $A$, the set
  $$
  \{k\in K : |F(k,v)|\le1\text{ for every }v\in U\}
  $$
  be finite.

Call such $K$ a test space for $E$. Define $\varphi(E)$ to be the supremum of $\aleph_0$ and all $t(K)$ for these tests. This is a set-sized bound. By continuity every $k$ belongs to the displayed finite set for some neighborhood, so $|K|\le\max(\aleph_0,2^{|E|})$. If desired one may require $K$ to be an actual compact subspace of $\mathbb R^A$ consisting of continuous functions, with $F(k,v)=k(v)$. The upper estimates below hold without this restriction and the lower witness satisfies it, since continuous functions separate the points of a compact Hausdorff space.

For Problem 8 define $P(E)$ by requiring that **every test space** be a countable union of closed sequential subspaces. Neither definition uses linear structure. Both tests are inherited by subspaces in the appropriate direction. For a continuous open surjection take the full preimage of $A$, lift $a$, and precompose $F$ in the second coordinate. The image of each neighborhood is a neighborhood, preserving finiteness. Thus $\varphi$ cannot increase under continuous open surjections and the property $P$ passes to such images.

For compact Hausdorff $X$ the claims are
$$
\varphi(C_p(X))=t(X),\qquad
P(C_p(X))\iff X\text{ is a countable union of closed sequential subspaces}.
$$

### The lower witness

Set $A=C_p(X)$, $a=0$, $K=X$, $F(x,v)=v(x)$. Every neighborhood of zero contains one given by finitely many coordinates $S$. For $x\notin S$, normality gives a continuous real function equal to zero on $S$ and 2 at $x$. Consequently the finite test set is contained in $S$. This proves both lower implications.

### Compact relations for every test

For $m,n\in\mathbb N$, $q\in X^m$, use the relative neighborhood
$$
U(q,n)=\{v\in A: |v(q_i)-a(q_i)|<1/(n+1)\text{ for all }i<m\}.
$$
Allow $m=0$. Define $R_{mn}\subseteq X^m\times K$ by $(q,k)\in R_{mn}$ if $|F(k,v)|\le1$ throughout $U(q,n)$. Its fibers over $q$ are finite. Its complement is open. Indeed, a single witness $v$ gives strict inequalities in every coordinate of $q$ and the strict inequality $|F(k,v)|>1$ in $k$. Thus $R_{mn}$ is compact. Every $k$ occurs in some such relation by continuity at $a$ and the finite-coordinate basis. This argument only needs separate continuity, and no continuity of joint evaluation on $C_p(X)\times X$ is assumed.

### Transfer of the tightness bound

Let $\kappa=t(X)$. A set $B$ is $\kappa$-closed if closures of its subsets of size at most $\kappa$ lie in $B$. Tightness at most $\kappa$ is equivalent to closedness of every such $B$. For the reverse implication, the union of the closures of all small subsets of a given set is itself $\kappa$-closed, by $\kappa\cdot\kappa=\kappa$.

1. In a compact Hausdorff domain the continuous image of a $\kappa$-closed set into a Hausdorff space is $\kappa$-closed. Lift one point for each member of a small subset of the image. The compact closure of the lifts stays in the original set and its image is closed.
2. Finite products of compact Hausdorff spaces of tightness at most $\kappa$ have that bound. For $B$ a $\kappa$-closed subset of a binary product and $(x,y)\notin B$, the vertical section $B_x$ is closed. Choose a closed neighborhood $V$ of $y$ disjoint from it. The first projection of $B\cap(X\times V)$ is $\kappa$-closed by step 1 and hence closed. Its complement gives the required neighborhood of $x$.
3. Each graph $R_{mn}$ has tightness at most $\kappa$. For a $\kappa$-closed subset $B$ of the graph and $p\notin B$, take a closed neighborhood $W$ of $p$ meeting its finite projection fiber only in $p$. The first projection of $B\cap W$ is closed by steps 1 and 2 and misses the image of $p$. This separates $p$ from $B$. The compact image of the graph in $K$ also has the bound, since under a continuous surjection between compact Hausdorff spaces the preimage of a $\kappa$-closed set is $\kappa$-closed and the map is closed.
4. A $\kappa$-closed subset $B$ of $K$ meets each of these countably many compact images in a closed subset. Therefore $B$ is a countable union of compacta and is Lindelöf. It is also countably compact, since the closure in $K$ of every countable subset stays in $B$. For instance, a countable cover with no finite subcover would supply a sequence avoiding successively longer prefixes, contradicting compactness of the closure of its range. Thus $B$ is compact and closed. This proves $t(K)\le\kappa$.

### Transfer of the sequential cover

Suppose $X$ is covered by countably many closed sequential subspaces. Each finite power is covered by countably many compact sequential products. To recall why the finite products are sequential, a sequential space is a quotient of a disjoint sum of convergent sequences with their limits, including constant sequences. The sum is locally compact Hausdorff. For two compact Hausdorff sequential factors take the product of those two quotient maps in two stages. Each stage is a quotient map since the other space is locally compact Hausdorff. The product of the sums is first countable, so its quotient is sequential.

Restrict each $R_{mn}$ to each such compact product. A compact Hausdorff space mapping continuously with finite fibers onto a compact Hausdorff sequential space is sequential. To see it, for a nonclosed set choose a missing closure point $p$ and a closed neighborhood meeting its fiber only at $p$. The image of the set inside that neighborhood is nonclosed, so contains a sequence converging outside it. The inverse image inside the neighborhood of that sequence and its limit is countable compact Hausdorff, hence metrizable. Lift the sequence and take a convergent subsequence. Its limit is outside the chosen set. This proves the assertion, also given in [Okunev’s proof of Proposition 1.6](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0202/Okune.pdf). Apply it to the first projection onto its closed image. The second projection is a quotient onto a compact subspace of $K$, so that subspace is sequential. These countably many closed sequential subspaces cover $K$.

## What Lean checks

[Chapter53.lean](Chapter53.lean) defines the pointwise topology by a subtype of the real product. Theorems `Test.pull`, `evaluation_test`, `refine_cylinder`, `graph_closed`, `graph_finite`, `graph_cover` and `finite_relation_cover` check the test and the decomposition, even for an inducing map into $C_p(X)$. The theorem `recovery` checks the resulting equivalence for any compact-space property satisfying the transfer principle. **The two transfer arguments above are paper proofs.** In Lean the transfer principle is a parameter of `recovery`. There is no axiom declaring those arguments valid. The file also proves `double_cp_tight` independently.

## Scope of all ten questions

| Problem | Margin | Result or gap |
|---|---|---|
| 1 | 1197 | Normal M-equivalent spaces in general remain untreated. Compact spaces are covered by the test and the chapter’s implication from M- to t-equivalence. |
| 2 | 1198 | For σ-compact t-equivalent spaces the suprema of tightnesses of compact subspaces agree, as detailed below. Equality of full tightness follows for k-spaces. General equality is not established here. |
| 3 | 1199 | For compact $X$ and t-equivalent $Y$, $t(X)\le t(Y)$ by the same reasoning, with equality if $Y$ is a k-space. The remaining reverse inequality is unproved here. |
| 4 | 1200 | General Lindelöf M-equivalent case unresolved here. |
| 5 | 1201 | General paracompact M-equivalent case unresolved here. |
| 6 | 1202 | The internal topological cardinal function $\varphi$ above, with the decomposition checked and transfer on paper. |
| 7 | 1203 | The same function on the underlying space of any locally convex space works without using its linear operations. |
| 8 | 1204 | The internal test property $P$ above, with sequential transfer on paper. |
| 9 | 1205 | Positive in Lean when $C_p(X)$ is separable. Restriction to a countable dense set embeds any compact family into a countable product of real lines. The general countably tight case lacks the finiteness hypothesis of the test. |
| 10 | 1206 | Negative under the same separability hypothesis, since $\omega_1+1$ lacks countable tightness at its last point. The unrestricted existence question is not settled here. |

For the σ-compact assertion, write $X$ as an increasing union of compacta. The closed relations still cover each test $K$, and restricting their domains to finite powers of these compacta makes the relations compact. Steps 1–4 now give $\varphi(C_p(X))\le\sup\{t(C): C\subseteq X\text{ compact}\}$. The reverse inequality follows by using each compact $C$ in the evaluation test, separating a point from a finite set by complete regularity. Since a k-space detects closedness on compact subspaces, its tightness is exactly this supremum. The chapter records that a space t-equivalent to a compact space is σ-compact.

The file’s principal theorems use only propositional extensionality, classical choice and quotient soundness.
