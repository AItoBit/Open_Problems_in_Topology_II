# Forty-plus annotated questions about large topological groups

Vladimir Pestov, *Open Problems in Topology II* (2007), pp. 439–450.

[Lean source](Chapter44.lean) · Namespace `TopologyII.Pestov`

**Question 30 is answered by an explicit distance matrix on the natural numbers.** The metric axioms, finite extension property, universality and ultrahomogeneity are verified in Lean. An intrinsic criterion for Question 37 is proved separately below on paper.

## Question 30 · 1053

We want a countable universal ultrahomogeneous metric space with distances in $\{0,1,2,3\}$. The key observation is that a triangle with three positive sides from this set fails exactly when the sides are $1,1,3$ in some order. Thus an unspecified edge can safely receive length 2.

### Building the matrix

Use the natural number pairing and finite-list encoding from Mathlib. At vertex $n$, unpair $n$ and decode the second coordinate as a list of natural numbers. If decoding fails use the empty list. Read a proposed distance $r_i$ to each earlier vertex $i<n$ from list position $i$, using 2 for missing entries. Accept the row if every entry is in $\{1,2,3\}$ and for every ordered pair $i,j<n$,

$$r_i\le r_j+d(i,j),\qquad d(i,j)\le r_i+r_j.$$

If any test fails, replace the whole row by 2. Reflect the row across the diagonal and put 0 on the diagonal. This determines all entries by finite recursion. The Lean definition `row` uses classical decidability of the finite validity condition and is intended as a mathematical specification. The tests themselves involve only finitely many integer computations.

Every newly completed triangle satisfies the triangle inequalities by the tests or the safe fallback. Theorems `d_self`, `d_comm`, `bounds`, `d_zero`, `triangle` and the definition `model` certify the metric. Distinct points are at least 1 apart, so every Cauchy sequence is eventually constant. Separability follows from countability.

### Finite extension

Prescribe distances $f$ from a fresh point to a finite set $S$, satisfying the same inequalities. Put 2 outside $S$. To check the extension, a triangle involving a new value 2 and two other positive lengths cannot have the forbidden pattern. Repeated vertices give a tautology. This is the lemma `fill`.

Choose an upper bound $b$ for $S$. Encode the list of the first $b+1$ filled values as $c$. For any $N$, take $n=\operatorname{pair}(1+\max(N,b),c)$. The pairing is at least its first argument. The proposed row at $n$ therefore includes all assigned entries and passes all tests. The theorem `extension` gives a realization outside $S$ above any prescribed index.

### Why this is the requested space

* **Universality.** Any separable metric space with this distance set is countable because distinct points have distance at least 1. Enumerate the domain and extend a finite isometry one point at a time by `extension`. The resulting increasing union is the graph of an isometric embedding. The theorem `universal` proves this for all countable types with integer-valued metrics bounded by 3. The conversion of real distances in the finite set to their corresponding integers is immediate.
* **Ultrahomogeneity.** Begin with any finite partial isometry. At stage $n$ extend it to include $n$ in the domain, then apply the same procedure to the inverse to include $n$ in the range. The union is a distance-preserving bijection extending the given partial map. This is `ultrahomogeneous`.

The same alternating extension between two countable spaces with the finite extension property proves uniqueness up to isometry. This last comparison is on paper. The file prints the axioms of its eighteen theorems, and Lean reported only `propext`, `Classical.choice` and `Quot.sound`.

## Question 37 · 1060

A Hausdorff topological group $G$ embeds topologically into the strong unitary group of separable infinite-dimensional Hilbert space exactly when it is **second countable** and has the following property.

For each identity neighborhood $U$ there are a continuous normalized complex positive definite function $p$ on $G$ and $\epsilon>0$ with

$$\{g:1-\mathrm{Re}\,p(g)<\epsilon\}\subset U.$$

Here normalized means $p(1)=1$ and positive definiteness means that $[p(g_i^{-1}g_j)]_{ij}$ is positive semidefinite for every finite list.

**Necessity.** The strong topology on the unitary group is determined by evaluation on a countable dense set of vectors, because all operators have norm 1. Hence it is second countable. A basic identity neighborhood restricts movement of finitely many unit vectors to less than some $\delta>0$. Average their diagonal matrix coefficients, taking the inner product linear in the second variable. This is a normalized positive definite function. For $k$ vectors the sum of the squared movements equals $2k(1-\mathrm{Re}\,p(g))$, so $\epsilon=\delta^2/(2k)$ works. A redundant vector may be included to ensure $k>0$.

**Sufficiency.** Choose witnesses for a countable identity neighborhood base. For each witness form the complex vector space of finite formal combinations of symbols $[g]$, with inner product $\langle[g],[h]\rangle=p(g^{-1}h)$. Quotient by the null space and complete. Left translation preserves the inner product and extends to unitary operators. The squared distance between symbols is $2(1-\mathrm{Re}\,p(g^{-1}h))$. Thus the symbol map is continuous, the Hilbert space is separable by separability of $G$, and the representation is strongly continuous, first on finite sums and then on all vectors by the unitary norm bound. The countable Hilbert direct sum is again separable and strongly continuous by truncating the tail. Each witness neighborhood test is recovered from movement of its vector $[1]$. Consequently the representation induces the given topology and has trivial kernel by Hausdorffness. Add a trivial infinite-dimensional separable summand if needed to identify the resulting space with $\ell^2$. This coefficient criterion is not part of the Lean file.

## Coverage of the other questions

These entries describe work included here and avoid inferring that every untreated question is still open.

| Questions | Status |
|---|---|
| 1–3 · 1024–1026 | No example resolving Glasner's character and extreme amenability questions, or the difference-set question for syndetic subsets of the integers. |
| 4–5 · 1027–1028 | No general free action construction for $k_\omega$ groups or the abelian subclass. |
| 6–9 · 1029–1032 | Footnotes 1–2 on p. 441 report negative divisibility and affirmative nondiscreteness answers from Melleray. Neither these reports nor the generic monothetic subgroup questions are proved here. |
| 10–14 · 1033–1037 | The uniform neighborhood and Banach–Lie questions for the Urysohn sphere isometry group, and the discrete group questions, are untreated. |
| 15–16 · 1038–1039 | Amenability of the indicated smooth and continuous mapping groups is untreated. |
| 17–21 · 1040–1044 | Footnotes 3–4 on p. 443 report a Farah–Solecki counterexample for the Lévy questions. No verification here or determination of the two specific groups or the quasi-invariant measure question. |
| 22–24 · 1045–1047 | No model of the indicated universal minimal flows of homeomorphism groups. |
| 25–26 · 1048–1049 | The requested geometric proof and distortion problem for Banach spheres are untreated. |
| 27–28 · 1050–1051 | Affirmative by the literature on [oscillation stability of bounded uncountable Urysohn spaces](https://arxiv.org/abs/1203.6024) and [indivisibility for finite distance sets, Theorem 9.1](https://arxiv.org/abs/1010.4212). These external results are not needed in the proof of 30. |
| 29 · 1052 | The neutral length 2 construction solves the four-distance problem only. It does not construct the full real-distance Urysohn space. |
| 31–34 · 1054–1057 | No universality or quotient construction in the indicated weights or Polish groups. |
| 35–36 · 1058–1059 | The coefficient criterion in 37 is not checked for these free topological groups. |
| 38–39 · 1061–1062 | No property (T) proof or obstruction for the specified unitary groups. |
| 40–41 · 1063–1066 | A [2026 preprint](https://arxiv.org/abs/2609.37761) reports non-hyperlinear groups. Its proof and the one-relator, hyperbolic and exact cases are not verified here. |
| 42 · 1067–1068 | No Kirchberg property conclusion for the infinite symmetric or measure-preserving groups. |
