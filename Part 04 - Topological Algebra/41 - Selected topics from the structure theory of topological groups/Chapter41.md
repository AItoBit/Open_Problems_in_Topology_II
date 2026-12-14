# Chapter 41 · Structure theory of topological groups

D. Dikranjan and D. Shakhmatov, *Open Problems in Topology II* (2007), pp. 389–406.

[Lean source](Chapter41.lean) · Namespace **TopologyII.Markov**

**Problem 44 and both parts of Question 45 have negative answers.** The formal proofs include the cardinal bounds. Problem 53 has an arithmetic characterization below, with a proof using Weyl's theorem outside Lean.

## How Zariski closure is represented

In an abelian group, moving the constants in a one-variable word equation to the right gives $kx=a$ for an integer $k$. Conversely any such equation is a word equation, including the case $k=0$ by cancellation. The chapter defines closed sets by intersecting arbitrary collections of finite unions of solution sets. Consequently a point belongs to the closure of $S$ precisely if it belongs to every such finite union covering $S$. This is the definition **zClosure**.

If $S$ contains the points $f(n)$ for infinitely many natural numbers and $n\mapsto kf(n)$ is injective for every nonzero $k$, then $S$ is Zariski dense. Indeed, a finite union that misses even one group element covers only finitely many of the indices. Its equations with $k=0$ have no solutions and its other equations each have at most one index as a solution. See **line_dense**.

## Problem 44 · 942

Take $G=\mathbb Z^{\mathbb N}$ and let $f(n)$ be constantly $n$. Use all the images $f[A]$ of subsets of the naturals. The group has cardinality $\mathfrak c$ and the family has cardinality at most $\mathfrak c<2^{|G|}$. Every infinite subfamily of points on this line is Zariski dense by the preceding argument.

In any Hausdorff topology choose two disjoint nonempty open sets. One of them misses infinitely many indices of the line, since two cofinite sets of indices intersect. The image of those missed indices is Zariski dense but misses a nonempty open set. Thus the closure equalities fail even without requiring the group operations to be continuous. The theorems are **missed_open** and **problem44**. For the distinct result about countable families see [Dikranjan and Shakhmatov, *A Kronecker-Weyl theorem for subsets of abelian groups*](https://arxiv.org/abs/1012.4177).

## Question 45 · 943–944

Here we use the doubling obstruction of [Dikranjan and Shakhmatov, Example 3.8](https://arxiv.org/pdf/0912.0497#page=6), with a different choice of subset and size of the torsion group.

Let $I=\mathcal P(\mathcal P(\mathbb N))$, $H=\mathbb Z^I$, $B=(\mathbb Z/2)^{\mathcal P(\mathbb N)}$ and $G=H\times B$. Put

$$S=(\{0\}\times B)\cup\{(\text{constant }n,0):n\in\mathbb N\}.$$

Again the line witnesses Zariski density. We have $|S|\ge 2^{\mathfrak c}$ and $|G|=|H|=2^{2^{\mathfrak c}}$, giving the required $|G|\le 2^{2^{|S|}}$.

If addition were continuous and $S$ dense, continuity of doubling would put $2G$ in the closure of the countable set $2S$. In any Hausdorff space the closure of a countable range $d[\mathbb N]$ has size at most $2^{\mathfrak c}$. Encode $x$ by the family of all traces $d^{-1}[U]$ of its open neighborhoods. For distinct points take disjoint neighborhoods. If the codes were equal, an open neighborhood of the second point would have the trace of the first. Its intersection with the second neighborhood would have empty trace, contradicting adherence. This is **closure_bound**.

Doubling on $H$ is injective, so $|2G|\ge |H|>2^{\mathfrak c}$, a contradiction. **question45** rules out even Hausdorff topologies with continuous addition. This covers the precompact case as well.

## Problem 53 · 954 · Mathematical proof only

The characterization is a local-to-global condition. For each integer $b$ such that $P(x)=b$ has a solution modulo every positive integer, it must have an integer solution. In fact, **the Bohr and profinite closures of the range of every integer polynomial coincide**. The range is Bohr closed exactly when this common closure equals the range. The criterion quantifies over all $b$ and does not give a finite algorithm.

Indeed, the character $x\mapsto x/q\bmod 1$ isolates each congruence class modulo $q$ by an open arc around its value, so the modular conditions are necessary for membership in the Bohr closure. For a constant polynomial they suffice immediately.

For nonconstant $P$ suppose all the modular conditions hold. A basic Bohr neighborhood at $b$ tests finitely many angles $\alpha_j$ modulo one. Choose a rational basis $1,\beta_1,\ldots,\beta_r$ of the rational span of $1$ and real representatives of those angles. Clear denominators to get $D\alpha_j=a_j+\sum_i c_{ji}\beta_i$ with all coefficients integral and $D>0$. Choose $u$ with $P(u)\equiv b\pmod D$. Then

$$Q(m)=\frac{P(u+Dm)-b}{D}$$

is a nonconstant integer polynomial by binomial expansion. For each nonzero integer vector $h$ the real polynomial $(h\cdot\beta)Q(m)$ has irrational leading coefficient. Hence by [Weyl's theorem](https://doi.org/10.1007/s00605-025-02057-2) and the [torus Weyl criterion, Theorem 10.10](https://fan.uni-wuppertal.de/fileadmin/mathe/reine_mathematik/funktionalanalysis/farkas/22ISEM-ErgTh.pdf), $Q(m)\beta$ is equidistributed modulo one. In particular it comes arbitrarily close to zero. If $r=0$ there is no condition to check. Taking the finite integer linear combinations given by the rows $c_j$ makes $(P(u+Dm)-b)\alpha_j$ simultaneously as small modulo one as desired. This proves sufficiency.

## Remaining scope

| Local numbers | Margins | Status in this development |
|---|---|---|
| 1–8 | 884–891 | Dimension and universality questions unformalized. The footnote on p. 390 reports a negative answer to 6. |
| 9–21 | 892–908 | Algebraic characterizations of groups admitting pseudocompact or countably compact topologies, products and separable variants remain outside the file. |
| 22–30 | 909–924 | Convergent sequences, dense subgroups and sequential completeness remain outside the file. |
| 31–36 | 925–931 | [Klyachko, Olshanskii and Osin, §1](https://arxiv.org/pdf/1210.7895) answer 31(i) and all four parts of 34 negatively. For 31(ii) multiply an infinite discrete example by the circle, using productivity of categorical compactness as cited on p. 395. The projection onto the infinite discrete factor prevents compactness. No Lean proof here for this section. |
| 37–43 | 932–941 | No general formal results on the Markov problem or simultaneous realization for nonabelian groups here. |
| 44–45 | 942–944 | All three negative answers checked in Lean. |
| 46–52, 54 | 945–953, 955 | Bohr embeddings, homeomorphisms and retractions unformalized. |
| 53 | 954 | Proof above uses external equidistribution results. |
| 55–59 | 956–962 | Transversal topologies, components and poset reconstruction unformalized. |

The file was checked with Lean 4.24.0. All theorem dependencies pass the [repository axiom audit](../../VERIFICATION.md).
