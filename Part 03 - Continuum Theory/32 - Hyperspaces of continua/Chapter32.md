# Hyperspaces of continua

Alejandro Illanes, *Open Problems in Topology II* (2007), pp. 279–288.

[Lean source](Chapter32.lean) · Namespace `TopologyII.Hyperspaces`

**Problem 43 has a negative answer.** A counterexample is the geometric realization of the complete graph on ten vertices. The proof uses a published nonembedding theorem. Lean verifies the reduction to that theorem. The file also covers the arcwise connected case of Problem 1, the monotone case of Problem 30, and an exact order-theoretic criterion in Problem 46.

## Problem 43 · 627

Take $X=|K_{10}|$, realized as the one-skeleton of a simplex on ten vertices. Split the vertices into two sets of five. Their induced subgraphs $A,B$ are disjoint copies of $|K_5|$. Edges in this geometric realization intersect only at their common endpoints, unless the edges are identical.

Define

$$j:A\times B\longrightarrow F_2(X),\qquad j(a,b)=\{a,b\}.$$

The Hausdorff distance between two such pairs is bounded above by the larger of the two corresponding coordinate distances. Thus $j$ is continuous. The two coordinates can be recovered by intersecting the pair with $A$ and with $B$ respectively, so $j$ is injective. Since the domain is compact and the target Hausdorff, $j$ is an embedding.

If $F_2(X)$ embedded in $\mathbb R^4$, composition would embed $|K_5|\times|K_5|$ there. This contradicts [M. Skopenkov, *Embedding products of graphs into Euclidean spaces*, Theorem 1 and the topological version immediately following it](https://arxiv.org/pdf/0808.1199#page=1). Both factors are nonplanar, with $n=2$ and no interval or circle factors, so the least dimension is $2n+1=5$. The paper credits the two-factor obstruction to B. Ummel (1978).

**Formal boundary.** `continuous_pair`, `product_in_F₂` and `obstruction_F₂` verify the metric estimate, embedding and composition argument. The disjoint graph embeddings and the published product obstruction are explicit inputs to the last theorem. Lean uses the Hausdorff metric on nonempty compacta and the subtype of sets $\{x,y\}$ allowing $x=y$. The four coordinates have the finite product topology. The cited topological obstruction is important since a restriction to piecewise linear embeddings would be insufficient.

## Problem 1 · 585

Suppose diameter strictly increases under proper inclusion of compact connected subsets. A pair realizing the diameter of any subcontinuum $B$ cannot belong to a smaller subcontinuum of $B$. Indeed that smaller set would already have at least the same diameter. This is `diam_pair`.

In a nondegenerate compact metric space some pair of distinct points realizes the diameter. If the continuum is arcwise connected, an arc through that pair must therefore fill the whole space. The theorem `arc_case` gives a homeomorphism with the unit interval. The familiar converse for the ordinary interval follows because a nonempty subcontinuum is a closed interval and proper inclusion increases length. The endpoint functions are 1-Lipschitz in the Hausdorff metric. This last observation is on paper. The existence of such a metric for a general continuum without arcwise connectedness is not decided here.

## Problem 30 · 614

If the given continuous surjection $f:X\to Y$ has connected fibers, take $g(A)=f[A]$. Uniform continuity of $f$ on compact $X$ gives continuity of the direct image map in the Hausdorff metric, by matching each point to a point of the other compact set in both directions.

For any subcontinuum $B$ of $Y$, its full preimage is compact and connected. To see connectedness, consider a cover of that preimage by two closed sets meeting it. Their images are closed and cover $B$. Some $y\in B$ belongs to both images by connectedness. The fiber over $y$ therefore meets both sets and is covered by them, so must meet their intersection. This proves connectedness of the preimage. Surjectivity now gives $g(f^{-1}(B))=B$. See `continuous_push`, `continuous_pushC`, `preimage_connected` and `monotone_surjection`. The chapter asks for any surjection between the hyperspaces even if this particular construction fails.

## Problem 46 · 630

A homeomorphism of the hyperspaces of nonempty compact sets of compact metric spaces is induced by a homeomorphism of the underlying spaces **if and only if it preserves and reflects inclusion**. The nonempty minimal elements are exactly the singletons. An order isomorphism therefore determines a bijection on points. Singleton insertion is a topological embedding, so this bijection is continuous and hence a homeomorphism. Testing membership by singleton inclusion gives its direct image formula for every compact set. Conversely, direct image under a bijection preserves and reflects inclusion.

See `point_embedding`, `point_minimal` and `induced_iff_order`. It remains to derive this order condition from the topological hypothesis in the hereditarily indecomposable case, or find a counterexample.

## Remaining questions

Here $C_n$ refers to nonempty compact sets with at most $n$ components and $F_n$ to nonempty sets with at most $n$ points. The entries record scope of this contribution, with no assertion of worldwide open status.

| Local numbers | Questions and limits |
|---|---|
| 2–4 | No classification of finitely determined Whitney maps or existence theorem for open diameter maps of suspensions, spheres, dendrites, graphs and locally connected continua is proved. |
| 5–9 | No cone or product classification for $C_n$ of the circle, finite graphs, hereditarily decomposable or indecomposable continua, or nonarcs. |
| 10–13 | Cone and product recognition for $F_n$ of graphs and other continua is untreated. |
| 14–17 | The monotone, open and confluent mean questions are untreated. The printed statement (c) on p. 282 appears to conflict with 15 for simple triods. No inference is drawn from it without checking the underlying mean theorem. |
| 18–22 | No fixed point conclusion for the full hyperspace of the triod with a surrounding ray or for symmetric products of the specified circle-like, hereditarily indecomposable, one-dimensional or tree-like continua. |
| 23–29 | No separation of the fixed point properties of different orders, no transfer theorem between $C$, $C_n$, $F_n$ and the full hyperspace, and no decision for the test continuum $Z$ or arc-like continua. |
| 31 | A surjection from $C(X)$ onto $C(C(X))$ does not follow from the monotone case without extra data. |
| 32–34 | No witness to failure of unicoherence for $F_2$ in the three stated classes. |
| 35–36 | Planar neighborhoods and detection of disjoint branching subcontinua from cells in $C_n$ remain untreated. |
| 37–42 | Uniqueness and recognition from homeomorphism of symmetric products or $C_2$ for the indicated indecomposable continua, dendrites and ray compactifications remain untreated. |
| 44–45 | No Whitney-level inheritance result or converse to the dendrite arc-hyperspace correspondence. |
| 47–50 | No proof about zero-dimensional closed set aposyndesis, comparisons between finite-dimensional hyperspaces, or contractibility from the indicated deformation retraction. |
| 51–52 | No recognition theorem or counterexample for the spaces of pointed hyperspaces $K(X)$ of triods and graphs. |
| 53 | For nondegenerate Peano remainders the [2016 result on incomparable ray compactifications](https://doi.org/10.1016/j.topol.2016.05.008) supplies a continuum-sized family. The general remainder question is not proved here. |

The file prints the axioms of its twelve theorems. Lean reported only `propext`, `Classical.choice` and `Quot.sound`.
