# Open problems in infinite-dimensional topology

Taras Banakh, Robert Cauty and Michael Zarichnyi, *Open Problems in Topology II* (2007), pp. 601–624.

[Lean source](Chapter56.lean) · Namespace `TopologyII.BoundedDimension`

**Question 9.3** has an exact descriptive answer. For each finite $n\ge0$, the nonempty compact metric spaces of covering dimension at most $n$ form a $\Pi^0_2$-complete subset of Gromov–Hausdorff space. Lean proves the full result for $n=0$, the $G_\delta$ upper bound for every $n$, and completeness of every proper sublevel. For $n>0$ the lower bound on the dimension of the unit cube is the remaining external input.

**Question 9.14**, with the global metric condition printed on p. 621, has a negative answer even for two points. Lean verifies this example. The printed definition conflicts with one of the accompanying examples, so the precise interpretation matters.

## Question 9.3 · 1303

The formalization uses Mathlib's `GromovHausdorff.GHSpace`, a metric space of isometry classes, and its compact representatives. Covering dimension at most $n$ means that every open cover admits a finite open refinement of multiplicity at most $n+1$. For compact spaces it makes no difference whether the original cover is required to be finite.

### A robust cover condition

For $\epsilon>0$ let $M_\epsilon$ consist of spaces admitting a finite family $V_i$ of multiplicity at most $n+1$ and numbers $r>0$, $b<\epsilon$ such that

* every open $r$-ball is contained in some $V_i$, and
* any two points in the same $V_i$ are at distance at most $b$.

The $V_i$ need not be open. The ball condition ensures that their interiors cover. This allows transfer by maps which need not be continuous.

A compact space of dimension at most $n$ belongs to every $M_\epsilon$. Refine the cover by balls of radius $\epsilon/3$, take a positive Lebesgue number for the refinement and use $b=2\epsilon/3$. Conversely, given an open cover with Lebesgue number $\delta$, use $M_{1/(k+1)}$ for $1/(k+1)<\delta$. Each nonempty $V_i$ sits in the $\delta$-ball about any of its points. The interiors give the required refinement. This proves `dim_iff_mesh`.

### Stability under Gromov–Hausdorff perturbation

Fix a witness on $X$ and put $\eta=\min(r/2,(\epsilon-b)/2)$. If $d_{GH}(X,Y)<\eta/2$, take a common isometric realization whose Hausdorff distance is less than $\eta/2$. Choose $f:Y\to X$ moving each point by less than $\eta/2$ in that realization. The triangle inequality gives distortion at most $\eta$. The preimages $f^{-1}(V_i)$ have the same multiplicity bound, contain all balls of radius $r/2$ in the required sense, and have diameter at most $b+\eta<\epsilon$. Thus $M_\epsilon$ is open. The result follows from

$$\{X:\dim X\le n\}=\bigcap_{k\ge0}M_{1/(k+1)}.$$

The formal steps are `Mesh.transfer`, `approximate`, `mesh_open` and `dimension_sublevel`.

### Sharpness

Write $A_n$ for the sublevel. Lean proves that $A_n$ is $\Pi^0_2$-complete if and only if $A_n$ is a proper subset of Gromov–Hausdorff space. Here completeness includes both failure to be $F_\sigma$ and a continuous reduction from every $G_\delta$ subset of Baire space.

Finite metric spaces belong to every $A_n$ by the singleton refinement. Every compact metric space admits arbitrarily fine finite nets, so $A_n$ is dense. If $T$ has dimension greater than $n$, replace its metric by $\min(d,\epsilon)$, which gives the same topology. Every compact metric space $X$ is then within $\epsilon$ of $X\times T$ in the Gromov–Hausdorff metric. A slice of this product is isometric to $T$, and small mesh covers restrict to that slice. Thus the complement of $A_n$ is also dense. Two disjoint dense $G_\delta$ sets would contradict the Baire theorem.

The theorem `dense_reduction` constructs a continuous reduction in any nonempty complete metric space with a dense $G_\delta$ target $A$ and dense complement. Write the source as $B=\bigcap_i U_i$ and the target as $A=\bigcap_i V_i$ with all sets open. Follow a nested sequence of closed balls with radii tending to zero, centered outside $A$. At stage $m$, test whether the length-$m$ cylinder of the input is contained in the next $U_i$. On success, choose the next closed ball inside both the current ball and $V_i$, and advance the index. On failure, shrink the ball with unchanged center. The limit depends continuously on the input because each finite stage depends only on a finite prefix. Inputs in $B$ pass every test eventually. Other inputs eventually keep one center outside $A$.

For $n=0$, a connected nondegenerate interval supplies the witness since an open refinement of multiplicity one partitions the space into clopen sets. The unconditional Lean theorem is `dimension_zero_complete`. For general $n$, the [Lebesgue covering dimension theorem for cubes](https://assets.cambridge.org/97805218/98058/excerpt/9780521898058_excerpt.pdf) gives $\dim [0,1]^{n+1}>n$. This last classical input is a hypothesis of `dimension_complete_of_cube`. The remaining steps, including the metric truncation and the equivalence in `dimension_complete_iff`, are formalized.

## Question 9.14 · 1314

Use the global quantifiers in the printed two-radius condition. Let $X=\{0,1\}$. Its hyperspace of nonempty closed bounded subsets is finite. For any embedding $e$ of a finite space into a metric space, take the union of the open regions where one image point is strictly closer than all the others. Each point of the embedded copy is in its own region. The regions are disjoint, so mapping each one to its center is a continuous neighborhood retraction. This proves the ANR property. Including an isolated empty set does not affect the argument.

For **any** metric on $X$, put $d=d(0,1)>0$ and choose $s=t=3d/4$. Although $d<s+t$, neither endpoint has distances less than $s$ and $t$ to the corresponding endpoints simultaneously. No metric on this set satisfies the global property, so neither the topology nor the uniformity can be generated by one. See `finite_anr`, `obstruction`, `no_metric` and `two_point_example`.

The sentence asserting that each subspace of the real line is almost convex fails for this very subspace under the printed definition. A local variant restricted to sufficiently close points, or an additional connectedness assumption, would change the question. The example makes no claim about such variants.

## Remaining questions

The entries below group all other local numbers by topic. They mark the limits of this contribution, without asserting contemporary open status.

| Questions | Not decided here |
|---|---|
| 1.1–1.4 | Absorbing spaces, Borel universality, one-dimensional models and stabilization by cubes. |
| 2.1–2.6 | Countable unions of Z-sets, projections of analytic linear spaces, infinite-dimensional meagerness and cardinal invariants. |
| 2.7–2.9 | Intrinsic homotopy density and the local compact approximation property. |
| 3.1–3.4 | Closed convex sets, their absorbing properties and infinite-dimensional meagerness. |
| 3.5–3.8 | Strong universality, absorbing groups and systems indexed by ordered sets. |
| 4.1–4.7 | Recognition and homeomorphism questions about spans, absolute retracts, hyperspaces, Nagata spaces and the indicated pairs. |
| 5.1–5.5 | Absolute neighborhood retracts, equiconnected spaces, Mal'tsev operations and the indicated compact examples. |
| 5.6–5.8 | The three classes associated with free constructions and closure under products. |
| 6.1–6.7 | Geometric Banach properties, weak balls, renormings and weak topologies. |
| 6.8–6.13 | The ordering and realizability of weak classes, including finite direct sums. |
| 6.14–6.15 | Topological distinctions and absorbing spaces among operator images. |
| 7.1–7.2 | Comparison of transfinite and weak dimension classes and countability of trt rank. |
| 8.1–8.7 | Homological Z-sets, cohomological dimension and dimension classes. |
| 8.8–8.12 | Absolute Z-spaces, Hilbert cube recognition and finite products. |
| 9.1–9.2, 9.4–9.7 | Homeomorphism types of the full Gromov–Hausdorff space and specified subspaces. |
| 9.8–9.11 | Banach–Mazur compacta and the Hilbert-space topological field question. |
| 9.12–9.13 | Borel dimension classification and ANR recognition in Wijsman hyperspaces of arbitrary Polish or metric spaces. The compact cover proof does not apply to general noncompact members. |
| 9.15–9.16 | Almost convex metrics on the specified subspace of $c_0$ and uniform neighborhood retractions for the Hilbert-space bounded hyperspace. |

The explicit axiom checks reported only `propext`, `Classical.choice` and `Quot.sound`.
