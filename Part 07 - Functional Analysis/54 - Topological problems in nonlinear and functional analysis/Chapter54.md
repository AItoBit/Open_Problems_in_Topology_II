# Chapter 54 · Topological problems in nonlinear and functional analysis

B. Ricceri, *Open Problems in Topology II* (2007), pp. 585–593. Here disconnected means admitting a separation into two nonempty open pieces. The domain in the fixed point questions is assumed nonempty.

## Problem 8 · No, even at critical growth

Let $X=H^1_0(\Omega)$, $p=2n/(n-2)>2$, $q=p-1$, and $D(u)=J_f'(u)$. I claim that $S=\{u:D(u)\ne0\}$ is polygonally connected. The critical Sobolev embedding need only be continuous in this argument.

Choose countably many pairwise disjoint balls inside $\Omega$ and put a translated and rescaled copy of one smooth nonzero compactly supported bump on each. Normalize each bump $w_i$ to Dirichlet norm one. The $w_i$ are orthonormal. Their $L^p$ norms are uniformly bounded by some $C$ by Sobolev's inequality, or directly by scaling. Take disjoint finite blocks $B_m$ of $m$ indices and put
$$
e_m=m^{-1/2}\sum_{i\in B_m} w_i .
$$
The $e_m$ are orthonormal, hence weakly null. By disjointness
$$
\|e_m\|_p^p\le C^p m^{1-p/2}\longrightarrow0.
$$
This avoids any claim of compact embedding at the critical exponent.

Given $a,b\in S$, choose $s>0$ small enough that the norm balls of radius $2s$ about both lie in $S$. This uses continuity of $D$ as stated in the chapter. Put $u_t=(1-t)a+tb$. Uniformly for $0\le t\le1$,
$$
D(u_t+s e_m)e_m=\langle u_t,e_m\rangle_X+s-
  \int_\Omega f(x,u_t+s e_m)e_m\,dx=s+o(1).
$$
Indeed the first term tends uniformly to zero by the two endpoint estimates. The integral is bounded in absolute value by
$$
C_f\left(|\Omega|^{1-1/p}+\|u_t+s e_m\|_p^{p-1}\right)\|e_m\|_p,
$$
by Hölder's inequality and the growth bound. The factor in parentheses is uniformly bounded. For large $m$ the translated segment thus stays in $S$. The two short end segments also lie in $S$. All three are continuous in every vector topology, including the strongest one.

The graph $\{(u,v):D(u)v=1\}$ is connected by chapter Theorem 3. Directly, the fiber over any $u\in S$ is affine and connected. Wherever $D(u)v_0\ne0$, the map $u\mapsto v_0/(D(u)v_0)$ gives a continuous local section in the strongest vector topology. Thus a separation would put each fiber entirely on one side, and these local sections would make both projected sides open in $S$, a contradiction.

[Chapter54.lean](Chapter54.lean) checks `problem8_detour`, the passage from the arbitrarily small translated-segment condition to preconnectedness for any realization in which lines are continuous. In the display above use $z=s e_m$ and multiply by $s$ to get the strict positivity required by Lean. The Sobolev estimates and graph argument are paper proofs.

## Conjecture 2 · False

Write $b=(x,y)$, $r(b)=\langle f(x)-x,y\rangle$, and let $c(a)$ denote the constant function $a$. The incidence set contains the connected graph $b\mapsto(c(r(b)),b)$. For any member $(\alpha,b)$, the straight segment from $\alpha$ to $c(r(b))$ retains the value $r(b)$ at $b$ and has Lipschitz bound at most $\epsilon$. Its continuity in the function variable follows from the vector topology, as does continuity of the scalar-to-constant map. Every point is therefore joined to that graph. This works for every positive tolerance. The Lean theorem `conjecture2_incidence` proves this connectedness argument for arbitrary preconnected bases and linear evaluations. Its hypotheses on the function class are the constant and segment properties just verified.

## Conjecture 3 · False

Take orthonormal vectors $u,v$ and set $a=1-2t$, $A(t)=au+(1-|a|)v$. The endpoints are opposite and $\|A(t)\|^2=a^2+(1-|a|)^2\ge1/2$. For $\lambda=1/2$ one endpoint gives score at most zero for every $x$, so the stated supremum of infima is finite. For any continuous $g:X\to[0,1]$ and $R>0$, the intermediate value theorem gives $t$ with $g(RA(t))=t$. At $x=RA(t)$ the selected score is at least $R(1-\mu)/2$, unbounded for every $\mu<1$. Lean checks the counterexample from an orthonormal pair in `conjecture3_false`. Such a pair exists in every infinite-dimensional real Hilbert space.

## Other problems

**Problem 1.** One sufficient condition is reflexivity together with weak lower semicontinuity on a closed ball intersected with a fixed closed hyperplane, and an interior test value below the infimum on the relative sphere. Weak compactness gives a minimizer on that intersection. The strict inequality places it away from the sphere, hence it is a local minimum on the hyperplane. This condition is compatible with the growth bound, for example $J(u)=\|u\|^{1/2}$ with a linear hyperplane.

**Problems 2–4.** For clarity, an elementary fixed-point argument independent of Brouwer is included first. Enclose $X$ in a simplex $\Delta$ and extend $f$ to $F=f\circ\pi_X$ by nearest-point projection. The projection exists by compactness, is unique by strict convexity of squared Euclidean distance, and is continuous by taking convergent subsequences and using uniqueness. In successive barycentric subdivisions label each vertex $z$ without $F(z)=z$ by an index $i$ where its barycentric coordinate exceeds that of $F(z)$. Such an index exists since both coordinate sums equal one. This label belongs to the face containing the vertex. If any vertex is fixed we are done.

For completeness, each subdivision has an odd number of fully labeled simplices. In dimension zero this is immediate. In dimension $n$ count incidences with facets having labels $0,\ldots,n-1$. Internal facets count twice. Boundary facets with those labels lie on the face opposite $n$ and contribute an odd number by induction. A simplex contributes one precisely when fully labeled, two when it has just the first $n$ labels, and zero otherwise. The meshes shrink to zero since barycenters of nested faces are at distance at most $n/(n+1)$ times the diameter. A converging subsequence of fully labeled simplices gives a limit with all barycentric coordinates at least their images, hence all equal. The resulting fixed point belongs to $X$. This proof uses finite counting and compactness only.

* **2.** For $f\ne\mathrm{id}$ take $\alpha(x)=\sqrt{\|f(x)-x\|}$. In the incidence set the part over fixed points is closed and nonempty. Every other point satisfies $\sqrt{\|f(x)-x\|}\,\|y\|\ge1$, so the fixed-point part is also relatively open. The nonfixed part is nonempty because a nonzero linear functional is onto. For the identity on a nonsingleton $X$, take $\alpha$ equal to distance from a pair of distinct points. For a singleton the literal universal question has a **negative** answer, since the incidence set is empty or the whole fiber.
* **3.** For nonidentity maps the preceding $\alpha$ has Lipschitz constant zero in $y$. For the identity take $\epsilon$ times distance in the $y$ variable from two distinct vectors, giving two disjoint copies of $X$. This also handles a singleton.
* **4.** Take the constant operator $J(\psi)=\mathbf1$. Its Lipschitz constant is zero and the equation at a fixed point is impossible. The solution set is empty, hence bounded. This uses the wording that does not require nonemptiness.

**Problem 5.** Yes. Declare $U$ open if every noncritical point of $U$ has an ordinary neighborhood contained in $U$. This finer topology is Hausdorff and isolates all critical points. Noncritical points retain their old neighborhoods. A local minimum there would have nonnegative one-sided derivatives along both $v$ and $-v$, forcing the linear derivative to vanish. Lean checks the topology and the chapter's one-sided Gâteaux convention in `problem5`.

**Problem 6.** On a $T_1$ domain the given cover makes every fiber discrete. Isolate a point by choosing one covering open set and deleting its possible second point in the fiber. Thus a sufficient condition is that each fiber be the union of at most two preconnected subsets. Lean verifies this in `problem6`. A separate sufficient condition, useful for open maps on Hausdorff domains, is the bound on fibers over a dense set of values. Three distinct preimages would have disjoint open neighborhoods whose open images intersect in a neighborhood containing a value from the dense set.

**Problem 7, a class of domains.** Suppose $\Omega$ has infinitely many components. On one component take $f(x,t)=|t|^{q-1}t$ with $1<q<(n+2)/(n-2)$, and on all other components take $f(x,t)=|t|^{s-2}t$ with $1<s<2$, using zero at zero. This is in $A_q$. Testing a ray supported in the first component gives unboundedness below for each $\lambda>0$. Given any $u$, if it is nonzero on infinitely many components, flipping its sign on one such component at a time gives distinct equal-energy points converging strongly to $u$. Restrictions extended by zero belong to $H^1_0$ by approximation with compactly supported smooth functions, and their squared norms sum to $\|u\|^2$. Otherwise take unit Dirichlet-norm smooth bumps $v_j$ in distinct unused components. Then $\|v_j\|_s\to0$ by Hölder, boundedness in $L^p$ and the vanishing volumes. Adding $t_jv_j$ with $t_j^{2-s}=2\lambda\|v_j\|_s^s/s$ gives zero energy increment and $t_j\to0$. Strong convergence implies convergence for the sequentially weakly open topology. This proves the claim on these domains. The case of an arbitrary prescribed domain remains unresolved here.

## Index and formal scope

| Margin | Item | Coverage |
|---|---|---|
| 1207 | Conjecture 1 | Antiproximinality in an incomplete normed space. Unresolved here. |
| 1208 | Problem 1 | Sufficient condition above. |
| 1209–1210 | Problems 2–3 | Paper constructions, including the singleton exception for 2. |
| 1211 | Conjecture 2 | Refuted. Abstract incidence argument checked. |
| 1212 | Problem 4 | Paper construction using the empty solution set. |
| 1213 | Conjecture 3 | Refuted. Lean counterexample from any orthonormal pair. |
| 1214–1215 | Problems 5–6 | Lean topology construction and sufficient condition. |
| 1216 | Problem 7 | Paper proof for infinitely many components. |
| 1217 | Problem 8 | Negative paper argument with abstract geometric step checked. |

The five principal Lean axiom checks report only `propext`, `Classical.choice` and `Quot.sound`.
