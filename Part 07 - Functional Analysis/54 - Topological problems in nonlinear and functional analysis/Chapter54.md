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

Write $b=(x,y)$, $r(b)=\langle f(x)-x,y\rangle$, and let $c(a)$ denote the constant function $a$. The incidence set contains the connected graph $b\mapsto(c(r(b)),b)$. For any member $(\alpha,b)$, the straight segment from $\alpha$ to $c(r(b))$ retains the value $r(b)$ at $b$ and has Lipschitz bound at most $\epsilon$. Its continuity in the function variable follows from the vector topology, as does continuity of the scalar-to-constant map. Every point is therefore joined to that graph. This works for every $\epsilon\ge 0$.

Lean verifies the full argument in `conjecture2_preconnected`. The definition `Lambda` imposes continuity and the uniform Lipschitz bound in the second variable. The incidence set uses the subspace topology induced by Mathlib’s `moduleTopology` on all real functions on the product. The proof checks the segment bound and transfers the ambient result `conjecture2_incidence` to the product with that subspace. The theorem `conjecture2_false` refutes the universal claim using the identity on the closed unit disk in $\mathbb R^2$.

## Conjecture 3 · False

Take orthonormal vectors $u,v$ and set $a=1-2t$, $A(t)=au+(1-|a|)v$. The endpoints are opposite and $\|A(t)\|^2=a^2+(1-|a|)^2\ge1/2$. For $\lambda=1/2$ one endpoint gives score at most zero for every $x$, so the stated supremum of infima is finite. For any continuous $g:X\to[0,1]$ and $R>0$, the intermediate value theorem gives $t$ with $g(RA(t))=t$. At $x=RA(t)$ the selected score is at least $R(1-\mu)/2$, unbounded for every $\mu<1$.

Lean proves `conjecture3_fails_in` for every infinite-dimensional real Hilbert space by selecting two distinct elements of a Hilbert basis. The definition `Conjecture3` uses maps from and into the unit interval and expresses finiteness of the suprema by boundedness above. Compactness gives a lower bound for each continuous score on the interval, justifying the real infimum. Finally, `conjecture3_counterexample` witnesses the failure of the universal statement in $\ell^2(\mathbb N,\mathbb R)$, proving infinite dimension from the linearly independent coordinate vectors.

## Other problems

**Problem 1.** Fix a nonzero continuous linear functional $T$ and let $V=\{x:T(x)=r\}$. Suppose $K=V\cap\{x:\|x\|\le R\}$ is weakly compact, $J$ is weakly lower semicontinuous on $K$, and some $a\in K$ satisfies $\|a\|<R$ and $J(a)<J(x)$ for every $x\in V$ with $\|x\|=R$. The closed sublevel sets $\{x\in K:J(x)\le J(y)\}$ for $y\in K$ have the finite intersection property. A common point minimizes $J$ on $K$. Its norm is strictly below $R$, so it is a local minimum on $V$. Lean proves this sufficient condition in `problem1` without using the growth hypothesis. In a reflexive Banach space the slice is weakly compact by the standard weak compactness theorem. For example $J(u)=\|u\|^{1/2}$ satisfies the growth bound and the criterion on a linear hyperplane for $R>0$.

**Problems 2–4.** For clarity, an elementary fixed-point argument independent of Brouwer is included first. Enclose $X$ in a simplex $\Delta$ and extend $f$ to $F=f\circ\pi_X$ by nearest-point projection. The projection exists by compactness, is unique by strict convexity of squared Euclidean distance, and is continuous by taking convergent subsequences and using uniqueness. In successive barycentric subdivisions label each vertex $z$ without $F(z)=z$ by an index $i$ where its barycentric coordinate exceeds that of $F(z)$. Such an index exists since both coordinate sums equal one. This label belongs to the face containing the vertex. If any vertex is fixed we are done.

For completeness, each subdivision has an odd number of fully labeled simplices. In dimension zero this is immediate. In dimension $n$ count incidences with facets having labels $0,\ldots,n-1$. Internal facets count twice. Boundary facets with those labels lie on the face opposite $n$ and contribute an odd number by induction. A simplex contributes one precisely when fully labeled, two when it has just the first $n$ labels, and zero otherwise. The meshes shrink to zero since barycenters of nested faces are at distance at most $n/(n+1)$ times the diameter. A converging subsequence of fully labeled simplices gives a limit with all barycentric coordinates at least their images, hence all equal. The resulting fixed point belongs to $X$. This proof uses finite counting and compactness only.

* **2.** The universal answer is **no** because the chapter permits a singleton. For its identity map the incidence set is empty or the whole fiber. Lean verifies this in `problem2_false`. On every nonsingleton convex domain, `problem2_iff_fixed_point` proves that the requested function exists exactly when $f$ has a fixed point. For a nonidentity map with a fixed point, take $d(x)=f(x)-x$ and $\alpha(x)=\sqrt{\|d(x)\|}$. In the incidence set the part over fixed points is closed and nonempty. Every other point satisfies $\alpha(x)\,\|y\|\ge1$, so the fixed-point part is also relatively open. A moving point $x$ supplies the solution $y=\alpha(x)d(x)/\|d(x)\|^2$. For the identity take $\alpha(x)=\operatorname{dist}(x,u)\operatorname{dist}(x,v)$ with $u\ne v$. Conversely, if $d$ never vanishes then replacing $y$ by $y+(\alpha(x)-\langle d(x),y\rangle)d(x)/\|d(x)\|^2$ retracts the connected product continuously onto the incidence set. Fixed-point existence for arbitrary compact convex domains uses the paper argument above.
* **3.** For nonidentity maps the preceding $\alpha$ has Lipschitz constant zero in $y$. For the identity take $\epsilon$ times distance in the $y$ variable from two distinct vectors, giving two disjoint copies of $X$. This also handles a singleton.
* **4.** Take the constant operator $J(\psi)=\mathbf1$. Its Lipschitz constant is zero and the equation at a fixed point is impossible. The solution set is empty, hence bounded. This uses the wording that does not require nonemptiness.

**Problem 5.** Yes. Declare $U$ open if every noncritical point of $U$ has an ordinary neighborhood contained in $U$. This finer topology is Hausdorff and isolates all critical points. Noncritical points retain their old neighborhoods. A local minimum there would have nonnegative one-sided derivatives along both $v$ and $-v$, forcing the linear derivative to vanish. Lean checks the topology and the chapter's one-sided Gâteaux convention in `problem5`.

**Problem 6.** On a $T_1$ domain the given cover makes every fiber discrete. Isolate a point by choosing one covering open set and deleting its possible second point in the fiber. Thus a sufficient condition is that each fiber be the union of at most two preconnected subsets. Lean verifies this in `problem6`. A separate sufficient condition, useful for open maps on Hausdorff domains, is the bound on fibers over a dense set of values. Three distinct preimages would have disjoint open neighborhoods whose open images intersect in a neighborhood containing a value from the dense set.

## Problem 7 · Proposed affirmative proof for review

This is a paper argument for every nonempty bounded open $\Omega\subset\mathbb R^n$, $n\ge3$. The absorption term is chosen so that every local minimum vanishes between infinitely many disjoint balls. A sign change or a small bump then yields a second point at the same energy. The argument has not been independently reviewed or formalized in full.

### A single nonlinearity for all parameters

Fix $1<q<(n+2)/(n-2)$. After translation, choose a closed ball $\overline B_{3R}(0)\subset\Omega$ and a second open ball $A$ compactly contained in $\Omega\setminus\overline B_{3R}(0)$. Take balls $B_j=B(c_j,r_j)$ with their doubled closed balls pairwise disjoint inside $B_{R/2}(0)$, for example $c_j=2^{-j-2}R e_1$, $r_j=2^{-j-8}R$ for $j\ge1$. Let
$$
\theta=\frac{1}{100+4n},\qquad
W_j=B(c_j,\delta_j r_j),\qquad W=\bigcup_j W_j,
\qquad b=\theta\mathbf1_W-\mathbf1_{\Omega\setminus W}.
$$
Choose $\delta_j=\eta 2^{-j}$ with $0<\eta<1/4$. The two smallness requirements below are independent of $\lambda$ and hold for all sufficiently small $\eta$. Define
$$
f(x,t)=\mathbf1_A(x)|t|^{q-1}t+b(x)\operatorname{sgn}(t)\sqrt{|t|}.
$$
This is Carathéodory and belongs to $A_q$. For every $\lambda>0$, testing $J=J_{\lambda f}$ on a nonzero smooth ray supported in $A$ proves unboundedness below, because $q+1>2$.

### Every norm-local minimum has a uniform bound after scaling

Write $I(u)=\int_A |u|^{q+1}$ and $B(u)=\int_\Omega b|u|^{3/2}$. For a norm-local minimum $u$, the first and second derivatives of $J(tu)$ at $t=1$ give
$$
\|u\|^2=\lambda(I(u)+B(u)),\qquad (q-1)I(u)\le\tfrac12 B(u).
$$
These use only scalar differentiation at positive $t$. Put $v=u/\lambda^2$ and $p=2n/(n-2)$. With Sobolev constant $S$ for $\|z\|_p\le S\|z\|$, we obtain
$$
\|v\|^2\le\left(1+\frac{1}{2(q-1)}\right) B(v)
\le\left(1+\frac{1}{2(q-1)}\right)\theta |W|^{1-3/(2p)} S^{3/2}\|v\|^{3/2}.
$$
Consequently $\|v\|$ is uniformly small as $\eta\downarrow0$, over **all** $\lambda>0$ and all such minima.

On $B_{3R}$ the Euler equation becomes
$$
-\Delta v=b(x)\operatorname{sgn}(v)\sqrt{|v|}.
$$
In $R<|x|<3R$ we have $\Delta(v^2)=2|\nabla v|^2+2|v|^{3/2}\ge0$ distributionally, by testing with $v$ times a smooth test function. The subharmonic mean-value estimate on balls of radius $R/4$ bounds the essential supremum of $v^2$ on $7R/4<|x|<9R/4$ by $C_{n,R}\|v\|_2^2$. The estimate follows also by convolution and passage to Lebesgue points. By the preceding bound and Hölder, choose $\eta$ so small that throughout this annulus
$$
|v|\le \theta^2 (3R/4)^4\quad\text{a.e.}
$$

### Compactly supported barriers

On $B_{2R}$ define the nonnegative function
$$
U(x)=\theta^2(|x|-R)_+^4+
\sum_j \theta^2 r_j^4\left(1-\frac{|x-c_j|^2}{r_j^2}\right)_+^4.
$$
The supports of the different summands are disjoint. The series converges in $H^1$ and in $C^2$ since the summands and their first two derivatives are bounded by constants times $r_j^4,r_j^3,r_j^2$ respectively. It satisfies
$$
-\Delta U\ \ge\ b(x)\sqrt U.
$$
Indeed on $B_j$ put $\rho=|x-c_j|/r_j$. The ratio of $-\Delta U$ to $\sqrt U$ is
$$
\theta\big(8n(1-\rho^2)-48\rho^2\big).
$$
For $\rho<1/4$ this is at least $\theta$, and throughout the ball it is bounded below by $-48\theta\ge-1$. On $R<|x|<2R$ the ratio is $-\theta(12+4(n-1)(|x|-R)/|x|)\ge-1$. Elsewhere the inequality follows by vanishing.

For either $w=v$ or $w=-v$, test the difference of the equation for $w$ and the supersolution inequality by $z=(w-U)_+$. The annulus bound makes $z$ vanish near $\partial B_{2R}$, so it belongs to $H^1_0(B_{2R})$. Outside $W$ the right-side difference is nonpositive on $\{z>0\}$. In $W$ use $\sqrt w-\sqrt U\le z/(2\sqrt U)$ on this same set. Thus, extending $z$ by zero,
$$
\|z\|^2\le\int Vz^2\le S^2\|V\|_{n/2}\|z\|^2,\qquad
V=\frac{\theta}{2\sqrt U}\ \text{on } W,\quad V=0\ \text{elsewhere}.
$$
On $W_j$, $V\le r_j^{-2}$, so $\int V^{n/2}\le |B(0,1)|\sum_j\delta_j^n$. Take $\eta$ small enough also that $S^2\|V\|_{n/2}<1$. This proves $|v|\le U$. In particular $u$ vanishes almost everywhere on every $2B_j\setminus B_j$.

### No point is isolated in its level

If a local minimum is nonzero on infinitely many $B_j$, flip its sign on one such ball at a time. This is a valid Sobolev modification by the vanishing annuli, using a smooth cutoff equal to one on $B_j$ and supported in $2B_j$. Energy is unchanged by evenness and the differences tend to zero in norm since the balls are disjoint.

Otherwise infinitely many $B_j$ carry zero restriction. Choose Dirichlet-unit smooth bumps $\phi_j$ supported in the corresponding $W_j$. Adding $t_j\phi_j$ with
$$
\sqrt{t_j}=\frac{4\lambda\theta}{3}\int |\phi_j|^{3/2}
$$
leaves energy unchanged by direct substitution. The right side tends to zero by Hölder and Sobolev, while each $t_j$ is positive.

Finally, if $u$ is not a norm-local minimum, every punctured norm ball about $u$ contains points of smaller energy. It also contains points of larger energy. For any small nonzero smooth $h$ supported in $R<|x|<2R$, convexity of $|t|^{3/2}$ there gives
$$
\tfrac12(J(u+h)+J(u-h))\ge J(u)+\tfrac12\|h\|^2.
$$
The punctured ball is path connected since the dimension is at least two. Continuity supplies another point on the same level inside this ball. Norm convergence of all the resulting sequences implies weak convergence and hence convergence in the topology $\tau_s$ from the chapter. This proves the claimed absence of isolated points for all levels.

## Index and formal scope

| Margin | Item | Coverage |
|---|---|---|
| 1207 | Conjecture 1 | Antiproximinality in an incomplete normed space. Unresolved here. |
| 1208 | Problem 1 | Weakly compact slice criterion proved in Lean. |
| 1209 | Problem 2 | Singleton refutation and nonsingleton equivalence proved in Lean. |
| 1210 | Problem 3 | Paper construction. |
| 1211 | Conjecture 2 | Refuted in Lean for the specified function class and topology. |
| 1212 | Problem 4 | Paper construction using the empty solution set. |
| 1213 | Conjecture 3 | Refuted in Lean for every infinite-dimensional real Hilbert space. |
| 1214–1215 | Problems 5–6 | Lean topology construction and sufficient condition. |
| 1216 | Problem 7 | Proposed paper proof for any nonempty bounded open domain, for review. |
| 1217 | Problem 8 | Negative paper argument with abstract geometric step checked. |

All Lean axiom checks report only `propext`, `Classical.choice` and `Quot.sound`.
