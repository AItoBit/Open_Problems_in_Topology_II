# Extending continuous real functions over products

Haruto Ohta and Kaori Yamazaki, *Open Problems in Topology II*, Chapter 5, pp. 35–45 (2007). The main targets below are on pp. 37–39. Numbers in parentheses are the book’s margin numbers.

**Questions 8, 9 and 10 have affirmative proofs in [Extensions.lean](Extensions.lean).** Question 10 uses a direct construction of a locally finite cozero refinement. This account makes no claim of historical priority.

## Statements and scope

Let $A=\prod_{n\in\mathbb N} A_n$ and $X=\prod_{n\in\mathbb N} X_n$ have the product topology, with $A_n\subseteq X_n$. For a real function on $A$, an extension means a continuous real function on $X$ agreeing at every point of $A$.

| Lean declaration in `TopologyII.Extensions` | Mathematical meaning |
| --- | --- |
| `productMap` | Coordinatewise inclusion when the arguments are subtype maps. The domain is the product of the subspaces, canonically homeomorphic to the corresponding subspace of the product. |
| `CStarEmbedded` | Each continuous real function bounded in absolute value by some constant extends. |
| `CEmbedded` | Every continuous real function extends. |
| `UOmegaEmbedded` | Every continuous real function on the domain has a continuous real majorant on the ambient space. |
| `question8` | If the $X_n$ are Tychonoff and each $A_n$ has at least two points, $C^*$-embedding implies $C$-embedding. Lean uses `T35Space` and `Nontrivial`. |
| `question9` | If all $A_n$ are nonempty, every finite initial product is $C$-embedded, and $A$ is $U^\omega$-embedded, then $A$ is $C$-embedded. The initial products use `Fin (m+1)`, covering coordinates $0$ through $m$. |
| `question10` | For finite products with the indicated normal-cover extension property, the full product inherits it under the hypotheses of Question 8. |

None of these proofs needs the chapter’s closedness assumption. Question 9 also needs no separation axiom. All three results therefore apply under the original hypotheses.

## Question 8 (119) · Bounding arbitrary functions using four bounded functions

Fix a continuous $f:A\to\mathbb R$. We construct a continuous majorant on $X$. Choose two points $z_i,o_i\in A_i$ and a continuous $e_i:A_i\to[0,1]$ taking values $0,1$ there. Complete regularity and the closedness of singletons give these functions. Write $T_n^b a$ for the point formed from the first $n$ coordinates of $a$ and the remaining coordinates of $b$.

For any continuous scalar function $g$, $g(T_n^b y)$ approaches $g(x)$ as $n\to\infty$ and $y\to x$ jointly. Indeed, a basic neighborhood of $x$ restricts only finitely many coordinates. This works in $A$ and in $X$ individually. The formal lemma is `cut_near`.

### A monotone sequence with small increments

Define $H_0=0$ and

$$
H_{n+1}(a)=\max\{H_n(a),\min\{H_n(a)+1,f(T_n^z a)\}\}.
$$

Each $H_n$ is continuous, $0\le H_n\le n$, and $\Delta_n=H_{n+1}-H_n$ lies in $[0,1]$. For every $r<f(a)$ eventually all the inputs $f(T_n^z a)$ exceed $r$. If the levels never exceeded $r$, they would then grow by one at every step. Thus some level exceeds $r$.

For $\epsilon>0$ choose $N$ so that $H_N(a)>f(a)-\epsilon/2$ and all inputs from stage $N$ onward are less than $f(a)+\epsilon/2$ throughout a neighborhood of $a$. Shrink this neighborhood to retain $H_N(y)>f(a)-\epsilon/2$. The recurrence gives $H_n(y)\le H_N(y)+\epsilon$ there for all $n\ge N$. This is `level_tail`.

### Recovering partial sums from bounded extensions

Use both weights $w_i=e_i$ and $w_i=1-e_i$. For either weight put

$$
S_n(a)=\sum_{k<n}\Delta_k(a)w_k(a_k),\qquad S(a)=\sup_n S_n(a).
$$

The local tail estimate for $H$ bounds all the tails of $S_n$ by the same $\epsilon$. Thus $S$ is finite and continuous. Take $b=z$ for the first weight and $b=o$ for the second. Since each increment uses only coordinates before its own index, truncating at $n$ preserves the first $n$ summands. All the later weights vanish, so $S(T_n^b a)=S_n(a)$.

Extend the two coordinates of $F(a)=(\sin(\pi S(a)/2),\cos(\pi S(a)/2))$ continuously to $X$ by the $C^*$ hypothesis. Denote the resulting map by $G$. On $X$ put

$$
D_n(x)=\|G(T_n^b x)-G(x)\|^2,\qquad
B(x)=\sup_n n\max(0,4D_n(x)-1).
$$

Near each $x$ all sufficiently late terms vanish by the joint convergence above. Consequently this supremum is locally the maximum of finitely many continuous nonnegative functions, so $B$ is continuous. Whenever $n>B(x)$ one has $D_n(x)<1/2$.

For $a\in A$ and $m>B(a)$, the remaining increase of $S_n(a)$ after $m$ is at most one. Otherwise, at the first increase past one, its size measured from $S_m(a)$ lies between one and two. The two unit-circle points would have squared distance at least two. Both have squared distance less than $1/2$ from $G(a)$, contradicting the triangle inequality. See `phase_gap` and `share_control`.

### Recovering the full extension

Write $B_0,B_1$ for the two bounds and choose $m=\lfloor B_0(a)+B_1(a)\rfloor+1$. The two partial sums add to $H_n$. Hence all later levels are at most $H_m(a)+2\le m+2$. Since they exceed every $r<f(a)$, the continuous function $B_0+B_1+3$ majorizes $f$.

Apply this construction to $|f|$ to get a majorant $M$. Set $d=1+|M|$. The bounded function $f/d$ on $A$ extends by assumption, and multiplication by $d$ on $X$ gives an extension of $f$. This final argument is `c_iff`.

The chapter also notes that the answer for every infinite index cardinal follows by grouping the factors into countably many nonempty blocks. Each block remains Tychonoff and its subproduct has at least two points. This regrouping is a mathematical corollary outside the Lean file.

## Question 9 (120) · Majorants control the convergence rate

Fix a point $z\in A$. For a nonnegative continuous $f$ let $f_n(a)=f(T_{n+1}^z a)$. Extend $f_n$ to $g_n$ on $X$ by extending its restriction to the first $n+1$ coordinates and composing with the projection. Fix $\epsilon>0$. The function

$$
p(a)=\sup_n n\max(0,2|f_n(a)-f(a)|/\epsilon-1)
$$

is continuous by the same local finite maximum argument. Let $B:X\to\mathbb R$ be a continuous majorant of $p$ on $A$. At every $a\in A$, $n>B(a)$ implies $|g_n(a)-f(a)|\le\epsilon$.

Define $w_n(x)=\max(0,\min(1,n-B(x),B(x)+4-n))$. For each $x$ these weights vanish locally for all large $n$. On $A$, a positive weight forces $n>B(a)$, and the index $\lfloor B(a)\rfloor+2$ has weight one. Thus $\sup_n w_n(x)\max(0,g_n(x))$ is continuous and approximates $f$ uniformly to within $\epsilon$ on $A$.

Take such approximants $u_n$ with errors $2^{-n}$. Clip each difference $u_{n+1}-u_n$ to $[-2^{1-n},2^{1-n}]$. Clipping leaves its values on $A$ unchanged. Adding the clipped differences to $u_0$ gives a uniformly convergent series on $X$ which telescopes to $f$ on $A$. Finally write a general function as $(f+|f|)-|f|$. This proves `question9`.

## Question 10 (121) · Affirmative for every infinite cardinal

[Theorem `question10`](Extensions.lean#L999) proves that the countable product is $P^\gamma$-embedded. The only use of $C^*$-embedding is to get the majorant property from Question 8. The more general [`p_finite_to_countable`](Extensions.lean#L892) starts directly with majorants.

### Cover convention

We use the [numerable formulation of a normal open cover](https://ncatlab.org/nlab/show/numerable%2Bopen%2Bcover). In `NormalCover`, a family $(U_i)$ has a locally finite cozero refinement given by continuous nonnegative weights $w_i$. At each point some weight is positive, and $\{w_i>0\}\subseteq U_i$. Dividing the weights by their positive locally finite sum gives a partition of unity. Conversely the positive sets of a subordinate locally finite partition give such a refinement. If closed supports are desired, first replace each weight by $\max(0,2w_i-\max_j w_j)$. Its closed support lies where $w_i$ is positive, and the new weights still cover.

This agrees with the chapter’s use of normality. Page 38 takes a uniformly locally finite cozero refinement of a normal cover, and page 39 uses normality of a σ-locally finite cozero cover. A cover coarser than a normal cover is normal. The proof only asks for trace refinement, so the weights themselves need not extend.

The predicate `PBound Γ` takes $\gamma=|\Gamma|$. Only the source index type must inject into $\Gamma$. The refining open cover on the ambient product may have any index type in the same universe. [`pBound_iff`](Extensions.lean#L979) proves that one can match labels by grouping the refining functions using a locally finite maximum. Empty members and repeated labels are allowed. Nonempty label types suffice because the subspaces in the question are nonempty.

### Proof

Let $U$ be the original normal cover and choose weights $w_i$ as above. Write $M(a)=\max_i w_i(a)>0$. For fixed base point $z$ let $T_n a$ retain the first $n+1$ coordinates of $a$ and fill the rest from $z$.

1. Shrink the cover to $2w_i>M$. For each $n$, pull this cover back to the finite initial product by filling the tail. Apply the finite $P^\gamma$ hypothesis and pull the refining weights back along the projection to get $v_{ni}$ on the ambient product. If $v_{ni}(a)>0$ on the subspace then $2w_i(T_n a)>M(T_n a)$. See [`initial_weights`](Extensions.lean#L863).
2. The function $d(b,a)=2\max_i |w_i(b)-w_i(a)|/M(b)$ is continuous by local finiteness. When $2w_i(b)>M(b)$ and $d(b,a)<1$, we have $a\in U_i$. This is [`Weights.gap`](Extensions.lean#L726).
3. The functions $p_n(a)=n\max(0,2d(T_n a,a)-1)$ vanish locally for all sufficiently large $n$. Indeed $T_n y\to a$ jointly as $n\to\infty$ and $y\to a$. By [`depth_bound`](Extensions.lean#L824), the continuous supremum of the $p_n$ has a continuous nonnegative majorant $B$ on the ambient product. If $n>B(a)$, then $d(T_n a,a)<1$, since otherwise $p_n(a)\ge n$.
4. Multiply each row by a continuous weight positive precisely when $B(x)<n<B(x)+3$. Take the maximum over $n$ at each label $i$. Near each $x$ only finitely many rows can contribute. Each row is locally finite, and at least one row has positive multiplier at $x$. Thus the resulting positive sets form a normal open cover. By steps 1–3 its trace refines $U$. The formal combination is [`window_merge`](Extensions.lean#L757).

The Lean proof uses the cozero formulation as its definition. The explanation relating it to normalized partitions above is mathematical context. No theorem about extending cozero families is assumed.

## Remaining questions

The entries below describe the extent of this work. Unresolved here does not assert that a question remains open in the literature.

| Question | Margin | Scope and remaining work |
| --- | --- | --- |
| 1 | 111 | Model-dependent. The chapter gives a negative case under $\mathfrak b=\mathfrak s=\mathfrak c$. Barman, Dow and Pichardo-Mendoza give a positive model by adding supercompact many random reals. No forcing proof here. |
| 2 | 112 | The Sorgenfrey plane question is unresolved here beyond the known antidiagonal case. |
| 3 | 113 | The Michael line times the irrationals, for arbitrary subspaces, is unresolved here. |
| 4–6 | 114–116 | The rectangle and paracompact M-space questions need a majorant in the two-factor setting. The infinite sequence of nontrivial coordinates in Question 8 cannot simply be omitted. |
| 7 | 117–118 | Both directions for stratifiable factors remain unresolved here. The file verifies the general identity $C=C^*+U^\omega$. |
| 8 | 119 | Affirmative, Lean checked. |
| 9 | 120 | Affirmative, Lean checked. |
| 10 | 121 | Affirmative in Lean via the majorant and finite-product cover hypotheses. |
| 11–12 | 122–123 | The testing classes for M-embedding and point-finite partition extension are unresolved here. |
| 13 | 124 | No internal characterization of spaces with the stated closed-set product property here. |
| 14–16 | 125–127 | The closed-image, countable union of locally compact closed pieces, and paracompact $\sigma$-space cases of $\pi$-embedding remain unresolved here. |
| 17–18 | 128–129 | The two implications to locally finite partition extension are unresolved here. |
| 19 | 130 | The passage from countable to uncountable locally finite partitions is unresolved here. |
| 20 | 131 | The authors give a counterexample under CH. No unconditional counterexample is established here. |

## Sources and checks

- H. Ohta and K. Yamazaki, “Extension problems of real-valued continuous functions,” Chapter 5 in E. Pearl, ed., *Open Problems in Topology II*, Elsevier, 2007, pp. 35–45. The supplied chapter is the source of the target statements and the reduction of Question 10.
- D. Barman, A. Dow and R. Pichardo-Mendoza, [Complete separation in the random and Cohen models](https://webpages.charlotte.edu/~adow/randCohen.pdf), *Topology and its Applications* **158** (2011), 1795–1801. See Section 3 for Question 1.
- [On C-embedded subspaces of the Sorgenfrey plane](https://www.polipapers.upv.es/index.php/AGT/article/view/3161), concerning Question 2 for subsets of the antidiagonal.
- H. Ohta and K. Yamazaki, [Extension of point-finite partitions of unity](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/191/3/88868/extension-of-point-finite-partitions-of-unity), *Fundamenta Mathematicae* **191** (2006), 187–199.

Lean 4.24.0 with Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` checked `lean Extensions.lean` with the Mathlib search path set. Each of the eight axiom reports at the end lists only `propext`, `Classical.choice`, and `Quot.sound`.
