# The fourth head of βℕ

I. Farah, *Open Problems in Topology II* (2007), pp. 135–142.

## What changed after publication

Alan Dow, [*A non-trivial copy of βℕ ∖ ℕ*](https://doi.org/10.1090/S0002-9939-2014-11985-X), *Proc. Amer. Math. Soc.* **142** (2014), 2907–2913, proves the existence theorem needed for Question 3. See [the author's paper](https://webpages.charlotte.edu/~adow/copyN.pdf), particularly Lemma 2.8 and Theorem 2.11. The construction gives a nowhere dense copy $K$ inside $\mathbb N^*$ for which no countable discrete $D\subseteq\beta\mathbb N$ has $K=\overline D\setminus D$.

Consequently Questions 1, 3 and 4 all have affirmative mathematical answers. The proof of the implication to Question 1 is given below. For Question 4, both of the countable locally compact spaces can be the discrete natural numbers.

[The Lean development](Remainders.lean) treats the existence of Dow's copy as an **explicit hypothesis** named `DowCopy`. The construction of the special filter and its embedding from Dow's paper have not been formalized. The reduction from this hypothesis to Questions 1 and 3 is checked. No axiom asserting this hypothesis is declared.

## The extension obstruction

Use Mathlib's ultrafilter model for $\beta\mathbb N$ and the subspace of nonprincipal ultrafilters for $\mathbb N^*$. A trivial map in Question 1 is the restriction of the extension of a sequence taking values anywhere in $\beta\mathbb N$.

1. Every countable set of free ultrafilters misses a nonempty open subset of any given nonempty open subset of $\mathbb N^*$. Start with an infinite set defining a basic open set inside the given one. Split it into two infinite pieces, retaining one missed by the first ultrafilter. Repeat for each ultrafilter. An infinite diagonal pseudointersection of the resulting decreasing sets belongs to none of the ultrafilters. Its basic open set is nonempty. This proves `thin` and `avoid_countable`.
2. Suppose $F:\beta\mathbb N\to\beta\mathbb N$ is continuous and injective on the remainder. Put $K=F[\mathbb N^*]$, $S=F[\mathbb N]$ and $D=S\setminus K$. Each fibre over a point of $D$ is open, since it consists entirely of principal ultrafilters. Its complement has compact image, so that point is isolated in the range of $F$. Thus $D$ is countable discrete and $\overline D\setminus D\subseteq K$.
3. Given open $O$ meeting $K$, write $g$ for the restriction of $F$ to the remainder. Inside $g^{-1}(O)$ choose a nonempty relatively open $V$ missing the countable set $g^{-1}(S)$ by step 1. Then $O\setminus g[\mathbb N^*\setminus V]$ is open and meets $K$ by injectivity. Its preimage under $F$ meets the dense principal ultrafilters, so it meets $S$. No such point of $S$ can be in $K$, by the choice of $V$. This gives $K\subseteq\overline D$. The equality is `discrete_remainder_of_extension`.
4. Applying this to a parametrization of Dow's copy gives a contradiction to triviality. This is `nontrivialMap_of_dowCopy`. The theorem `nontrivialCopy_of_dowCopy` checks the passage from Dow's ambient-space obstruction to the relative closure required in the chapter.

## Further checks and remaining questions

| Question | Margin | Result |
| --- | --- | --- |
| 1 | 346 | Yes by Dow and the checked reduction above. |
| 2 | 347 | Pending. A surjection onto a nonseparable target cannot extend continuously into that target on all of βℕ. This leaves general surjections onto nonseparable extremally disconnected spaces undecided here. |
| 3 | 348 | Yes by Dow. The implication from the stronger ambient statement is checked. |
| 4 | 349 | Yes by Question 1 using the same domain and codomain. The general theory of remainders is outside this formalization. |
| 5 | 350 | Pending. The injection in Question 1 supplies no constant finite multiplicity surjection of the kind requested. |
| 6 | 351 | Partial. For a nonempty zero set any proposed Hausdorff target is compact, and it must be nonseparable by `nonseparable_of_no_image`. The extremal disconnectedness condition remains to be exploited. |
| 7 | 352 | Partial. The rectangle Stone space is nonseparable. No surjection onto it can extend into the target itself. The existence of an arbitrary continuous surjection remains undecided here. |

For a nonempty compact Hausdorff space, `extending_iff_separable` proves that separability is equivalent to admitting a surjection from $\mathbb N^*$ that extends over $\beta\mathbb N$ with values in that same target. Repeat each entry of a dense sequence infinitely often and extend the sequence by compactness. Each repeated value occurs at a free ultrafilter on its infinite fibre. The image of the remainder is compact and contains the dense sequence. The converse follows by density of the principal ultrafilters.

For Question 7 the file uses the concrete Stone model obtained by taking the closure of the rectangle-membership vectors of all sequences in $\mathbb N^\mathbb N$. To identify the model, finite Boolean combinations of the coordinate tests form the rectangle algebra on the dense evaluation vectors. Equality there is equality on the closure by continuity. Conversely each clopen of the closure is a finite union of basic cylinders by compactness. This Stone identification is an explanatory argument outside Lean. The file verifies directly in this model that the singleton rectangle tests separate an uncountable disjoint family of nonempty open sets. In particular `rectangle_no_extending` concerns only target-valued extensions.

Lean 4.24.0, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Running `lean Remainders.lean` with that Mathlib on the search path checks the file. The printed dependencies of all principal theorems are `propext`, `Classical.choice`, and `Quot.sound`.
