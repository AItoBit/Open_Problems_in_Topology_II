import Mathlib.Topology.Sequences
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Order.Zorn

/-!
# The Scarborough–Stone problem

Chapter 29 of Open Problems in Topology II, J. E. Vaughan.
The Hausdorff counterexample uses a maximal almost-disjoint system
of sequences on a type of trees. Compare Nyikos and Vaughan (1992).
-/

open Filter Topology Set

namespace TopologyII.Scarborough

universe u

/-- Countable compactness, in the countable open cover formulation. -/
def CC (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ x, ∃ n, x ∈ U n) →
    ∃ m : ℕ, ∀ x, ∃ n ≤ m, x ∈ U n

/-- A free ultrafilter contains every tail of the naturals. -/
abbrev Free := {r : Ultrafilter ℕ // (r : Filter ℕ) ≤ atTop}

def RCompact (r : Free) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ s : ℕ → X, ∃ x, Tendsto s (r.val : Filter ℕ) (𝓝 x)

variable {X : Type*} [TopologicalSpace X]

theorem cc_iff_cluster :
    CC X ↔ ∀ s : ℕ → X, ∃ x, MapClusterPt x atTop s := by
  constructor
  · intro h s
    by_contra hn
    let U (n : ℕ) := (closure (s '' Ici n))ᶜ
    have hc (x : X) : ∃ n, x ∈ U n := by
      by_contra hb
      refine hn ⟨x, mapClusterPt_iff_frequently.mpr fun V hv => frequently_atTop.mpr ?_⟩
      intro n
      have hx : x ∈ closure (s '' Ici n) := by
        by_contra ha
        exact hb ⟨n, ha⟩
      obtain ⟨y, hy, m, hm, rfl⟩ := mem_closure_iff_nhds.mp hx V hv
      exact ⟨m, hm, hy⟩
    obtain ⟨m, hm⟩ := h U (fun _ => isClosed_closure.isOpen_compl) hc
    obtain ⟨n, hn', hs⟩ := hm (s m)
    exact hs (subset_closure ⟨m, hn', rfl⟩)
  · intro h U ho hu
    by_contra hb
    push_neg at hb
    choose s hs using hb
    obtain ⟨x, hx⟩ := h s
    obtain ⟨n, hn⟩ := hu x
    obtain ⟨m, hm, hmn⟩ := frequently_atTop.mp
      (mapClusterPt_iff_frequently.mp hx _ ((ho n).mem_nhds hn)) n
    exact hs m n hm hmn

theorem cc_iff_free :
    CC X ↔ ∀ s : ℕ → X, ∃ r : Free, ∃ x, Tendsto s (r.val : Filter ℕ) (𝓝 x) := by
  rw [cc_iff_cluster]
  constructor
  · intro h s
    obtain ⟨x, hx⟩ := h s
    obtain ⟨r, hr, h'⟩ := mapClusterPt_iff_ultrafilter.mp hx
    exact ⟨⟨r, hr⟩, x, h'⟩
  · intro h s
    obtain ⟨r, x, ht⟩ := h s
    exact ⟨x, mapClusterPt_iff_ultrafilter.mpr ⟨r.val, r.property, ht⟩⟩

section Products
variable {ι : Type*} (Y : ι → Type*) [∀ i, TopologicalSpace (Y i)]

theorem rCompact_product (r : Free) (h : ∀ i, RCompact r (Y i)) :
    RCompact r (∀ i, Y i) := by
  intro s
  choose x hx using fun i => h i (fun n => s n i)
  exact ⟨x, tendsto_pi_nhds.mpr hx⟩

theorem cc_product (r : Free) (h : ∀ i, RCompact r (Y i)) : CC (∀ i, Y i) :=
  cc_iff_free.mpr fun s => ⟨r, rCompact_product Y r h s⟩

/-- Vaughan, Lemma 2.1. Every candidate ultrafilter is blocked somewhere. -/
theorem ss_family_iff :
    ¬ CC (∀ i, Y i) ↔ ∃ s : ∀ i, ℕ → Y i, ∀ r : Free,
      ∃ i, ¬ ∃ x, Tendsto (s i) (r.val : Filter ℕ) (𝓝 x) := by
  rw [cc_iff_free]
  constructor
  · intro hn
    obtain ⟨s, hs⟩ := not_forall.mp hn
    refine ⟨fun i n => s n i, fun r => ?_⟩
    by_contra hb
    have h (i : ι) : ∃ x, Tendsto (fun n => s n i) (r.val : Filter ℕ) (𝓝 x) := by
      by_contra h'
      exact hb ⟨i, h'⟩
    choose x hx using h
    exact hs ⟨r, x, tendsto_pi_nhds.mpr hx⟩
  · rintro ⟨s, hs⟩ h
    obtain ⟨r, x, hx⟩ := h (fun n i => s i n)
    obtain ⟨i, hi⟩ := hs r
    exact hi ⟨x i, tendsto_pi_nhds.mp hx i⟩

end Products

theorem diagonal_failure (Y : Free → Type*) [∀ r, TopologicalSpace (Y r)]
    (h : ∀ r, ¬ RCompact r (Y r)) : ¬ CC (∀ r, Y r) := by
  choose s hs using fun r => not_forall.mp (h r)
  exact (ss_family_iff Y).mpr ⟨s, fun r => ⟨r, hs r⟩⟩

/-- One canonical power detects productivity of all powers. -/
theorem powers_iff :
    CC ((ℕ → X) → X) ↔ ∃ r : Free, RCompact r X := by
  constructor
  · intro h
    obtain ⟨r, x, hx⟩ := cc_iff_free.mp h (fun n s => s n)
    exact ⟨r, fun s => ⟨x s, tendsto_pi_nhds.mp hx s⟩⟩
  · rintro ⟨r, hr⟩
    exact cc_product (fun _ => X) r fun _ => hr

/-- All products in a class of spaces are countably compact precisely
when one fixed free ultrafilter works uniformly throughout the class.
For the necessity, index sets of the size of the free ultrafilters suffice. -/
theorem productive_iff (P : ∀ (T : Type u), TopologicalSpace T → Prop) :
    (∀ (ι : Type) (Y : ι → Type u) [t : ∀ i, TopologicalSpace (Y i)],
      (∀ i, P (Y i) (t i)) → CC (∀ i, Y i)) ↔
    ∃ r : Free, ∀ (T : Type u) [t : TopologicalSpace T], P T t → RCompact r T := by
  constructor
  · intro h
    by_contra hb
    have hex (r : Free) :
        ∃ (T : Type u) (t : TopologicalSpace T), P T t ∧ ¬ @RCompact r T t := by
      by_contra hn
      apply hb
      refine ⟨r, fun T t hp => ?_⟩
      by_contra h'
      exact hn ⟨T, t, hp, h'⟩
    choose Y t hp hn using hex
    exact diagonal_failure Y hn (h Free Y hp)
  · rintro ⟨r, hr⟩ ι Y t hp
    exact cc_product Y r fun i => hr (Y i) (hp i)

def TychonoffFactors (T : Type u) (t : TopologicalSpace T) : Prop :=
  CompletelyRegularSpace T ∧ T2Space T ∧ SeqCompactSpace T

def GroupFactors (T : Type u) (t : TopologicalSpace T) : Prop :=
  T2Space T ∧ SeqCompactSpace T ∧ ∃ _ : Group T, IsTopologicalGroup T

theorem tychonoff_criterion :
    (∀ (ι : Type) (Y : ι → Type u) [t : ∀ i, TopologicalSpace (Y i)],
      (∀ i, TychonoffFactors (Y i) (t i)) → CC (∀ i, Y i)) ↔
    ∃ r : Free, ∀ (T : Type u) [t : TopologicalSpace T],
      TychonoffFactors T t → RCompact r T :=
  productive_iff TychonoffFactors

theorem group_criterion :
    (∀ (ι : Type) (Y : ι → Type u) [t : ∀ i, TopologicalSpace (Y i)],
      (∀ i, GroupFactors (Y i) (t i)) → CC (∀ i, Y i)) ↔
    ∃ r : Free, ∀ (T : Type u) [t : TopologicalSpace T],
      GroupFactors T t → RCompact r T :=
  productive_iff GroupFactors

/-- An ample supply of names for potential limits. -/
inductive Point where
  | leaf : ℕ → Point
  | node : (ℕ → Point) → Point

open Point

def row : Point → Set Point
  | leaf _ => ∅
  | node f => range f

theorem row_countable (x : Point) : (row x).Countable := by
  cases x with
  | leaf _ => exact countable_empty
  | node f => exact countable_range f

/-- The weak-base topology. For an open set to contain a node it must
contain all but finitely many distinct members of its row. -/
instance : TopologicalSpace Point where
  IsOpen U := ∀ x ∈ U, (row x \ U).Finite
  isOpen_univ := fun _ _ => by simp
  isOpen_inter := by
    intro U V hu hv x hx
    apply ((hu x hx.1).union (hv x hx.2)).subset
    rintro y ⟨hy, hn⟩
    by_cases h : y ∈ U
    · exact Or.inr ⟨hy, fun h' => hn ⟨h, h'⟩⟩
    · exact Or.inl ⟨hy, h⟩
  isOpen_sUnion := by
    intro S h x hx
    obtain ⟨U, hu, hx'⟩ := mem_sUnion.mp hx
    exact (h U hu x hx').subset fun _ hy => ⟨hy.1, fun h' => hy.2 (mem_sUnion_of_mem h' hu)⟩

def Stable (M : Set Point) : Prop := ∀ x ∈ M, row x ⊆ M

def AlmostDisjoint (M : Set Point) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, x ≠ y → (row x ∩ row y).Finite

/-- Closure under the row operation preserves countability. -/
theorem stable_hull {M S : Set Point} (hm : Stable M) (hs : S ⊆ M)
    (hc : S.Countable) : ∃ D : Set Point, S ⊆ D ∧ D ⊆ M ∧ D.Countable ∧ Stable D := by
  let C : ℕ → Set Point := Nat.rec S fun _ T => T ∪ ⋃ x ∈ T, row x
  have hc' (n) : (C n).Countable ∧ C n ⊆ M := by
    induction n with
    | zero => exact ⟨hc, hs⟩
    | succ n ih =>
      refine ⟨ih.1.union (ih.1.biUnion (fun x _ => row_countable x)), union_subset ih.2 ?_⟩
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
      exact hm _ (ih.2 hy) hxy
  refine ⟨⋃ n, C n, subset_iUnion C 0, iUnion_subset fun n => (hc' n).2,
    countable_iUnion fun n => (hc' n).1, ?_⟩
  intro x hx y hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨n+1, Or.inr (mem_iUnion₂.mpr ⟨x, hn, hy⟩)⟩

/-- The invariant allows a vertex that has not been assigned a color to
lose only finitely many of its children to that color. -/
def Paint (D U V : Set Point) : Prop :=
  Disjoint U V ∧ U ⊆ D ∧ V ⊆ D ∧
  (∀ z ∈ D, z ∉ U → (row z ∩ U).Finite) ∧
  (∀ z ∈ D, z ∉ V → (row z ∩ V).Finite)

theorem Paint.swap {D U V : Set Point} (p : Paint D U V) : Paint D V U :=
  ⟨p.1.symm, p.2.2.1, p.2.1, p.2.2.2.2, p.2.2.2.1⟩

theorem color_one {D U V : Set Point} (h : Stable D) (ha : AlmostDisjoint D)
    (p : Paint D U V) {x : Point} (hx : x ∈ D) (hv : x ∉ V) :
    ∃ U', Paint D U' V ∧ U ⊆ U' ∧ x ∈ U' ∧ (row x \ U').Finite := by
  let U' := U ∪ insert x (row x \ V)
  have he : x ∈ U' := Or.inr (Or.inl rfl)
  refine ⟨U', ⟨?_, ?_, p.2.2.1, ?_, p.2.2.2.2⟩, subset_union_left, he, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro y (hy | heq | hy) hyv
    · exact Set.disjoint_left.mp p.1 hy hyv
    · exact hv (heq ▸ hyv)
    · exact hy.2 hyv
  · rintro y (hy | heq | hy)
    · exact p.2.1 hy
    · exact heq.symm ▸ hx
    · exact h x hx hy.1
  · intro z hz hn
    have hne : z ≠ x := fun heq => hn (heq.symm ▸ he)
    have hz' := p.2.2.2.1 z hz (fun hy => hn (Or.inl hy))
    apply (hz'.union ((ha z hz x hx hne).insert x)).subset
    rintro y ⟨hy, h' | heq | h'⟩
    · exact Or.inl ⟨hy, h'⟩
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr ⟨hy, h'.1⟩)
  · apply (p.2.2.2.2 x hx hv).subset
    rintro y ⟨hy, hn⟩
    refine ⟨hy, ?_⟩
    by_contra h'
    exact hn (Or.inr (Or.inr ⟨hy, h'⟩))

theorem split_open {M A B : Set Point} (hm : Stable M) (ha : AlmostDisjoint M)
    (hA : A ⊆ M) (hB : B ⊆ M) (hc : (A ∪ B).Countable) (hne : (A ∪ B).Nonempty)
    (hd : Disjoint A B) (hf : ∀ z ∈ M, (row z ∩ (A ∪ B)).Finite) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ A ⊆ U ∧ B ⊆ V ∧ U ⊆ M ∧ V ⊆ M := by
  obtain ⟨D, hs, hdm, hdc, hds⟩ := stable_hull hm (union_subset hA hB) hc
  obtain ⟨f, he⟩ := hdc.exists_eq_range (hne.mono hs)
  have hfd (n) : f n ∈ D := he.symm ▸ mem_range_self n
  have had : AlmostDisjoint D := fun x hx y hy => ha x (hdm hx) y (hdm hy)
  let Stage := {p : Set Point × Set Point // Paint D p.1 p.2}
  let R (p : Stage) := p.val.1
  let L (p : Stage) := p.val.2
  have advance (n : ℕ) (p : Stage) :
      ∃ q : Stage, R p ⊆ R q ∧ L p ⊆ L q ∧
        ((f n ∈ R q ∧ (row (f n) \ R q).Finite) ∨
         (f n ∈ L q ∧ (row (f n) \ L q).Finite)) := by
    by_cases h : f n ∈ L p
    · obtain ⟨V, hv, hl, hmem, hfin⟩ := color_one hds had p.property.swap (hfd n)
        (fun h' => Set.disjoint_left.mp p.property.1 h' h)
      exact ⟨⟨(R p, V), hv.swap⟩, Subset.rfl, hl, Or.inr ⟨hmem, hfin⟩⟩
    · obtain ⟨U, hu, hr, hmem, hfin⟩ := color_one hds had p.property (hfd n) h
      exact ⟨⟨(U, L p), hu⟩, hr, Subset.rfl, Or.inl ⟨hmem, hfin⟩⟩
  choose step hR hL hstep using advance
  let p₀ : Stage := ⟨(A, B), hd, subset_union_left.trans hs, subset_union_right.trans hs,
    fun z hz _ => (hf z (hdm hz)).subset fun _ hy => ⟨hy.1, Or.inl hy.2⟩,
    fun z hz _ => (hf z (hdm hz)).subset fun _ hy => ⟨hy.1, Or.inr hy.2⟩⟩
  let d : ℕ → Stage := Nat.rec p₀ step
  let U := ⋃ n, R (d n)
  let V := ⋃ n, L (d n)
  have mr : Monotone (fun n => R (d n)) := monotone_nat_of_le_succ (fun n => hR n (d n))
  have ml : Monotone (fun n => L (d n)) := monotone_nat_of_le_succ (fun n => hL n (d n))
  have ud : U ⊆ D := iUnion_subset fun n => (d n).property.2.1
  have vd : V ⊆ D := iUnion_subset fun n => (d n).property.2.2.1
  have dis : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x h1 h2
    obtain ⟨m, hm'⟩ := mem_iUnion.mp h1
    obtain ⟨n, hn'⟩ := mem_iUnion.mp h2
    exact Set.disjoint_left.mp (d (max m n)).property.1 (mr (le_max_left m n) hm')
      (ml (le_max_right m n) hn')
  refine ⟨U, V, ?_, ?_, dis, subset_iUnion (fun n => R (d n)) 0,
    subset_iUnion (fun n => L (d n)) 0, ud.trans hdm, vd.trans hdm⟩
  · intro x hx
    obtain ⟨n, rfl⟩ := (show x ∈ range f from he ▸ ud hx)
    rcases hstep n (d n) with h | h
    · exact h.2.subset fun _ hy => ⟨hy.1, fun h' => hy.2 (mem_iUnion.mpr ⟨n+1, h'⟩)⟩
    · exact False.elim (Set.disjoint_left.mp dis hx (mem_iUnion.mpr ⟨n+1, h.1⟩))
  · intro x hx
    obtain ⟨n, rfl⟩ := (show x ∈ range f from he ▸ vd hx)
    rcases hstep n (d n) with h | h
    · exact False.elim (Set.disjoint_left.mp dis (mem_iUnion.mpr ⟨n+1, h.1⟩) hx)
    · exact h.2.subset fun _ hy => ⟨hy.1, fun h' => hy.2 (mem_iUnion.mpr ⟨n+1, h'⟩)⟩

theorem hausdorff {M : Set Point} (hm : Stable M) (ha : AlmostDisjoint M) :
    T2Space M := by
  constructor
  intro x y he
  have hd : Disjoint ({x.val} : Set Point) {y.val} :=
    Set.disjoint_left.mpr fun _ h h' => he (Subtype.ext (Eq.trans (Eq.symm h) h'))
  have hf := (finite_singleton x.val).union (finite_singleton y.val)
  obtain ⟨U, V, hu, hv, hd', hx, hy, _⟩ := split_open hm ha (singleton_subset_iff.mpr x.property)
    (singleton_subset_iff.mpr y.property) hf.countable ⟨_, Or.inl (mem_singleton x.val)⟩ hd
    (fun _ _ => hf.subset inter_subset_right)
  exact ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V, hu.preimage continuous_subtype_val,
    hv.preimage continuous_subtype_val, hx (mem_singleton _), hy (mem_singleton _),
    Set.disjoint_left.mpr fun _ h h' => Set.disjoint_left.mp hd' h h'⟩

def Good (r : Free) (x : Point) : Prop :=
  ∃ U : Set Point, IsOpen U ∧ x ∈ U ∧ leaf ⁻¹' U ∉ r.val

def Admissible (r : Free) (M : Set Point) : Prop :=
  Stable M ∧ AlmostDisjoint M ∧ ∀ x ∈ M, Good r x

theorem maximal_system (r : Free) :
    ∃ M : Set Point, range leaf ⊆ M ∧ Maximal (Admissible r) M := by
  have h0 : Admissible r (range leaf) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact empty_subset _
    · rintro _ ⟨n, rfl⟩ y _ _
      exact finite_empty.subset inter_subset_left
    · rintro _ ⟨n, rfl⟩
      refine ⟨{leaf n}, ?_, mem_singleton _, ?_⟩
      · intro x hx
        rw [mem_singleton_iff] at hx
        subst x
        simp [row]
      · intro hh
        have hm : Ici (n+1) ∈ (r.val : Filter ℕ) := r.property (Ici_mem_atTop _)
        obtain ⟨m, hm', hmn⟩ := Filter.nonempty_of_mem
          (inter_mem hm (show leaf ⁻¹' {leaf n} ∈ (r.val : Filter ℕ) from hh))
        have he : leaf m = leaf n := hmn
        exact Nat.not_succ_le_self n (Point.leaf.inj he ▸ hm')
  apply zorn_subset_nonempty {M | Admissible r M} _ (range leaf) h0
  intro c hc hch _
  refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun _ h => subset_sUnion_of_mem h⟩
  · intro x hx
    obtain ⟨S, hs, hx'⟩ := mem_sUnion.mp hx
    exact ((show Admissible r S from hc hs).1 _ hx').trans (subset_sUnion_of_mem hs)
  · intro x hx y hy hne
    obtain ⟨S, hs, hx'⟩ := mem_sUnion.mp hx
    obtain ⟨T, ht, hy'⟩ := mem_sUnion.mp hy
    rcases hch.total hs ht with h | h
    · exact (show Admissible r T from hc ht).2.1 _ (h hx') _ hy' hne
    · exact (show Admissible r S from hc hs).2.1 _ hx' _ (h hy') hne
  · intro x hx
    obtain ⟨S, hs, hx'⟩ := mem_sUnion.mp hx
    exact (show Admissible r S from hc hs).2.2 x hx'

theorem add_node {r : Free} {M : Set Point} (h : Maximal (Admissible r) M)
    {f : ℕ → Point} (hi : Function.Injective f) (hs : range f ⊆ M)
    (hf : ∀ z ∈ M, (row z ∩ range f).Finite)
    {U : Set Point} (ho : IsOpen U) (hu : range f ⊆ U) (hn : leaf ⁻¹' U ∉ r.val) :
    False := by
  have hg : Good r (node f) := by
    refine ⟨insert (node f) U, ?_, Or.inl rfl, ?_⟩
    · rintro x (he | hx)
      · subst x
        exact finite_empty.subset fun y hy => False.elim (hy.2 (Or.inr (hu hy.1)))
      · exact (ho _ hx).subset fun _ hy => ⟨hy.1, fun h' => hy.2 (Or.inr h')⟩
    · intro he
      apply hn
      refine mem_of_superset (show leaf ⁻¹' insert (node f) U ∈ (r.val : Filter ℕ) from he) ?_
      rintro n (heq | h')
      · cases heq
      · exact h'
  have he : Admissible r (insert (node f) M) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ (rfl | hx)
      · exact hs.trans (subset_insert _ _)
      · exact (h.1.1 _ hx).trans (subset_insert _ _)
    · rintro x (rfl | hx) y (rfl | hy) hne
      · exact False.elim (hne rfl)
      · rw [inter_comm]
        exact hf _ hy
      · exact hf _ hx
      · exact h.1.2.1 _ hx _ hy hne
    · rintro _ (rfl | hx)
      · exact hg
      · exact h.1.2.2 _ hx
  have hx : node f ∈ M := h.2 he (subset_insert _ _) (mem_insert _ _)
  have hfin : (range f ∩ range f).Finite := hf _ hx
  rw [inter_self] at hfin
  exact infinite_range_of_injective hi hfin

/-- Maximality forces each infinite subset to meet a row infinitely.
If it missed every row modulo finite sets, split it into two infinite
parts, extend to disjoint open sets, then add a node on the side the
ultrafilter does not see. -/
theorem hits_row {r : Free} {M : Set Point} (h : Maximal (Admissible r) M)
    {S : Set Point} (hi : S.Infinite) (hs : S ⊆ M) :
    ∃ x ∈ M, (row x ∩ S).Infinite := by
  by_contra hb
  have hf (x) (hx : x ∈ M) : (row x ∩ S).Finite := by
    by_contra h'
    exact hb ⟨x, hx, h'⟩
  let f (n : ℕ) := (hi.natEmbedding S n).val
  have fi : Function.Injective f := fun _ _ he =>
    (hi.natEmbedding S).injective (Subtype.ext he)
  let a (n : ℕ) := f (2*n)
  let b (n : ℕ) := f (2*n+1)
  have ai : Function.Injective a := fun i j he => by
    have := fi (show f (2*i) = f (2*j) from he)
    omega
  have bi : Function.Injective b := fun i j he => by
    have := fi (show f (2*i+1) = f (2*j+1) from he)
    omega
  have hd : Disjoint (range a) (range b) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ ⟨j, he⟩
    have := fi (show f (2*j+1) = f (2*i) from he)
    omega
  have ha : range a ⊆ S := by
    rintro _ ⟨n, rfl⟩
    exact (hi.natEmbedding S (2*n)).property
  have hc : range b ⊆ S := by
    rintro _ ⟨n, rfl⟩
    exact (hi.natEmbedding S (2*n+1)).property
  obtain ⟨U, V, hu, hv, hd', hau, hbv, _⟩ := split_open h.1.1 h.1.2.1
    (ha.trans hs) (hc.trans hs) ((countable_range a).union (countable_range b))
    ⟨a 0, Or.inl (mem_range_self 0)⟩ hd
    (fun z hz => (hf z hz).subset (inter_subset_inter Subset.rfl (union_subset ha hc)))
  by_cases hn : leaf ⁻¹' U ∈ (r.val : Filter ℕ)
  · apply add_node h bi (hc.trans hs)
      (fun z hz => (hf z hz).subset (inter_subset_inter Subset.rfl hc)) hv hbv
    intro hn'
    obtain ⟨n, h1, h2⟩ := Filter.nonempty_of_mem (inter_mem hn hn')
    exact Set.disjoint_left.mp hd' h1 h2
  · exact add_node h ai (ha.trans hs)
      (fun z hz => (hf z hz).subset (inter_subset_inter Subset.rfl ha)) hu hau hn

theorem sequential {r : Free} {M : Set Point} (h : Maximal (Admissible r) M) :
    SeqCompactSpace M := by
  constructor
  intro s _
  let f (n : ℕ) := (s n).val
  by_cases hc : ∃ a : Point, ∃ᶠ n in atTop, f n = a
  · obtain ⟨a, ha⟩ := hc
    obtain ⟨φ, hφ, h'⟩ := extraction_of_frequently_atTop ha
    refine ⟨s (φ 0), mem_univ _, φ, hφ, ?_⟩
    have he : s ∘ φ = fun _ => s (φ 0) := funext fun n =>
      Subtype.ext ((h' n).trans (h' 0).symm)
    rw [he]
    exact tendsto_const_nhds
  have avoid {T : Set Point} (ht : T.Finite) : ∀ᶠ n in atTop, f n ∉ T := by
    induction T, ht using Set.Finite.induction_on with
    | empty => exact Eventually.of_forall fun _ => notMem_empty _
    | @insert x T _ _ ih =>
      have he : ∀ᶠ n in atTop, f n ≠ x := by
        by_contra hb
        exact hc ⟨x, hb⟩
      exact (he.and ih).mono fun _ hn h' => h'.elim hn.1 hn.2
  have hi : (range f).Infinite := by
    intro ht
    obtain ⟨n, hn⟩ := (avoid ht).exists
    exact hn (mem_range_self n)
  have hs : range f ⊆ M := by
    rintro _ ⟨n, rfl⟩
    exact (s n).property
  obtain ⟨x, hx, hi'⟩ := hits_row h hi hs
  have hf : ∃ᶠ n in atTop, f n ∈ row x := by
    intro hn
    obtain ⟨N, hN⟩ := eventually_atTop.mp hn
    apply hi'
    apply ((finite_Iio N).image f).subset
    rintro _ ⟨hy, n, rfl⟩
    exact ⟨n, lt_of_not_ge (fun hle => hN n hle hy), rfl⟩
  obtain ⟨φ, hφ, h'⟩ := extraction_of_frequently_atTop hf
  refine ⟨⟨x, hx⟩, mem_univ _, φ, hφ, tendsto_subtype_rng.mpr ?_⟩
  apply tendsto_nhds.mpr
  intro U hu hxu
  exact (hφ.tendsto_atTop.eventually (avoid (hu x hxu))).mono fun n hn =>
    by_contra fun hno => hn ⟨h' n, hno⟩

/-- For each free ultrafilter there is a sequentially compact Hausdorff
space in which the leaf sequence has no limit along that ultrafilter. -/
theorem one_factor (r : Free) :
    ∃ M : Set Point, T2Space M ∧ SeqCompactSpace M ∧ ¬ RCompact r M := by
  obtain ⟨M, hm, h⟩ := maximal_system r
  refine ⟨M, hausdorff h.1.1 h.1.2.1, sequential h, ?_⟩
  intro hr
  obtain ⟨x, hx⟩ := hr (fun n => ⟨leaf n, hm (mem_range_self n)⟩)
  obtain ⟨U, hu, hx', hn⟩ := h.1.2.2 _ x.property
  exact hn ((tendsto_subtype_rng.mp hx) (hu.mem_nhds hx'))

/-- Problem 1.1, margin 517. A ZFC Hausdorff counterexample.
No regularity or group structure is asserted. -/
theorem hausdorff_counterexample :
    ∃ M : Free → Set Point, (∀ r, T2Space (M r)) ∧ (∀ r, SeqCompactSpace (M r)) ∧
      ¬ CC (∀ r, ↥(M r)) := by
  choose M hT hS hR using one_factor
  exact ⟨M, hT, hS, diagonal_failure (fun r => ↥(M r)) hR⟩

#print axioms tychonoff_criterion
#print axioms group_criterion
#print axioms cc_iff_free
#print axioms cc_product
#print axioms ss_family_iff
#print axioms powers_iff
#print axioms hausdorff_counterexample

end TopologyII.Scarborough
