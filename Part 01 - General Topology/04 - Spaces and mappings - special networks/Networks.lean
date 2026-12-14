import Mathlib.Topology.Compactness.CompactlyCoherentSpace
import Mathlib.Topology.Separation.Regular
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Bases

/-!
# Weak bases and single-space criteria for squares

Liu and Tanaka, *Spaces and mappings: special networks*, Problems 9, 17(2)
and 19(2), margin numbers 91, 106 and 110. We use X-indexed families of closed
subsets of X. The two criteria only involve the topology on X itself.

The chapter assumes regular T₁ spaces. Its k-space convention is exactly
Mathlib's CompactlyCoherentSpace. Neither result needs a point-countable
k-network, and the countable tightness criterion requires no separation.
-/

open Set Topology

namespace TopologyII.Networks

variable {X : Type*} [TopologicalSpace X]

/-- Indices whose assigned sets meet V. -/
def hit (F : X → Set X) (V : Set X) : Set X :=
  {u | ∃ v ∈ V, v ∈ F u}

/-- The upper limit of the family along the neighborhoods of x. -/
def upperLimit (F : X → Set X) (x : X) : Set X :=
  {y | ∀ V ∈ 𝓝 y, x ∈ closure (hit F V)}

/-- Compact-hit closedness implies that every upper limit lies in its fiber. -/
def CompactHitCriterion (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ F : X → Set X, (∀ u, IsClosed (F u)) →
    (∀ K : Set X, IsCompact K → IsClosed (hit F K)) →
    ∀ x, upperLimit F x ⊆ F x

/-- Countable simultaneous thinning of the set of indices, for closed values. -/
def CountableHitCriterion (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ F : X → Set X, (∀ u, IsClosed (F u)) →
    ∀ x y, y ∈ upperLimit F x →
      ∃ D : Set X, D.Countable ∧ ∀ V ∈ 𝓝 y, x ∈ closure (D ∩ hit F V)

/-- The closure definition on p. 31. -/
def CountableTightness (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ A : Set Y, ∀ z ∈ closure A, ∃ B ⊆ A, B.Countable ∧ z ∈ closure B

/-- Used only in the proof, to move between families and subsets of a square. -/
def graphSet (F : X → Set X) : Set (X × X) :=
  {p | p.2 ∈ F p.1}

theorem mem_closure_graph_iff (F : X → Set X) (x y : X) :
    (x, y) ∈ closure (graphSet F) ↔ y ∈ upperLimit F x := by
  constructor
  · intro h V hV
    refine mem_closure_iff_nhds.mpr fun U hU => ?_
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ :=
      mem_closure_iff_nhds.mp h _ (prod_mem_nhds hU hV)
    exact ⟨u, hu, v, hv, huv⟩
  · intro h
    refine mem_closure_iff_nhds.mpr fun W hW => ?_
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨u, hu, v, hv, huv⟩ := mem_closure_iff_nhds.mp (h V hV) U hU
    exact ⟨(u, v), hUV ⟨hu, hv⟩, huv⟩

section KSpace

/-- In a Hausdorff space, relative closedness on a compact K makes the
intersection with K closed in the ambient space. -/
theorem closed_inter_of_trace {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {A K : Set Y} (hK : IsCompact K)
    (ht : IsClosed ((Subtype.val : K → Y) ⁻¹' A)) : IsClosed (A ∩ K) := by
  have he : (Subtype.val : K → Y) '' (Subtype.val ⁻¹' A) = A ∩ K := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z.property⟩
    · rintro ⟨hy, hyK⟩
      exact ⟨⟨y, hyK⟩, hy, rfl⟩
  rw [← he]
  exact hK.isClosed.isClosedMap_subtype_val _ ht

theorem closed_trace_of_inter {Y : Type*} [TopologicalSpace Y]
    {A K : Set Y} (h : IsClosed (A ∩ K)) :
    IsClosed ((Subtype.val : K → Y) ⁻¹' A) := by
  have he : (Subtype.val : K → Y) ⁻¹' A = Subtype.val ⁻¹' (A ∩ K) := by
    ext y
    exact ⟨fun hy => ⟨hy, y.property⟩, fun hy => hy.1⟩
  rw [he]
  exact h.preimage continuous_subtype_val

/-- On a k-space, closed traces of a graph imply closed compact hits:
project the graph restricted to a compact rectangle. -/
theorem isClosed_hit_of_traces [T2Space X] [CompactlyCoherentSpace X]
    (F : X → Set X)
    (ht : ∀ C : Set (X × X), IsCompact C →
      IsClosed ((Subtype.val : C → X × X) ⁻¹' graphSet F))
    (K : Set X) (hK : IsCompact K) : IsClosed (hit F K) := by
  refine (CompactlyCoherentSpace.isClosed_iff _).mpr fun L hL =>
    closed_trace_of_inter ?_
  have hC := hL.prod hK
  have hcl := closed_inter_of_trace hC (ht _ hC)
  have hc := hC.of_isClosed_subset hcl inter_subset_right
  have he : Prod.fst '' (graphSet F ∩ (L ×ˢ K)) = hit F K ∩ L := by
    ext u
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hab, ha, hb⟩, rfl⟩
      exact ⟨⟨b, hb, hab⟩, ha⟩
    · rintro ⟨⟨v, hv, huv⟩, hu⟩
      exact ⟨(u, v), ⟨huv, hu, hv⟩, rfl⟩
  rw [← he]
  exact (hc.image continuous_fst).isClosed

/-- On every compact part of the square, a closed neighborhood in the second
factor turns a point outside the graph into a compact-hit test. -/
theorem closed_inter_graph_of_hits [T3Space X] (F : X → Set X)
    (hF : ∀ u, IsClosed (F u))
    (hh : ∀ K : Set X, IsCompact K → IsClosed (hit F K))
    (C : Set (X × X)) (hC : IsCompact C) : IsClosed (graphSet F ∩ C) := by
  apply isClosed_of_closure_subset
  rintro ⟨x, y⟩ hp
  refine ⟨?_, closure_minimal inter_subset_right hC.isClosed hp⟩
  change y ∈ F x
  by_contra hy
  obtain ⟨V, hV, hcV, hv⟩ :=
    exists_mem_nhds_isClosed_subset ((hF x).isOpen_compl.mem_nhds hy)
  let K := (Prod.snd '' C) ∩ V
  have hK : IsCompact K := (hC.image continuous_snd).inter_right hcV
  have hx : x ∈ (hit F K)ᶜ := by
    rintro ⟨v, ⟨_, hvV⟩, hvF⟩
    exact hv hvV hvF
  have hU := (hh K hK).isOpen_compl.mem_nhds hx
  obtain ⟨⟨u, v⟩, ⟨hu, hvV⟩, huv, hpC⟩ :=
    mem_closure_iff_nhds.mp hp _ (prod_mem_nhds hU hV)
  exact hu ⟨v, ⟨⟨(u, v), hpC, rfl⟩, hvV⟩, huv⟩

/-- Problem 17(2). The k-space criterion on a regular T₁ k-space. -/
theorem square_kspace_iff [T3Space X] [CompactlyCoherentSpace X] :
    CompactlyCoherentSpace (X × X) ↔ CompactHitCriterion X := by
  constructor
  · intro h F hF hh x y hy
    have hc : IsClosed (graphSet F) :=
      (CompactlyCoherentSpace.isClosed_iff _).mpr fun C hC =>
        closed_trace_of_inter (closed_inter_graph_of_hits F hF hh C hC)
    exact hc.closure_subset ((mem_closure_graph_iff F x y).mpr hy)
  · intro h
    refine CompactlyCoherentSpace.of_isClosed fun A ht => ?_
    let F : X → Set X := fun u => {v | (u, v) ∈ A}
    have hh := isClosed_hit_of_traces F ht
    have hF : ∀ u, IsClosed (F u) := by
      intro u
      refine (CompactlyCoherentSpace.isClosed_iff _).mpr fun K hK =>
        closed_trace_of_inter ?_
      have hC := (isCompact_singleton (x := u)).prod hK
      have hc := closed_inter_of_trace hC (ht _ hC)
      have he : F u ∩ K = (fun v => (u, v)) ⁻¹' (A ∩ ({u} ×ˢ K)) := by
        ext v
        exact ⟨fun hv => ⟨hv.1, rfl, hv.2⟩, fun hv => ⟨hv.1, hv.2.2⟩⟩
      rw [he]
      exact hc.preimage (continuous_const.prodMk continuous_id)
    apply isClosed_of_closure_subset
    rintro ⟨x, y⟩ hp
    exact h F hF hh x ((mem_closure_graph_iff F x y).mp hp)

end KSpace

section Tightness

/-- Thin just the first coordinate of an arbitrary relation. Replacing
each fiber by its closure does not change hits of open sets. -/
theorem thin_indices (h : CountableHitCriterion X)
    (A : Set (X × X)) (x y : X) (hp : (x, y) ∈ closure A) :
    ∃ D : Set X, D.Countable ∧ (x, y) ∈ closure {p ∈ A | p.1 ∈ D} := by
  let F : X → Set X := fun u => closure {v | (u, v) ∈ A}
  have hag : A ⊆ graphSet F := fun _ hq => subset_closure hq
  have hl := (mem_closure_graph_iff F x y).mp (closure_mono hag hp)
  obtain ⟨D, hD, hw⟩ := h F (fun _ => isClosed_closure) x y hl
  refine ⟨D, hD, mem_closure_iff_nhds.mpr fun W hW => ?_⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨V', hsub, hopen, hy⟩ := mem_nhds_iff.mp hV
  obtain ⟨u, hu, huD, z, hz, hzF⟩ :=
    mem_closure_iff_nhds.mp (hw V' (hopen.mem_nhds hy)) U hU
  obtain ⟨v, hv, huv⟩ := mem_closure_iff.mp hzF V' hopen hz
  exact ⟨(u, v), hUV ⟨hu, hsub hv⟩, huv, huD⟩

/-- Swap coordinates, transporting closure in the process. -/
theorem swap_closure {A : Set (X × X)} {x y : X} (hp : (x, y) ∈ closure A) :
    (y, x) ∈ closure {p : X × X | (p.2, p.1) ∈ A} := by
  refine mem_closure_iff_nhds.mpr fun W hW => ?_
  obtain ⟨V, hV, U, hU, hVU⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ :=
    mem_closure_iff_nhds.mp hp _ (prod_mem_nhds hU hV)
  exact ⟨(v, u), hVU ⟨hv, hu⟩, huv⟩

/-- Problem 19(2). A criterion using only closed subsets, closures,
neighborhoods and countable subsets of X. The same thinning principle
can be applied twice, in opposite directions, because this is a square. -/
theorem square_countable_tightness_iff :
    CountableTightness (X × X) ↔ CountableHitCriterion X := by
  constructor
  · intro h F _ x y hy
    obtain ⟨B, hb, hc, hp⟩ :=
      h (graphSet F) (x, y) ((mem_closure_graph_iff F x y).mpr hy)
    refine ⟨Prod.fst '' B, hc.image _, fun V hV => ?_⟩
    refine mem_closure_iff_nhds.mpr fun U hU => ?_
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ :=
      mem_closure_iff_nhds.mp hp _ (prod_mem_nhds hU hV)
    exact ⟨u, hu, ⟨(u, v), huv, rfl⟩, v, hv, hb huv⟩
  · intro h A
    rintro ⟨x, y⟩ hp
    obtain ⟨D, hd, hpD⟩ := thin_indices h A x y hp
    obtain ⟨E, he, hpE⟩ := thin_indices h _ y x (swap_closure hpD)
    refine ⟨A ∩ (D ×ˢ E), inter_subset_left, (hd.prod he).mono inter_subset_right, ?_⟩
    refine closure_mono ?_ (swap_closure hpE)
    exact fun _ hp' => ⟨hp'.1.1, hp'.1.2, hp'.2⟩

end Tightness

section WeakBases

/-- Weak bases in the sense of pp. 24–25. Each local family is nonempty
by applying the open-set condition to the whole space. -/
structure WeakBase (B : X → Set (Set X)) : Prop where
  center : ∀ x, ∀ A ∈ B x, x ∈ A
  inter : ∀ x, ∀ A ∈ B x, ∀ C ∈ B x, A ∩ C ∈ B x
  detect : ∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ A ∈ B x, A ⊆ U

def WeaklyFirstCountable (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ B : X → Set (Set X), WeakBase B ∧ ∀ x, (B x).Countable

/-- Page 23, allowing the empty finite subfamily for the empty compactum. -/
def KNetwork (P : Set (Set X)) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ U : Set X, IsOpen U → K ⊆ U →
    ∃ Q : Set (Set X), Q.Finite ∧ Q ⊆ P ∧ K ⊆ ⋃₀ Q ∧ ⋃₀ Q ⊆ U

/-- Keep sets inside A or with closure missing the designated point. -/
def trim (B : X → Set (Set X)) (x : X) (A : Set X) (z : X) : Set (Set X) :=
  {C ∈ B z | C ⊆ A ∨ x ∉ closure C}

theorem WeakBase.trimmed [T2Space X] {B : X → Set (Set X)} (hB : WeakBase B)
    {x : X} {A : Set X} (ha : A ∈ B x) : WeakBase (trim B x A) := by
  refine ⟨fun z C hc => hB.center z C hc.1, ?_, ?_⟩
  · intro z C hc D hd
    refine ⟨hB.inter z C hc.1 D hd.1, ?_⟩
    rcases hc.2 with h | h
    · exact Or.inl (inter_subset_left.trans h)
    · exact Or.inr fun hx => h (closure_mono inter_subset_left hx)
  · intro U
    constructor
    · intro hu z hz
      by_cases he : z = x
      · subst z
        obtain ⟨C, hc, hcu⟩ := (hB.detect U).mp hu x hz
        exact ⟨C ∩ A, ⟨hB.inter x C hc A ha, Or.inl inter_subset_right⟩,
          inter_subset_left.trans hcu⟩
      · obtain ⟨V, W, hv, hw, hx, hzw, hd⟩ := t2_separation (Ne.symm he)
        obtain ⟨C, hc, hcu⟩ := (hB.detect (U ∩ W)).mp (hu.inter hw) z ⟨hz, hzw⟩
        refine ⟨C, ⟨hc, Or.inr ?_⟩, hcu.trans inter_subset_left⟩
        intro hcl
        obtain ⟨v, hvV, hvC⟩ := mem_closure_iff.mp hcl V hv hx
        exact Set.disjoint_left.mp hd hvV (hcu hvC).2
    · intro h
      refine (hB.detect U).mpr fun z hz => ?_
      obtain ⟨C, hc, hcu⟩ := h z hz
      exact ⟨C, hc.1, hcu⟩

/-- The finite cover given by a k-network forces A to be a neighborhood
relative to K. Intersect the complements of the finitely many closures
that miss x. -/
theorem mem_nhdsWithin_of_trim {B : X → Set (Set X)} {x : X} {A K : Set X}
    (hnet : KNetwork (⋃ z, trim B x A z)) (hk : IsCompact K) : A ∈ 𝓝[K] x := by
  obtain ⟨Q, hq, hsub, hcover, _⟩ := hnet K hk univ isOpen_univ (subset_univ _)
  let W : Set (Set X) := {C ∈ Q | x ∉ closure C}
  have hw : W.Finite := hq.subset (fun _ hc => hc.1)
  have hn : (⋂ C ∈ W, (closure C)ᶜ) ∈ 𝓝[K] x :=
    (Filter.biInter_mem hw).mpr fun _ hc =>
      mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hc.2)
  refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hn) ?_
  rintro y ⟨hyk, hyw⟩
  obtain ⟨C, hc, hyc⟩ := mem_sUnion.mp (hcover hyk)
  obtain ⟨_, ht⟩ := mem_iUnion.mp (hsub hc)
  rcases ht.2 with ha | hx
  · exact ha hyc
  · exact False.elim (mem_iInter₂.mp hyw C ⟨hc, hx⟩ (subset_closure hyc))

/-- Problem 9. An exact criterion on a fixed Hausdorff space. -/
theorem every_weakBase_kNetwork_iff [T2Space X] :
    (∀ B : X → Set (Set X), WeakBase B → KNetwork (⋃ x, B x)) ↔
      ∀ B : X → Set (Set X), WeakBase B →
        ∀ K : Set X, IsCompact K → ∀ x ∈ K, ∀ A ∈ B x, A ∈ 𝓝[K] x := by
  constructor
  · intro h B hB K hk x _ A ha
    exact mem_nhdsWithin_of_trim (h _ (hB.trimmed ha)) hk
  · intro h B hB K hk U hu hku
    have hex : ∀ x : K, ∃ A ∈ B x.val, A ⊆ U :=
      fun x => (hB.detect U).mp hu x.val (hku x.property)
    choose A ha hsub using hex
    obtain ⟨s, hs⟩ := hk.elim_nhdsWithin_subcover' (fun x hx => A ⟨x, hx⟩)
      (fun x hx => h B hB K hk x hx _ (ha ⟨x, hx⟩))
    refine ⟨A '' (s : Set K), s.finite_toSet.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact mem_iUnion_of_mem x.val (ha x)
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hs hy)
      exact mem_sUnion_of_mem hyx (mem_image_of_mem A hx)
    · apply sUnion_subset
      rintro _ ⟨x, _, rfl⟩
      exact hsub x

/-- Problem 9. Every compact Hausdorff weakly first-countable space which is
not first-countable carries a weak base that fails to be a k-network. The
existence of such a space is a separate set-theoretic input. -/
theorem bad_weakBase_of_not_firstCountable [T2Space X] [CompactSpace X]
    (hw : WeaklyFirstCountable X) (hn : ¬ FirstCountableTopology X) :
    ∃ B : X → Set (Set X), WeakBase B ∧ (∀ x, (B x).Countable) ∧
      ¬ KNetwork (⋃ x, B x) := by
  obtain ⟨B, hB, hcount⟩ := hw
  by_contra hb
  apply hn
  constructor
  intro x
  haveI : Countable (B x) := (hcount x).to_subtype
  have basis : (𝓝 x).HasBasis (fun _ : B x => True) (fun A => A.val) := by
    refine Filter.hasBasis_iff.mpr fun U => ⟨?_, ?_⟩
    · intro hu
      obtain ⟨V, hsub, ho, hx⟩ := mem_nhds_iff.mp hu
      obtain ⟨A, ha, hav⟩ := (hB.detect V).mp ho x hx
      exact ⟨⟨A, ha⟩, trivial, hav.trans hsub⟩
    · rintro ⟨A, _, hau⟩
      have hnet : KNetwork (⋃ z, trim B x A.val z) := by
        by_contra hbad
        exact hb ⟨trim B x A.val, hB.trimmed A.property,
          fun z => (hcount z).mono (fun _ hc => hc.1), hbad⟩
      have hnA := mem_nhdsWithin_of_trim hnet isCompact_univ
      rw [nhdsWithin_univ] at hnA
      exact Filter.mem_of_superset hnA hau
  exact basis.isCountablyGenerated

end WeakBases

#print axioms square_kspace_iff
#print axioms square_countable_tightness_iff
#print axioms every_weakBase_kNetwork_iff
#print axioms bad_weakBase_of_not_firstCountable

end TopologyII.Networks
