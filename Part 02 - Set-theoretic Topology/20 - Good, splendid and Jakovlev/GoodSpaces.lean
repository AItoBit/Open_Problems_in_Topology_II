import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Good, splendid and Jakovlev, Chapter 20

The forward implication in Problem 4. In any splendid space the compact open
sets form a cofinal Kurepa family. The construction uses the topology on the
given carrier and does not change cardinality.
-/

open Set TopologicalSpace Topology
open scoped Topology

namespace TopologyII.GoodSpaces

universe u
variable {X : Type u} [TopologicalSpace X]

def CountablyCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (I : Type u) [Countable I] (U : I → Set X), (∀ i, IsOpen (U i)) →
    (∀ x, ∃ i, x ∈ U i) → ∃ F : Finset I, ∀ x, ∃ i ∈ F, x ∈ U i

def LocallyCountable (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, U.Countable

structure Good (X : Type u) [TopologicalSpace X] : Prop where
  regular : T3Space X
  cc : CountablyCompact X
  lc : LocallyCountable X

structure Splendid (X : Type u) [TopologicalSpace X] : Prop extends Good X where
  small : ∀ A : Set X, A.Countable → (closure A).Countable

/-- Countable members cofinal among all finite or countable sets, with at
most countably many different traces on each countable subset. -/
structure CofinalKurepa {α : Type u} (F : Set (Set α)) : Prop where
  small : ∀ U ∈ F, U.Countable
  cofinal : ∀ D : Set α, D.Countable → ∃ U ∈ F, D ⊆ U
  traces : ∀ D : Set α, D.Countable → ((fun U => U ∩ D) '' F).Countable

def family (X : Type u) [TopologicalSpace X] : Set (Set X) :=
  {U | IsCompact U ∧ IsOpen U}

theorem CountablyCompact.compact_closed (h : CountablyCompact X) {A : Set X}
    (hA : A.Countable) (cl : IsClosed A) : IsCompact A := by
  rcases A.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · rw [he]
    exact isCompact_empty
  classical
  letI : Countable A := hA
  apply isCompact_iff_finite_subcover.mpr
  intro I U op cover
  have pick : ∀ x : A, ∃ i, x.val ∈ U i := fun x => mem_iUnion.mp (cover x.property)
  choose k hk using pick
  obtain ⟨F,hF⟩ := h A (fun x => U (k x) ∪ Aᶜ)
    (fun x => (op _).union cl.isOpen_compl) (by
      intro x
      by_cases hx : x ∈ A
      · exact ⟨⟨x,hx⟩,Or.inl (hk ⟨x,hx⟩)⟩
      · exact ⟨⟨a,ha⟩,Or.inr hx⟩)
  refine ⟨F.image k, fun x hx => ?_⟩
  obtain ⟨y,hy,inU⟩ := hF x
  exact mem_iUnion₂.mpr ⟨k y,Finset.mem_image_of_mem k hy,inU.resolve_right (fun hc => hc hx)⟩

theorem LocallyCountable.small_compact (h : LocallyCountable X)
    {K : Set X} (hk : IsCompact K) : K.Countable := by
  choose U hu count using h
  obtain ⟨F,_,sub⟩ := hk.elim_nhds_subcover U (fun x _ => hu x)
  exact (F.finite_toSet.countable.biUnion (fun x _ => count x)).mono sub

/-- The two formulations of the extra condition defining a splendid space. -/
theorem splendid_iff (h : Good X) : Splendid X ↔
    ∀ A : Set X, A.Countable → IsCompact (closure A) := by
  exact ⟨fun s A hA => h.cc.compact_closed (s.small A hA) isClosed_closure,
    fun k => ⟨h,fun A hA => h.lc.small_compact (k A hA)⟩⟩

private theorem clopen_base [CompactSpace X] [T2Space X] [Countable X] :
    IsTopologicalBasis {U : Set X | IsClopen U} :=
  CompletelyRegularSpace.isTopologicalBasis_clopens_of_cardinalMk_lt_continuum
    ((Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt Cardinal.aleph0_lt_continuum)

/-- Good spaces have a basis of compact open neighborhoods. -/
theorem Good.compact_open (h : Good X) (x : X) {U : Set X} (hx : U ∈ 𝓝 x) :
    ∃ B ∈ family X, x ∈ B ∧ B ⊆ U := by
  letI : T3Space X := h.regular
  obtain ⟨D,hD,count⟩ := h.lc x
  obtain ⟨K,hK,cl,sub⟩ := exists_mem_nhds_isClosed_subset (Filter.inter_mem hD hx)
  have size : K.Countable := count.mono (sub.trans inter_subset_left)
  letI : Countable K := size
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (h.cc.compact_closed size cl)
  let a : K := ⟨x,mem_of_mem_nhds hK⟩
  have ha : a ∈ (Subtype.val ⁻¹' interior K : Set K) := mem_interior_iff_mem_nhds.mpr hK
  obtain ⟨B,hB,ab,inner⟩ :=
    clopen_base.exists_subset_of_mem_open ha (isOpen_interior.preimage continuous_subtype_val)
  change IsClopen B at hB
  refine ⟨Subtype.val '' B,
    ⟨hB.isClosed.isCompact.image continuous_subtype_val,?_⟩,
    ⟨a,ab,rfl⟩,?_⟩
  · obtain ⟨V,hV,e⟩ := isOpen_induced_iff.mp hB.isOpen
    have eq : Subtype.val '' B = V ∩ interior K := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨show z ∈ Subtype.val ⁻¹' V by rw [e]; exact hz, inner hz⟩
      · rintro ⟨hy,hk⟩
        exact ⟨⟨y,interior_subset hk⟩,by rw [← e]; exact hy,rfl⟩
    rw [eq]
    exact hV.inter isOpen_interior
  · rintro _ ⟨z,_,rfl⟩
    exact (sub z.property).2

theorem Good.enlarge (h : Good X) {K : Set X} (hk : IsCompact K) :
    ∃ B ∈ family X, K ⊆ B := by
  choose U hu inc _ using (fun x : X => h.compact_open x (Filter.univ_mem : univ ∈ 𝓝 x))
  obtain ⟨F,sub⟩ := hk.elim_finite_subcover U (fun x => (hu x).2)
    (fun x _ => mem_iUnion.mpr ⟨x,inc x⟩)
  exact ⟨_,⟨F.finite_toSet.isCompact_biUnion (fun x _ => (hu x).1),
    isOpen_iUnion (fun x => isOpen_iUnion (fun _ => (hu x).2))⟩,sub⟩

/-- A countable compact Hausdorff space has at most countably many clopen sets.
For each ordered pair of different points choose a clopen separator. A clopen
set is a finite union of finite intersections of these separators. -/
theorem countable_clopens [CompactSpace X] [T2Space X] [Countable X] :
    {U : Set X | IsClopen U}.Countable := by
  classical
  have sep : ∀ x y : X, ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ (x ≠ y → y ∉ U) := by
    intro x y
    by_cases h : x = y
    · exact ⟨univ,isClopen_univ,mem_univ _,fun h' => (h' h).elim⟩
    obtain ⟨V,hV,hx,sub⟩ := clopen_base.exists_subset_of_mem_open
      (show x ∈ ({y} : Set X)ᶜ from h) isClosed_singleton.isOpen_compl
    exact ⟨V,hV,hx,fun _ hy => sub hy (mem_singleton _)⟩
  choose B cl mem miss using sep
  let L : X × Finset X → Set X := fun p => ⋂ y ∈ p.2, B p.1 y
  let G := fun A : Finset (X × Finset X) => ⋃ p ∈ A, L p
  apply (countable_range G).mono
  intro U hU
  change IsClopen U at hU
  have sub : ∀ x : U, ∃ F : Finset X, x.val ∈ L (x.val,F) ∧ L (x.val,F) ⊆ U := by
    intro x
    obtain ⟨F,hF⟩ := hU.isOpen.isClosed_compl.isCompact.elim_finite_subcover
      (fun y => (B x.val y)ᶜ) (fun y => (cl _ _).isClosed.isOpen_compl) (by
        intro y hy
        exact mem_iUnion.mpr ⟨y,miss _ _ (by rintro rfl; exact hy x.property)⟩)
    refine ⟨F,mem_iInter₂.mpr (fun y _ => mem _ _),?_⟩
    intro z hz
    by_contra hn
    obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (hF hn)
    exact hm (mem_iInter₂.mp hz y hy)
  choose k hx inside using sub
  let f := fun x : U => (x.val,k x)
  obtain ⟨A,hA⟩ := hU.isClosed.isCompact.elim_finite_subcover (fun x => L (f x))
    (fun x => isOpen_biInter_finset (fun y _ => (cl _ _).isOpen))
    (fun x hu => mem_iUnion.mpr ⟨⟨x,hu⟩,hx ⟨x,hu⟩⟩)
  refine ⟨A.image f, Subset.antisymm ?_ ?_⟩
  · intro x hx'
    obtain ⟨p,hp,hxL⟩ := mem_iUnion₂.mp hx'
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
    exact inside a hxL
  · intro x hx'
    obtain ⟨a,ha,hm⟩ := mem_iUnion₂.mp (hA hx')
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem f ha,hm⟩

theorem Splendid.trace (s : Splendid X) {D : Set X} (hd : D.Countable) :
    ((fun U => U ∩ D) '' family X).Countable := by
  letI : T3Space X := s.regular
  letI : Countable (closure D) := s.small D hd
  letI : CompactSpace (closure D) :=
    isCompact_iff_compactSpace.mp ((splendid_iff s.toGood).mp s D hd)
  let r := fun V : Set (closure D) => Subtype.val '' V ∩ D
  apply ((countable_clopens (X := closure D)).image r).mono
  rintro _ ⟨U,⟨compact,op⟩,rfl⟩
  refine ⟨Subtype.val ⁻¹' U, ⟨compact.isClosed.preimage continuous_subtype_val,
    op.preimage continuous_subtype_val⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hx⟩
    exact ⟨hz,hx⟩
  · rintro ⟨hu,hx⟩
    exact ⟨⟨⟨x,subset_closure hx⟩,hu,rfl⟩,hx⟩

/-- Problem 4, forward direction. No well-foundedness is assumed or obtained. -/
theorem Splendid.kurepa (s : Splendid X) : CofinalKurepa (family X) where
  small _ hu := s.lc.small_compact hu.1
  cofinal D hd := by
    obtain ⟨B,hB,sub⟩ := s.enlarge ((splendid_iff s.toGood).mp s D hd)
    exact ⟨B,hB,subset_closure.trans sub⟩
  traces _ hd := s.trace hd

theorem Good.intersections (h : Good X) {U V : Set X}
    (hu : U ∈ family X) (hv : V ∈ family X) : U ∩ V ∈ family X := by
  letI : T3Space X := h.regular
  exact ⟨hu.1.inter_right hv.1.isClosed,hu.2.inter hv.2⟩

theorem Good.first_countable (h : Good X) : FirstCountableTopology X := by
  letI : T3Space X := h.regular
  constructor
  intro x
  obtain ⟨K,⟨hc,ho⟩,hx,_⟩ := h.compact_open x (Filter.univ_mem : univ ∈ 𝓝 x)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  letI : Countable K := h.lc.small_compact hc
  let D := {V : Set K | IsClopen V}
  letI : Countable D := countable_clopens
  let a : K := ⟨x,hx⟩
  have b : (𝓝 x).HasBasis (fun V : D => a ∈ V.val)
      (fun V => Subtype.val '' V.val) := by
    refine Filter.hasBasis_iff.mpr fun U => ⟨?_,?_⟩
    · intro hu
      obtain ⟨V,sub,op,hv⟩ := mem_nhds_iff.mp hu
      obtain ⟨W,hw,ha,hs⟩ := clopen_base.exists_subset_of_mem_open
        (show a ∈ Subtype.val ⁻¹' V from hv) (op.preimage continuous_subtype_val)
      exact ⟨⟨W,hw⟩,ha,(image_subset_iff.mpr hs).trans sub⟩
    · rintro ⟨V,ha,hs⟩
      have hv : IsClopen V.val := V.property
      exact Filter.mem_of_superset ((ho.isOpenMap_subtype_val _ hv.isOpen).mem_nhds
        (show x ∈ Subtype.val '' V.val from ⟨a,ha,rfl⟩)) hs
  exact b.isCountablyGenerated

/-- This converse concerns the specific family from an already given good
topology. It does not construct a topology from an arbitrary Kurepa family. -/
theorem Good.splendid_iff_family (h : Good X) :
    Splendid X ↔ CofinalKurepa (family X) := by
  letI : T3Space X := h.regular
  refine ⟨Splendid.kurepa, fun k => ⟨h,?_⟩⟩
  intro D hD
  obtain ⟨B,hB,sub⟩ := k.cofinal D hD
  exact (k.small _ hB).mono (closure_minimal sub hB.1.isClosed)

/-- Problem 3, reduction to a closed noncompact separable subspace. -/
theorem Good.separable_witness (h : Good X) (hn : ¬ Splendid X) :
    ∃ B : Set X, IsClosed B ∧ SeparableSpace B ∧ ¬ IsCompact B ∧
      ¬ B.Countable ∧ FirstCountableTopology B := by
  rw [splendid_iff h] at hn
  push_neg at hn
  obtain ⟨D,count,bad⟩ := hn
  letI : FirstCountableTopology X := h.first_countable
  letI : Countable D := count
  exact ⟨closure D,isClosed_closure,
    SeparableSpace.of_denseRange (inclusion (subset_closure : D ⊆ closure D))
      ((denseRange_inclusion_iff _).mpr (Subset.rfl)),
    bad,fun ct => bad (h.cc.compact_closed ct isClosed_closure),inferInstance⟩

section Intersections

variable {α : Type u}

/-- The family of all nonempty finite intersections. -/
def meetClosure (F : Set (Set α)) : Set (Set α) :=
  {B | ∃ S : Finset F, S.Nonempty ∧ B = ⋂ U ∈ S, U.val}

theorem mem_meetClosure {F : Set (Set α)} {U : Set α} (hu : U ∈ F) :
    U ∈ meetClosure F := by
  classical
  exact ⟨{⟨U,hu⟩},Finset.singleton_nonempty _,by simp⟩

theorem meetClosure_inter {F : Set (Set α)} {U V : Set α}
    (hu : U ∈ meetClosure F) (hv : V ∈ meetClosure F) : U ∩ V ∈ meetClosure F := by
  classical
  obtain ⟨S,hs,rfl⟩ := hu
  obtain ⟨T,_,rfl⟩ := hv
  obtain ⟨p,hp⟩ := hs
  refine ⟨S ∪ T,⟨p,Finset.mem_union.mpr (Or.inl hp)⟩,?_⟩
  ext x
  simp only [mem_inter_iff, mem_iInter, Finset.mem_union]
  exact ⟨fun h a ha => ha.elim (h.1 a) (h.2 a),
    fun h => ⟨fun a ha => h a (Or.inl ha),fun a ha => h a (Or.inr ha)⟩⟩

/-- Finite intersection closure can be imposed on any cofinal Kurepa family
without changing the carrier, cofinality or countable-trace property. -/
theorem CofinalKurepa.meetClosure {F : Set (Set α)} (h : CofinalKurepa F) :
    CofinalKurepa (TopologyII.GoodSpaces.meetClosure F) := by
  classical
  constructor
  · rintro _ ⟨S,⟨p,hp⟩,rfl⟩
    exact (h.small _ p.property).mono (fun _ hx => mem_iInter₂.mp hx p hp)
  · intro D hd
    obtain ⟨U,hu,sub⟩ := h.cofinal D hd
    exact ⟨U,mem_meetClosure hu,sub⟩
  · intro D hd
    let T := (fun U => U ∩ D) '' F
    letI : Countable T := h.traces D hd
    let f : F → T := fun U => ⟨U.val ∩ D,mem_image_of_mem _ U.property⟩
    let g : Finset T → Set α := fun S => (⋂ t ∈ S, t.val) ∩ D
    apply (countable_range g).mono
    rintro _ ⟨_,⟨S,_,rfl⟩,rfl⟩
    refine ⟨S.image f,?_⟩
    ext x
    constructor
    · rintro ⟨hx,hdx⟩
      exact ⟨mem_iInter₂.mpr (fun U hu =>
        (show x ∈ U.val ∩ D from mem_iInter₂.mp hx (f U) (Finset.mem_image_of_mem f hu)).1),hdx⟩
    · rintro ⟨hx,hdx⟩
      refine ⟨mem_iInter₂.mpr ?_,hdx⟩
      intro t ht
      obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨mem_iInter₂.mp hx U hu,hdx⟩

end Intersections

end TopologyII.GoodSpaces

#print axioms TopologyII.GoodSpaces.CountablyCompact.compact_closed
#print axioms TopologyII.GoodSpaces.LocallyCountable.small_compact
#print axioms TopologyII.GoodSpaces.splendid_iff
#print axioms TopologyII.GoodSpaces.Good.compact_open
#print axioms TopologyII.GoodSpaces.Good.enlarge
#print axioms TopologyII.GoodSpaces.countable_clopens
#print axioms TopologyII.GoodSpaces.Splendid.trace
#print axioms TopologyII.GoodSpaces.Splendid.kurepa
#print axioms TopologyII.GoodSpaces.Good.intersections
#print axioms TopologyII.GoodSpaces.Good.first_countable
#print axioms TopologyII.GoodSpaces.Good.splendid_iff_family
#print axioms TopologyII.GoodSpaces.Good.separable_witness

#print axioms TopologyII.GoodSpaces.mem_meetClosure
#print axioms TopologyII.GoodSpaces.meetClosure_inter
#print axioms TopologyII.GoodSpaces.CofinalKurepa.meetClosure
