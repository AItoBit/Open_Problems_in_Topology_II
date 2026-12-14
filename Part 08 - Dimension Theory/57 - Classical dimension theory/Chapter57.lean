import Mathlib.Topology.Separation.Regular
import Mathlib.Data.Nat.Pairing

/-! Chapter 57, Question 22. Product theorem with a C-space factor.
Disjoint open neighborhoods encode partitions via the complement of their union. -/
namespace ClassicalDimension
open Set Topology TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def WeakInfinite (X : Type) [TopologicalSpace X] : Prop :=
  ∀ A B : ℕ → Set X, (∀ n, IsClosed (A n) ∧ IsClosed (B n) ∧ Disjoint (A n) (B n)) →
    ∃ U V : ℕ → Set X, (∀ n, IsOpen (U n) ∧ IsOpen (V n) ∧ Disjoint (U n) (V n) ∧
      A n ⊆ U n ∧ B n ⊆ V n) ∧ (∀ x, ∃ n, x ∈ U n ∪ V n)

/-- Pair-cover version of weak infinite dimensionality. -/
def TwoC (X : Type) [TopologicalSpace X] : Prop :=
  ∀ A B : ℕ → Set X, (∀ n, IsOpen (A n) ∧ IsOpen (B n) ∧ ∀ x, x ∈ A n ∪ B n) →
    ∃ U V : ℕ → Set X, (∀ n, IsOpen (U n) ∧ IsOpen (V n) ∧ Disjoint (U n) (V n) ∧
      U n ⊆ A n ∧ V n ⊆ B n) ∧ (∀ x, ∃ n, x ∈ U n ∪ V n)

def PropertyC (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ W : ℕ → Set (Set Y), (∀ n, (∀ U ∈ W n, IsOpen U) ∧ ∀ y, ∃ U ∈ W n, y ∈ U) →
    ∃ D : ℕ → Set (Set Y), (∀ n, (∀ U ∈ D n, IsOpen U ∧ ∃ V ∈ W n, U ⊆ V) ∧
      (∀ U ∈ D n, ∀ V ∈ D n, U ≠ V → Disjoint U V)) ∧ ∀ y, ∃ n, ∃ U ∈ D n, y ∈ U

/-- A compact Hausdorff space admits a closed shrinking of any open cover,
with the original index set and possibly empty closed sets. -/
private theorem closed_shrink [CompactSpace X] [T2Space X] {J : Type} (U : J → Set X)
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) :
    ∃ K : J → Set X, (∀ i, IsClosed (K i) ∧ K i ⊆ U i) ∧ ∀ x, ∃ i, x ∈ K i := by
  choose i hi using hcov
  choose F hf hcl hsub using fun x => exists_mem_nhds_isClosed_subset ((ho (i x)).mem_nhds (hi x))
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (F x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hf x)⟩)
  let K (j : J) := ⋃ x ∈ {x ∈ (s : Set X) | i x = j}, F x
  refine ⟨K, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact (s.finite_toSet.sep _).isClosed_biUnion (fun x _ => hcl x)
  · intro y hy
    obtain ⟨x,⟨_,rfl⟩,hx⟩ := mem_iUnion₂.mp hy
    exact hsub x hx
  · intro y
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact ⟨i x,mem_iUnion₂.mpr ⟨x,⟨hx,rfl⟩,interior_subset hxy⟩⟩

theorem weak_iff_two [CompactSpace X] [T2Space X] : WeakInfinite X ↔ TwoC X := by
  constructor
  · intro h A B ho
    have hc (n : ℕ) : IsClosed (B n)ᶜ ∧ IsClosed (A n)ᶜ ∧ Disjoint (B n)ᶜ (A n)ᶜ := by
      exact ⟨(ho n).2.1.isClosed_compl,(ho n).1.isClosed_compl,
        disjoint_left.mpr fun x hb ha => ha (((ho n).2.2 x).resolve_right hb)⟩
    obtain ⟨U,V,hh,hcov⟩ := h _ _ hc
    refine ⟨U,V,fun n => ?_,hcov⟩
    obtain ⟨hu,hv,hd,ha,hb⟩ := hh n
    refine ⟨hu,hv,hd,?_,?_⟩
    · intro x hx
      by_contra hn
      exact disjoint_left.mp hd hx (hb hn)
    · intro x hx
      by_contra hn
      exact disjoint_left.mp hd (ha hn) hx
  · intro h A B hc
    have ho (n : ℕ) : IsOpen (B n)ᶜ ∧ IsOpen (A n)ᶜ ∧ ∀ x, x ∈ (B n)ᶜ ∪ (A n)ᶜ := by
      refine ⟨(hc n).2.1.isOpen_compl,(hc n).1.isOpen_compl,fun x => ?_⟩
      by_cases ha : x ∈ A n
      · exact Or.inl (disjoint_left.mp (hc n).2.2 ha)
      · exact Or.inr ha
    obtain ⟨U,V,hh,hcov⟩ := h _ _ ho
    let W (p : ℕ × Bool) := if p.2 then U p.1 else V p.1
    have hw (p : ℕ × Bool) : IsOpen (W p) := by
      rcases p with ⟨n,_|_⟩
      · exact (hh n).2.1
      · exact (hh n).1
    have hcw (x : X) : ∃ p, x ∈ W p := by
      obtain ⟨n,hn⟩ := hcov x
      exact hn.elim (fun h => ⟨(n,true),h⟩) (fun h => ⟨(n,false),h⟩)
    obtain ⟨K,hk,hkc⟩ := closed_shrink W hw hcw
    have sep (n : ℕ) : SeparatedNhds (A n ∪ K (n,true)) (B n ∪ K (n,false)) := by
      obtain ⟨_,_,hd,hus,hvs⟩ := hh n
      refine normal_separation ((hc n).1.union (hk _).1) ((hc n).2.1.union (hk _).1) ?_
      apply disjoint_left.mpr
      intro x hx hy
      rcases hx with ha|ht <;> rcases hy with hb|hf
      · exact disjoint_left.mp (hc n).2.2 ha hb
      · exact hvs ((hk _).2 hf) ha
      · exact hus ((hk _).2 ht) hb
      · exact disjoint_left.mp hd ((hk _).2 ht) ((hk _).2 hf)
    unfold SeparatedNhds at sep
    choose P Q hp hq hpa hqb hd using sep
    refine ⟨P,Q,fun n => ⟨hp n,hq n,hd n,fun _ ha => hpa n (Or.inl ha),
      fun _ hb => hqb n (Or.inl hb)⟩,fun x => ?_⟩
    obtain ⟨⟨n,_|_⟩,hx⟩ := hkc x
    · exact ⟨n,Or.inr (hqb n (Or.inr hx))⟩
    · exact ⟨n,Or.inl (hpa n (Or.inr hx))⟩

/-- Consolidate disjoint refinements carrying the same label. -/
private theorem indexed_refinement (h : PropertyC Y) (W : ℕ → Y → Set Y)
    (ho : ∀ n y, IsOpen (W n y)) (hc : ∀ n y, y ∈ W n y) :
    ∃ D : ℕ → Y → Set Y, (∀ n y, IsOpen (D n y) ∧ D n y ⊆ W n y) ∧
      (∀ n i j, i ≠ j → Disjoint (D n i) (D n j)) ∧ (∀ y, ∃ n i, y ∈ D n i) := by
  obtain ⟨E,he,hcov⟩ := h (fun n => range (W n)) (fun n =>
    ⟨by rintro _ ⟨y,rfl⟩; exact ho _ _,fun y => ⟨W n y,mem_range_self y,hc n y⟩⟩)
  have pick (n : ℕ) (e : E n) : ∃ y, e.val ⊆ W n y := by
    obtain ⟨_,⟨y,rfl⟩,hs⟩ := ((he n).1 e.val e.property).2
    exact ⟨y,hs⟩
  choose label hl using pick
  let D (n : ℕ) (y : Y) := ⋃ e ∈ {e : E n | label n e = y}, e.val
  refine ⟨D,fun n y => ⟨isOpen_biUnion fun e _ => ((he n).1 e.val e.property).1, ?_⟩,?_,?_⟩
  · intro x hx
    obtain ⟨e,he',hh⟩ := mem_iUnion₂.mp hx
    exact (show label n e = y from he') ▸ hl n e hh
  · intro n i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨e,hi,hx⟩ := mem_iUnion₂.mp hxi
    obtain ⟨e',hj,hx'⟩ := mem_iUnion₂.mp hxj
    have hne : e.val ≠ e'.val := by
      intro heq
      have hh := Subtype.ext heq
      subst e'
      exact hij ((show label n e = i from hi).symm.trans hj)
    exact disjoint_left.mp ((he n).2 e.val e.property e'.val e'.property hne) hx hx'
  · intro x
    obtain ⟨n,e,he',hx⟩ := hcov x
    exact ⟨n,label n ⟨e,he'⟩,mem_iUnion₂.mpr ⟨⟨e,he'⟩,rfl,hx⟩⟩

theorem product_two [CompactSpace X] (hX : TwoC X) (hY : PropertyC Y) : TwoC (X × Y) := by
  intro A B ho
  have slice (n : ℕ) (y : Y) :
      ∃ U V : ℕ → Set (X × Y),
        (∀ j, IsOpen (U j) ∧ IsOpen (V j) ∧ Disjoint (U j) (V j) ∧
          U j ⊆ A (Nat.pair n j) ∧ V j ⊆ B (Nat.pair n j)) ∧
        ∀ x, ∃ j, (x,y) ∈ U j ∪ V j := by
    let l (x : X) := (x,y)
    have hl : Continuous l := continuous_id.prodMk continuous_const
    obtain ⟨P,Q,hp,hcov⟩ := hX (fun j => l ⁻¹' A (Nat.pair n j)) (fun j => l ⁻¹' B (Nat.pair n j))
      (fun j => ⟨(ho _).1.preimage hl, (ho _).2.1.preimage hl, fun x => (ho _).2.2 (x,y)⟩)
    let U (j : ℕ) := A (Nat.pair n j) ∩ Prod.fst ⁻¹' P j
    let V (j : ℕ) := B (Nat.pair n j) ∩ Prod.fst ⁻¹' Q j
    refine ⟨U,V,fun j => ?_,fun x => ?_⟩
    · obtain ⟨hop,hoq,hd,-,-⟩ := hp j
      exact ⟨(ho _).1.inter (hop.preimage continuous_fst),
        (ho _).2.1.inter (hoq.preimage continuous_fst),
        disjoint_left.mpr fun _ hu hv => disjoint_left.mp hd hu.2 hv.2,
        inter_subset_left,inter_subset_left⟩
    · obtain ⟨j,hj⟩ := hcov x
      exact ⟨j,hj.imp (fun h => ⟨(hp j).2.2.2.1 h,h⟩) (fun h => ⟨(hp j).2.2.2.2 h,h⟩)⟩
  choose U V hUV hs using slice
  let G (n : ℕ) (y : Y) := ⋃ j, U n y j ∪ V n y j
  let W (n : ℕ) (y : Y) := (Prod.snd '' (G n y)ᶜ)ᶜ
  have hw (n : ℕ) (y : Y) : IsOpen (W n y) := by
    have hg : IsOpen (G n y) := isOpen_iUnion fun j =>
      (hUV n y j).1.union (hUV n y j).2.1
    exact (isClosedMap_snd_of_compactSpace _ hg.isClosed_compl).isOpen_compl
  have hc (n : ℕ) (y : Y) : y ∈ W n y := by
    rintro ⟨⟨x,y⟩,hp,rfl⟩
    exact hp (mem_iUnion.mpr (hs n y x))
  obtain ⟨D,hd,hdis,hcov⟩ := indexed_refinement hY W hw hc
  let P (k : ℕ) := ⋃ y, U k.unpair.1 y k.unpair.2 ∩ Prod.snd ⁻¹' D k.unpair.1 y
  let Q (k : ℕ) := ⋃ y, V k.unpair.1 y k.unpair.2 ∩ Prod.snd ⁻¹' D k.unpair.1 y
  refine ⟨P,Q,fun k => ⟨?_,?_,?_,?_,?_⟩,?_⟩
  · exact isOpen_iUnion fun y => (hUV _ y _).1.inter ((hd _ y).1.preimage continuous_snd)
  · exact isOpen_iUnion fun y => (hUV _ y _).2.1.inter ((hd _ y).1.preimage continuous_snd)
  · apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,ha,hda⟩ := mem_iUnion.mp hp
    obtain ⟨b,hb,hdb⟩ := mem_iUnion.mp hq
    by_cases he : a = b
    · subst b
      exact disjoint_left.mp (hUV _ a _).2.2.1 ha hb
    · exact disjoint_left.mp (hdis _ a b he) hda hdb
  · intro p hp
    obtain ⟨a,ha,-⟩ := mem_iUnion.mp hp
    have h := (hUV _ a _).2.2.2.1 ha
    rwa [Nat.pair_unpair] at h
  · intro p hp
    obtain ⟨a,ha,-⟩ := mem_iUnion.mp hp
    have h := (hUV _ a _).2.2.2.2 ha
    rwa [Nat.pair_unpair] at h
  · rintro ⟨x,y⟩
    obtain ⟨n,a,hy⟩ := hcov y
    have hg : (x,y) ∈ G n a := by
      by_contra hn
      exact (hd n a).2 hy ⟨(x,y),hn,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hg
    refine ⟨Nat.pair n j, ?_⟩
    simp only [P,Q,Nat.unpair_pair]
    exact hj.imp (fun h => mem_iUnion.mpr ⟨a,h,hy⟩) (fun h => mem_iUnion.mpr ⟨a,h,hy⟩)

/-- The Hattori-Yamada special case in the paragraph before Question 22. -/
theorem product_weak [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (hX : WeakInfinite X) (hY : PropertyC Y) : WeakInfinite (X × Y) :=
  weak_iff_two.mpr (product_two (weak_iff_two.mp hX) hY)

#print axioms weak_iff_two
#print axioms product_two
#print axioms product_weak
end ClassicalDimension
