import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Chapter 39, Problem 4. A criterion entirely in terms of open saturations
and partitions of the domain, with no reference to target spaces. -/
namespace SpecialMaps
open Set Topology TopologicalSpace Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def DiscreteFibration (f : X → Y) : Prop :=
  ∀ (x : X) (v : Ultrafilter Y), (v : Filter Y) ≤ 𝓝 (f x) →
    ∃! u : Ultrafilter X, (u : Filter X) ≤ 𝓝 x ∧ u.map f = v

def OpenSaturations (R : Setoid X) : Prop :=
  ∀ A : Set X, IsOpen A → IsOpen {b | ∃ a ∈ A, R.r a b}

def LocalCuts (R : Setoid X) : Prop :=
  ∀ (x : X) (A : Set X), ∃ U ∈ 𝓝 x,
    ∀ a ∈ U, ∀ b ∈ U, R.r a b → a ∈ A → b ∈ A

def LocalTransversals (R : Setoid X) : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, R.r a b → a = b

def PartitionCriterion (X : Type) [TopologicalSpace X] : Prop :=
  ∀ R : Setoid X, OpenSaturations R → LocalCuts R → LocalTransversals R

/- An ultrafilter finer than a pushforward lifts to an ultrafilter
finer than the original filter. No topology is required. -/
omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem lift_map (f : X → Y) (F : Filter X) (v : Ultrafilter Y)
    (h : (v : Filter Y) ≤ F.map f) :
    ∃ u : Ultrafilter X, (u : Filter X) ≤ F ∧ u.map f = v := by
  have hn : (F ⊓ comap f (v : Filter Y)).NeBot := by
    refine inf_neBot_iff.mpr ?_
    intro A ha B hb
    obtain ⟨C,hc,hsub⟩ := mem_comap.mp hb
    have him : f '' A ∈ (v : Filter Y) := h (image_mem_map ha)
    obtain ⟨y,⟨a,ha',rfl⟩,hy⟩ := Filter.nonempty_of_mem (inter_mem him hc)
    exact ⟨a, ha', hsub hy⟩
  obtain ⟨u,hu⟩ := exists_ultrafilter_iff.mpr hn
  obtain ⟨h₁,h₂⟩ := le_inf_iff.mp hu
  exact ⟨u,h₁,Ultrafilter.eq_of_le (map_le_iff_le_comap.mpr h₂)⟩

theorem open_of_fibration {f : X → Y} (h : DiscreteFibration f) : IsOpenMap f := by
  apply isOpenMap_iff_nhds_le.mpr
  intro x
  apply le_iff_ultrafilter.mpr
  intro v hv
  obtain ⟨u, ⟨hu, rfl⟩, -⟩ := h x v hv
  exact map_mono hu

/-- Two lifts would arise from any cut whose two sides have intersecting
image filters at the same point. -/
theorem cuts_of_fibration {f : X → Y} (hc : Continuous f) (h : DiscreteFibration f) :
    LocalCuts (Setoid.ker f) := by
  intro x A
  have hd : Disjoint (map f (𝓝 x ⊓ 𝓟 A)) (map f (𝓝 x ⊓ 𝓟 Aᶜ)) := by
    by_contra hn
    obtain ⟨v,hv⟩ := exists_ultrafilter_iff.mpr (neBot_iff.mpr (mt _root_.disjoint_iff.mpr hn))
    obtain ⟨u,hu,huv⟩ := lift_map f _ v (le_inf_iff.mp hv).1
    obtain ⟨w,hw,hwv⟩ := lift_map f _ v (le_inf_iff.mp hv).2
    have hux : (u : Filter X) ≤ 𝓝 x := (le_inf_iff.mp hu).1
    have hwx : (w : Filter X) ≤ 𝓝 x := (le_inf_iff.mp hw).1
    have hvx : (v : Filter Y) ≤ 𝓝 (f x) := by
      rw [← huv, Ultrafilter.coe_map]
      exact (map_mono hux).trans (hc.tendsto x)
    have he := (h x v hvx).unique (y₁ := u) (y₂ := w) ⟨hux,huv⟩ ⟨hwx,hwv⟩
    have hua : A ∈ u := le_principal_iff.mp (le_inf_iff.mp hu).2
    have hwa : Aᶜ ∈ w := le_principal_iff.mp (le_inf_iff.mp hw).2
    exact Ultrafilter.compl_mem_iff_notMem.mp hwa (he ▸ hua)
  obtain ⟨B,hb,C,hc',hbc⟩ := Filter.disjoint_iff.mp hd
  refine ⟨_, inter_mem (mem_inf_principal.mp (mem_map.mp hb))
    (mem_inf_principal.mp (mem_map.mp hc')), ?_⟩
  intro a ha b hb' hab haA
  by_contra hbA
  have he : f a = f b := hab
  exact disjoint_left.mp hbc (he ▸ (show f a ∈ B from ha.1 haA)) (hb'.2 hbA)

theorem fibration_of_cuts {f : X → Y} (ho : IsOpenMap f) (h : LocalCuts (Setoid.ker f)) :
    DiscreteFibration f := by
  intro x v hv
  obtain ⟨u,hu,huv⟩ := lift_map f (𝓝 x) v (hv.trans (ho.nhds_le x))
  refine ⟨u, ⟨hu,huv⟩, ?_⟩
  rintro w ⟨hw,hwv⟩
  have inc (a b : Ultrafilter X) (ha : (a : Filter X) ≤ 𝓝 x)
      (hb : (b : Filter X) ≤ 𝓝 x) (he : a.map f = b.map f) (A : Set X) (haA : A ∈ a) :
      A ∈ b := by
    obtain ⟨U,hU,hcut⟩ := h x A
    have him : f '' (U ∩ A) ∈ (a.map f : Filter Y) :=
      image_mem_map (inter_mem (ha hU) haA)
    rw [he, Ultrafilter.coe_map, mem_map] at him
    refine mem_of_superset (inter_mem (hb hU) him) ?_
    rintro z ⟨hz, y, ⟨hy,hya⟩, hyz⟩
    exact hcut y hy z hz hyz hya
  exact Ultrafilter.ext fun A =>
    ⟨inc w u hw hu (hwv.trans huv.symm) A, inc u w hu hw (huv.trans hwv.symm) A⟩

theorem fibration_iff {f : X → Y} (hc : Continuous f) :
    DiscreteFibration f ↔ IsOpenMap f ∧ LocalCuts (Setoid.ker f) :=
  ⟨fun h => ⟨open_of_fibration h, cuts_of_fibration hc h⟩, fun h => fibration_of_cuts h.1 h.2⟩

theorem local_iff {f : X → Y} (hc : Continuous f) :
    IsLocalHomeomorph f ↔ IsOpenMap f ∧ LocalTransversals (Setoid.ker f) := by
  constructor
  · intro h
    refine ⟨h.isOpenMap, fun x => ?_⟩
    obtain ⟨U,hu,hx,hi⟩ := h.isLocallyInjective x
    exact ⟨U,hu.mem_nhds hx, fun _ ha _ hb he => hi ha hb he⟩
  · rintro ⟨ho, ht⟩
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro x
    obtain ⟨V,hv,hv'⟩ := ht x
    obtain ⟨U,hu,hou,hx⟩ := mem_nhds_iff.mp hv
    have hi : InjOn f U := fun _ ha _ hb he => hv' _ (hu ha) _ (hu hb) he
    exact ⟨U,hou.mem_nhds hx, IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hc.comp continuous_subtype_val) hi.injective (ho.restrict hou)⟩

theorem local_fibration {f : X → Y} (h : IsLocalHomeomorph f) : DiscreteFibration f := by
  apply fibration_of_cuts h.isOpenMap
  intro x A
  obtain ⟨U,hu,hi⟩ := ((local_iff h.continuous).mp h).2 x
  exact ⟨U,hu, fun a ha b hb he hA => (hi a ha b hb he) ▸ hA⟩

/-- Problem 4, margin 837. The left side is intrinsic to the domain. -/
theorem problem4 (X : Type) [TopologicalSpace X] :
    PartitionCriterion X ↔
    ∀ (Y : Type) [TopologicalSpace Y] (f : X → Y), Continuous f →
      (IsLocalHomeomorph f ↔ DiscreteFibration f) := by
  constructor
  · intro h Y t f hc
    refine ⟨local_fibration, fun hf => (local_iff hc).mpr ?_⟩
    have ho := open_of_fibration hf
    have hs : OpenSaturations (Setoid.ker f) := fun A ha => (ho A ha).preimage hc
    exact ⟨ho,h _ hs (cuts_of_fibration hc hf)⟩
  · intro h R hs hcut
    letI : Setoid X := R
    let q : X → Quotient R := Quotient.mk'
    have hc : Continuous q := continuous_quotient_mk'
    have ho : IsOpenMap q := by
      intro A ha
      apply (isQuotientMap_quotient_mk' (s := R)).isOpen_preimage.mp
      have he : q ⁻¹' (q '' A) = {b | ∃ a ∈ A, R.r a b} := by
        ext b
        exact ⟨fun ⟨a,ha',he⟩ => ⟨a,ha',Quotient.exact he⟩,
          fun ⟨a,ha',he⟩ => ⟨a,ha',Quotient.sound he⟩⟩
      exact he.symm ▸ hs A ha
    have hd : DiscreteFibration q := by
      apply fibration_of_cuts ho
      intro x A
      obtain ⟨U,hu,hU⟩ := hcut x A
      exact ⟨U,hu,fun a ha b hb he => hU a ha b hb (Quotient.exact he)⟩
    have ht := ((local_iff hc).mp ((h _ q hc).mpr hd)).2
    intro x
    obtain ⟨U,hu,hU⟩ := ht x
    exact ⟨U,hu,fun a ha b hb he => hU a ha b hb (Quotient.sound he)⟩

#print axioms fibration_iff
#print axioms local_iff
#print axioms local_fibration
#print axioms problem4
end SpecialMaps
