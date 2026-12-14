import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# D-spaces and countable compactness

Todd Eisworth, *On D-spaces*, Question 10 (margin 345).
The countable union theorem is due to Juhász and Szentmiklóssy.
This proof minimizes the set of occupied layers by countably many steps.
-/

open Set Topology

namespace TopologyII.DSpaces

variable {X : Type*} [TopologicalSpace X]

/-- At each point some open neighborhood meets D only, possibly, in that point.
Outside D this gives openness of the complement. On D it gives discreteness. -/
def ClosedDiscrete (D : Set X) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ D, y ∈ U → y = x

/-- Eisworth's definition with open neighborhood assignments. -/
def DSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ N : X → Set X, (∀ x, IsOpen (N x)) → (∀ x, x ∈ N x) →
    ∃ D : Set X, ClosedDiscrete D ∧ ∀ x, ∃ d ∈ D, x ∈ N d

/-- Countable compactness in the decreasing closed set formulation. -/
def CountablyCompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ F : ℕ → Set X, Antitone F → (∀ n, IsClosed (F n)) →
    (∀ n, (F n).Nonempty) → (⋂ n, F n).Nonempty

theorem closedDiscrete_iff (D : Set X) : ClosedDiscrete D ↔
    IsClosed D ∧ ∀ x ∈ D, ∃ U : Set X, IsOpen U ∧ U ∩ D = {x} := by
  constructor
  · intro h
    constructor
    · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
      obtain ⟨U, hu, hxU, hU⟩ := h x
      exact Filter.mem_of_superset (hu.mem_nhds hxU)
        (fun y hy hyd => hx ((hU y hyd hy) ▸ hyd))
    · intro x hx
      obtain ⟨U, hu, hxU, hU⟩ := h x
      refine ⟨U, hu, ?_⟩
      ext y
      exact ⟨fun hy => hU y hy.2 hy.1, by rintro rfl; exact ⟨hxU, hx⟩⟩
  · rintro ⟨hc, hd⟩ x
    by_cases hx : x ∈ D
    · obtain ⟨U, hu, he⟩ := hd x hx
      have hh : x ∈ U ∩ D := he.symm ▸ (mem_singleton x)
      refine ⟨U, hu, hh.1, fun y hy hyu => ?_⟩
      have hm : y ∈ U ∩ D := ⟨hyu, hy⟩
      rwa [he] at hm
    · exact ⟨Dᶜ, hc.isOpen_compl, hx, fun _ hy hyu => False.elim (hyu hy)⟩

theorem compact_dSpace [T1Space X] [CompactSpace X] : DSpace X := by
  intro N ho hn
  obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover N
    (fun x _ => (ho x).mem_nhds (hn x))
  refine ⟨s, ?_, ?_⟩
  swap
  · intro x
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨i, hi, hx⟩
  intro x
  refine ⟨((s : Set X) \ {x})ᶜ, (s.finite_toSet.diff).isClosed.isOpen_compl,
    fun h => h.2 rfl, ?_⟩
  exact fun y hy h => by_contra fun hne => h ⟨hy, hne⟩

theorem finite_of_closedDiscrete (hc : CountablyCompact X)
    {D : Set X} (hd : ClosedDiscrete D) : D.Finite := by
  by_contra h
  let f := Set.Infinite.natEmbedding D h
  let F : ℕ → Set X := fun n => {x | ∃ m ≥ n, (f m).val = x}
  have anti : Antitone F := by
    intro n m hnm x hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨k, hnm.trans hk, rfl⟩
  have cl (n : ℕ) : IsClosed (F n) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨U, hu, hxu, hU⟩ := hd x
    obtain ⟨_, hyu, k, hk, rfl⟩ := mem_closure_iff.mp hx U hu hxu
    exact ⟨k, hk, hU _ (f k).property hyu⟩
  obtain ⟨x, hx⟩ := hc F anti cl (fun n => ⟨_, n, le_rfl, rfl⟩)
  obtain ⟨m, _, hm⟩ := mem_iInter.mp hx 0
  obtain ⟨k, hk, he⟩ := mem_iInter.mp hx (m+1)
  exact (Nat.ne_of_lt hk) (f.injective (Subtype.ext (hm.trans he.symm)))

/-- The nonaccumulation formulation also applies to subsets of subspaces. -/
def IsolatedFrom (D : Set X) (x : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ D, y ∈ U → y = x

theorem open_isolated [T1Space X] (D : Set X) : IsOpen {x | IsolatedFrom D x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨U, ho, hu, he⟩ := hx
  refine Filter.mem_of_superset (ho.mem_nhds hu) ?_
  intro y hy
  by_cases h : y = x
  · subst y
    exact ⟨U, ho, hu, he⟩
  · exact ⟨U \ {x}, ho.sdiff isClosed_singleton, ⟨hy, h⟩,
      fun z hz hzu => False.elim (hzu.2 (he _ hz hzu.1))⟩

/-- Apply the D property on S. Centers outside the closed set F receive
the complement of F and therefore do not cover any points of F. -/
theorem centers_on_closed {S F : Set X} (hs : DSpace S) (hf : IsClosed F)
    (N : X → Set X) (ho : ∀ x, IsOpen (N x)) (hn : ∀ x, x ∈ N x) :
    ∃ D : Set X, D ⊆ F ∩ S ∧ (∀ x ∈ S, IsolatedFrom D x) ∧
      ∀ x ∈ F ∩ S, ∃ d ∈ D, x ∈ N d := by
  classical
  let V : S → Set X := fun x => if x.val ∈ F then N x.val else Fᶜ
  have op (x : S) : IsOpen (V x) := by
    unfold V
    split
    · exact ho _
    · exact hf.isOpen_compl
  have hv (x : S) : x.val ∈ V x := by
    unfold V
    split
    · exact hn _
    · assumption
  obtain ⟨E, hd, he⟩ := hs (fun x => Subtype.val ⁻¹' V x)
    (fun x => (op x).preimage continuous_subtype_val) hv
  refine ⟨(Subtype.val '' E) ∩ F, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨d, _, rfl⟩, h⟩
    exact ⟨h, d.property⟩
  · intro x hx
    obtain ⟨U, hu, hxu, hi⟩ := hd ⟨x, hx⟩
    obtain ⟨W, hw, heq⟩ := isOpen_induced_iff.mp hu
    subst U
    refine ⟨W, hw, hxu, ?_⟩
    rintro _ ⟨⟨d, hde, rfl⟩, _⟩ hdw
    exact congrArg Subtype.val (hi d hde hdw)
  · rintro x ⟨hx, hxs⟩
    obtain ⟨d, hdE, hxd⟩ := he ⟨x, hxs⟩
    change x ∈ V d at hxd
    unfold V at hxd
    split at hxd
    · exact ⟨d.val, ⟨mem_image_of_mem _ hdE, by assumption⟩, hxd⟩
    · exact False.elim (hxd hx)

section Covers

variable {ι : Type*} {U : ι → Set X}

/-- A closed set escaping every individual member of the cover. -/
def Escapes (U : ι → Set X) (F : Set X) : Prop :=
  IsClosed F ∧ ∀ i, ¬ F ⊆ U i

/-- Greedily avoid the n-th layer if a closed escaping refinement does so.
Countable compactness preserves escape from each fixed open set at the limit. -/
theorem minimal_layers (hc : CountablyCompact X) (S : ℕ → Set X)
    (ho : ∀ i, IsOpen (U i)) (h : Escapes U univ) :
    ∃ F, Escapes U F ∧ ∀ G, Escapes U G → G ⊆ F →
      ∀ n, (F ∩ S n).Nonempty → (G ∩ S n).Nonempty := by
  classical
  let E := {A : Set X // Escapes U A}
  have step : ∀ n (A : E), ∃ B : E, B.val ⊆ A.val ∧
      ((B.val ∩ S n).Nonempty → ∀ C : E, C.val ⊆ A.val → (C.val ∩ S n).Nonempty) := by
    intro n A
    by_cases ha : ∃ C : E, C.val ⊆ A.val ∧ ¬ (C.val ∩ S n).Nonempty
    · obtain ⟨C, hca, hd⟩ := ha
      exact ⟨C, hca, fun hm => False.elim (hd hm)⟩
    · exact ⟨A, Subset.rfl, fun _ C hca => by_contra fun hh => ha ⟨C, hca, hh⟩⟩
  choose nextSet sub avoid using step
  let f : ℕ → E := Nat.rec ⟨univ, h⟩ nextSet
  let g : ℕ → Set X := fun n => (f n).val
  have anti : Antitone g := antitone_nat_of_succ_le fun n => sub n (f n)
  refine ⟨⋂ n, g n, ⟨isClosed_iInter (fun n => (f n).property.1), ?_⟩, ?_⟩
  · intro i
    have non (n : ℕ) : (g n ∩ (U i)ᶜ).Nonempty := by
      obtain ⟨x, hx, hi⟩ := Set.not_subset.mp ((f n).property.2 i)
      exact ⟨x, hx, hi⟩
    obtain ⟨x, hx⟩ := hc (fun n => g n ∩ (U i)ᶜ)
      (fun _ _ hnm _ hx => ⟨anti hnm hx.1, hx.2⟩)
      (fun n => (f n).property.1.inter (ho i).isClosed_compl) non
    exact fun hsub => (mem_iInter.mp hx 0).2
      (hsub (mem_iInter.mpr fun n => (mem_iInter.mp hx n).1))
  · rintro G hg hgf n ⟨x, hx, hxs⟩
    exact avoid n (f n) ⟨x, mem_iInter.mp hx (n+1), hxs⟩
      ⟨G, hg⟩ (hgf.trans (iInter_subset g n))

/-- The selected centers have no accumulation point in S. Their accumulation
set is a closed subset of F missing S, so minimality bounds it by a single
cover member. The remaining centers are closed discrete, hence finite. -/
theorem bounded_layer [T1Space X] [LinearOrder ι] [Nonempty ι]
    (hc : CountablyCompact X) {S F : Set X} (hs : DSpace S) (hf : IsClosed F)
    (hmin : ∀ G, Escapes U G → G ⊆ F → (G ∩ S).Nonempty)
    (ho : ∀ i, IsOpen (U i)) (hm : Monotone U)
    (r : X → ι) (hr : ∀ x, x ∈ U (r x)) (hle : ∀ x i, x ∈ U i → r x ≤ i) :
    ∃ i, F ∩ S ⊆ U i := by
  obtain ⟨D, hdf, hd, hcov⟩ := centers_on_closed hs hf (fun x => U (r x))
    (fun _ => ho _) hr
  let G := {x | IsolatedFrom D x}ᶜ
  have hgf : G ⊆ F := by
    intro x hx
    by_contra hxf
    exact hx ⟨Fᶜ, hf.isOpen_compl, hxf, fun _ hy hyf => False.elim (hyf (hdf hy).1)⟩
  have hbound : ∃ i, G ⊆ U i := by
    by_contra! h
    obtain ⟨x, hx, hxs⟩ := hmin G ⟨(open_isolated D).isClosed_compl, h⟩ hgf
    exact hx (hd x hxs)
  obtain ⟨i, hi⟩ := hbound
  have hdisc : ClosedDiscrete (D \ U i) := by
    intro x
    by_cases hxi : x ∈ U i
    · exact ⟨U i, ho i, hxi, fun _ hy hyi => False.elim (hy.2 hyi)⟩
    · have hix : IsolatedFrom D x := by_contra fun h => hxi (hi h)
      obtain ⟨V, hv, hxv, hiso⟩ := hix
      exact ⟨V, hv, hxv, fun _ hy => hiso _ hy.1⟩
  obtain ⟨j, hj⟩ := ((finite_of_closedDiscrete hc hdisc).image r).bddAbove
  refine ⟨max i j, ?_⟩
  intro x hx
  obtain ⟨d, hdn, hxd⟩ := hcov x hx
  apply hm _ hxd
  by_cases hdi : d ∈ U i
  · exact (hle d i hdi).trans (le_max_left _ _)
  · exact (hj (mem_image_of_mem r (show d ∈ D \ U i from ⟨hdn, hdi⟩))).trans
      (le_max_right _ _)

/-- Every well-ordered increasing open cover has a member covering X. -/
theorem increasing_cover [T1Space X] [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι]
    (hc : CountablyCompact X) (S : ℕ → Set X) (hs : ∀ n, DSpace (S n))
    (hS : ∀ x, ∃ n, x ∈ S n)
    (ho : ∀ i, IsOpen (U i)) (hm : Monotone U) (hu : ∀ x, ∃ i, x ∈ U i) :
    ∃ i, univ ⊆ U i := by
  classical
  by_contra! hbad
  obtain ⟨F, hf, hmin⟩ := minimal_layers hc S ho ⟨isClosed_univ, hbad⟩
  let t (x : X) := {i | x ∈ U i}
  have ht (x : X) : (t x).Nonempty := hu x
  let r (x : X) := wellFounded_lt.min (t x) (ht x)
  have hr (x : X) : x ∈ U (r x) := wellFounded_lt.min_mem (t x) (ht x)
  have hle (x : X) (i : ι) (hi : x ∈ U i) : r x ≤ i :=
    le_of_not_gt (wellFounded_lt.not_lt_min (t x) (ht x) hi)
  have hb (n : ℕ) : ∃ i, F ∩ S n ⊆ U i := by
    by_cases hn : (F ∩ S n).Nonempty
    · exact bounded_layer hc (hs n) hf.1 (fun G hg hgF => hmin G hg hgF n hn)
        ho hm r hr hle
    · exact ⟨Classical.arbitrary ι, fun x hx => False.elim (hn ⟨x, hx⟩)⟩
  choose i hi using hb
  let B (n : ℕ) : ι := Nat.rec (i 0) (fun k a => max a (i (k+1))) n
  have hbmono : Monotone B := monotone_nat_of_le_succ (fun _ => le_max_left _ _)
  have hbge (n : ℕ) : i n ≤ B n := by
    cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let C (n : ℕ) := F ∩ (U (B n))ᶜ
  have ha : Antitone C :=
    fun _ _ hnm _ hx => ⟨hx.1, fun h => hx.2 (hm (hbmono hnm) h)⟩
  have hn (n : ℕ) : (C n).Nonempty := by
    obtain ⟨x, hx, hu'⟩ := Set.not_subset.mp (hf.2 (B n))
    exact ⟨x, hx, hu'⟩
  obtain ⟨x, hx⟩ := hc C ha (fun _ => hf.1.inter (ho _).isClosed_compl) hn
  obtain ⟨n, hxn⟩ := hS x
  have hw := mem_iInter.mp hx n
  exact hw.2 (hm (hbge n) (hi n ⟨hw.1, hxn⟩))

end Covers

/-- Question 10, margin 345. No closedness of the D subspaces is required.
For a well-ordered cover, first bound the indices needed. Removing the last
open set permits well-founded descent to a smaller bound. -/
theorem compact_of_countablyCompact_countable_union_dSpaces [T1Space X]
    (hc : CountablyCompact X) (S : ℕ → Set X) (hs : ∀ n, DSpace (S n))
    (hS : ∀ x, ∃ n, x ∈ S n) : CompactSpace X := by
  classical
  constructor
  refine isCompact_iff_finite_subcover.mpr ?_
  intro ι U ho hu
  rcases isEmpty_or_nonempty ι with hempty | hne
  · refine ⟨∅, ?_⟩
    intro x hx
    obtain ⟨i, _⟩ := mem_iUnion.mp (hu hx)
    exact isEmptyElim i
  obtain ⟨ord, hwf⟩ := exists_wellOrder ι
  let W (i : ι) := ⋃ j ≤ i, U j
  have ow (i) : IsOpen (W i) := isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j
  have mw : Monotone W := by
    intro i j hij x hx
    obtain ⟨k, hk, h⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k, hk.trans hij, h⟩
  have cw (x : X) : ∃ i, x ∈ W i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hu (mem_univ x))
    exact ⟨i, mem_iUnion₂.mpr ⟨i, le_rfl, hi⟩⟩
  obtain ⟨b, hb⟩ := increasing_cover hc S hs hS ow mw cw
  have fin (i : ι) : ∀ F : Set X, IsClosed F → F ⊆ W i →
      ∃ s : Finset ι, F ⊆ ⋃ j ∈ s, U j := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro F hF hf
      by_cases h : F ⊆ U i
      · exact ⟨{i}, fun x hx => mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self _, h hx⟩⟩
      let G := F ∩ (U i)ᶜ
      have hg : IsClosed G := hF.inter (ho i).isClosed_compl
      have earlier (x : X) (hx : x ∈ G) : ∃ j : Set.Iio i, x ∈ W j.val := by
        obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp (hf hx.1)
        have hj' : j < i := lt_of_le_of_ne hj (fun he => hx.2 (he ▸ hjx))
        exact ⟨⟨j, hj'⟩, mem_iUnion₂.mpr ⟨j, le_rfl, hjx⟩⟩
      obtain ⟨x, hx, hxi⟩ := Set.not_subset.mp h
      obtain ⟨j₀, _⟩ := earlier x ⟨hx, hxi⟩
      haveI : Nonempty (Set.Iio i) := ⟨j₀⟩
      let V (j : Set.Iio i) := W j.val ∪ Gᶜ
      have ov (j) : IsOpen (V j) := (ow _).union hg.isOpen_compl
      have mv : Monotone V := fun _ _ hab => union_subset_union (mw hab) Subset.rfl
      have cv (y : X) : ∃ j, y ∈ V j := by
        by_cases hy : y ∈ G
        · obtain ⟨j, hj⟩ := earlier y hy
          exact ⟨j, Or.inl hj⟩
        · exact ⟨j₀, Or.inr hy⟩
      obtain ⟨j, hj⟩ := increasing_cover hc S hs hS ov mv cv
      have hgj : G ⊆ W j.val := fun y hy =>
        (hj (mem_univ y) : y ∈ W j.val ∪ Gᶜ).resolve_right (fun hny => hny hy)
      obtain ⟨s, hs'⟩ := ih j.val j.property G hg hgj
      refine ⟨insert i s, ?_⟩
      intro y hy
      by_cases he : y ∈ U i
      · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, he⟩
      · obtain ⟨k, hk, hky⟩ := mem_iUnion₂.mp (hs' ⟨hy, he⟩)
        exact mem_iUnion₂.mpr ⟨k, Finset.mem_insert_of_mem hk, hky⟩
  exact fin b univ isClosed_univ hb


/-- Countably many D subspaces suffice when each partial union is closed.
This includes the union of two D subspaces when the first is closed. -/
theorem dSpace_of_closed_prefixes (S : ℕ → Set X) (hs : ∀ n, DSpace (S n))
    (hS : ∀ x, ∃ n, x ∈ S n) (hp : ∀ n, IsClosed (⋃ i ≤ n, S i)) :
    DSpace X := by
  classical
  intro N ho hn
  let W (D : Set X) := ⋃ d ∈ D, N d
  have ow (D) : IsOpen (W D) := isOpen_iUnion fun d => isOpen_iUnion fun _ => ho d
  have mw : Monotone W := by
    intro D E h x hx
    obtain ⟨d, hd, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨d, h hd, hx⟩
  let stage (n : ℕ) := {D : Set X // ClosedDiscrete D ∧ ∀ i < n, S i ⊆ W D}
  have grow (n) (D : stage n) : ∃ E : stage (n+1), D.val ⊆ E.val ∧
      E.val ∩ W D.val ⊆ D.val := by
    let F := (W D.val)ᶜ
    have hc : IsClosed (F ∩ S n) := by
      have he : F ∩ S n = F ∩ (⋃ i ≤ n, S i) := by
        ext x
        constructor
        · exact fun h => ⟨h.1, mem_iUnion₂.mpr ⟨n, le_rfl, h.2⟩⟩
        · rintro ⟨hx, h⟩
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp h
          rcases hi.eq_or_lt with rfl | hlt
          · exact ⟨hx, hxi⟩
          · exact False.elim (hx (D.property.2 i hlt hxi))
      rw [he]
      exact (ow _).isClosed_compl.inter (hp n)
    obtain ⟨A, ha, hd, hcov⟩ := centers_on_closed (hs n) (ow D.val).isClosed_compl N ho hn
    have hda : ClosedDiscrete A := by
      intro x
      by_cases hx : x ∈ F ∩ S n
      · exact hd x hx.2
      · exact ⟨_, hc.isOpen_compl, hx, fun y hy h => False.elim (h (ha hy))⟩
    have hu : ClosedDiscrete (D.val ∪ A) := by
      intro x
      obtain ⟨U, ou, xu, hu⟩ := D.property.1 x
      obtain ⟨V, ov, xv, hv⟩ := hda x
      exact ⟨U ∩ V, ou.inter ov, ⟨xu, xv⟩, fun y hy h =>
        hy.elim (fun h' => hu y h' h.1) (fun h' => hv y h' h.2)⟩
    have hw : ∀ i < n+1, S i ⊆ W (D.val ∪ A) := by
      intro i hi x hx
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
      · by_cases hwx : x ∈ W D.val
        · exact mw subset_union_left hwx
        · obtain ⟨d, hda', hxd⟩ := hcov x ⟨hwx, hx⟩
          exact mem_iUnion₂.mpr ⟨d, Or.inr hda', hxd⟩
      · exact mw subset_union_left (D.property.2 i hlt hx)
    refine ⟨⟨D.val ∪ A, hu, hw⟩, subset_union_left, ?_⟩
    exact fun _ h => h.1.resolve_right (fun hy => (ha hy).1 h.2)
  choose nextD incr stable using grow
  have h0 : ClosedDiscrete (∅ : Set X) :=
    fun x => ⟨univ, isOpen_univ, mem_univ x, fun _ hy _ => False.elim hy⟩
  let d : ∀ n, stage n := Nat.rec (motive := stage)
    ⟨∅, h0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩ nextD
  let D (n : ℕ) := (d n).val
  have md : Monotone D := monotone_nat_of_le_succ (fun n => incr n (d n))
  have stay (n m : ℕ) (h : n ≤ m) : D m ∩ W (D n) ⊆ D n := by
    induction m, h using Nat.le_induction with
    | base => exact inter_subset_left
    | succ m hm ih =>
      exact fun _ hx => ih ⟨stable m (d m) ⟨hx.1, mw (md hm) hx.2⟩, hx.2⟩
  have covers (x : X) : ∃ n, x ∈ W (D n) := by
    obtain ⟨i, hi⟩ := hS x
    exact ⟨i+1, (d (i+1)).property.2 i (Nat.lt_succ_self _) hi⟩
  refine ⟨⋃ n, D n, ?_, ?_⟩
  · intro x
    obtain ⟨n, hx⟩ := covers x
    obtain ⟨U, ou, hxu, hu⟩ := (d n).property.1 x
    refine ⟨U ∩ W (D n), ou.inter (ow _), ⟨hxu, hx⟩, ?_⟩
    intro y hy hyu
    obtain ⟨m, hm⟩ := mem_iUnion.mp hy
    rcases le_total m n with h | h
    · exact hu y (md h hm) hyu.1
    · exact hu y (stay n m h ⟨hm, hyu.2⟩) hyu.1
  · intro x
    obtain ⟨n, hx⟩ := covers x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    exact ⟨y, mem_iUnion_of_mem n hy, hxy⟩

/-- In particular, a σ-compact Hausdorff space is a D-space. -/
theorem sigmaCompact_dSpace [T2Space X] [SigmaCompactSpace X] : DSpace X := by
  apply dSpace_of_closed_prefixes (compactCovering X)
  · intro n
    haveI : CompactSpace (compactCovering X n) :=
      isCompact_iff_compactSpace.mp (isCompact_compactCovering X n)
    exact compact_dSpace
  · exact exists_mem_compactCovering
  · intro n
    have he : (⋃ i ≤ n, compactCovering X i) = compactCovering X n := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp hx
        exact compactCovering_subset X hi hix
      · exact fun hx => mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩
    rw [he]
    exact (isCompact_compactCovering X n).isClosed

/-- Identification with the countable cover formulation used in Chapter 10. -/
theorem countablyCompact_iff :
    CountablyCompact X ↔
      ∀ U : ℕ → Set X, (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
        ∃ n : ℕ, ∀ x, ∃ i ≤ n, x ∈ U i := by
  constructor
  · intro h U ho hu
    by_contra hb
    let F (n : ℕ) := (⋃ i ≤ n, U i)ᶜ
    have anti : Antitone F := by
      intro i j hij x hx h'
      obtain ⟨k, hk, hku⟩ := mem_iUnion₂.mp h'
      exact hx (mem_iUnion₂.mpr ⟨k, hk.trans hij, hku⟩)
    have hc (n : ℕ) : IsClosed (F n) :=
      (isOpen_iUnion fun i => isOpen_iUnion fun _ => ho i).isClosed_compl
    have hn (n : ℕ) : (F n).Nonempty := by
      by_contra hs
      apply hb
      refine ⟨n, fun x => ?_⟩
      by_contra hh
      apply hs
      refine ⟨x, fun hx => ?_⟩
      obtain ⟨k, hk, hku⟩ := mem_iUnion₂.mp hx
      exact hh ⟨k, hk, hku⟩
    obtain ⟨x, hx⟩ := h F anti hc hn
    obtain ⟨n, hx'⟩ := hu x
    exact (mem_iInter.mp hx n) (mem_iUnion₂.mpr ⟨n, le_rfl, hx'⟩)
  · intro h F anti hc hn
    by_contra hs
    have hu (x : X) : ∃ i, x ∈ (F i)ᶜ := by
      by_contra hh
      exact hs ⟨x, mem_iInter.mpr fun i => by_contra fun hx => hh ⟨i, hx⟩⟩
    obtain ⟨n, hcov⟩ := h (fun i => (F i)ᶜ) (fun i => (hc i).isOpen_compl) hu
    obtain ⟨x, hx⟩ := hn n
    obtain ⟨i, hi, hxi⟩ := hcov x
    exact hxi (anti hi hx)

#print axioms countablyCompact_iff
#print axioms closedDiscrete_iff
#print axioms compact_dSpace
#print axioms compact_of_countablyCompact_countable_union_dSpaces
#print axioms dSpace_of_closed_prefixes
#print axioms sigmaCompact_dSpace

end TopologyII.DSpaces
