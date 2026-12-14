import Mathlib.Data.Set.Card
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Clopen

/-!
# Chapter 17 — selections for hyperspaces

Question 17 uses the terminology on p. 167 of the chapter. The hypothesis is
that singletons are intersections of clopens, i.e. clopens separate points.
We give a direct construction on all nonempty compact sets.
-/

open Set TopologicalSpace Topology

namespace HyperspaceSelections

universe u v
variable {X : Type u} [TopologicalSpace X]

/-- Nonempty closed subsets. -/
structure ClosedSet (X : Type u) [TopologicalSpace X] where
  carrier : Set X
  ne : carrier.Nonempty
  closed : IsClosed carrier

/-- The Vietoris generators from p. 161. -/
def bracket (V : Set (Set X)) : Set (ClosedSet X) :=
  {S | S.carrier ⊆ ⋃₀ V ∧ ∀ U ∈ V, (S.carrier ∩ U).Nonempty}

instance : TopologicalSpace (ClosedSet X) :=
  generateFrom {W | ∃ V : Set (Set X), V.Finite ∧ (∀ U ∈ V, IsOpen U) ∧ W = bracket V}

theorem bracket_open {V : Set (Set X)} (hV : V.Finite) (ho : ∀ U ∈ V, IsOpen U) :
    IsOpen (bracket V) :=
  isOpen_generateFrom_of_mem ⟨V, hV, ho, rfl⟩

theorem upper_open {U : Set X} (ho : IsOpen U) :
    IsOpen {S : ClosedSet X | S.carrier ⊆ U} := by
  have E : {S : ClosedSet X | S.carrier ⊆ U} = bracket {U} := by
    ext S
    simp only [bracket, mem_setOf_eq, sUnion_singleton, mem_singleton_iff, forall_eq]
    exact ⟨fun h => ⟨h, S.ne.imp fun _ hx => ⟨hx, h hx⟩⟩, And.left⟩
  rw [E]
  exact bracket_open (finite_singleton _) (by rintro _ rfl; exact ho)

theorem hit_open {U : Set X} (ho : IsOpen U) :
    IsOpen {S : ClosedSet X | (S.carrier ∩ U).Nonempty} := by
  have E : {S : ClosedSet X | (S.carrier ∩ U).Nonempty} = bracket {U, univ} := by
    ext S
    simp [bracket, S.ne]
  rw [E]
  apply bracket_open ((finite_singleton _).insert _)
  simp [ho]

/-- Selections use the actual subspace topology of the indicated family. -/
def Selects (D : Set (ClosedSet X)) : Prop :=
  ∃ f : D → X, Continuous f ∧ ∀ S, f S ∈ S.val.carrier

def compactFamily (X : Type u) [TopologicalSpace X] : Set (ClosedSet X) :=
  {S | IsCompact S.carrier}

def finiteFamily (X : Type u) [TopologicalSpace X] (n : ℕ) : Set (ClosedSet X) :=
  {S | S.carrier.Finite ∧ S.carrier.ncard ≤ n}

theorem Selects.restrict {C D : Set (ClosedSet X)} (h : Selects D) (hs : C ⊆ D) :
    Selects C := by
  obtain ⟨f, hf, hmem⟩ := h
  let i : C → D := fun S => ⟨S.val, hs S.property⟩
  exact ⟨f ∘ i, hf.comp (continuous_subtype_val.subtype_mk _), fun S => hmem (i S)⟩

/-- Michael's sufficient condition in Question 1, for an arbitrary subfamily. -/
theorem selection_compose {Y : Type v} [TopologicalSpace Y] {D : Set (ClosedSet X)}
    (h : Selects D) {Φ : Y → D} (hΦ : Continuous Φ) :
    ∃ f : Y → X, Continuous f ∧ ∀ y, f y ∈ (Φ y).val.carrier := by
  obtain ⟨g, hg, hm⟩ := h
  exact ⟨g ∘ Φ, hg.comp hΦ, fun y => hm (Φ y)⟩

/-- Chapter convention on p. 167. This is often called total separation. -/
def ClopenSeparated (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x y : X, x ≠ y → ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ y ∉ U

theorem clopen_separation_iff :
    ClopenSeparated X ↔ ∀ x : X, ∃ C : Set (Set X),
      (∀ U ∈ C, IsClopen U) ∧ ⋂₀ C = {x} := by
  constructor
  · intro h x
    refine ⟨{U | IsClopen U ∧ x ∈ U}, fun _ hU => hU.1, ?_⟩
    ext y
    constructor
    · intro hy
      by_contra hn
      obtain ⟨U, hU, hx, hy'⟩ := h x y (fun e => hn e.symm)
      exact hy' (mem_sInter.mp hy _ ⟨hU, hx⟩)
    · rintro rfl
      exact mem_sInter.mpr fun _ hU => hU.2
  · intro h x y hxy
    obtain ⟨C, hC, e⟩ := h x
    have hx : x ∈ ⋂₀ C := e.symm ▸ mem_singleton _
    have hy : y ∉ ⋂₀ C := by rw [e]; exact hxy.symm
    rw [mem_sInter] at hy
    obtain ⟨U, hu⟩ := not_forall.mp hy
    obtain ⟨hU, hy'⟩ := Classical.not_imp.mp hu
    exact ⟨U, hC _ hU, mem_sInter.mp hx _ hU, hy'⟩

/-- Lindelöf reduction in X × X using open rectangles U × Uᶜ. -/
theorem countable_separation [SecondCountableTopology X] (h : ClopenSeparated X) :
    ∃ B : ℕ → Set X, (∀ n, IsClopen (B n)) ∧
      ∀ x y : X, x ≠ y → ∃ n, x ∈ B n ∧ y ∉ B n := by
  let I := {U : Set X | IsClopen U}
  let R : Set X → Set (X × X) := fun U => U ×ˢ Uᶜ
  obtain ⟨C, hc, hcount, e⟩ := isOpen_biUnion_countable I R
    (fun U (hU : IsClopen U) => hU.isOpen.prod hU.isClosed.isOpen_compl)
  obtain ⟨B, he⟩ := (hcount.insert ∅).exists_eq_range ⟨∅, mem_insert _ _⟩
  refine ⟨B, ?_, ?_⟩
  · intro n
    have hn : B n ∈ insert ∅ C := he.symm ▸ mem_range_self n
    rcases hn with h0 | h'
    · rw [h0]
      exact isClopen_empty
    · exact hc h'
  · intro x y hxy
    obtain ⟨U, hU, hx, hy⟩ := h x y hxy
    have hm : (x,y) ∈ ⋃ U ∈ C, R U := by
      rw [e]
      exact mem_iUnion₂.mpr ⟨U, hU, hx, hy⟩
    obtain ⟨V, hV, hmem⟩ := mem_iUnion₂.mp hm
    have hv : V ∈ range B := he ▸ mem_insert_of_mem _ hV
    obtain ⟨n, rfl⟩ := hv
    exact ⟨n, hmem⟩

open scoped Classical

variable {Y : Type v} [TopologicalSpace Y]

/-- At each step prefer the clopen side when it meets the current set.
Otherwise keep the current set unchanged. -/
noncomputable def trim (W S : Set X) : Set X :=
  if (S ∩ W).Nonempty then S ∩ W else S

omit [TopologicalSpace X] in
theorem trim_subset (W S : Set X) : trim W S ⊆ S := by
  unfold trim
  split
  · exact inter_subset_left
  · exact Subset.rfl

omit [TopologicalSpace X] in
theorem trim_ne (W : Set X) {S : Set X} (h : S.Nonempty) : (trim W S).Nonempty := by
  unfold trim
  split <;> assumption

theorem trim_closed {W S : Set X} (hw : IsClosed W) (hs : IsClosed S) :
    IsClosed (trim W S) := by
  unfold trim
  split
  · exact hs.inter hw
  · exact hs

def OpenTests (F : Y → Set X) : Prop :=
  ∀ U : Set X, IsOpen U → IsOpen {y | F y ⊆ U} ∧ IsOpen {y | (F y ∩ U).Nonempty}

theorem OpenTests.trim {F : Y → Set X} (h : OpenTests F) {W : Set X} (hw : IsClopen W) :
    OpenTests (fun y => HyperspaceSelections.trim W (F y)) := by
  let H := {y | (F y ∩ W).Nonempty}
  have hh : IsOpen H := (h W hw.isOpen).2
  have hm : IsOpen Hᶜ := by
    have e : Hᶜ = {y | F y ⊆ Wᶜ} := by
      ext y
      constructor
      · exact fun hn z hz hw' => hn ⟨z, hz, hw'⟩
      · rintro h' ⟨z, hz, hw'⟩
        exact h' hz hw'
    rw [e]
    exact (h _ hw.isClosed.isOpen_compl).1
  intro U hu
  constructor
  · have e : {y | HyperspaceSelections.trim W (F y) ⊆ U} =
        (H ∩ {y | F y ⊆ U ∪ Wᶜ}) ∪ (Hᶜ ∩ {y | F y ⊆ U}) := by
      ext y
      by_cases hy : (F y ∩ W).Nonempty
      · simp only [HyperspaceSelections.trim, H, mem_setOf, mem_union, mem_inter_iff,
          mem_compl_iff, hy, true_and, not_true, false_and, or_false]
        constructor
        · intro hs z hz
          by_cases hzw : z ∈ W
          · exact Or.inl (hs ⟨hz, hzw⟩)
          · exact Or.inr hzw
        · rintro hs z ⟨hz, hzw⟩
          exact (hs hz).resolve_right (fun hn => hn hzw)
      · simp [HyperspaceSelections.trim, H, hy]
    rw [e]
    exact (hh.inter (h _ (hu.union hw.isClosed.isOpen_compl)).1).union (hm.inter (h _ hu).1)
  · have e : {y | (HyperspaceSelections.trim W (F y) ∩ U).Nonempty} =
        (H ∩ {y | (F y ∩ (W ∩ U)).Nonempty}) ∪ (Hᶜ ∩ {y | (F y ∩ U).Nonempty}) := by
      ext y
      by_cases hy : (F y ∩ W).Nonempty <;>
        simp [HyperspaceSelections.trim, H, hy, inter_assoc]
    rw [e]
    exact (hh.inter (h _ (hw.isOpen.inter hu)).2).union (hm.inter (h _ hu).2)

noncomputable def level (B : ℕ → Set X) (S : Set X) : ℕ → Set X
  | 0 => S
  | n+1 => trim (B n) (level B S n)

omit [TopologicalSpace X] in
theorem level_nonempty (B : ℕ → Set X) {S : Set X} (h : S.Nonempty) (n : ℕ) :
    (level B S n).Nonempty := by
  induction n with
  | zero => exact h
  | succ n ih => exact trim_ne _ ih

theorem level_closed {B : ℕ → Set X} (hB : ∀ n, IsClopen (B n))
    {S : Set X} (h : IsClosed S) (n : ℕ) : IsClosed (level B S n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact trim_closed (hB n).isClosed ih

theorem level_tests {B : ℕ → Set X} (hB : ∀ n, IsClopen (B n)) (n : ℕ) :
    OpenTests (fun S : compactFamily X => level B S.val.carrier n) := by
  induction n with
  | zero =>
    intro U hu
    exact ⟨(upper_open hu).preimage continuous_subtype_val,
      (hit_open hu).preimage continuous_subtype_val⟩
  | succ n ih => exact ih.trim (hB n)

theorem branch_exists {B : ℕ → Set X} (hB : ∀ n, IsClopen (B n)) (S : compactFamily X) :
    ∃ x, ∀ n, x ∈ level B S.val.carrier n := by
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (level B S.val.carrier) (fun _ => trim_subset _ _) (level_nonempty B S.val.ne)
    S.property (level_closed hB S.val.closed)
  exact ⟨x, mem_iInter.mp hx⟩

omit [TopologicalSpace X] in
theorem branch_unique {B : ℕ → Set X}
    (hs : ∀ x y, x ≠ y → ∃ n, x ∈ B n ∧ y ∉ B n) {S : Set X} {x y : X}
    (hx : ∀ n, x ∈ level B S n) (hy : ∀ n, y ∈ level B S n) : x = y := by
  by_contra hn
  obtain ⟨n, hnx, hny⟩ := hs x y hn
  have hhit : (level B S n ∩ B n).Nonempty := ⟨x, hx n, hnx⟩
  have h := hy (n+1)
  rw [level, trim, if_pos hhit] at h
  exact hny h.2

theorem eventually_inside {B : ℕ → Set X} (hB : ∀ n, IsClopen (B n))
    (hs : ∀ x y, x ≠ y → ∃ n, x ∈ B n ∧ y ∉ B n) {S : compactFamily X}
    {x : X} (hx : ∀ n, x ∈ level B S.val.carrier n) {U : Set X} (ho : IsOpen U)
    (hu : x ∈ U) : ∃ n, level B S.val.carrier n ⊆ U := by
  by_contra hn
  have hn' : ∀ n, (level B S.val.carrier n ∩ Uᶜ).Nonempty := by
    intro n
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp (fun h => hn ⟨n, h⟩)
    exact ⟨y, hy, hy'⟩
  have hK : IsCompact S.val.carrier := S.property
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => level B S.val.carrier n ∩ Uᶜ)
    (fun _ _ h => ⟨trim_subset _ _ h.1, h.2⟩) hn'
    (hK.inter_right ho.isClosed_compl)
    (fun n => (level_closed hB S.val.closed n).inter ho.isClosed_compl)
  have he := branch_unique hs hx (fun n => (mem_iInter.mp hy n).1)
  exact (mem_iInter.mp hy 0).2 (he ▸ hu)

/-- Countably many point-separating clopens suffice for a continuous choice
on the entire compact hyperspace, even without second countability. -/
theorem compact_selection_of_clopens {B : ℕ → Set X} (hB : ∀ n, IsClopen (B n))
    (hs : ∀ x y, x ≠ y → ∃ n, x ∈ B n ∧ y ∉ B n) :
    Selects (compactFamily X) := by
  choose f hf using branch_exists hB
  refine ⟨f, ?_, fun S => hf S 0⟩
  apply continuous_def.mpr
  intro U ho
  apply isOpen_iff_mem_nhds.mpr
  intro S h
  obtain ⟨n, hn⟩ := eventually_inside hB hs (hf S) ho h
  exact Filter.mem_of_superset (((level_tests hB n) U ho).1.mem_nhds hn)
    (fun T ht => ht (hf T n))

/-- Chapter 17, Question 17 (margin 395). -/
theorem q17 [SecondCountableTopology X] (h : ClopenSeparated X) :
    Selects (compactFamily X) := by
  obtain ⟨_, hB, hs⟩ := countable_separation h
  exact compact_selection_of_clopens hB hs

/-- Literal singleton-intersection formulation from the chapter. -/
theorem q17_chapter [Infinite X] [T2Space X] [SecondCountableTopology X]
    (h : ∀ x : X, ∃ C : Set (Set X), (∀ U ∈ C, IsClopen U) ∧ ⋂₀ C = {x}) :
    Selects (compactFamily X) := by
  exact q17 (clopen_separation_iff.mpr h)

/-- Questions 4–6 in the class of Question 17. -/
theorem all_finite_selections [SecondCountableTopology X] (h : ClopenSeparated X) (n : ℕ) :
    Selects (finiteFamily X n) :=
  (q17 h).restrict (fun _ hf => hf.1.isCompact)

/-- Question 1 for continuous maps with compact nonempty values, under
the hypotheses of Question 17. -/
theorem compact_valued_selection [SecondCountableTopology X] (h : ClopenSeparated X)
    {Φ : Y → compactFamily X} (hΦ : Continuous Φ) :
    ∃ f : Y → X, Continuous f ∧ ∀ y, f y ∈ (Φ y).val.carrier :=
  selection_compose (q17 h) hΦ

/-! ## Full closed-set selections and the clopen π-base questions -/

def FullSelection (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ g : ClosedSet X → X, Continuous g ∧ ∀ S, g S ∈ S.carrier

def outcomes (X : Type u) [TopologicalSpace X] [Nonempty X] : Set X :=
  {x | ∃ g : ClosedSet X → X, Continuous g ∧ (∀ S, g S ∈ S.carrier) ∧
    g ⟨univ, univ_nonempty, isClosed_univ⟩ = x}

def ClopenPiBase (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ V ⊆ U, IsClopen V ∧ V.Nonempty

theorem continuous_of_tests {g : Y → ClosedSet X} (ht : OpenTests fun y => (g y).carrier) :
    Continuous g := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨V, hV, ho, rfl⟩
  have E : g ⁻¹' bracket V = {y | (g y).carrier ⊆ ⋃₀ V} ∩
      ⋂ U ∈ V, {y | ((g y).carrier ∩ U).Nonempty} := by
    ext y
    simp [bracket]
  rw [E]
  exact (ht _ (isOpen_sUnion ho)).1.inter (hV.isOpen_biInter (fun U h => (ht U (ho U h)).2))

theorem dense_outcomes [Nonempty X] (h : FullSelection X) (hb : ClopenPiBase X) :
    Dense (outcomes X) := by
  obtain ⟨f, hf, hm⟩ := h
  apply dense_iff_inter_open.mpr
  intro U ho hne
  obtain ⟨W, hw, hc, hn⟩ := hb U ho hne
  let g : ClosedSet X → ClosedSet X := fun S =>
    ⟨trim W S.carrier, trim_ne W S.ne, trim_closed hc.isClosed S.closed⟩
  have ht : OpenTests (fun S : ClosedSet X => S.carrier) :=
    fun _ h => ⟨upper_open h, hit_open h⟩
  have hg : Continuous g := continuous_of_tests (ht.trim hc)
  let A : ClosedSet X := ⟨univ, univ_nonempty, isClosed_univ⟩
  refine ⟨f (g A), ?_, f ∘ g, hf.comp hg, fun S => trim_subset W _ (hm (g S)), rfl⟩
  have hmem : f (g A) ∈ trim W univ := hm (g A)
  rw [trim, univ_inter, if_pos hn] at hmem
  exact hw hmem

theorem q13_compact [CompactSpace X] (h : ClopenSeparated X) : ClopenPiBase X := by
  rintro U ho ⟨x, hx⟩
  let I := {V : Set X | IsClopen V ∧ x ∉ V}
  have hh : Uᶜ ⊆ ⋃ V ∈ I, V := by
    intro y hy
    obtain ⟨V, hV, hy', hx'⟩ := h y x (fun e => hy (e.symm ▸ hx))
    exact mem_iUnion₂.mpr ⟨V, ⟨hV, hx'⟩, hy'⟩
  obtain ⟨C, hC, hc, hcov⟩ := ho.isClosed_compl.isCompact.elim_finite_subcover_image
    (fun V hV => hV.1.isOpen) hh
  refine ⟨(⋃ V ∈ C, V)ᶜ, compl_subset_comm.mp hcov, ?_, x, ?_⟩
  · have hcl : IsClosed (⋃ V ∈ C, V) := hc.isClosed_biUnion (fun V hV => (hC hV).1.isClosed)
    have hop : IsOpen (⋃ V ∈ C, V) := isOpen_biUnion (fun V hV => (hC hV).1.isOpen)
    exact ⟨hop.isClosed_compl, hcl.isOpen_compl⟩
  · intro hm
    obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp hm
    exact (hC hV).2 hxV

theorem q12_compact [Nonempty X] [CompactSpace X] (h : ClopenSeparated X)
    (hs : FullSelection X) : Dense (outcomes X) :=
  dense_outcomes hs (q13_compact h)

end HyperspaceSelections
