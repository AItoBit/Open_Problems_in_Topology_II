import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Prod.Lex

/-!
Chapter 1, Question 10(a), margin 15. A direct proof using the two rays at
each split point. Compare Gruenhage, Monotonically compact and monotonically
Lindelöf spaces, Theorems 2.1 and 4.1.
-/

open Set Topology

namespace OrderedProblems

def Covers {X : Type*} [TopologicalSpace X] (U : Set (Set X)) : Prop :=
  (∀ A ∈ U, IsOpen A) ∧ ∀ x : X, ∃ A ∈ U, x ∈ A

def Refines {X : Type*} (U V : Set (Set X)) : Prop :=
  ∀ A ∈ U, ∃ B ∈ V, A ⊆ B

def MonotonicallyCompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ r : Set (Set X) → Set (Set X),
    (∀ U, Covers U → Covers (r U) ∧ (r U).Finite ∧ Refines (r U) U) ∧
    ∀ U V, Covers U → Covers V → Refines U V → Refines (r U) (r V)

abbrev UnitSeg := ↥(Icc (0 : ℝ) 1)
abbrev InteriorSeg := ↥(Ioo (0 : ℝ) 1)
abbrev Arrow := UnitSeg ×ₗ Fin 2

noncomputable def lower (x : UnitSeg) : Arrow := toLex (x, 0)
noncomputable def upper (x : UnitSeg) : Arrow := toLex (x, 1)
noncomputable def inc (x : InteriorSeg) : UnitSeg := ⟨x, x.property.1.le, x.property.2.le⟩
noncomputable def rays (x : UnitSeg) : Set (Set Arrow) := {Iio (upper x), Ioi (lower x)}

theorem rays_cover [TopologicalSpace Arrow] [OrderTopology Arrow] (x : UnitSeg) :
    Covers (rays x) := by
  constructor
  · intro A h
    rcases (show A = Iio (upper x) ∨ A = Ioi (lower x) from h) with rfl | rfl
    · exact isOpen_Iio
    · exact isOpen_Ioi
  · intro a
    have h : lower x < upper x := Prod.Lex.lt_iff.mpr (.inr ⟨rfl, by exact (show (0 : Fin 2) < 1 by decide)⟩)
    rcases lt_or_ge (lower x) a with ha|ha
    · exact ⟨Ioi (lower x), .inr rfl, ha⟩
    · exact ⟨Iio (upper x), .inl rfl, ha.trans_lt h⟩

theorem anchor [TopologicalSpace Arrow] [OrderTopology Arrow]
    (x : InteriorSeg) (V : Set Arrow) (hV : IsOpen V) (hx : lower (inc x) ∈ V) :
    ∃ a : UnitSeg, ∃ q : ℚ, a.val = q ∧ a < inc x ∧ lower a ∈ V := by
  let z : UnitSeg := ⟨0, le_rfl, zero_le_one⟩
  have hz : lower z < lower (inc x) := Prod.Lex.lt_iff.mpr (.inl x.property.1)
  obtain ⟨b, hb, sub⟩ := exists_Ioc_subset_of_mem_nhds (hV.mem_nhds hx) ⟨_, hz⟩
  have h : (ofLex b).1 < inc x := by
    rcases Prod.Lex.lt_iff.mp hb with he|he
    · exact he
    · exact False.elim ((not_lt_of_ge (Fin.zero_le _)) he.2)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show (ofLex b).1.val < x.val from h)
  let a : UnitSeg := ⟨q, (ofLex b).1.property.1.trans hq.le, hq'.le.trans x.property.2.le⟩
  exact ⟨a, q, rfl, hq', sub ⟨Prod.Lex.lt_iff.mpr (.inl hq),
    (Prod.Lex.lt_iff.mpr (.inl hq')).le⟩⟩

/-- All indices below t for which both the lower point and a fixed anchor
lie in one refinement member have a common bound strictly below t. -/
theorem finite_bound (t : InteriorSeg) (a : UnitSeg) (F : Set (Set Arrow))
    (hf : F.Finite)
    (h : ∀ A ∈ F, lower a ∈ A → ∃ z : InteriorSeg, z < t ∧ A ⊆ Iio (upper (inc z))) :
    ∃ b : ℝ, b < t.val ∧ ∀ A ∈ F, lower a ∈ A →
      ∀ s : InteriorSeg, lower (inc s) ∈ A → s.val ≤ b := by
  induction F, hf using Set.Finite.induction_on with
  | empty => exact ⟨0, t.property.1, by simp⟩
  | @insert A F _ _ ih =>
    obtain ⟨b, hb, hF⟩ := ih (fun B hB => h B (mem_insert_of_mem _ hB))
    by_cases ha : lower a ∈ A
    · obtain ⟨z, hz, sub⟩ := h A (mem_insert _ _) ha
      refine ⟨max b z.val, max_lt hb hz, ?_⟩
      intro B hB haB s hs
      rcases mem_insert_iff.mp hB with rfl|hB
      · have hk : inc s ≤ inc z :=
          (Prod.Lex.lt_iff.mp (show lower (inc s) < upper (inc z) from sub hs)).elim
            (fun v => le_of_lt v) (fun v => le_of_eq v.1)
        exact le_trans (show s.val ≤ z.val from hk) (le_max_right _ _)
      · exact le_trans (hF B hB haB s hs) (le_max_left _ _)
    · refine ⟨b, hb, ?_⟩
      intro B hB haB
      rcases mem_insert_iff.mp hB with rfl|hB
      · exact (ha haB).elim
      · exact hF B hB haB

theorem doubleArrow_not_monotonicallyCompact [TopologicalSpace Arrow] [OrderTopology Arrow] :
    ¬ MonotonicallyCompact Arrow := by
  rintro ⟨r, hr, mono⟩
  have pick (x : InteriorSeg) :
      ∃ V ∈ r (rays (inc x)), lower (inc x) ∈ V ∧ IsOpen V := by
    have cover := (hr _ (rays_cover (inc x))).1
    obtain ⟨V, hV, hx⟩ := cover.2 (lower (inc x))
    exact ⟨V, hV, hx, cover.1 V hV⟩
  choose V hV hp using pick
  choose a q hq using fun x => anchor x (V x) (hp x).2 (hp x).1
  have gap (t : InteriorSeg) :
      ∃ p : ℚ, (p : ℝ) < t.val ∧ ∀ s : InteriorSeg, s < t → q s = q t → s.val < p := by
    let S : Set InteriorSeg := {s | s < t ∧ q s = q t}
    by_cases hS : S.Nonempty
    · let U : Set (Set Arrow) := {A | ∃ s ∈ S, A ∈ rays (inc s)}
      have cover : Covers U := by
        constructor
        · rintro A ⟨s, _, hA⟩
          exact (rays_cover _).1 A hA
        · intro y
          obtain ⟨s, hs⟩ := hS
          obtain ⟨A, hA, hy⟩ := (rays_cover (inc s)).2 y
          exact ⟨A, ⟨s, hs, hA⟩, hy⟩
      have eqA (s : InteriorSeg) (hs : s ∈ S) : a s = a t :=
        Subtype.ext (by rw [(hq s).1, (hq t).1, hs.2])
      have bd : ∀ A ∈ r U, lower (a t) ∈ A →
          ∃ z : InteriorSeg, z < t ∧ A ⊆ Iio (upper (inc z)) := by
        intro A hA ha
        obtain ⟨B, ⟨s, hs, hB⟩, hsub⟩ := (hr _ cover).2.2 A hA
        rcases (show B = Iio (upper (inc s)) ∨ B = Ioi (lower (inc s)) from hB) with rfl|rfl
        · exact ⟨s, hs.1, hsub⟩
        · have hv : lower (a s) < lower (inc s) := Prod.Lex.lt_iff.mpr (.inl (hq s).2.1)
          rw [eqA s hs] at hv
          exact (not_lt_of_ge hv.le (hsub ha)).elim
      obtain ⟨b,hb,hb'⟩ := finite_bound t (a t) (r U) (hr _ cover).2.1 bd
      obtain ⟨p,hp1,hp2⟩ := exists_rat_btwn hb
      refine ⟨p, hp2, ?_⟩
      intro s hs he
      have href : Refines (rays (inc s)) U :=
        fun A hA => ⟨A, ⟨s, ⟨hs,he⟩, hA⟩, Subset.rfl⟩
      obtain ⟨A,hA,hsub⟩ := mono _ _ (rays_cover _) cover href (V s) (hV s)
      have ha := hsub (hq s).2.2
      rw [eqA s ⟨hs,he⟩] at ha
      exact (hb' A hA ha s (hsub (hp s).1)).trans_lt hp1
    · obtain ⟨p, _, hp'⟩ := exists_rat_btwn t.property.1
      exact ⟨p, hp', fun s hs he => (hS ⟨s,hs,he⟩).elim⟩
  choose p hp using gap
  have inj : Function.Injective (fun t => (q t, p t)) := by
    intro s t e
    obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj e
    rcases lt_trichotomy s t with h|h|h
    · have h' := (hp t).2 s h eq₁
      rw [← eq₂] at h'
      exact (lt_asymm h' (hp s).1).elim
    · exact h
    · have h' := (hp s).2 t h eq₁.symm
      rw [eq₂] at h'
      exact (lt_asymm h' (hp t).1).elim
  exact (not_le_of_gt zero_lt_one)
    (Cardinal.Real.Ioo_countable_iff.mp (Set.countable_coe_iff.mp inj.countable))

/-- The order on the split interval is lexicographic, not the product order. -/
theorem question10a :
    ¬ @MonotonicallyCompact Arrow (Preorder.topology Arrow) := by
  letI : TopologicalSpace Arrow := Preorder.topology Arrow
  letI : OrderTopology Arrow := ⟨rfl⟩
  exact doubleArrow_not_monotonicallyCompact

#print axioms question10a
end OrderedProblems
