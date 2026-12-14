import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Thin-tall spaces and cardinal sequences

Bagaria, Chapter 11, Lemmas 1.1 and 1.2. We use a well-ordered set of
ranks so that points, levels and the index of the sequence can all live
in one universe. These are necessary conditions, not forcing results.
-/

open Set Topology Cardinal

namespace ThinTall

universe u

variable {X I : Type u} [TopologicalSpace X] [LinearOrder I]

def level (r : X → I) (a : I) := {x | r x = a}
def tail (r : X → I) (a : I) := {x | a ≤ r x}

/-- Rank presentation of the Cantor–Bendixson levels. On each tail, the
points isolated in the relative topology are exactly its bottom level.
Surjectivity rules out gaps in the list of nonempty levels. -/
structure Ranks (r : X → I) : Prop where
  onto : Function.Surjective r
  isolated : ∀ a x, a ≤ r x → (r x = a ↔
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, a ≤ r y → y = x)

variable {r : X → I} (h : Ranks r)

include h

theorem isolating (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, r x ≤ r y → y = x :=
  (h.isolated (r x) x le_rfl).mp rfl

theorem tail_closed (a : I) : IsClosed (tail r a) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨U, ho, hu, hi⟩ := isolating h x
  refine ⟨U, ?_, ho, hu⟩
  intro y hy he
  have e := hi y hy (le_trans (le_of_not_ge hx) he)
  exact hx (e ▸ he)

variable [WellFoundedLT I]

/-- Every neighborhood of a point in the a-th derivative meets level a. -/
theorem level_meets {a : I} {x : X} (hx : a ≤ r x) {U : Set X}
    (ho : IsOpen U) (hu : x ∈ U) : ∃ y ∈ U, r y = a := by
  let S := r '' (U ∩ tail r a)
  have hn : S.Nonempty := ⟨r x, x, ⟨hu, hx⟩, rfl⟩
  obtain ⟨y, ⟨hy, hya⟩, he⟩ := wellFounded_lt.min_mem S hn
  obtain ⟨V, hV, hyv, hv⟩ := isolating h y
  refine ⟨y, hy, (h.isolated a y hya).mpr ⟨U ∩ V, ho.inter hV, ⟨hy, hyv⟩, ?_⟩⟩
  intro z hz hza
  refine hv z hz.2 ?_
  rw [he]
  exact le_of_not_gt (wellFounded_lt.not_lt_min S hn ⟨z, ⟨hz.1, hza⟩, rfl⟩)

theorem tail_eq_closure_level (a : I) : tail r a = closure (level r a) := by
  refine Subset.antisymm ?_ (closure_minimal (fun x hx =>
    le_of_eq (show r x = a from hx).symm) (tail_closed h a))
  intro x hx
  apply mem_closure_iff.mpr
  intro U ho hu
  obtain ⟨y, hy, here⟩ := level_meets h hx ho hu
  exact ⟨y, hy, here⟩

/-- Lemma 1.1. Compare points in rank order to make uniqueness of the
code work even for two different levels. -/
theorem tail_bound [RegularSpace X] (a : I) :
    #(tail r a) ≤ 2 ^ #(level r a) := by
  have H (x : tail r a) : ∃ C : Set (level r a), x.val ∈ closure (Subtype.val '' C) ∧
      ∀ y ∈ closure (Subtype.val '' C), r x.val ≤ r y → y = x.val := by
    obtain ⟨U, ho, hu, hi⟩ := isolating h x.val
    obtain ⟨P, hp, hcl, hsub⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hu)
    refine ⟨Subtype.val ⁻¹' P, ?_, ?_⟩
    · apply mem_closure_iff.mpr
      intro W hw hx
      obtain ⟨y, ⟨hy, hyP⟩, he⟩ := level_meets h x.property (hw.inter isOpen_interior)
        ⟨hx, mem_interior_iff_mem_nhds.mpr hp⟩
      exact ⟨y, hy, ⟨y, he⟩, (show y ∈ P from interior_subset hyP), rfl⟩
    · intro y hy
      exact hi y (hsub (closure_minimal (image_preimage_subset _ _) hcl hy))
  choose C hc hi using H
  rw [← mk_set]
  apply mk_le_of_injective (f := C)
  intro x y he
  apply Subtype.ext
  rcases le_total (r x.val) (r y.val) with hxy | hyx
  · exact (hi x _ (he.symm ▸ hc y) hxy).symm
  · exact hi y _ (he ▸ hc x) hyx

theorem height_bound [RegularSpace X] [OrderBot I] {κ : Cardinal.{u}}
    (hκ : #(level r ⊥) ≤ κ) : #I ≤ 2 ^ κ := by
  have H : Function.Surjective (fun x : tail r ⊥ => r x.val) := by
    intro a
    obtain ⟨x, e⟩ := h.onto a
    exact ⟨⟨x, bot_le⟩, e⟩
  exact (mk_le_of_surjective H).trans ((tail_bound h ⊥).trans
    (power_le_power_left (by exact two_ne_zero) hκ))

theorem cardinal_obstruction [RegularSpace X] [OrderBot I] {κ μ : Cardinal.{u}}
    (hκ : #(level r ⊥) ≤ κ) (hlen : μ ≤ #I) (hsmall : 2 ^ κ < μ) : False :=
  (not_le_of_gt hsmall) (hlen.trans (height_bound h hκ))

/-- A point of a higher level has infinitely many points of each
lower level in every neighborhood. -/
theorem infinite_lower [T1Space X] {a : I} (x : X) (hx : a < r x) {U : Set X}
    (hu : x ∈ interior U) : (U ∩ level r a).Infinite := by
  intro hf
  have hx' : x ∈ interior U ∩ (U ∩ level r a)ᶜ :=
    ⟨hu, fun he => (ne_of_gt hx) he.2⟩
  obtain ⟨y, ⟨hy, hny⟩, he⟩ := level_meets h hx.le
    (isOpen_interior.inter hf.isClosed.isOpen_compl) hx'
  exact hny ⟨interior_subset hy, he⟩

omit [WellFoundedLT I] in
theorem finite_top {K : Set X} (hk : IsCompact K) (a : I) (ha : ∀ x ∈ K, r x ≤ a) :
    (K ∩ level r a).Finite := by
  refine hk.induction_on (p := fun s => (s ∩ level r a).Finite)
    (finite_empty.subset inter_subset_left) ?_ ?_ ?_
  · intro s t hst ht
    exact ht.subset (fun _ hx => ⟨hst hx.1, hx.2⟩)
  · intro s t hs ht
    rw [union_inter_distrib_right]
    exact hs.union ht
  · intro x hx
    obtain ⟨V, ho, hv, hi⟩ := isolating h x
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hv), (finite_singleton x).subset ?_⟩
    intro y hy
    exact hi y hy.1 ((ha x hx).trans (ge_of_eq hy.2))

omit [WellFoundedLT I] in
theorem compact_bounded {K : Set X} (hk : IsCompact K) {b : I} (ha : ∀ x ∈ K, r x < b)
    (hb : ∃ a, a < b) : ∃ a < b, ∀ x ∈ K, r x ≤ a := by
  obtain ⟨a, hab⟩ := hb
  refine hk.induction_on (p := fun s => ∃ c < b, ∀ x ∈ s, r x ≤ c)
    ⟨a, hab, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨c, hc, h⟩
    exact ⟨c, hc, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨c, hc, h⟩ ⟨d, hd, k⟩
    refine ⟨max c d, max_lt hc hd, fun x hx => ?_⟩
    exact hx.elim (fun h' => le_max_of_le_left (h x h')) (fun h' => le_max_of_le_right (k x h'))
  · intro x hx
    obtain ⟨V, ho, hv, hi⟩ := isolating h x
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hv), r x, ha x hx, fun y hy => ?_⟩
    exact le_of_not_gt fun hxy => hxy.ne (congrArg r (hi y hy hxy.le)).symm

variable [T2Space X] [LocallyCompactSpace X]

omit [WellFoundedLT I] [T2Space X] in
theorem compact_isolators (b : I) :
    ∃ K : level r b → Set X, (∀ x, IsCompact (K x) ∧ x.val ∈ interior (K x)) ∧
      ∀ x y, x ≠ y → ∀ z ∈ K x ∩ K y, r z < b := by
  have H (x : level r b) : ∃ K : Set X, IsCompact K ∧ x.val ∈ interior K ∧
      ∀ y ∈ K, b ≤ r y → y = x.val := by
    obtain ⟨U, ho, hx, hi⟩ := (h.isolated b x.val (ge_of_eq x.property)).mp x.property
    obtain ⟨K, hk, hiK, hs⟩ := exists_compact_subset ho hx
    exact ⟨K, hk, hiK, fun y hy => hi y (hs hy)⟩
  choose K hk hx hi using H
  refine ⟨K, fun x => ⟨hk x, hx x⟩, ?_⟩
  intro x y he z hz
  exact lt_of_not_ge fun h' => he (Subtype.ext ((hi x z hz.1 h').symm.trans (hi y z hz.2 h')))

/-- Lemma 1.2(1). The predecessor level supplies a distinct countable
sequence for each point of the successor level. -/
theorem successor_bound {a b : I} (hab : a < b) (hs : ∀ c < b, c ≤ a) :
    #(level r b) ≤ #(level r a) ^ ℵ₀ := by
  obtain ⟨K, hk, hxy⟩ := compact_isolators h b
  have inf (x : level r b) : (K x ∩ level r a).Infinite :=
    infinite_lower h x.val (lt_of_lt_of_eq hab (show r x.val = b from x.property).symm) (hk x).2
  let f (x : level r b) := (inf x).natEmbedding _
  let code (x : level r b) (n : ℕ) : level r a := ⟨(f x n).val, (f x n).property.2⟩
  have hinj : Function.Injective code := by
    intro x y he
    by_contra hn
    have hf := finite_top h ((hk x).1.inter (hk y).1) a
      (fun z hz => hs _ (hxy x y hn z hz))
    let g (n : ℕ) : ((K x ∩ K y) ∩ level r a : Set X) :=
      ⟨(f x n).val, ⟨(f x n).property.1, by
        have hval : (f x n).val = (f y n).val := congrArg Subtype.val (congrFun he n)
        rw [hval]
        exact (f y n).property.1⟩, (f x n).property.2⟩
    have hg : Function.Injective g := fun _ _ h' =>
      (f x).injective (Subtype.ext (congrArg (fun z : ((K x ∩ K y) ∩ level r a : Set X) => z.val) h'))
    haveI := hf.to_subtype
    exact Infinite.not_finite (Finite.of_injective _ hg)
  simpa only [mk_arrow, lift_id, lift_uzero, mk_nat, lift_aleph0] using mk_le_of_injective hinj

/-- Lemma 1.2(2), allowing any strictly cofinal list of indices below b.
The common compact part of two different isolators cannot meet levels
arbitrarily high below b. -/
theorem limit_bound {b : I} {J : Type u} [Nonempty J] (c : J → I)
    (hc : ∀ i, c i < b) (hcof : ∀ a < b, ∃ i, a < c i) :
    #(level r b) ≤ Cardinal.prod (fun i => #(level r (c i))) := by
  obtain ⟨K, hk, hxy⟩ := compact_isolators h b
  have H (x : level r b) (i : J) : ∃ y : level r (c i), y.val ∈ K x := by
    obtain ⟨y, hy, he⟩ := level_meets h
      (le_trans (hc i).le (ge_of_eq x.property)) isOpen_interior (hk x).2
    exact ⟨⟨y, he⟩, interior_subset hy⟩
  choose f hf using H
  have hinj : Function.Injective f := by
    intro x y he
    by_contra hn
    obtain ⟨i⟩ := ‹Nonempty J›
    obtain ⟨a, ha, hmax⟩ := compact_bounded h ((hk x).1.inter (hk y).1)
      (hxy x y hn) ⟨_, hc i⟩
    obtain ⟨j, hj⟩ := hcof a ha
    have hy : (f x j).val ∈ K y := by rw [he]; exact hf y j
    exact hj.not_ge ((ge_of_eq (f x j).property).trans (hmax _ ⟨hf x j, hy⟩))
  rw [← mk_pi (fun i => level r (c i))]
  exact mk_le_of_injective hinj

omit [LocallyCompactSpace X] [T2Space X] [WellFoundedLT I] in
/-- The successor tail removes exactly the relatively isolated points. -/
theorem successor_tail {a b : I} (hab : a < b) (hs : ∀ c < b, c ≤ a) :
    tail r b = {x ∈ tail r a | ¬ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, a ≤ r y → y = x} := by
  ext x
  constructor
  · intro hx
    have hh := hab.trans_le (show b ≤ r x from hx)
    exact ⟨hh.le, fun hi => hh.ne' ((h.isolated a x hh.le).mpr hi)⟩
  · rintro ⟨hx, hne⟩
    exact le_of_not_gt fun h' => hne ((h.isolated a x hx).mp (le_antisymm (hs _ h') hx))

omit h [LocallyCompactSpace X] [T2Space X] [WellFoundedLT I] [TopologicalSpace X] in
/-- The limit tail is the intersection of its predecessors. -/
theorem limit_tail {b : I} (hb : ∀ a < b, ∃ d < b, a < d) :
    tail r b = ⋂ a < b, tail r a := by
  ext x
  constructor
  · exact fun hx => mem_iInter₂.mpr fun _ h' => le_trans h'.le hx
  · intro hx
    apply le_of_not_gt
    intro hlt
    obtain ⟨d, hd, hx'⟩ := hb _ hlt
    exact hx'.not_ge (mem_iInter₂.mp hx d hd)

omit [LocallyCompactSpace X] [T2Space X] in
/-- Problems 5.2 and 5.3. The indicated power set must have size
at least ℵ₃. An upper bound of ℵ₂ rules out the space. -/
theorem omega_three_obstruction [RegularSpace X] [OrderBot I] {κ : Cardinal.{u}}
    (hwidth : ∀ a, #(level r a) ≤ κ) (hheight : #I = ℵ_ 3)
    (hpow : 2 ^ κ ≤ ℵ_ 2) : False := by
  apply cardinal_obstruction h (hwidth ⊥) hheight.ge
  exact hpow.trans_lt (aleph_lt_aleph.mpr (by exact lt_add_one (2 : Ordinal)))

end ThinTall
#print axioms ThinTall.tail_bound
#print axioms ThinTall.height_bound
#print axioms ThinTall.cardinal_obstruction
#print axioms ThinTall.successor_bound
#print axioms ThinTall.limit_bound
#print axioms ThinTall.successor_tail
#print axioms ThinTall.limit_tail
#print axioms ThinTall.omega_three_obstruction
