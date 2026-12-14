import Mathlib.Topology.Compactness.Compact

/-! Chapter 61, BST 3. Work in a presentation by compact open bases.
The increasing chain over a missed point detects failure of universality. -/

namespace TopologyII.Chapter61
open Set
universe u v
variable {X : Type v} {Y : Type u}

structure GoldBasis (B : Set (Set Y)) : Prop where
  top : univ ∈ B
  inter : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B
  compact : ∀ U ∈ B, ∀ (I : Type u) (V : I → Set Y), (∀ i, V i ∈ B) →
    (∀ y ∈ U, ∃ i, y ∈ V i) → ∃ t : Set I, t.Finite ∧ ∀ y ∈ U, ∃ i ∈ t, y ∈ V i
  localClosed : ∀ y : Y, ∃ U ∈ B, y ∈ U ∧
    ∀ x ∈ U, x ≠ y → ∃ V ∈ B, x ∈ V ∧ y ∉ V

def Preserves (L : Set (Set X)) (B : Set (Set Y)) (p : X → Y) : Prop :=
  ∀ U ∈ B, p ⁻¹' U ∈ L

def Universal (L : Set (Set X)) (B : Set (Set Y)) (p : X → Y) : Prop :=
  ∀ (Z : Type u) (C : Set (Set Z)), GoldBasis C →
    ∀ f : X → Z, Preserves L C f →
    ∃! g : Y → Z, Preserves B C g ∧ g ∘ p = f

def Chain (z : Y) := {w : Y × ℕ // w.1 = z ∨ w.2 = 0}
def base {z : Y} (w : Chain z) := w.val.1
def level {z : Y} (w : Chain z) := w.val.2
def atZero (z y : Y) : Chain z := ⟨(y,0), Or.inr rfl⟩
def copy (z : Y) (n : ℕ) : Chain z := ⟨(z,n), Or.inl rfl⟩

def piece (z : Y) (U : Set Y) (n : ℕ) : Set (Chain z) :=
  {w | base w ∈ U ∧ (base w = z → n ≤ level w)}

def splitBasis (B : Set (Set Y)) (z : Y) : Set (Set (Chain z)) :=
  {W | ∃ U ∈ B, ∃ n, W = piece z U n}

theorem split_gold {B : Set (Set Y)} (hB : GoldBasis B) (z : Y) :
    GoldBasis (splitBasis B z) := by
  classical
  constructor
  · exact ⟨univ,hB.top,0,by ext; simp [piece]⟩
  · rintro _ ⟨U,hU,m,rfl⟩ _ ⟨V,hV,n,rfl⟩
    refine ⟨U ∩ V,hB.inter _ hU _ hV,max m n, ?_⟩
    ext w
    simp only [piece, mem_inter_iff, mem_setOf_eq, max_le_iff]
    tauto
  · rintro _ ⟨U,hU,n,rfl⟩ I V hV hcover
    choose O hO k hk using hV
    have hc (y) (hy : y ∈ U) : ∃ i, y ∈ O i := by
      by_cases h : y = z
      · subst y
        obtain ⟨i,hi⟩ := hcover (copy z n) ⟨hy, fun _ => le_rfl⟩
        rw [hk] at hi
        exact ⟨i, hi.1⟩
      · obtain ⟨i,hi⟩ := hcover (atZero z y) ⟨hy, fun he => (h he).elim⟩
        rw [hk] at hi
        exact ⟨i, hi.1⟩
    obtain ⟨t,ht,htc⟩ := hB.compact U hU I O hO hc
    have away (w : Chain z) (hw : w ∈ piece z U n) (hne : base w ≠ z) :
        ∃ i ∈ t, w ∈ V i := by
      obtain ⟨i,hit,hi⟩ := htc _ hw.1
      exact ⟨i,hit,by rw [hk]; exact ⟨hi, fun h => (hne h).elim⟩⟩
    by_cases hz : z ∈ U
    · obtain ⟨i,hi⟩ := hcover (copy z n) ⟨hz, fun _ => le_rfl⟩
      rw [hk] at hi
      refine ⟨insert i t,ht.insert _,fun w hw => ?_⟩
      by_cases he : base w = z
      · refine ⟨i,mem_insert _ _,?_⟩
        rw [hk]
        exact ⟨he.symm ▸ (show z ∈ O i from hi.1), fun _ => (hi.2 rfl).trans (hw.2 he)⟩
      · obtain ⟨j,hj,h⟩ := away w hw he
        exact ⟨j,mem_insert_of_mem _ hj,h⟩
    · exact ⟨t,ht,fun w hw => away w hw (fun h => hz (h ▸ hw.1))⟩
  · intro w
    obtain ⟨U,hU,hw,hlocal⟩ := hB.localClosed (base w)
    refine ⟨piece z U (level w),⟨U,hU,_,rfl⟩,⟨hw,fun _ => le_rfl⟩,?_⟩
    intro v hv hne
    by_cases he : base v = base w
    · have hlev : level v ≠ level w :=
        fun e => hne (Subtype.ext (Prod.ext he e))
      have hz : base v = z := by
        by_contra hn
        have hn' : base w ≠ z := he ▸ hn
        exact hlev ((v.property.resolve_left hn).trans (w.property.resolve_left hn').symm)
      refine ⟨piece z univ (level v),⟨_,hB.top,_,rfl⟩,⟨mem_univ _, fun _ => le_rfl⟩, ?_⟩
      exact fun h => hlev (le_antisymm (h.2 (he.symm.trans hz)) (hv.2 hz))
    · obtain ⟨V,hV,hvV,hwV⟩ := hlocal _ hv.1 he
      exact ⟨piece z V 0,⟨V,hV,_,rfl⟩,⟨hvV,fun _ => Nat.zero_le _⟩,fun h => hwV h.1⟩

open Classical in
noncomputable def shift {z : Y} (w : Chain z) : Chain z :=
  if base w = z then copy z (level w + 1) else w

theorem shift_pull {z : Y} (U : Set Y) (n : ℕ) :
    shift ⁻¹' piece z U n = piece z U (n-1) := by
  ext w
  by_cases h : base w = z
  · simp [shift, h, piece, show base (copy z (level w + 1)) = z from rfl,
      show level (copy z (level w + 1)) = level w + 1 from rfl, Nat.sub_le_iff_le_add]
  · simp [shift, h, piece]

variable {L : Set (Set X)} {B : Set (Set Y)} {p : X → Y}

theorem universal_surjective (hB : GoldBasis B) (hp : Preserves L B p)
    (hu : Universal L B p) : Function.Surjective p := by
  classical
  intro z
  by_contra h
  have hn (x) : p x ≠ z := fun e => h ⟨x,e⟩
  let f := atZero z ∘ p
  have hf : Preserves L (splitBasis B z) f := by
    rintro _ ⟨U,hU,n,rfl⟩
    have e : f ⁻¹' piece z U n = p ⁻¹' U := by
      ext x
      exact ⟨fun h => h.1,fun hx => ⟨hx,fun eq => (hn x eq).elim⟩⟩
    rw [e]
    exact hp _ hU
  obtain ⟨g,⟨hg,hgp⟩,uniq⟩ := hu _ _ (split_gold hB z) f hf
  have section_eq : base ∘ g = id := by
    apply (hu _ _ hB p hp).unique
    · constructor
      · intro U hU
        have eq : base ⁻¹' U = piece z U 0 := by ext; simp [piece]
        rw [preimage_comp,eq]
        exact hg _ ⟨U,hU,0,rfl⟩
      · rw [Function.comp_assoc,hgp]
        rfl
    · exact ⟨fun _ h => h,rfl⟩
  have fixed : shift ∘ g = g := by
    apply uniq
    constructor
    · rintro _ ⟨U,hU,n,rfl⟩
      rw [preimage_comp,shift_pull]
      exact hg _ ⟨U,hU,_,rfl⟩
    · rw [Function.comp_assoc,hgp]
      funext x
      exact if_neg (hn x)
  have he : base (g z) = z := congrFun section_eq z
  have he' : shift (g z) = g z := congrFun fixed z
  rw [shift, if_pos he] at he'
  exact Nat.succ_ne_self _ (congrArg level he')

theorem basis_ext {a b : Y} (hB : GoldBasis B)
    (h : ∀ U ∈ B, a ∈ U ↔ b ∈ U) : a = b := by
  by_contra hne
  obtain ⟨U,hU,ha,hl⟩ := hB.localClosed a
  obtain ⟨V,hV,hb,hn⟩ := hl b ((h U hU).mp ha) (Ne.symm hne)
  exact hn ((h V hV).mpr hb)

theorem universal_of_surjective (hs : Function.Surjective p)
    (hr : ∀ A ∈ L, ∃ U ∈ B, p ⁻¹' U = A) : Universal L B p := by
  classical
  intro Z C hC f hf
  obtain ⟨s,hsp⟩ := hs.hasRightInverse
  let g := f ∘ s
  have he : g ∘ p = f := by
    funext x
    apply basis_ext hC
    intro V hV
    obtain ⟨U,_,hu⟩ := hr _ (hf V hV)
    change s (p x) ∈ f ⁻¹' V ↔ x ∈ f ⁻¹' V
    rw [← hu, mem_preimage, hsp, mem_preimage]
  refine ⟨g,⟨?_,he⟩,?_⟩
  · intro V hV
    obtain ⟨U,hU,hu⟩ := hr _ (hf V hV)
    have eq : g ⁻¹' V = U := hs.preimage_injective (by rw [← preimage_comp, he, hu])
    exact eq.symm ▸ hU
  · intro g' hg'
    funext y
    obtain ⟨x,rfl⟩ := hs y
    exact congrFun (hg'.2.trans he.symm) x

abbrev Two := ULift.{u} Bool
def tests : Set (Set Two.{u}) := {U | U = ∅ ∨ U = {⟨true⟩} ∨ U = univ}

theorem tests_gold : GoldBasis tests.{u} := by
  classical
  constructor
  · exact Or.inr (Or.inr rfl)
  · rintro _ (rfl | rfl | rfl) V hv
    · simp [tests]
    · rcases hv with rfl | rfl | rfl <;> simp [tests]
    · simpa using hv
  · intro U _ I V _ hc
    choose i hi using fun x : U => hc x.val x.property
    refine ⟨range i,finite_range i,?_⟩
    exact fun y hy => ⟨i ⟨y,hy⟩,mem_range_self _,hi ⟨y,hy⟩⟩
  · rintro ⟨b⟩
    cases b
    · refine ⟨univ,Or.inr (Or.inr rfl),mem_univ _,?_⟩
      rintro ⟨c⟩ _ hne
      refine ⟨{⟨true⟩},Or.inr (Or.inl rfl),?_,by simp⟩
      cases c <;> simp_all
    · refine ⟨{⟨true⟩},Or.inr (Or.inl rfl),rfl,?_⟩
      exact fun _ h hne => (hne h).elim

theorem universal_represents (h₀ : ∅ ∈ L) (h₁ : univ ∈ L)
    (hu : Universal L B p) : ∀ A ∈ L, ∃ U ∈ B, p ⁻¹' U = A := by
  classical
  intro A hA
  let f : X → Two.{u} := fun x => ⟨if x ∈ A then true else false⟩
  have he : f ⁻¹' {⟨true⟩} = A := by ext; simp [f]
  have hf : Preserves L tests f := by
    rintro _ (rfl | rfl | rfl)
    · simpa using h₀
    · rwa [he]
    · simpa using h₁
  obtain ⟨g,⟨hg,hgp⟩,_⟩ := hu _ _ tests_gold f hf
  exact ⟨_,hg _ (Or.inr (Or.inl rfl)),by rw [← preimage_comp,hgp,he]⟩

theorem bst3_criterion (h₀ : ∅ ∈ L) (h₁ : univ ∈ L)
    (hB : GoldBasis B) (hp : Preserves L B p) :
    Universal L B p ↔ Function.Surjective p ∧ ∀ A ∈ L, ∃ U ∈ B, p ⁻¹' U = A := by
  exact ⟨fun hu => ⟨universal_surjective hB hp hu, universal_represents h₀ h₁ hu⟩,
    fun h => universal_of_surjective h.1 h.2⟩


/-- Conditions solely on the distinguished family, without any target space. -/
def GoldTest (L : Set (Set X)) : Prop :=
  (∀ U ∈ L, ∀ (I : Type v) (V : I → Set X), (∀ i, V i ∈ L) →
    (∀ y ∈ U, ∃ i, y ∈ V i) → ∃ t : Set I, t.Finite ∧ ∀ y ∈ U, ∃ i ∈ t, y ∈ V i) ∧
  ∀ y : X, ∃ U ∈ L, y ∈ U ∧
    ∀ x ∈ U, {A ∈ L | x ∈ A} ≠ {A ∈ L | y ∈ A} → ∃ V ∈ L, x ∈ V ∧ y ∉ V

abbrev Classes (L : Set (Set X)) := ↥(range (fun y : X => {A ∈ L | y ∈ A}))
def cls (L : Set (Set X)) (x : X) : Classes L := ⟨_,x,rfl⟩
def basic (L : Set (Set X)) (U : Set X) : Set (Classes L) := {y | U ∈ y.val}
def basics (L : Set (Set X)) := basic L '' L

theorem cls_surj : Function.Surjective (cls L) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

theorem cls_pull {U : Set X} (h : U ∈ L) : cls L ⁻¹' basic L U = U := by
  ext x
  exact ⟨fun hx => hx.2, fun hx => ⟨h,hx⟩⟩

theorem make_gold (h₁ : univ ∈ L) (h₂ : ∀ U ∈ L, ∀ V ∈ L, U ∩ V ∈ L)
    (ht : GoldTest L) : GoldBasis (basics L) := by
  constructor
  · exact ⟨_,h₁,cls_surj.preimage_injective (by rw [cls_pull h₁,preimage_univ])⟩
  · rintro _ ⟨U,hU,rfl⟩ _ ⟨V,hV,rfl⟩
    exact ⟨_,h₂ _ hU _ hV,cls_surj.preimage_injective (by
      rw [cls_pull (h₂ _ hU _ hV),preimage_inter,cls_pull hU,cls_pull hV])⟩
  · rintro _ ⟨U,hU,rfl⟩ I V hV hc
    let W (i : I) := cls L ⁻¹' V i
    have hw (i) : W i ∈ L := by
      obtain ⟨A,hA,h⟩ := hV i
      unfold W
      rwa [← h, cls_pull hA]
    obtain ⟨t,hfin,hcov⟩ := ht.1 _ hU I W hw (fun y hy => hc (cls L y) ⟨hU,hy⟩)
    refine ⟨t,hfin,fun y hy => ?_⟩
    obtain ⟨x,rfl⟩ := cls_surj y
    exact hcov x hy.2
  · intro y
    obtain ⟨a,rfl⟩ := cls_surj y
    obtain ⟨U,hU,ha,hl⟩ := ht.2 a
    refine ⟨_,⟨U,hU,rfl⟩,⟨hU,ha⟩,?_⟩
    intro x hx hne
    obtain ⟨b,rfl⟩ := cls_surj x
    obtain ⟨V,hV,hb,hn⟩ := hl b hx.2 (fun he => hne (Subtype.ext he))
    exact ⟨_,⟨V,hV,rfl⟩,⟨hV,hb⟩,fun h => hn h.2⟩

theorem bst3 (h₀ : ∅ ∈ L) (h₁ : univ ∈ L) (h₂ : ∀ U ∈ L, ∀ V ∈ L, U ∩ V ∈ L) :
    (∃ (Z : Type v) (C : Set (Set Z)) (q : X → Z),
      GoldBasis C ∧ Preserves L C q ∧ Universal L C q) ↔ GoldTest L := by
  classical
  constructor
  · rintro ⟨Z,C,q,hC,hq,hu⟩
    obtain ⟨hs,hr⟩ := (bst3_criterion h₀ h₁ hC hq).mp hu
    constructor
    · intro U hU I V hV hc
      obtain ⟨W,hW,rfl⟩ := hr _ hU
      choose O hO ho using fun i => hr _ (hV i)
      have cov (z) (hz : z ∈ W) : ∃ i, z ∈ O i := by
        obtain ⟨x,rfl⟩ := hs z
        obtain ⟨i,hi⟩ := hc x hz
        exact ⟨i,show x ∈ q ⁻¹' O i by rwa [ho]⟩
      obtain ⟨t,ht,htc⟩ := hC.compact W hW I O hO cov
      refine ⟨t,ht,fun x hx => ?_⟩
      obtain ⟨i,hi,h⟩ := htc _ hx
      exact ⟨i,hi,by rw [← ho]; exact h⟩
    · intro y
      obtain ⟨U,hU,hy,hl⟩ := hC.localClosed (q y)
      refine ⟨_,hq _ hU,hy,fun x hx hne => ?_⟩
      have ne : q x ≠ q y := by
        intro he
        apply hne
        ext A
        by_cases h : A ∈ L
        · obtain ⟨V,_,rfl⟩ := hr _ h
          simp [he]
        · simp [h]
      obtain ⟨V,hV,hxV,hyV⟩ := hl _ hx ne
      exact ⟨_,hq _ hV,hxV,hyV⟩
  · intro ht
    refine ⟨Classes L, basics L, cls L, make_gold h₁ h₂ ht, ?_,
      universal_of_surjective cls_surj (fun U h => ⟨_,⟨U,h,rfl⟩,cls_pull h⟩)⟩
    rintro _ ⟨U,hU,rfl⟩
    rwa [cls_pull hU]

#print axioms bst3_criterion
#print axioms bst3
end TopologyII.Chapter61
