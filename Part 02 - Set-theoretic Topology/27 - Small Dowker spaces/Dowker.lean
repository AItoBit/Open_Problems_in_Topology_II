import Mathlib.Topology.Sequences
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.SetTheory.Cardinal.Aleph

/-! Chapter 27, Problem 8. An ideal and coloring criterion, with a proof
of the product-normality equivalence for infinite compact second-countable factors. -/

namespace SmallDowker
open Topology Set TopologicalSpace Cardinal Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every increasing open cover has a closed refinement with the same indices. -/
def Shrinks (X : Type) [TopologicalSpace X] : Prop :=
  ∀ W : ℕ → Set X, (∀ n, IsOpen (W n)) → Monotone W → (∀ x, ∃ n, x ∈ W n) →
    ∃ K : ℕ → Set X, (∀ n, IsClosed (K n) ∧ K n ⊆ W n) ∧ ∀ x, ∃ n, x ∈ K n

theorem shrink_from_product [Infinite Y] [CompactSpace Y] [FirstCountableTopology Y]
    [T1Space Y] (hn : NormalSpace (X × Y)) : Shrinks X := by
  intro W hw hm hcov
  let e := Infinite.natEmbedding Y
  obtain ⟨a, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq e
  let u := e ∘ φ
  have hi : Function.Injective u := e.injective.comp hφ.injective
  let S : Set (X × Y) := {p | ∃ n, p.1 ∉ W n ∧ p.2 = u n ∧ u n ≠ a}
  have hsub : (univ : Set X) ×ˢ ({a} : Set Y) ⊆ (closure S)ᶜ := by
    rintro ⟨x, y⟩ ⟨-, hya⟩ hmem
    change y = a at hya
    subst y
    obtain ⟨n, hx⟩ := hcov x
    let B := (u '' Iic n) \ {a}
    have hB : IsClosed B := (((finite_Iic n).image u).subset (fun _ h => h.1)).isClosed
    have ha : a ∈ Bᶜ := fun h => h.2 rfl
    obtain ⟨⟨z, b⟩, ⟨hz, hb⟩, m, hzm, hbm, hma⟩ :=
      mem_closure_iff.mp hmem _ ((hw n).prod hB.isOpen_compl) ⟨hx, ha⟩
    change b = u m at hbm
    rcases le_total n m with h | h
    · exact hzm (hm h hz)
    · exact hb ⟨⟨m, h, hbm.symm⟩, fun hba => hma (hbm.symm.trans hba)⟩
  obtain ⟨V, ho, hv, hcl⟩ := normal_exists_closure_subset
    (isClosed_univ.prod isClosed_singleton) isClosed_closure.isOpen_compl hsub
  let K (n : ℕ) := {x : X | (x, u n) ∈ closure V ∧ u n ≠ a}
  refine ⟨K, fun n => ⟨?_, ?_⟩, ?_⟩
  · by_cases h : u n = a
    · simp [K, h]
    · simp only [K, h, ne_eq, not_false_eq_true, and_true]
      exact isClosed_closure.preimage (continuous_id.prodMk continuous_const)
  · intro x hx
    by_contra h
    exact hcl hx.1 (subset_closure ⟨n, h, rfl, hx.2⟩)
  · intro x
    have hlim : Tendsto (fun n => (x, u n)) atTop (𝓝 (x, a)) :=
      tendsto_const_nhds.prodMk_nhds ht
    obtain ⟨n, hs⟩ := eventually_atTop.mp
      (hlim.eventually (ho.eventually_mem (hv ⟨mem_univ x, rfl⟩)))
    by_cases h : u n = a
    · exact ⟨n+1, subset_closure (hs _ (Nat.le_succ n)),
        fun he => (Nat.succ_ne_self n) (hi (he.trans h.symm))⟩
    · exact ⟨n, subset_closure (hs _ le_rfl), h⟩

/-- Finite shrinking over a closed part of the base. The open set returned
covers the part of A over K and its closure avoids B. -/
private theorem finite_step [NormalSpace X] (A B : Set (X × Y))
    (W : ℕ → Set X) (hw : ∀ i, IsOpen (W i))
    (step : ∀ i (L : Set X), IsClosed L → L ⊆ W i →
      ∃ V : Set (X × Y), IsOpen V ∧ Disjoint (closure V) B ∧ ∀ p ∈ A, p.1 ∈ L → p ∈ V)
    (n : ℕ) (K : Set X) (hk : IsClosed K) (hsub : K ⊆ ⋃ i ∈ Iic n, W i) :
    ∃ V : Set (X × Y), IsOpen V ∧ Disjoint (closure V) B ∧ ∀ p ∈ A, p.1 ∈ K → p ∈ V := by
  induction n generalizing K with
  | zero =>
    apply step 0 K hk
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hsub hx)
    exact (Nat.eq_zero_of_le_zero hi) ▸ hxi
  | succ n ih =>
    let U := ⋃ i ∈ Iic n, W i
    have ho : IsOpen U := isOpen_biUnion (fun i _ => hw i)
    have hdiff : K \ U ⊆ W (n+1) := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hsub hx.1)
      rcases Nat.eq_or_lt_of_le hi with he | hl
      · exact he ▸ hxi
      · exact (hx.2 (mem_iUnion₂.mpr ⟨i, Nat.le_of_lt_succ hl, hxi⟩)).elim
    obtain ⟨G, hg, hgsub, hcl⟩ :=
      normal_exists_closure_subset (hk.sdiff ho) (hw (n+1)) hdiff
    obtain ⟨V, hv, hdv, hav⟩ := step (n+1) (closure G) isClosed_closure hcl
    have hrem : K \ G ⊆ U := by
      intro x hx
      by_contra hxu
      exact hx.2 (hgsub ⟨hx.1, hxu⟩)
    obtain ⟨T, ht, hdt, hat⟩ := ih _ (hk.sdiff hg) hrem
    refine ⟨V ∪ T, hv.union ht, ?_, ?_⟩
    · rw [closure_union, disjoint_union_left]
      exact ⟨hdv, hdt⟩
    · intro p hp hpk
      by_cases h : p.1 ∈ G
      · exact Or.inl (hav p hp (subset_closure h))
      · exact Or.inr (hat p hp ⟨hpk, h⟩)

/-- The good base points for a vertical window O are those where A is
inside O and B misses its closure. Closed projection makes this set open. -/
private def good (A B : Set (X × Y)) (O : Set Y) : Set X :=
  (Prod.fst '' (A ∩ Prod.snd ⁻¹' Oᶜ))ᶜ ∩
  (Prod.fst '' (B ∩ Prod.snd ⁻¹' closure O))ᶜ

private theorem separating_cover [NormalSpace X] (h : Shrinks X) [CompactSpace Y]
    [T2Space Y] [SecondCountableTopology Y] {A B : Set (X × Y)}
    (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B) : HasSeparatingCover A B := by
  let D := {s : Set (Set Y) | s.Finite ∧ s ⊆ countableBasis Y}
  have hD : D.Countable := countable_setOf_finite_subset (countable_countableBasis Y)
  obtain ⟨d, he⟩ := hD.exists_eq_range ⟨∅, finite_empty, empty_subset _⟩
  let O (n : ℕ) := ⋃₀ d n
  have ho (n : ℕ) : IsOpen (O n) := by
    have hh : d n ∈ D := he.symm ▸ mem_range_self n
    exact isOpen_sUnion fun _ ht => isOpen_of_mem_countableBasis (hh.2 ht)
  let W (n : ℕ) := good A B (O n)
  have hw (n : ℕ) : IsOpen (W n) := by
    exact (isClosedMap_fst_of_compactSpace _
      (ha.inter ((ho n).isClosed_compl.preimage continuous_snd))).isOpen_compl.inter
      (isClosedMap_fst_of_compactSpace _
        (hb.inter (isClosed_closure.preimage continuous_snd))).isOpen_compl
  have hcov (x : X) : ∃ n, x ∈ W n := by
    let l (y : Y) := (x, y)
    have hl : Continuous l := continuous_const.prodMk continuous_id
    have has := ha.preimage hl
    have hbs := hb.preimage hl
    have hsub : l ⁻¹' A ⊆ (l ⁻¹' B)ᶜ := fun _ h => disjoint_left.mp hd h
    obtain ⟨G, hg, hag, hgb⟩ :=
      normal_exists_closure_subset has hbs.isOpen_compl hsub
    let E := {U ∈ countableBasis Y | U ⊆ G}
    have hs : l ⁻¹' A ⊆ ⋃ U ∈ E, U := by
      intro y hy
      obtain ⟨V, hv, hyv, hvg⟩ :=
        (isBasis_countableBasis Y).exists_subset_of_mem_open (hag hy) hg
      exact mem_iUnion₂.mpr ⟨V, ⟨hv, hvg⟩, hyv⟩
    obtain ⟨s, hse, hfin, hs⟩ := has.isCompact.elim_finite_subcover_image
      (fun U h => isOpen_of_mem_countableBasis h.1) hs
    have hsd : s ∈ D := ⟨hfin, fun U h => (hse h).1⟩
    rw [he] at hsd
    obtain ⟨n, rfl⟩ := hsd
    have hog : O n ⊆ G := by
      intro y hy
      obtain ⟨U, hu, hyu⟩ := mem_sUnion.mp hy
      exact (hse hu).2 hyu
    refine ⟨n, ?_, ?_⟩
    · rintro ⟨⟨z, y⟩, ⟨hp, hn⟩, rfl⟩
      obtain ⟨U, hU, hy⟩ := mem_iUnion₂.mp (hs hp)
      exact hn (mem_sUnion.mpr ⟨U, hU, hy⟩)
    · rintro ⟨⟨z, y⟩, ⟨hp, hn⟩, rfl⟩
      exact hgb (closure_mono hog hn) hp
  let R (n : ℕ) := ⋃ i ∈ Iic n, W i
  have hm : Monotone R := by
    intro m n hmn x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, le_trans hi hmn, hxi⟩
  have hr (x : X) : ∃ n, x ∈ R n := by
    obtain ⟨n, hn⟩ := hcov x
    exact ⟨n, mem_iUnion₂.mpr ⟨n, Nat.le_refl n, hn⟩⟩
  obtain ⟨K, hk, hkc⟩ := h R (fun _ => isOpen_biUnion (fun i _ => hw i)) hm hr
  have step (i : ℕ) (L : Set X) (hl : IsClosed L) (hs : L ⊆ W i) :
      ∃ V : Set (X × Y), IsOpen V ∧ Disjoint (closure V) B ∧ ∀ p ∈ A, p.1 ∈ L → p ∈ V := by
    obtain ⟨U, hu, hlu, hcl⟩ := normal_exists_closure_subset hl (hw i) hs
    refine ⟨U ×ˢ O i, hu.prod (ho i), ?_, ?_⟩
    · rw [closure_prod_eq]
      exact disjoint_left.mpr fun p hp hpb => (hcl hp.1).2 ⟨p, ⟨hpb, hp.2⟩, rfl⟩
    · intro p hp hpl
      refine ⟨hlu hpl, ?_⟩
      by_contra hn
      exact (hs hpl).1 ⟨p, ⟨hp, hn⟩, rfl⟩
  choose V hv hdv hvc using fun n => finite_step A B W hw step n (K n) (hk n).1 (hk n).2
  refine ⟨V, ?_, fun n => ⟨hv n, hdv n⟩⟩
  intro p hp
  obtain ⟨n, hn⟩ := hkc p.1
  exact mem_iUnion.mpr ⟨n, hvc n p hp hn⟩

theorem product_iff [NormalSpace X] [Infinite Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] : NormalSpace (X × Y) ↔ Shrinks X := by
  refine ⟨shrink_from_product, fun h => ⟨?_⟩⟩
  intro A B ha hb hd
  exact hasSeparatingCovers_iff_separatedNhds.mp
    ⟨separating_cover h ha hb hd, separating_cover h hb ha hd.symm⟩

abbrev Interval := Icc (0 : ℝ) 1

theorem interval_iff [NormalSpace X] : NormalSpace (X × Interval) ↔ Shrinks X := by
  haveI : Infinite Interval := (Icc_infinite (show (0 : ℝ) < 1 from zero_lt_one)).to_subtype
  exact product_iff
#print axioms interval_iff

/-! Purely set theoretic side. `J x A` means A is small at x. -/
variable {I : Type}

structure IdealSystem (J : I → Set I → Prop) : Prop where
  empty : ∀ x, J x ∅
  down : ∀ x A B, A ⊆ B → J x B → J x A
  join : ∀ x A B, J x A → J x B → J x (A ∪ B)
  proper : ∀ x A, J x A → x ∉ A
  single : ∀ x y, x ≠ y → J x {y}
  coherent : ∀ x A, J x A → J x {y | ¬ J y A}
  split : ∀ A B, (∀ x, J x A ∨ J x B) → ∃ C : Set I,
    (∀ x ∈ A, J x C) ∧ (∀ x ∈ B, J x Cᶜ)

/-- A demand function with small upward jumps, defeating every coloring. -/
def Obstruction (J : I → Set I → Prop) : Prop :=
  ∃ d : I → ℕ, (∀ x, J x {y | d x < d y}) ∧
    ∀ g : I → ℕ, ∃ x n, n < d x ∧ ¬ J x {y | g y = n}

def Combinatorial (I : Type) : Prop :=
  ∃ J : I → Set I → Prop, IdealSystem J ∧ Obstruction J

def DowkerOn (I : Type) : Prop :=
  ∃ _ : TopologicalSpace I, T4Space I ∧ ¬ NormalSpace (I × Interval)

def small (x : X) (A : Set X) : Prop := x ∉ closure A

theorem ideals_of_normal [T4Space X] : IdealSystem (small (X := X)) where
  empty := by simp [small]
  down := fun _ _ _ hab hb h => hb (closure_mono hab h)
  join := by
    intro x A B ha hb h
    rw [closure_union] at h
    exact h.elim ha hb
  proper := fun _ _ h ha => h (subset_closure ha)
  single := by
    intro x y h
    simpa [small, isClosed_singleton.closure_eq] using h
  coherent := by
    intro x A h
    have hs : {y | ¬small y A} ⊆ closure A := fun _ hy => not_not.mp hy
    exact fun hh => h (closure_minimal hs isClosed_closure hh)
  split := by
    intro A B h
    have hd : Disjoint (closure A) (closure B) := by
      exact disjoint_left.mpr fun x ha hb => (h x).elim (fun ha' => ha' ha) (fun hb' => hb' hb)
    obtain ⟨U, V, hu, hv, hau, hbv, huv⟩ :=
      normal_separation isClosed_closure isClosed_closure hd
    refine ⟨Uᶜ, ?_, ?_⟩
    · intro x hx hm
      rw [hu.isClosed_compl.closure_eq] at hm
      exact hm (hau (subset_closure hx))
    · intro x hx hm
      rw [compl_compl] at hm
      obtain ⟨y, hy, hyu⟩ := mem_closure_iff.mp hm V hv (hbv (subset_closure hx))
      exact disjoint_left.mp huv hyu hy

variable {J : I → Set I → Prop}

def topologyOf (h : IdealSystem J) : TopologicalSpace I where
  IsOpen U := ∀ x ∈ U, J x Uᶜ
  isOpen_univ := by simpa using h.empty
  isOpen_inter := by
    intro U V hu hv x hx
    rw [compl_inter]
    exact h.join _ _ _ (hu x hx.1) (hv x hx.2)
  isOpen_sUnion := by
    intro S hs x hx
    obtain ⟨U, hu, hxu⟩ := mem_sUnion.mp hx
    exact h.down _ _ _ (compl_subset_compl.mpr (subset_sUnion_of_mem hu)) (hs U hu x hxu)

theorem realize (h : IdealSystem J) :
    ∃ _ : TopologicalSpace I, T4Space I ∧ ∀ x A, J x A ↔ small x A := by
  letI := topologyOf h
  have he (x : I) (A : Set I) : J x A ↔ small x A := by
    constructor
    · intro hx hm
      have ho : IsOpen {y | J y A} := fun y hy => h.coherent y A hy
      obtain ⟨y, hy, hya⟩ := mem_closure_iff.mp hm _ ho hx
      exact h.proper y A hy hya
    · intro hn
      have ho : ∀ z ∈ (closure A)ᶜ, J z (closure A)ᶜᶜ := (show IsOpen (closure A)ᶜ from isClosed_closure.isOpen_compl)
      exact h.down _ _ _ (by rw [compl_compl]; exact subset_closure) (ho x hn)
  haveI : T1Space I := by
    refine ⟨fun y => isOpen_compl_iff.mp ?_⟩
    change ∀ x ∈ ({y} : Set I)ᶜ, J x ({y} : Set I)ᶜᶜ
    rw [compl_compl]
    exact fun x hx => h.single _ _ hx
  haveI : NormalSpace I := by
    constructor
    intro A B ha hb hd
    have hs (x : I) : J x A ∨ J x B := by
      rw [he, he, small, small, ha.closure_eq, hb.closure_eq]
      by_cases hx : x ∈ A
      · exact Or.inr (disjoint_left.mp hd hx)
      · exact Or.inl hx
    obtain ⟨C, hac, hbc⟩ := h.split A B hs
    refine ⟨(closure C)ᶜ, (closure Cᶜ)ᶜ, isClosed_closure.isOpen_compl,
      isClosed_closure.isOpen_compl, fun x hx => (he x _).mp (hac x hx),
      fun x hx => (he x _).mp (hbc x hx), ?_⟩
    exact disjoint_left.mpr fun x hx hy => hy (subset_closure (fun h => hx (subset_closure h)))
  exact ⟨topologyOf h, inferInstance, he⟩

theorem coloring_iff {L : X → Set X → Prop} (he : ∀ x A, L x A ↔ small x A) :
    Obstruction L ↔ ¬ Shrinks X := by
  classical
  constructor
  · rintro ⟨d, hd, bad⟩ h
    let W (n : ℕ) := {x | d x ≤ n}
    have hw (n : ℕ) : IsOpen (W n) := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      have hs := (he x _).mp (hd x)
      refine mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hs) ?_
      intro y hy
      exact Nat.le_trans (le_of_not_gt (fun h : d x < d y => hy (subset_closure h))) hx
    have hm : Monotone W := fun _ _ hmn _ hx => Nat.le_trans hx hmn
    obtain ⟨K, hk, hcov⟩ := h W hw hm (fun x => ⟨d x, Nat.le_refl _⟩)
    choose g hg using hcov
    obtain ⟨x, n, hn, hbad⟩ := bad g
    apply hbad
    apply (he _ _).mpr
    have hsub : {y | g y = n} ⊆ K n := by
      intro y hy
      exact (show g y = n from hy) ▸ hg y
    intro hm
    exact (not_le_of_gt hn) ((hk n).2 (closure_minimal hsub (hk n).1 hm))
  · intro hn
    by_contra hb
    apply hn
    intro W hw hm hcov
    let d (x : X) := Nat.find (hcov x)
    have hdx (x : X) : x ∈ W (d x) := Nat.find_spec (hcov x)
    have hd (x : X) : L x {y | d x < d y} := by
      apply (he _ _).mpr
      intro hx
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hx _ (hw _) (hdx x)
      exact (not_le_of_gt hy') (Nat.find_min' (hcov y) hy)
    by_contra hk
    apply hb
    refine ⟨d, hd, fun g => ?_⟩
    by_contra hgood
    push_neg at hgood
    apply hk
    refine ⟨fun n => closure {y | g y = n}, fun n => ⟨isClosed_closure, ?_⟩, ?_⟩
    · intro x hx
      have hdxn : d x ≤ n := by
        by_contra h
        exact (he x _).mp (hgood x n (lt_of_not_ge h)) hx
      exact hm hdxn (hdx x)
    · exact fun x => ⟨g x, subset_closure (show x ∈ {y | g y = g x} from rfl)⟩

theorem on_carrier (I : Type) : DowkerOn I ↔ Combinatorial I := by
  constructor
  · rintro ⟨t, hT, hn⟩
    exact ⟨small, ideals_of_normal,
      (coloring_iff (L := small) (fun _ _ => Iff.rfl)).mpr (mt interval_iff.mpr hn)⟩
  · rintro ⟨J, h, hb⟩
    obtain ⟨t, hT, he⟩ := realize h
    exact ⟨t, hT, fun hn => (coloring_iff he).mp hb (interval_iff.mp hn)⟩

/-- Chapter 27, Problem 8. The right side contains only sets, ideals,
natural-number colorings and the cardinality constraint. -/
theorem problem8 :
    (∃ I : Type, #I = ℵ_ 1 ∧ DowkerOn I) ↔
    (∃ I : Type, #I = ℵ_ 1 ∧ Combinatorial I) := by
  simp only [on_carrier]

#print axioms product_iff
#print axioms coloring_iff
#print axioms on_carrier
#print axioms problem8
end SmallDowker
