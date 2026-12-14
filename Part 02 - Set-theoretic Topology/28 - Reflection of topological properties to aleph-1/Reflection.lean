import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Sequences
import Mathlib.Topology.Metrizable.Basic

/-!
# Chapter 28 — reflection to ℵ₁

The first part studies Problem 8 by closing under limits and countable
failures to cover. The second part studies the covering trees of Problem 7′.
-/

open Set Filter Topology TopologicalSpace Order Ordinal Cardinal

namespace TallReflection

/-- Well-founded countably branching trees with a bit and a Baire-space
parameter at each non-leaf node. -/
inductive Term where
  | leaf
  | node (b : Bool) (p : ℕ → ℕ) (s : ℕ → Term)

/-- Encode the tree on finite paths. The zero edge stores the parameter. -/
def code : Term → List ℕ → ℕ
  | .leaf, _ => 0
  | .node b _ _, [] => if b then 2 else 1
  | .node _ _ _, [0] => 0
  | .node _ p _, 0 :: i :: _ => p i
  | .node _ _ s, (i+1) :: l => code (s i) l

theorem code_injective : Function.Injective code := by
  intro t u he
  induction t generalizing u with
  | leaf =>
    cases u with
    | leaf => rfl
    | node b p s => cases b <;> simpa [code] using congrFun he []
  | node b p s ih =>
    cases u with
    | leaf => cases b <;> simpa [code] using congrFun he []
    | node c q t =>
      have hb : b = c := by
        cases b <;> cases c <;> first | rfl | simpa [code] using congrFun he []
      have hp : p = q := by
        funext i
        simpa [code] using congrFun he [0,i]
      have hs : s = t := by
        funext i
        apply ih i
        funext l
        simpa [code] using congrFun he ((i+1) :: l)
      rw [hb, hp, hs]

theorem term_card : #Term ≤ 𝔠 := by
  apply (mk_le_of_injective code_injective).trans
  simp [aleph0_power_aleph0]

variable {X : Type}

/-- Close a single point under a family of operations of countable arity. -/
def evaluate (p : X) (G : Bool → (ℕ → ℕ) → (ℕ → X) → X) : Term → X
  | .leaf => p
  | .node b q s => G b q fun i => evaluate p G (s i)

theorem closed_hull (p : X) (G : Bool → (ℕ → ℕ) → (ℕ → X) → X) :
    ∃ H : Set X, p ∈ H ∧ #H ≤ 𝔠 ∧
      ∀ b q (s : ℕ → X), (∀ n, s n ∈ H) → G b q s ∈ H := by
  refine ⟨range (evaluate p G), ⟨.leaf, rfl⟩, ?_, ?_⟩
  · exact (mk_range_le).trans term_card
  intro b q s hs
  choose t ht using hs
  exact ⟨.node b q t, by simp only [evaluate, ht]⟩

private theorem index_set [Nonempty X] {L : Set X} (h : #L ≤ 𝔠) :
    ∃ e : (ℕ → ℕ) → X, L ⊆ range e := by
  classical
  by_cases hn : L.Nonempty
  · haveI : Nonempty L := hn.to_subtype
    have hm : #L ≤ #(ℕ → ℕ) := by simpa [mk_arrow, aleph0_power_aleph0] using h
    obtain ⟨i⟩ := hm
    refine ⟨fun q => (Function.invFun i q).val, ?_⟩
    intro x hx
    refine ⟨i ⟨x, hx⟩, ?_⟩
    exact congrArg Subtype.val (Function.leftInverse_invFun i.injective ⟨x, hx⟩)
  · exact ⟨fun _ => Classical.arbitrary X, fun x hx => (hn ⟨x, hx⟩).elim⟩

variable [TopologicalSpace X]

def limits (s : ℕ → X) : Set X := {x | Tendsto s atTop (𝓝 x)}

/-- In a Lindelöf first-countable T₁ space, the full cardinal bound is
equivalent to that bound for the limit set of every single sequence. -/
theorem problem8_iff [FirstCountableTopology X] [LindelofSpace X] [T1Space X] :
    #X ≤ 𝔠 ↔ ∀ s : ℕ → X, #(limits s) ≤ 𝔠 := by
  classical
  constructor
  · exact fun h s => (mk_set_le _).trans h
  intro h
  cases isEmpty_or_nonempty X with
  | inl he => simp
  | inr hX =>
    choose B hB hb using fun x : X => (nhds_basis_opens x).exists_antitone_subbasis
    choose E hE using fun s => index_set (h s)
    let p : X := Classical.arbitrary X
    let V := fun (q : ℕ → ℕ) (s : ℕ → X) => ⋃ i, B (s i) (q i)
    have ha : ∀ q s, ∃ z : X, (∃ x, x ∉ V q s) → z ∉ V q s := by
      intro q s
      by_cases hy : ∃ x, x ∉ V q s
      · obtain ⟨x, hx⟩ := hy
        exact ⟨x, fun _ => hx⟩
      · exact ⟨p, fun h => (hy h).elim⟩
    choose A hA using ha
    let G := fun (b : Bool) (q : ℕ → ℕ) (s : ℕ → X) => if b then E s q else A q s
    obtain ⟨H, hp, hc, hg⟩ := closed_hull p G
    have hcl : IsClosed H := by
      apply isClosed_of_closure_subset
      intro x hx
      obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp hx
      obtain ⟨q, rfl⟩ := hE s (show x ∈ limits s from ht)
      exact hg true q s hs
    have hu : H = Set.univ := by
      apply eq_univ_of_forall
      intro y
      by_contra hy
      have havoid : ∀ x : H, ∃ n, y ∉ B x.val n := by
        intro x
        have hxy : x.val ≠ y := fun e => hy (e ▸ x.property)
        obtain ⟨n, -, hn⟩ := (hb x.val).toHasBasis.mem_iff.mp
          (isOpen_compl_singleton.mem_nhds (show x.val ∈ ({y} : Set X)ᶜ from hxy))
        exact ⟨n, fun hm => hn hm rfl⟩
      choose k hk using havoid
      let U := fun x : H => B x.val (k x)
      have hcover : H ⊆ ⋃ x, U x := fun x hx =>
        mem_iUnion.mpr ⟨⟨x, hx⟩, (hB x _).1⟩
      obtain ⟨D, hd, hD⟩ := hcl.isLindelof.elim_countable_subcover U
        (fun x => (hB _ _).2) hcover
      obtain ⟨x, hx, -⟩ := mem_iUnion₂.mp (hD hp)
      obtain ⟨d, rfl⟩ := hd.exists_eq_range ⟨x, hx⟩
      let q := fun n => k (d n)
      let s := fun n => (d n).val
      have hv : y ∉ V q s := fun hm =>
        (mem_iUnion.mp hm).elim (fun i hi => hk (d i) hi)
      have hz : A q s ∈ H := hg false q s (fun i => (d i).property)
      obtain ⟨z, ⟨i, rfl⟩, hi⟩ := mem_iUnion₂.mp (hD hz)
      exact hA q s ⟨y, hv⟩ (mem_iUnion.mpr ⟨i, hi⟩)
    simpa [hu] using hc

/-- The Hausdorff case follows from uniqueness of limits. -/
theorem arhangelskii [FirstCountableTopology X] [LindelofSpace X] [T2Space X] :
    #X ≤ 𝔠 := by
  apply problem8_iff.mpr
  intro s
  have hs : (limits s).Subsingleton := fun _ hx _ hy => tendsto_nhds_unique hx hy
  exact hs.cardinalMk_le_one.trans (one_le_aleph0.trans aleph0_le_continuum)

/-- Ordinals below the first uncountable ordinal, in a small type. -/
abbrev Step := (ω₁ : Ordinal.{0}).toType

theorem step_card : #Step = ℵ₁ := by
  rw [Step, mk_toType, card_omega]

theorem bounded {D : Set Step} (hd : D.Countable) : ∃ a : Step, ∀ b ∈ D, b < a := by
  haveI : Countable D := hd.to_subtype
  let e := (Ordinal.enumIsoToType (ω₁ : Ordinal.{0})).symm
  let d : D → Ordinal.{0} := fun i => (e i.val).val
  have hu : iSup d < ω₁ := by
    rw [← Cardinal.ord_aleph]
    apply Ordinal.iSup_sequence_lt_omega1
    intro i
    rw [Cardinal.ord_aleph]
    exact (e i.val).property
  refine ⟨e.symm ⟨succ (iSup d), (Cardinal.isSuccLimit_omega 1).succ_lt hu⟩, ?_⟩
  intro b hb
  apply e.lt_iff_lt.mp
  rw [e.apply_symm_apply]
  exact lt_succ_of_le (Ordinal.le_iSup d ⟨b, hb⟩)

/-- Each of ℵ₁ tasks is revisited cofinally often. -/
theorem schedule : ∃ w : Step → Step, ∀ i a, ∃ b ≥ a, w b = i := by
  classical
  have h : #(Step × Step) = #Step := by
    simp only [mk_prod, step_card, Cardinal.lift_id, mul_eq_self aleph0_lt_aleph_one.le]
  obtain ⟨e⟩ := Cardinal.eq.mp h
  refine ⟨fun b => (e.symm b).1, ?_⟩
  intro i a
  by_contra hn
  have ht : ∀ j, e (i, j) < a := fun j => lt_of_not_ge fun h =>
    hn ⟨_, h, by simp⟩
  let g : Step → Iio a := fun j => ⟨_, ht j⟩
  have hi : Function.Injective g := fun j k h =>
    congrArg Prod.snd (e.injective (congrArg Subtype.val h))
  have hl : #(Iio a) < ℵ₁ := by
    have hu : ∀ b : Step, #(Iio b) < ℵ₁ := by
      unfold Step
      rw [← Cardinal.ord_aleph]
      exact fun b => Cardinal.mk_Iio_ord_toType b
    exact hu a
  exact (not_le_of_gt hl) (step_card ▸ mk_le_of_injective hi)

/-- Successor nodes of Tall's tree. Root and limit labels can be ignored
when proving a positive result using only the successor labels. -/
structure CoverTree (X : Type) [TopologicalSpace X] where
  move : ∀ a : Step, (∀ b : Step, b < a → ℕ) → ℕ → Set X
  opened : ∀ a p n, IsOpen (move a p n)
  covers : ∀ a p x, ∃ n, x ∈ move a p n

namespace CoverTree
variable (T : CoverTree X)

def selected (f : Step → ℕ) (a : Step) : Set X := T.move a (fun b _ => f b) (f a)

def succeeds : Prop :=
  ∃ (f : Step → ℕ) (a : Step), ∀ x : X, ∃ b < a, x ∈ T.selected f b

theorem bounded_subcover (U : Step → Set X) (ho : ∀ a, IsOpen (U a))
    {S : Set X} (hl : IsLindelof S) (hc : S ⊆ ⋃ a, U a) :
    ∃ a : Step, ∀ x ∈ S, ∃ b < a, x ∈ U b := by
  obtain ⟨D, hd, hh⟩ := hl.elim_countable_subcover U ho hc
  obtain ⟨a, ha⟩ := bounded hd
  refine ⟨a, ?_⟩
  intro x hx
  obtain ⟨b, hb, hm⟩ := mem_iUnion₂.mp (hh hx)
  exact ⟨b, ha b hb, hm⟩

/-- Play a branch that covers a fresh point in each scheduled set
whenever the previous moves have not yet covered that set. -/
theorem play (W : Step → Set X) :
    ∃ f : Step → ℕ, ∀ a, (∃ x ∈ W a, ∀ b < a, x ∉ T.selected f b) →
      ∃ x ∈ W a, x ∈ T.selected f a ∧ ∀ b < a, x ∉ T.selected f b := by
  classical
  let New := fun (a : Step) (p : ∀ b : Step, b < a → ℕ) x =>
    x ∈ W a ∧ ∀ (b : Step) (h : b < a), x ∉ T.move b
      (fun c hc => p c (lt_trans hc h)) (p b h)
  have he : ∀ a p, ∃ n, (∃ x, New a p x) → ∃ x, New a p x ∧ x ∈ T.move a p n := by
    intro a p
    by_cases h : ∃ x, New a p x
    · obtain ⟨x, hx⟩ := h
      obtain ⟨n, hn⟩ := T.covers a p x
      exact ⟨n, fun _ => ⟨x, hx, hn⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose pick hp using he
  let f := wellFounded_lt.fix (C := fun _ : Step => ℕ) pick
  refine ⟨f, ?_⟩
  intro a ha
  have hfa : f a = pick a (fun b _ => f b) := WellFounded.fix_eq _ _ a
  obtain ⟨x, ⟨hx, hnew⟩, hm⟩ := hp a (fun b _ => f b) ha
  exact ⟨x, hx, by unfold selected; rw [hfa]; exact hm, hnew⟩

/-- Problem 7′ for Lindelöf spaces covered by at most ℵ₁ hereditarily
Lindelöf subspaces, without any separation or pseudocharacter hypothesis. -/
theorem succeeds_of_cover [LindelofSpace X] (S : Step → Set X)
    (hs : ∀ i, IsHereditarilyLindelof (S i)) (hc : ∀ x, ∃ i, x ∈ S i) :
    T.succeeds := by
  obtain ⟨w, hw⟩ := schedule
  obtain ⟨f, hf⟩ := T.play (fun a => S (w a))
  let U := T.selected f
  have hopen : ∀ a, IsOpen (U a) := fun a => T.opened a _ _
  have hall : Set.univ ⊆ ⋃ a, U a := by
    intro x _
    obtain ⟨i, hi⟩ := hc x
    obtain ⟨a, ha⟩ := bounded_subcover U hopen
      (hs i (S i ∩ ⋃ b, U b) inter_subset_left) inter_subset_right
    obtain ⟨b, hb, he⟩ := hw i a
    by_contra hn
    obtain ⟨y, hy, hm, hy'⟩ := hf b ⟨x, by simpa [he] using hi,
      fun c _ h => hn (mem_iUnion.mpr ⟨c, h⟩)⟩
    rw [he] at hy
    obtain ⟨c, hc, hmem⟩ := ha y ⟨hy, mem_iUnion.mpr ⟨b, hm⟩⟩
    exact hy' c (hc.trans_le hb) hmem
  obtain ⟨a, ha⟩ := bounded_subcover U hopen isLindelof_univ hall
  exact ⟨f, a, fun x => ha x (mem_univ _)⟩

theorem succeeds_of_small [LindelofSpace X] (h : #X ≤ ℵ₁) : T.succeeds := by
  rw [← step_card] at h
  obtain ⟨e⟩ := h
  apply T.succeeds_of_cover (fun i => e ⁻¹' {i})
  · intro i t ht
    apply Set.Subsingleton.isLindelof
    intro x hx y hy
    exact e.injective ((mem_singleton_iff.mp (ht hx)).trans (mem_singleton_iff.mp (ht hy)).symm)
  exact fun x => ⟨e x, rfl⟩

theorem succeeds_of_CH [FirstCountableTopology X] [LindelofSpace X] [T2Space X]
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : T.succeeds :=
  T.succeeds_of_small (arhangelskii.trans_eq ch)

end CoverTree

/-- The nontrivial formulation of Problem 9 assumes uncountability. -/
def HasLindelofSubspace (X : Type) [TopologicalSpace X] : Prop :=
  ∃ S : Set X, #S = ℵ₁ ∧ IsLindelof S

theorem problem9_hereditary [HereditarilyLindelofSpace X] [Uncountable X] :
    HasLindelofSubspace X := by
  have h : #Step ≤ #X := by
    rw [step_card, ← succ_aleph0]
    exact succ_le_iff.mpr aleph0_lt_mk
  obtain ⟨e⟩ := h
  exact ⟨range e, (mk_range_eq _ e.injective).trans step_card,
    HereditarilyLindelof_LindelofSets _⟩

theorem problem9_CH [FirstCountableTopology X] [LindelofSpace X] [T2Space X]
    [Uncountable X] (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : HasLindelofSubspace X := by
  refine ⟨Set.univ, ?_, isLindelof_univ⟩
  rw [mk_univ]
  apply le_antisymm (arhangelskii.trans_eq ch)
  rw [← succ_aleph0]
  exact succ_le_iff.mpr aleph0_lt_mk

theorem problem9_literal_counterexample : ¬ HasLindelofSubspace Unit := by
  rintro ⟨S, h, _⟩
  exact (not_le_of_gt aleph0_lt_aleph_one) (h ▸ (mk_le_aleph0 (α := S)))

/-- Countable previous stages, used in the reflection argument. -/
theorem countable_initial (a : Step) : (Iio a).Countable := by
  rw [countable_iff_lt_aleph_one]
  revert a
  unfold Step
  rw [← Cardinal.ord_aleph]
  exact fun b => Cardinal.mk_Iio_ord_toType b

/-- A non-second-countable first-countable space has a non-second-countable
subspace of size at most ℵ₁ containing any prescribed countable set. -/
theorem reflect_second_countability [FirstCountableTopology X]
    {D : Set X} (hd : D.Countable)
    (h : ∀ H : Set X, D ⊆ H → #H ≤ ℵ₁ → SecondCountableTopology H) :
    SecondCountableTopology X := by
  classical
  by_contra hn
  choose B hB hb using fun x : X => (nhds_basis_opens x).exists_antitone_subbasis
  let Small := {s : Set X // s.Countable}
  have hw : ∀ A : Small, ∃ E : Small, D ⊆ E.val ∧ ∃ x ∈ E.val,
      ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
        ∀ y ∈ A.val, ∀ n, x ∈ B y n → ∃ z ∈ E.val, z ∈ B y n ∧ z ∉ U := by
    intro A
    let V := ⋃ y ∈ A.val, range (B y)
    have hc : V.Countable := A.property.biUnion fun y _ => countable_range (B y)
    have ho : ∀ v ∈ V, IsOpen v := by
      intro v hv
      obtain ⟨y, _, n, rfl⟩ := mem_iUnion₂.mp hv
      exact (hB y n).2
    have hm : ¬ ∀ x U, x ∈ U → IsOpen U → ∃ v ∈ V, x ∈ v ∧ v ⊆ U :=
      fun hx => hn ((isTopologicalBasis_of_isOpen_of_nhds ho hx).secondCountableTopology hc)
    push_neg at hm
    obtain ⟨x, U, hx, hu, hm⟩ := hm
    have hz : ∀ v : V, ∃ z, x ∈ v.val → z ∈ v.val ∧ z ∉ U := by
      intro v
      by_cases hv : x ∈ v.val
      · obtain ⟨z, h1, h2⟩ := not_subset.mp (hm v.val v.property hv)
        exact ⟨z, fun _ => ⟨h1, h2⟩⟩
      exact ⟨x, fun h => (hv h).elim⟩
    choose z hz using hz
    haveI : Countable V := hc.to_subtype
    exact ⟨⟨insert x (D ∪ range z), (hd.union (countable_range z)).insert x⟩,
      (subset_union_left.trans (subset_insert _ _)), x, mem_insert _ _, U, hx, hu,
      fun y hy n hxy => ⟨z ⟨B y n, mem_iUnion₂.mpr ⟨y, hy, mem_range_self n⟩⟩,
        Or.inr (Or.inr (mem_range_self _)), hz ⟨B y n, mem_iUnion₂.mpr ⟨y, hy, mem_range_self n⟩⟩ hxy⟩⟩
  choose nextSet hD hstep using hw
  let prior := fun (a : Step) (p : ∀ b : Step, b < a → Small) =>
    (⟨⋃ b : Iio a, (p b.val b.property).val, by
      haveI : Countable (Iio a) := (countable_initial a).to_subtype
      exact countable_iUnion fun b => (p b.val b.property).property⟩ : Small)
  let F := fun a p => nextSet (prior a p)
  let P := wellFounded_lt.fix (C := fun _ : Step => Small) F
  have he : ∀ a, P a = nextSet (prior a (fun b _ => P b)) :=
    fun a => WellFounded.fix_eq _ _ a
  let H := ⋃ a, (P a).val
  have hdH : D ⊆ H := by
    obtain ⟨a, _⟩ := bounded (countable_empty (α := Step))
    exact (show D ⊆ (P a).val by rw [he]; exact hD _).trans (subset_iUnion (fun b => (P b).val) a)
  have hcH : #H ≤ ℵ₁ := by
    apply (Cardinal.mk_iUnion_le (fun a => (P a).val)).trans
    rw [step_card, ← mul_eq_self aleph0_lt_aleph_one.le]
    exact mul_le_mul' (by simp [mul_eq_self aleph0_lt_aleph_one.le])
      (ciSup_le' fun a => (countable_iff_lt_aleph_one _ |>.mp (P a).property).le)
  haveI := h H hdH hcH
  let B' := fun p : H × ℕ => (Subtype.val : H → X) ⁻¹' B p.1.val p.2
  have hbase : IsTopologicalBasis (range B') := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨p, rfl⟩
      exact (hB _ _).2.preimage continuous_subtype_val
    intro x U hx hu
    obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨n, -, hn⟩ := (hb x.val).toHasBasis.mem_iff.mp (hw.mem_nhds hx)
    exact ⟨B' (x,n), mem_range_self _, (hB _ _).1, preimage_mono hn⟩
  obtain ⟨C, hC, hc, hcb⟩ := hbase.exists_countable
  choose g hg using fun v : C => hC v.property
  choose d hd using fun v : C => mem_iUnion.mp (g v).1.property
  haveI : Countable C := hc.to_subtype
  obtain ⟨a, ha⟩ := bounded (countable_range d)
  let A := prior a (fun b _ => P b)
  have hsub : (nextSet A).val ⊆ H := by
    change (nextSet (prior a (fun b _ => P b))).val ⊆ H
    rw [← he a]
    exact subset_iUnion (fun b => (P b).val) a
  obtain ⟨x, hx, U, hxU, hu, hh⟩ := hstep A
  obtain ⟨v, hv, hxv, hsubv⟩ := hcb.isOpen_iff.mp (hu.preimage
    (continuous_subtype_val (p := fun x => x ∈ H))) ⟨x, hsub hx⟩ hxU
  let t : C := ⟨v, hv⟩
  have hmem : (g t).1.val ∈ A.val :=
    mem_iUnion.mpr ⟨⟨d t, ha _ (mem_range_self t)⟩, hd t⟩
  have hgt : B' (g t) = v := hg t
  rw [← hgt] at hxv hsubv
  obtain ⟨z, hz, hzb, hzu⟩ := hh _ hmem (g t).2 hxv
  exact hzu (hsubv (show (⟨z, hsub hz⟩ : H) ∈ B' (g t) from hzb))

theorem separable_subspace {D H : Set X} (hd : D.Countable) (hdense : Dense D)
    (h : D ⊆ H) : SeparableSpace H := by
  let S := (Subtype.val : H → X) ⁻¹' D
  refine ⟨S, hd.preimage Subtype.val_injective, ?_⟩
  apply dense_iff_inter_open.mpr
  intro V hv hn
  obtain ⟨U, hu, rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨x, hx⟩ := hn
  obtain ⟨y, hy, hym⟩ := hdense.exists_mem_open hu ⟨x.val, hx⟩
  exact ⟨⟨y, h hy⟩, hym, hy⟩

/-- The second countability step for separable spaces in Problem 2. -/
theorem problem2_separable [FirstCountableTopology X] [SeparableSpace X]
    (h : ∀ H : Set X, #H ≤ ℵ₁ → MetrizableSpace H) : SecondCountableTopology X := by
  obtain ⟨D, hd, hdense⟩ := exists_countable_dense X
  apply reflect_second_countability hd
  intro H hh hc
  haveI := separable_subspace hd hdense hh
  haveI := h H hc
  letI := TopologicalSpace.metrizableSpaceMetric H
  exact UniformSpace.secondCountable_of_separable H

def PointCountableBase (X : Type) [TopologicalSpace X] : Prop :=
  ∃ V : Set (Set X), IsTopologicalBasis V ∧ ∀ x : X, {v ∈ V | x ∈ v}.Countable

theorem point_countable_separable [SeparableSpace X] (h : PointCountableBase X) :
    SecondCountableTopology X := by
  obtain ⟨D, hd, hdense⟩ := exists_countable_dense X
  obtain ⟨V, hv, hc⟩ := h
  apply hv.secondCountableTopology
  apply ((hd.biUnion fun x _ => hc x).insert ∅).mono
  intro v hv'
  rcases v.eq_empty_or_nonempty with rfl | hn
  · exact mem_insert _ _
  obtain ⟨x, hx, hxv⟩ := hdense.exists_mem_open (hv.isOpen hv') hn
  exact Or.inr (mem_iUnion₂.mpr ⟨x, hx, hv', hxv⟩)

/-- Problem 5 holds for separable first-countable spaces in ZFC. -/
theorem problem5_separable [FirstCountableTopology X] [SeparableSpace X]
    (h : ∀ H : Set X, #H ≤ ℵ₁ → PointCountableBase H) : PointCountableBase X := by
  obtain ⟨D, hd, hdense⟩ := exists_countable_dense X
  haveI : SecondCountableTopology X := by
    apply reflect_second_countability hd
    intro H hh hc
    haveI := separable_subspace hd hdense hh
    exact point_countable_separable (h H hc)
  exact ⟨_, isBasis_countableBasis X,
    fun _ => (countable_countableBasis X).mono (fun _ hv => hv.1)⟩

end TallReflection
