import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Sequences
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Chapter 28 — reflection to ℵ₁

The cardinal and covering results address Problems 7′, 8 and 9.
The reflection results address Problems 1, 2 and 5, including a common
reduction for spaces whose non-isolated points form a discrete subspace.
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

/-- T₁ is already detected by two-point subspaces. -/
theorem reflect_t1 (h : ∀ H : Set X, H.Countable → T1Space H) : T1Space X := by
  apply t1Space_iff_exists_open.mpr
  intro x y hxy
  let H : Set X := {x, y}
  haveI := h H ((countable_singleton y).insert x)
  let a : H := ⟨x, mem_insert _ _⟩
  let b : H := ⟨y, Or.inr rfl⟩
  have hab : a ≠ b := fun he => hxy (congrArg Subtype.val he)
  obtain ⟨V, hv, ha, hb⟩ := t1Space_iff_exists_open.mp ‹T1Space H› hab
  obtain ⟨U, hu, rfl⟩ := isOpen_induced_iff.mp hv
  exact ⟨U, hu, ha, hb⟩

/-- A failure of regularity is witnessed by countably many sequences in a
first-countable space, one for each element of a local base. -/
theorem reflect_regular [FirstCountableTopology X]
    (h : ∀ H : Set X, H.Countable → RegularSpace H) : RegularSpace X := by
  classical
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x U hU
  obtain ⟨B, hB, hb⟩ := (nhds_basis_opens x).exists_antitone_subbasis
  by_contra hn
  have hbad : ∀ n, ∃ y, y ∈ closure (B n) ∧ y ∉ U := by
    intro n
    apply not_subset.mp
    exact fun hs => hn ⟨closure (B n), mem_of_superset ((hB n).2.mem_nhds (hB n).1)
      subset_closure, isClosed_closure, hs⟩
  choose y hy hout using hbad
  choose s hs hlim using fun n => mem_closure_iff_seq_limit.mp (hy n)
  let H := insert x (range y ∪ ⋃ n, range (s n))
  haveI := h H (((countable_range y).union
    (countable_iUnion fun n => countable_range (s n))).insert x)
  let a : H := ⟨x, mem_insert _ _⟩
  have hU' : (Subtype.val : H → X) ⁻¹' U ∈ 𝓝 a :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨F, hf, hclosed, hsub⟩ := exists_mem_nhds_isClosed_subset hU'
  obtain ⟨V, hv, hopen, ha⟩ := mem_nhds_iff.mp hf
  obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp hopen
  obtain ⟨n, -, hnW⟩ := hb.toHasBasis.mem_iff.mp (hw.mem_nhds ha)
  let b : H := ⟨y n, Or.inr (Or.inl (mem_range_self n))⟩
  let t : ℕ → H := fun k =>
    ⟨s n k, Or.inr (Or.inr (mem_iUnion.mpr ⟨n, mem_range_self k⟩))⟩
  have ht : Tendsto t atTop (𝓝 b) := tendsto_subtype_rng.mpr (hlim n)
  have hmem : b ∈ closure F := mem_closure_iff_seq_limit.mpr
    ⟨t, fun k => hv (hnW (hs n k)), ht⟩
  exact hout n (hsub (hclosed.closure_eq ▸ hmem : b ∈ F))

/-- The separation part of Hamburger's problem needs no separability. -/
theorem t3_of_countable_metrizable [FirstCountableTopology X]
    (h : ∀ H : Set X, H.Countable → MetrizableSpace H) : T3Space X := by
  haveI : T1Space X := reflect_t1 fun H hc => by
    haveI := h H hc
    infer_instance
  haveI : RegularSpace X := reflect_regular fun H hc => by
    haveI := h H hc
    letI := TopologicalSpace.metrizableSpaceMetric H
    infer_instance
  infer_instance

/-- Hamburger's implication for separable spaces, using the at-most version. -/
theorem problem2_separable_metrizable [FirstCountableTopology X] [SeparableSpace X]
    (h : ∀ H : Set X, #H ≤ ℵ₁ → MetrizableSpace H) : MetrizableSpace X := by
  haveI := problem2_separable h
  haveI := t3_of_countable_metrizable (X := X) fun H hc =>
    h H ((countable_iff_lt_aleph_one H).mp hc).le
  exact metrizableSpace_of_t3_secondCountable X

/-- On an uncountable ambient space the exact-size hypothesis suffices. -/
theorem metrizable_of_exact_aleph_one [Uncountable X]
    (h : ∀ H : Set X, #H = ℵ₁ → MetrizableSpace H)
    (H : Set X) (hc : #H ≤ ℵ₁) : MetrizableSpace H := by
  have hle : #Step ≤ #X := by
    rw [step_card, ← succ_aleph0]
    exact succ_le_iff.mpr aleph0_lt_mk
  obtain ⟨e⟩ := hle
  have he : #(range e) = ℵ₁ := (mk_range_eq _ e.injective).trans step_card
  have hu : #↥(H ∪ range e) = ℵ₁ := by
    apply le_antisymm
    · exact (mk_union_le _ _).trans ((add_le_add hc he.le).trans
        (add_eq_self aleph0_lt_aleph_one.le).le)
    exact he.ge.trans (mk_le_mk_of_subset subset_union_right)
  haveI := h _ hu
  exact (IsEmbedding.inclusion (show H ⊆ H ∪ range e from subset_union_left)).metrizableSpace

/-- Problem 2 with exactly the chapter's size test for uncountable separable spaces. -/
theorem problem2_separable_exact [FirstCountableTopology X] [SeparableSpace X]
    [Uncountable X] (h : ∀ H : Set X, #H = ℵ₁ → MetrizableSpace H) :
    MetrizableSpace X :=
  problem2_separable_metrizable (metrizable_of_exact_aleph_one h)
/-- A set of points separated by pairwise disjoint ambient open sets. -/
def OpenSeparated (S : Set X) : Prop :=
  ∃ U : S → Set X, (∀ a, IsOpen (U a)) ∧ (∀ a, a.val ∈ U a) ∧
    Pairwise (fun a b => Disjoint (U a) (U b))

/-- The countable chain condition for families of nonempty open sets. -/
def CountableChainCondition (X : Type) [TopologicalSpace X] : Prop :=
  ∀ {ι : Type} (U : ι → Set X), (∀ a, IsOpen (U a)) → (∀ a, (U a).Nonempty) →
    Pairwise (fun a b => Disjoint (U a) (U b)) → Countable ι

private theorem closed_subset_of_closed_discrete {S A : Set X} (hs : IsClosed S)
    (hd : DiscreteTopology S) (ha : A ⊆ S) : IsClosed A := by
  have hr : A ⊆ range (Subtype.val : S → X) := fun x hx => ⟨⟨x, ha hx⟩, rfl⟩
  exact (image_preimage_eq_of_subset hr) ▸
    hs.isClosedMap_subtype_val _ (isClosed_discrete ((Subtype.val : S → X) ⁻¹' A))

/-- Problem 1 under the countable chain condition. First countability
is unnecessary here. -/
theorem problem1_ccc (ccc : CountableChainCondition X)
    (h : ∀ S : Set X, IsClosed S → DiscreteTopology S → #S ≤ ℵ₁ → OpenSeparated S)
    (S : Set X) (hs : IsClosed S) (hd : DiscreteTopology S) : OpenSeparated S := by
  apply h S hs hd
  apply le_of_not_ge
  intro hcard
  obtain ⟨A, ha, he⟩ := Cardinal.le_mk_iff_exists_subset.mp hcard
  have hclosed := closed_subset_of_closed_discrete hs hd ha
  obtain ⟨U, ho, hm, hp⟩ := h A hclosed (IsEmbedding.inclusion ha).discreteTopology he.le
  haveI := ccc U ho (fun i => ⟨i.val, hm i⟩) hp
  exact aleph0_lt_aleph_one.not_ge (he ▸ (mk_le_aleph0 (α := A)))

/-- In particular, Problem 1 holds in every separable space. -/
theorem problem1_separable [SeparableSpace X]
    (h : ∀ S : Set X, IsClosed S → DiscreteTopology S → #S ≤ ℵ₁ → OpenSeparated S)
    (S : Set X) (hs : IsClosed S) (hd : DiscreteTopology S) : OpenSeparated S :=
  problem1_ccc (fun _ ho hn hp => Pairwise.countable_of_isOpen_disjoint hp ho hn) h S hs hd

/-- Enlarge a small subspace by witnesses to all intersections of pairs
of its ambient basic neighbourhoods. Disjoint families centred on the
original subspace can then be lifted from the enlargement to the ambient space. -/
theorem reflect_open_separation [FirstCountableTopology X] (H : Set X) (hc : #H ≤ ℵ₁) :
    ∃ K : Set X, ∃ hHK : H ⊆ K, #K ≤ ℵ₁ ∧
      ∀ {ι : Type} (x : ι → H) (U : ι → Set K), (∀ i, IsOpen (U i)) →
      (∀ i, inclusion hHK (x i) ∈ U i) → Pairwise (fun i j => Disjoint (U i) (U j)) →
      ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, (x i).val ∈ V i) ∧
        Pairwise (fun i j => Disjoint (V i) (V j)) := by
  classical
  choose B hB hb using fun x : X => (nhds_basis_opens x).exists_antitone_subbasis
  let V := fun p : H × ℕ => B p.1.val p.2
  have hw : ∀ p : (H × ℕ) × (H × ℕ), ∃ z, ¬Disjoint (V p.1) (V p.2) →
      z ∈ V p.1 ∧ z ∈ V p.2 := by
    intro p
    by_cases h : Disjoint (V p.1) (V p.2)
    · exact ⟨p.1.1.val, fun hn => (hn h).elim⟩
    obtain ⟨z, hz⟩ := Set.not_disjoint_iff.mp h
    exact ⟨z, fun _ => hz⟩
  choose w hw using hw
  let K := H ∪ range w
  have hin : H ⊆ K := subset_union_left
  refine ⟨K, hin, ?_, ?_⟩
  · have hp : #(H × ℕ) ≤ ℵ₁ := by
      rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_nat]
      exact (mul_le_mul' hc aleph0_lt_aleph_one.le).trans (mul_eq_self aleph0_lt_aleph_one.le).le
    have hr : #(range w) ≤ ℵ₁ := by
      apply mk_range_le.trans
      rw [mk_prod, Cardinal.lift_id]
      exact (mul_le_mul' hp hp).trans (mul_eq_self aleph0_lt_aleph_one.le).le
    exact (mk_union_le _ _).trans ((add_le_add hc hr).trans (add_eq_self aleph0_lt_aleph_one.le).le)
  intro ι x U ho hm hd
  have hs : ∀ i, ∃ n, (Subtype.val : K → X) ⁻¹' B (x i).val n ⊆ U i := by
    intro i
    obtain ⟨W, hw', he⟩ := isOpen_induced_iff.mp (ho i)
    have hx := hm i
    rw [← he] at hx ⊢
    obtain ⟨n, -, hn⟩ := (hb (x i).val).toHasBasis.mem_iff.mp (hw'.mem_nhds hx)
    exact ⟨n, preimage_mono hn⟩
  choose n hn using hs
  refine ⟨fun i => B (x i).val (n i), fun _ => (hB _ _).2, fun _ => (hB _ _).1, ?_⟩
  intro i j hij
  by_contra hnd
  let p := ((x i, n i), (x j, n j))
  let z : K := ⟨w p, Or.inr (mem_range_self p)⟩
  exact Set.not_disjoint_iff.mpr ⟨z, hn i (hw p hnd).1, hn j (hw p hnd).2⟩ (hd hij)

/-- A subspace of a metric space is separable if all disjoint families
of balls centred in the subspace are countable. -/
theorem separable_of_countable_packings {Y : Type} [MetricSpace Y] {f : X → Y}
    (hf : IsEmbedding f)
    (h : ∀ (A : Set X) (r : ℝ), 0 < r →
      A.Pairwise (fun x y => r ≤ dist (f x) (f y)) → A.Countable) :
    SeparableSpace X := by
  classical
  have he : ∀ r : ℝ, 0 < r → ∃ A : Set X, A.Countable ∧
      ∀ x, ∃ y ∈ A, dist (f x) (f y) < r := by
    intro r hr
    let R := fun x y => r ≤ dist (f x) (f y)
    obtain ⟨A, hA, hmax⟩ := zorn_subset {s : Set X | s.Pairwise R} (by
      intro c hc hchain
      exact ⟨⋃₀ c, (pairwise_sUnion hchain.directedOn).mpr (fun s hs => hc hs),
        fun _ hs => subset_sUnion_of_mem hs⟩)
    refine ⟨A, h A r hr hA, ?_⟩
    intro x
    by_contra hn
    push_neg at hn
    have hp : (insert x A).Pairwise R := pairwise_insert.mpr
      ⟨hA, fun y hy _ => ⟨hn y hy, by unfold R; rw [dist_comm]; exact hn y hy⟩⟩
    have hx : x ∈ A := hmax hp (subset_insert _ _) (mem_insert _ _)
    exact hr.not_ge (by simpa using hn x hx)
  choose A hc ha using fun n : ℕ => he (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨⋃ n, A n, countable_iUnion hc, ?_⟩
  intro x
  rw [hf.isInducing.closure_eq_preimage_closure_image]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨y, hy, hd⟩ := ha n x
  exact ⟨f y, ⟨y, mem_iUnion.mpr ⟨n, hy⟩, rfl⟩, hd.trans hn⟩

/-- Under the countable chain condition Hamburger's hypothesis implies
second countability and metrizability, without assuming separability. -/
theorem problem2_ccc [FirstCountableTopology X] (ccc : CountableChainCondition X)
    (h : ∀ H : Set X, #H ≤ ℵ₁ → MetrizableSpace H) :
    SecondCountableTopology X ∧ MetrizableSpace X := by
  haveI : SecondCountableTopology X := by
    apply reflect_second_countability (countable_empty (α := X))
    intro H _ hc
    obtain ⟨K, hin, hk, hlift⟩ := reflect_open_separation H hc
    haveI := h K hk
    letI := TopologicalSpace.metrizableSpaceMetric K
    haveI : SeparableSpace H := by
      apply separable_of_countable_packings (IsEmbedding.inclusion hin)
      intro A r hr hp
      let U := fun a : A => Metric.ball (inclusion hin a.val) (r / 2)
      have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
        intro i j hij
        apply Metric.ball_disjoint_ball
        rw [add_halves]
        exact hp i.property j.property (fun e => hij (Subtype.ext e))
      obtain ⟨V, ho, hm, hv⟩ := hlift (Subtype.val : A → H) U (fun _ => Metric.isOpen_ball)
        (fun _ => Metric.mem_ball_self (half_pos hr)) hd
      exact countable_coe_iff.mp (ccc V ho (fun i => ⟨_, hm i⟩) hv)
    haveI := h H hc
    letI := TopologicalSpace.metrizableSpaceMetric H
    exact UniformSpace.secondCountable_of_separable H
  exact ⟨inferInstance, problem2_separable_metrizable h⟩

theorem problem2_ccc_exact [FirstCountableTopology X] [Uncountable X]
    (ccc : CountableChainCondition X) (h : ∀ H : Set X, #H = ℵ₁ → MetrizableSpace H) :
    SecondCountableTopology X ∧ MetrizableSpace X :=
  problem2_ccc ccc (metrizable_of_exact_aleph_one h)

/-- In a metrizable ambient space each discrete subspace has a pairwise
disjoint expansion, even if it is not closed. -/
theorem expand_discrete {Y : Type} [TopologicalSpace Y] [MetrizableSpace Y]
    [DiscreteTopology X] {f : X → Y} (hf : IsEmbedding f) :
    ∃ U : X → Set Y, (∀ a, IsOpen (U a)) ∧ (∀ a, f a ∈ U a) ∧
      Pairwise (fun a b => Disjoint (U a) (U b)) := by
  letI := TopologicalSpace.metrizableSpaceMetric Y
  have hex : ∀ a : X, ∃ r : ℝ, 0 < r ∧ ∀ b, a ≠ b → r ≤ dist (f a) (f b) := by
    intro a
    obtain ⟨V, hv, he⟩ := hf.isInducing.isOpen_iff.mp (isOpen_discrete {a})
    have ha : f a ∈ V := show a ∈ f ⁻¹' V by rw [he]; exact rfl
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds ha)
    refine ⟨r, hr, fun b hab => le_of_not_gt fun h => ?_⟩
    have hm : b ∈ f ⁻¹' V := hsub (Metric.mem_ball'.mpr h)
    rw [he] at hm
    exact hab (mem_singleton_iff.mp hm).symm
  choose r hr hd using hex
  refine ⟨fun a => Metric.ball (f a) (r a / 2), fun _ => Metric.isOpen_ball,
    fun a => Metric.mem_ball_self (half_pos (hr a)), ?_⟩
  intro a b hab
  apply Metric.ball_disjoint_ball
  have h₁ := hd a b hab
  have h₂ := hd b a hab.symm
  rw [dist_comm] at h₂
  exact (add_le_add (div_le_div_of_nonneg_right h₁ zero_le_two)
    (div_le_div_of_nonneg_right h₂ zero_le_two)).trans (add_halves _).le

/-- The premise of Problem 2 implies the premise of Problem 1, even for
discrete subsets which are not closed. -/
theorem problem2_implies_small_separation [FirstCountableTopology X]
    (h : ∀ H : Set X, #H ≤ ℵ₁ → MetrizableSpace H)
    (D : Set X) (hd : DiscreteTopology D) (hc : #D ≤ ℵ₁) : OpenSeparated D := by
  obtain ⟨K, hin, hk, hlift⟩ := reflect_open_separation D hc
  haveI := h K hk
  obtain ⟨U, ho, hm, hp⟩ := expand_discrete (IsEmbedding.inclusion hin)
  exact hlift id U ho hm hp

/-- Collapse one disjoint family of basic neighbourhoods per coordinate
to embed the space in a countable power of a discrete space. -/
private theorem metrize_by_coordinates [FirstCountableTopology X] [T1Space X]
    {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] (e : X ↪ Y)
    {D : Set X} (hiso : ∀ x ∉ D, IsOpen ({x} : Set X))
    (hsep : OpenSeparated D) : MetrizableSpace X := by
  classical
  obtain ⟨U, ho, hm, hp⟩ := hsep
  choose B hB hb using fun a : D => (nhds_basis_opens a.val).exists_antitone_subbasis
  let W := fun (a : D) (n : ℕ) => U a ∩ B a n
  have hW : ∀ a n, a.val ∈ W a n := fun a n => ⟨hm a, (hB a n).1⟩
  let F : X → ℕ → Y := fun x n =>
    if h : ∃ a, x ∈ W a n then e h.choose.val else e x
  have hrep : ∀ x n, F x n = e x ∨ ∃ a : D, x ∈ W a n ∧ F x n = e a.val := by
    intro x n
    unfold F
    split
    · next h => exact Or.inr ⟨h.choose, h.choose_spec, rfl⟩
    exact Or.inl rfl
  have hfix : ∀ (a : D) n x, x ∈ W a n → F x n = e a.val := by
    intro a n x hx
    have hex : ∃ b, x ∈ W b n := ⟨a, hx⟩
    have he : hex.choose = a :=
      hp.eq (Set.not_disjoint_iff.mpr ⟨x, hex.choose_spec.1, hx.1⟩)
    simp only [F, dif_pos hex, he]
  have hcont : Continuous F := by
    apply continuous_pi
    intro n
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ D
    · let a : D := ⟨x, hx⟩
      apply (continuousAt_const (y := e a.val)).congr
      exact mem_of_superset (((ho a).inter (hB a n).2).mem_nhds (hW a n))
        (fun y hy => (hfix a n y hy).symm)
    apply (continuousAt_const (y := F x n)).congr
    exact mem_of_superset ((hiso x hx).mem_nhds (mem_singleton x)) (by rintro _ rfl; rfl)
  have hbase : ∀ x V, x ∈ V → IsOpen V → ∃ n, ∀ y, F y n = F x n → y ∈ V := by
    intro x V hx hv
    by_cases hd : x ∈ D
    · let a : D := ⟨x, hd⟩
      obtain ⟨n, -, hn⟩ := (hb a).toHasBasis.mem_iff.mp (hv.mem_nhds hx)
      refine ⟨n, fun y he => ?_⟩
      have hy : F y n = e a.val := he.trans (hfix a n x (hW a n))
      rcases hrep y n with h | ⟨b, hb', h⟩
      · exact (e.injective (h.symm.trans hy)).symm ▸ (show a.val ∈ V from hx)
      have heq : b = a := Subtype.ext (e.injective (h.symm.trans hy))
      exact hn (heq ▸ hb'.2)
    have hsingle : ∃ n, F x n = e x := by
      by_cases he : ∃ a, x ∈ U a
      · obtain ⟨a, ha⟩ := he
        have hne : a.val ≠ x := fun heq => hd (heq ▸ a.property)
        obtain ⟨n, -, hn⟩ := (hb a).toHasBasis.mem_iff.mp
          (isOpen_compl_singleton.mem_nhds (show a.val ∈ ({x} : Set X)ᶜ from hne))
        refine ⟨n, (hrep x n).resolve_right ?_⟩
        rintro ⟨b, hx', _⟩
        have heq : b = a := hp.eq (Set.not_disjoint_iff.mpr ⟨x, hx'.1, ha⟩)
        exact hn (heq ▸ hx'.2) rfl
      exact ⟨0, (hrep x 0).resolve_right fun ⟨a, ha, _⟩ => he ⟨a, ha.1⟩⟩
    obtain ⟨n, hn⟩ := hsingle
    refine ⟨n, fun y he => ?_⟩
    rcases hrep y n with h | ⟨b, _, h⟩
    · exact (e.injective (h.symm.trans (he.trans hn))).symm ▸ hx
    exact (hd (e.injective (h.symm.trans (he.trans hn)) ▸ b.property)).elim
  have hi : IsInducing F := by
    refine ⟨le_antisymm (continuous_iff_le_induced.mp hcont) ?_⟩
    intro V hv
    apply (@isOpen_iff_forall_mem_open X (induced F Pi.topologicalSpace) V).mpr
    intro x hx
    obtain ⟨n, hn⟩ := hbase x V hx hv
    let C : Set (ℕ → Y) := (fun z => z n) ⁻¹' {F x n}
    exact ⟨F ⁻¹' C, fun y hy => hn y hy, isOpen_induced_iff.mpr
      ⟨C, (isOpen_discrete _).preimage (continuous_apply n), rfl⟩, rfl⟩
  letI := TopologicalSpace.metrizableSpaceMetric Y
  haveI : MetrizableSpace (ℕ → Y) := UniformSpace.metrizableSpace
  exact hi.isEmbedding.metrizableSpace

/-- A first-countable T₁ space with all points off a separated set
isolated is metrizable, without a cardinal bound on the space. -/
theorem metrize_of_separated [FirstCountableTopology X] [T1Space X]
    {D : Set X} (hiso : ∀ x ∉ D, IsOpen ({x} : Set X))
    (hsep : OpenSeparated D) : MetrizableSpace X :=
  @metrize_by_coordinates X _ _ _ X ⊥ (@DiscreteTopology.mk X ⊥ rfl) (Function.Embedding.refl X) D hiso hsep

/-- Exact reduction of metrizability for a space split into a discrete set
and isolated points to separation of that discrete set. -/
theorem split_metrizable_iff [FirstCountableTopology X] [T1Space X]
    {D : Set X} (hd : DiscreteTopology D) (hiso : ∀ x ∉ D, IsOpen ({x} : Set X)) :
    MetrizableSpace X ↔ OpenSeparated D := by
  refine ⟨fun hm => ?_, metrize_of_separated hiso⟩
  exact expand_discrete (IsEmbedding.subtypeVal (p := fun x => x ∈ D))

/-- The matching reduction for all small subspaces. Only subsets of the
distinguished discrete set have to be tested. -/
theorem split_small_metrizable_iff [FirstCountableTopology X] [T1Space X]
    {D : Set X} (hd : DiscreteTopology D) (hiso : ∀ x ∉ D, IsOpen ({x} : Set X)) :
    (∀ H : Set X, #H ≤ ℵ₁ → MetrizableSpace H) ↔
      ∀ S : Set X, S ⊆ D → #S ≤ ℵ₁ → OpenSeparated S := by
  constructor
  · intro h S hs hc
    exact problem2_implies_small_separation h S (IsEmbedding.inclusion hs).discreteTopology hc
  intro h H hc
  let A := (Subtype.val : H → X) ⁻¹' D
  have ha : ∀ x ∉ A, IsOpen ({x} : Set H) := by
    intro x hx
    have he : (Subtype.val : H → X) ⁻¹' {x.val} = {x} := by
      ext y
      exact Subtype.val_injective.eq_iff
    rw [← he]
    exact (hiso x.val hx).preimage continuous_subtype_val
  apply metrize_of_separated ha
  obtain ⟨U, ho, hm, hp⟩ := h (D ∩ H) inter_subset_left
    ((mk_le_mk_of_subset inter_subset_right).trans hc)
  let f : A → ↥(D ∩ H) := fun x => ⟨x.val.val, x.property, x.val.property⟩
  refine ⟨fun x => (Subtype.val : H → X) ⁻¹' U (f x),
    fun x => (ho _).preimage continuous_subtype_val, fun x => hm (f x), ?_⟩
  intro i j hij
  have hne : f i ≠ f j := fun e =>
    hij (Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥(D ∩ H) → X) e)))
  exact (hp hne).preimage _

/-- On these spaces the two reflection implications coincide. -/
theorem split_reflection_iff [FirstCountableTopology X] [T1Space X]
    {D : Set X} (hd : DiscreteTopology D) (hiso : ∀ x ∉ D, IsOpen ({x} : Set X)) :
    ((∀ H : Set X, #H ≤ ℵ₁ → MetrizableSpace H) → MetrizableSpace X) ↔
      ((∀ S : Set X, IsClosed S → DiscreteTopology S → #S ≤ ℵ₁ → OpenSeparated S) →
        ∀ S : Set X, IsClosed S → DiscreteTopology S → OpenSeparated S) := by
  have hclosed : IsClosed D := by
    apply isOpen_compl_iff.mp
    exact isOpen_iff_forall_mem_open.mpr fun x hx =>
      ⟨{x}, singleton_subset_iff.mpr hx, hiso x hx, rfl⟩
  constructor
  · intro h hs S _ hdisc
    haveI : MetrizableSpace X := by
      apply h
      apply (split_small_metrizable_iff hd hiso).mpr
      intro A ha hc
      have hA := closed_subset_of_closed_discrete hclosed hd ha
      exact hs A hA (IsEmbedding.inclusion ha).discreteTopology hc
    exact expand_discrete (IsEmbedding.subtypeVal (p := fun x => x ∈ S))
  intro h hs
  apply (split_metrizable_iff hd hiso).mpr
  exact h (fun S _ => problem2_implies_small_separation hs S) D hclosed hd

/-- Problem 2 holds for spaces with a discrete set of at most ℵ₁
non-isolated points, regardless of the number of isolated points. -/
theorem problem2_small_discrete_remainder [FirstCountableTopology X] [Uncountable X]
    (h : ∀ H : Set X, #H = ℵ₁ → MetrizableSpace H)
    {D : Set X} (hd : DiscreteTopology D) (hc : #D ≤ ℵ₁)
    (hiso : ∀ x ∉ D, IsOpen ({x} : Set X)) : MetrizableSpace X := by
  have hm := metrizable_of_exact_aleph_one h
  haveI := t3_of_countable_metrizable (X := X) fun H hH =>
    hm H ((countable_iff_lt_aleph_one H).mp hH).le
  exact metrize_of_separated hiso (problem2_implies_small_separation hm D hd hc)

end TallReflection
