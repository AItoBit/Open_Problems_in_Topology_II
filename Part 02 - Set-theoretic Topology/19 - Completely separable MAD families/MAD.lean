import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Order.Interval.Finset.Nat

/-! Chapter 19. Exact containment and finite covers in the source convention. -/
namespace SeparableMAD
open Set Cardinal
noncomputable section

abbrev Family := Set (Set ℕ)
def AD (A : Family) : Prop :=
  (∀ a ∈ A, a.Infinite) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a ∩ b).Finite

def MAD (A : Family) : Prop :=
  A.Infinite ∧ AD A ∧ ∀ M : Set ℕ, M.Infinite → ∃ a ∈ A, (M ∩ a).Infinite

def Covered (A : Family) (M : Set ℕ) : Prop :=
  ∃ B ⊆ A, B.Finite ∧ M ⊆ ⋃₀ B

def Complete (A : Family) : Prop :=
  MAD A ∧ ∀ M : Set ℕ, (∃ a ∈ A, a ⊆ M) ∨ Covered A M

def Positive (A : Family) (M : Set ℕ) : Prop :=
  {a ∈ A | (M ∩ a).Infinite}.Infinite

def RefinesPositive (B A : Family) : Prop :=
  B.Infinite ∧ AD B ∧ ∀ M : Set ℕ, Positive A M → ∃ b ∈ B, b ⊆ M

def Small (A : Family) (M : Set ℕ) : Prop :=
  ∃ B ⊆ A, B.Finite ∧ (M \ ⋃₀ B).Finite

/-- Countable avoidance, used at every stage of the recursion. -/
theorem diagonal {A : Family} (hc : A.Countable) {M : Set ℕ} (hm : ¬Small A M) :
    ∃ B ⊆ M, B.Infinite ∧ ∀ a ∈ A, (B ∩ a).Finite := by
  by_cases ne : A.Nonempty
  · obtain ⟨f,rfl⟩ := hc.exists_eq_range ne
    have big (i : ℕ) : (M \ ⋃₀ (f '' Iic i)).Infinite :=
      fun h => hm ⟨_,image_subset_range _ _,(finite_Iic i).image _,h⟩
    choose b hb hgt using fun i => (big i).exists_gt i
    refine ⟨range b,range_subset_iff.mpr (fun i => (hb i).1),
      infinite_of_forall_exists_gt fun i => ⟨_,mem_range_self i,hgt i⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    apply ((finite_Iio i).image b).subset
    rintro _ ⟨⟨j,rfl⟩,hj⟩
    exact ⟨j,show j < i from lt_of_not_ge (fun h => (hb j).2 ⟨f i,⟨i,h,rfl⟩,hj⟩),rfl⟩
  · exact ⟨M,Subset.rfl,fun h => hm ⟨∅,empty_subset _,finite_empty,h.diff⟩,
      fun a ha => False.elim (ne ⟨a,ha⟩)⟩

private theorem next_set (G : Set ℕ → Prop)
    (hg : ∀ M : Set ℕ, M.Infinite → ∃ b ⊆ M, b.Infinite ∧ G b)
    (A : Family) (hc : A.Countable) (M : Set ℕ) :
    ∃ b : Set ℕ, (b = ∅ ∧ Small A M) ∨
      (b ⊆ M ∧ b.Infinite ∧ G b ∧ ∀ a ∈ A, (b ∩ a).Finite) := by
  by_cases h : Small A M
  · exact ⟨∅,Or.inl ⟨rfl,h⟩⟩
  obtain ⟨B,hB,hi,ho⟩ := diagonal hc h
  obtain ⟨b,hb,hb',hbg⟩ := hg B hi
  exact ⟨b,Or.inr ⟨hb.trans hB,hb',hbg,fun a ha =>
    (ho a ha).subset (inter_subset_inter_left _ hb)⟩⟩

/-- A single CH recursion handles both complete separability and the disjoint
refinement question. G restricts which new sets can be used. -/
theorem build (ch : Cardinal.continuum.{0} = ℵ₁) (T : Family) (hc : T.Countable) (ha : AD T)
    (G : Set ℕ → Prop) (hT : ∀ a ∈ T, G a)
    (hg : ∀ M : Set ℕ, M.Infinite → ∃ b ⊆ M, b.Infinite ∧ G b) :
    ∃ A : Family, T ⊆ A ∧ AD A ∧ (∀ a ∈ A, G a) ∧
      ∀ M : Set ℕ, (∃ a ∈ A, a ⊆ M) ∨ Small A M := by
  classical
  obtain ⟨r,well,hr⟩ := Cardinal.ord_eq (Set ℕ)
  have wf : WellFounded r := IsWellFounded.wf
  have count (M : Set ℕ) : Countable {N // r N M} := by
    have h := Cardinal.card_typein_lt r M hr
    rw [mk_set_nat,ch] at h
    exact countable_coe_iff.mpr ((countable_iff_lt_aleph_one {N | r N M}).mpr h)
  let prev (M : Set ℕ) (g : ∀ N, r N M → Set ℕ) :=
    T ∪ range (fun N : {N // r N M} => g N.val N.property)
  have pc (M) (g : ∀ N, r N M → Set ℕ) : (prev M g).Countable := by
    letI := count M
    exact hc.union (countable_range _)
  let recStep (M) (g : ∀ N, r N M → Set ℕ) :=
    (next_set G hg (prev M g) (pc M g) M).choose
  let f := wf.fix (C := fun _ => Set ℕ) recStep
  let P (M) := prev M (fun N _ => f N)
  have spec (M) : (f M = ∅ ∧ Small (P M) M) ∨
      (f M ⊆ M ∧ (f M).Infinite ∧ G (f M) ∧ ∀ a ∈ P M, (f M ∩ a).Finite) := by
    have e : f M = recStep M (fun N _ => f N) := wf.fix_eq recStep M
    rw [e]
    exact (next_set G hg (P M) (pc M (fun N _ => f N)) M).choose_spec
  let A := T ∪ {a ∈ range f | a ≠ ∅}
  have ok (M) (hne : f M ≠ ∅) := (spec M).resolve_left (fun h => hne h.1)
  have pair (M N) (hm : f M ≠ ∅) (h : r N M) : (f M ∩ f N).Finite :=
    (ok M hm).2.2.2 _ (Or.inr ⟨⟨N,h⟩,rfl⟩)
  refine ⟨A,subset_union_left,⟨?_,?_⟩,?_,?_⟩
  · rintro a (h | ⟨⟨i,rfl⟩,h⟩)
    · exact ha.1 a h
    · exact (ok i h).2.1
  · rintro a (h | ⟨⟨i,rfl⟩,h⟩) b (k | ⟨⟨j,rfl⟩,k⟩) ne
    · exact ha.2 a h b k ne
    · rw [inter_comm]
      exact (ok j k).2.2.2 a (Or.inl h)
    · exact (ok i h).2.2.2 b (Or.inl k)
    · rcases trichotomous (r := r) i j with hij | hij | hij
      · rw [inter_comm]
        exact pair j i k hij
      · exact False.elim (ne (congrArg f hij))
      · exact pair i j h hij
  · rintro a (h | ⟨⟨i,rfl⟩,h⟩)
    · exact hT a h
    · exact (ok i h).2.2.1
  · intro M
    rcases spec M with ⟨_,B,hB,hfin,hs⟩ | ⟨h,hi,_⟩
    · right
      refine ⟨B \ {∅}, ?_, hfin.diff, hs.subset ?_⟩
      · rintro a ⟨ha,hne⟩
        rcases hB ha with he | ⟨i,hi⟩
        · exact Or.inl he
        · exact Or.inr ⟨⟨i.val,hi⟩,hne⟩
      · rintro x ⟨hx,hn⟩
        refine ⟨hx, ?_⟩
        rintro ⟨a,ha,hxa⟩
        exact hn ⟨a,⟨ha,show a ≠ ∅ from (show a.Nonempty from ⟨_,hxa⟩).ne_empty⟩,hxa⟩
    · left
      exact ⟨f M,Or.inr ⟨mem_range_self _,hi.nonempty.ne_empty⟩,h⟩

private theorem max_of_alt {A : Family} (h : AD A)
    (alt : ∀ M : Set ℕ, (∃ a ∈ A, a ⊆ M) ∨ Small A M) :
    ∀ M : Set ℕ, M.Infinite → ∃ a ∈ A, (M ∩ a).Infinite := by
  intro M hm
  rcases alt M with ⟨a,ha,hs⟩ | ⟨B,hB,hfin,hs⟩
  · exact ⟨a,ha,(h.1 _ ha).mono (subset_inter hs Subset.rfl)⟩
  by_contra! hno
  have hf : (⋃ a ∈ B, M ∩ a).Finite :=
    hfin.biUnion fun a ha => not_not.mp (hno a (hB ha))
  apply hm
  apply (hs.union hf).subset
  intro x hx
  by_cases hh : x ∈ ⋃₀ B
  · obtain ⟨a,ha,hxa⟩ := hh
    exact Or.inr (mem_biUnion ha ⟨hx,hxa⟩)
  · exact Or.inl ⟨hx,hh⟩

/-- Extends any countable infinite AD cover. Keeping the cover assumption
ensures the conclusion uses actual finite covers as on p. 179. -/
theorem extend_of_CH (ch : Cardinal.continuum.{0} = ℵ₁)
    {T : Family} (hi : T.Infinite) (hc : T.Countable) (ha : AD T)
    (hcov : ∀ n : ℕ, ∃ t ∈ T, n ∈ t) : ∃ A : Family, T ⊆ A ∧ Complete A := by
  choose t ht hnt using hcov
  obtain ⟨A,hT,hA,_,alt⟩ := build ch T hc ha (fun _ => True) (fun _ _ => trivial)
    (fun M hm => ⟨M,Subset.rfl,hm,trivial⟩)
  refine ⟨A,hT,⟨hi.mono hT,hA,max_of_alt hA alt⟩,?_⟩
  intro M
  rcases alt M with h | ⟨B,hB,hfin,hs⟩
  · exact Or.inl h
  right
  refine ⟨B ∪ t '' (M \ ⋃₀ B),union_subset hB (image_subset_iff.mpr fun n _ => hT (ht n)),
    hfin.union (hs.image t),?_⟩
  intro n hn
  by_cases h : n ∈ ⋃₀ B
  · obtain ⟨a,ha,hna⟩ := h
    exact ⟨a,Or.inl ha,hna⟩
  · exact ⟨t n,Or.inr ⟨n,⟨hn,h⟩,rfl⟩,hnt n⟩

/-- Problem 1 under CH, using the fibres of the first unpairing coordinate. -/
theorem complete_of_CH (ch : Cardinal.continuum.{0} = ℵ₁) : ∃ A : Family, Complete A := by
  let T (i : ℕ) := {n : ℕ | (Nat.unpair n).1 = i}
  have ht (i j) : Nat.pair i j ∈ T i := by simp [T]
  have hi : Function.Injective T := by
    intro i j h
    have := ht i 0
    rw [h] at this
    simpa [T] using this
  have adT : AD (range T) := by
    constructor
    · rintro _ ⟨i,rfl⟩
      have inj : Function.Injective (Nat.pair i) :=
        fun _ _ h => (Nat.pair_eq_pair.mp h).2
      exact (infinite_range_of_injective inj).mono (range_subset_iff.mpr (ht i))
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
      apply finite_empty.subset
      rintro n ⟨hn,hm⟩
      exact False.elim (ne (congrArg T ((show (Nat.unpair n).1 = i from hn).symm.trans hm)))
  obtain ⟨A,_,hA⟩ := extend_of_CH ch (infinite_range_of_injective hi)
    (countable_range T) adT (fun n => ⟨T (Nat.unpair n).1,mem_range_self _,rfl⟩)
  exact ⟨A,hA⟩

/-- For a fixed MAD family, a positive set cannot be covered modulo finite
by finitely many subsets of its members. -/
theorem positive_not_small {A B : Family} (ha : AD A)
    (hb : ∀ b ∈ B, ∃ a ∈ A, b ⊆ a)
    {M : Set ℕ} (hm : Positive A M) : ¬Small B M := by
  classical
  rintro ⟨C,hC,hfin,hs⟩
  have req (c : Set ℕ) : ∃ a, c ∈ C → a ∈ A ∧ c ⊆ a := by
    by_cases h : c ∈ C
    · obtain ⟨a,h1,h2⟩ := hb c (hC h)
      exact ⟨a,fun _ => ⟨h1,h2⟩⟩
    · exact ⟨∅,fun hc => False.elim (h hc)⟩
  choose f hf using req
  apply hm
  apply (hfin.image f).subset
  rintro a ⟨haa,hi⟩
  by_contra hn
  have hh : (⋃ c ∈ C, a ∩ f c).Finite := by
    refine hfin.biUnion fun c hc => ha.2 a haa (f c) (hf c hc).1 ?_
    exact fun h => hn ⟨c,hc,h.symm⟩
  apply hi
  apply (hs.union hh).subset
  rintro n ⟨hnM,hna⟩
  by_cases h : n ∈ ⋃₀ C
  · obtain ⟨c,hc,hcn⟩ := h
    exact Or.inr (mem_biUnion hc ⟨hna,(hf c hc).2 hcn⟩)
  · exact Or.inl ⟨hnM,h⟩

/-- Problem 3 under CH, uniformly over all infinite MAD families. -/
theorem refinement_of_CH (ch : Cardinal.continuum.{0} = ℵ₁)
    {A : Family} (ha : MAD A) : ∃ B : Family, RefinesPositive B A := by
  let e := ha.1.natEmbedding A
  let g (n : ℕ) := (e n).val
  have inj : Function.Injective g := fun _ _ he => e.injective (Subtype.ext he)
  have sub : range g ⊆ A := range_subset_iff.mpr fun n => (e n).property
  have adT : AD (range g) :=
    ⟨fun a h => ha.2.1.1 a (sub h), fun a h b k => ha.2.1.2 a (sub h) b (sub k)⟩
  let G := fun b : Set ℕ => ∃ a ∈ A, b ⊆ a
  have hg (M : Set ℕ) (hm : M.Infinite) : ∃ b ⊆ M, b.Infinite ∧ G b := by
    obtain ⟨a,ha,hi⟩ := ha.2.2 M hm
    exact ⟨M ∩ a,inter_subset_left,hi,a,ha,inter_subset_right⟩
  obtain ⟨B,hT,hB,hgB,alt⟩ := build ch _ (countable_range g) adT G
    (fun a h => ⟨a,sub h,Subset.rfl⟩) hg
  exact ⟨B,(infinite_range_of_injective inj).mono hT,hB,
    fun M hm => (alt M).resolve_right (positive_not_small ha.2.1 hgB hm)⟩

/-- An infinite MAD family cannot be countable. -/
theorem not_countable {A : Family} (h : MAD A) : ¬A.Countable := by
  intro hc
  have hm : Positive A univ := by
    exact h.1.mono fun a ha => ⟨ha,by simpa using h.2.1.1 a ha⟩
  have hs := positive_not_small h.2.1 (B := A) (fun a ha => ⟨a,ha,Subset.rfl⟩) hm
  obtain ⟨M,_,hi,hh⟩ := diagonal hc hs
  obtain ⟨a,ha,hbig⟩ := h.2.2 M hi
  exact hbig (hh a ha)

/-- For a MAD family covering ℕ, the two chapter formulations coincide. -/
theorem complete_iff_self_refines {A : Family} (ha : MAD A)
    (hcov : ∀ n : ℕ, ∃ a ∈ A, n ∈ a) :
    Complete A ↔ RefinesPositive A A := by
  constructor
  · rintro ⟨_,h⟩
    refine ⟨ha.1,ha.2.1,fun M hm => ?_⟩
    rcases h M with yes | ⟨B,hB,hfin,hs⟩
    · exact yes
    exfalso
    apply positive_not_small ha.2.1 (B := A) (fun a h => ⟨a,h,Subset.rfl⟩) hm
    exact ⟨B,hB,hfin,by rw [diff_eq_empty.mpr hs]; exact finite_empty⟩
  · rintro ⟨_,_,h⟩
    refine ⟨ha,fun M => ?_⟩
    by_cases pos : Positive A M
    · exact Or.inl (h M pos)
    let B := {a ∈ A | (M ∩ a).Infinite}
    have fin : B.Finite := not_not.mp pos
    have hs : (M \ ⋃₀ B).Finite := by
      by_contra hne
      obtain ⟨a,haa,hbig⟩ := ha.2.2 _ hne
      have hab : a ∈ B :=
        ⟨haa,hbig.mono (fun _ hx => ⟨hx.1.1,hx.2⟩)⟩
      obtain ⟨n,⟨_,hn⟩,hna⟩ := hbig.nonempty
      exact hn ⟨a,hab,hna⟩
    choose t ht hnt using hcov
    right
    refine ⟨B ∪ t '' (M \ ⋃₀ B),union_subset (fun a h => h.1)
      (image_subset_iff.mpr fun n _ => ht n),fin.union (hs.image t),?_⟩
    intro n hn
    by_cases h : n ∈ ⋃₀ B
    · obtain ⟨a,ha,hna⟩ := h
      exact ⟨a,Or.inl ha,hna⟩
    · exact ⟨t n,Or.inr ⟨n,⟨hn,h⟩,rfl⟩,hnt n⟩

#print axioms diagonal
#print axioms build
#print axioms extend_of_CH
#print axioms complete_of_CH
#print axioms positive_not_small
#print axioms refinement_of_CH
#print axioms not_countable
#print axioms complete_iff_self_refines

end
end SeparableMAD
