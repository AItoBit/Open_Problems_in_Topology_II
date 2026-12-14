import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Set.Countable

/-! Chapter 67, Question 7. A family of open regions meeting every finite
cover remainder yields an independent closed family of empty intersection. -/

namespace TopologyII.Chapter67
open Set
universe u

variable {X : Type u} [TopologicalSpace X]

def InverselyCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ C : Set (Set X), (∀ F ∈ C, IsClosed F) →
    (∀ A B : Set (Set X), A.Finite → B.Finite → A ⊆ C → B ⊆ C → Disjoint A B →
      ∃ x : X, (∀ F ∈ A, x ∈ F) ∧ (∀ F ∈ B, x ∉ F)) →
    ∃ x : X, ∀ F ∈ C, x ∈ F

abbrev Test := Σ t : Finset ℕ, Set (t → Bool)
def accepts (t : Test) (c : ℕ → Bool) : Prop := (fun n : t.1 => c n) ∈ t.2

theorem finite_test {ι : Type*} (code : ι → ℕ → Bool) (hc : Function.Injective code)
    {A B : Set ι} (ha : A.Finite) (hb : B.Finite) (hd : Disjoint A B) :
    ∃ t : Test, (∀ i ∈ A, accepts t (code i)) ∧ (∀ i ∈ B, ¬ accepts t (code i)) := by
  classical
  have diff (p : ↥(A ×ˢ B)) : ∃ n, code p.val.1 n ≠ code p.val.2 n := by
    by_contra! h
    exact disjoint_left.mp hd p.property.1 ((hc (funext h)).symm ▸ p.property.2)
  choose n hn using diff
  letI : Finite ↥(A ×ˢ B) := ha.prod hb
  let s := (finite_range n).toFinset
  let f (i : ι) (k : s) := code i k
  refine ⟨⟨s,f '' A⟩,fun i hi => ⟨i,hi,rfl⟩,?_⟩
  rintro j hj ⟨i,hi,e⟩
  let p : ↥(A ×ˢ B) := ⟨(i,j),hi,hj⟩
  exact hn p (congrFun e ⟨n p, (finite_range n).mem_toFinset.mpr (mem_range_self p)⟩)

theorem obstruction {ι : Type*} (code : ι → ℕ → Bool) (hc : Function.Injective code)
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (R : Test → Set X) (hr : ∀ t, IsOpen (R t))
    (hd : ∀ s t, s ≠ t → Disjoint (R s) (R t))
    (large : ∀ t, ∀ A : Set ι, A.Finite → ∃ x ∈ R t, ∀ i ∈ A, x ∉ U i) :
    ¬ InverselyCompact X := by
  classical
  let P (i : ι) := ⋃ t : Test, ⋃ (_ : accepts t (code i)), R t
  let F (i : ι) := closure (P i) ∩ (U i)ᶜ
  intro hi
  have closed : ∀ S ∈ range F, IsClosed S := by
    rintro _ ⟨i,rfl⟩
    exact isClosed_closure.inter (ho i).isClosed_compl
  apply (show ¬ ∃ x : X, ∀ S ∈ range F, x ∈ S from by
    rintro ⟨x,hx⟩
    obtain ⟨i,hi⟩ := cov x
    exact (hx _ (mem_range_self i)).2 hi)
  apply hi _ closed
  intro A B ha hb hac hbc hab
  choose a ea using fun S : A => hac S.property
  choose b eb using fun S : B => hbc S.property
  letI : Finite A := ha
  letI : Finite B := hb
  have disj : Disjoint (range a) (range b) := by
    rw [disjoint_left]
    rintro _ ⟨s,rfl⟩ ⟨t,he⟩
    have e : s.val = t.val := (ea s).symm.trans ((congrArg F he.symm).trans (eb t))
    exact disjoint_left.mp hab s.property (e.symm ▸ t.property)
  obtain ⟨t,yes,no⟩ := finite_test code hc (finite_range a) (finite_range b) disj
  obtain ⟨x,hx,hxu⟩ := large t _ (finite_range a)
  refine ⟨x,?_,?_⟩
  · intro S hS
    let s : A := ⟨S,hS⟩
    change x ∈ s.val
    rw [← ea s]
    exact ⟨subset_closure (mem_iUnion₂.mpr ⟨t,yes _ (mem_range_self s),hx⟩),
      hxu _ (mem_range_self s)⟩
  · intro S hS
    let s : B := ⟨S,hS⟩
    change x ∉ s.val
    rw [← eb s]
    intro h
    obtain ⟨y,hy,hyP⟩ := (mem_closure_iff.mp h.1) _ (hr t) hx
    obtain ⟨t',ht',hy'⟩ := mem_iUnion₂.mp hyP
    by_cases e : t = t'
    · exact no _ (mem_range_self s) (e.symm ▸ ht')
    · exact disjoint_left.mp (hd _ _ e) hy hy'

theorem boundary {Y ι : Type*} [TopologicalSpace Y] [T2Space Y]
    (e : X → Y) (he : Continuous e) (hD : DenseRange e)
    (code : ι → ℕ → Bool) (hc : Function.Injective code)
    (U : ι → Set Y) (ho : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, e x ∈ U i)
    (K : Set Y) (hk : IsCompact K) (away : ∀ y ∈ K, ∀ i, y ∉ closure (U i))
    (hi : InverselyCompact X) : K.Finite := by
  classical
  by_contra hinf
  obtain ⟨p,_,hp⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hk Subset.rfl
  let N := {V : Set Y // IsOpen V ∧ p ∈ V}
  have step (V : N) : ∃ W : N, ∃ R : Set Y, W.val ⊆ V.val ∧ R ⊆ V.val ∧
      IsOpen R ∧ (R ∩ K).Nonempty ∧ Disjoint R W.val := by
    obtain ⟨y,⟨hy,hk⟩,hne⟩ := accPt_iff_nhds.mp hp _ (V.property.1.mem_nhds V.property.2)
    obtain ⟨A,B,hA,hB,ha,hb,hd⟩ := t2_separation hne
    exact ⟨⟨B ∩ V.val,hB.inter V.property.1,hb,V.property.2⟩,A ∩ V.val,
      inter_subset_right,inter_subset_right,hA.inter V.property.1,
      ⟨y,⟨ha,hy⟩,hk⟩,hd.mono inter_subset_left inter_subset_left⟩
  choose W R hw hr hop hne hdis using step
  let V (n : ℕ) : N := Nat.rec ⟨univ,isOpen_univ,mem_univ _⟩ (fun _ A => W A) n
  have ha : Antitone (fun n => (V n).val) := antitone_nat_of_succ_le fun n => hw (V n)
  have dis (n m : ℕ) (h : n < m) : Disjoint (R (V n)) (R (V m)) :=
    (hdis (V n)).mono_right ((hr _).trans (ha (show n+1 ≤ m from h)))
  obtain ⟨j,hj⟩ := Countable.exists_injective_nat Test
  refine obstruction code hc (fun i => e ⁻¹' U i) (fun i => (ho i).preimage he) cov
    (fun t => e ⁻¹' R (V (j t))) (fun _ => (hop _).preimage he) ?_ ?_ hi
  · intro s t h
    have d : Disjoint (R (V (j s))) (R (V (j t))) := by
      rcases lt_or_gt_of_ne (hj.ne h) with h' | h'
      · exact dis _ _ h'
      · exact (dis _ _ h').symm
    exact disjoint_left.mpr fun _ h1 h2 => disjoint_left.mp d h1 h2
  · intro t A hA
    obtain ⟨y,hy,hyk⟩ := hne (V (j t))
    have op := (hop (V (j t))).inter
      (hA.isClosed_biUnion (f := fun i => closure (U i)) (fun _ _ => isClosed_closure)).isOpen_compl
    have hy' : y ∉ ⋃ i ∈ A, closure (U i) := by
      intro h
      obtain ⟨i,_,h⟩ := mem_iUnion₂.mp h
      exact away _ hyk _ h
    obtain ⟨_,⟨hr',ho'⟩,x,rfl⟩ := Dense.inter_open_nonempty hD _ op ⟨y,hy,hy'⟩
    exact ⟨x,hr',fun i hI hx => ho' (mem_iUnion₂.mpr ⟨i,hI,subset_closure hx⟩)⟩

#print axioms obstruction
#print axioms boundary
end TopologyII.Chapter67
