import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences
import Mathlib.Data.Set.Countable

/-!
# Efimov's problem and discrete sets

K. P. Hart, Chapter 18, pp. 171–177. The main question is represented as
a proposition. We prove a reduction to dyadic systems and a criterion for
Question 7, without assuming the existence of the system in the reduction.
-/

open Set Topology Filter

namespace TopologyII.Efimov

variable {X : Type*} [TopologicalSpace X]

def HasSequence (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ x : X, ∃ u : ℕ → X, Function.Injective u ∧ Tendsto u atTop (𝓝 x)

def ContainsBetaNat (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ f : StoneCech ℕ → X, IsEmbedding f

/-- Margin 397, for an individual infinite compact Hausdorff space X. -/
def Dichotomy (X : Type*) [TopologicalSpace X] : Prop :=
  HasSequence X ∨ ContainsBetaNat X

theorem dichotomy_of_seqCompact [Infinite X] [SeqCompactSpace X] : Dichotomy X := by
  let f := Infinite.natEmbedding X
  obtain ⟨x, σ, hs, h⟩ := SeqCompactSpace.tendsto_subseq f
  exact Or.inl ⟨x, f ∘ σ, f.injective.comp hs.injective, h⟩

/-- Disjoint subsets of the index set have images with disjoint closures. -/
def Separates (f : ℕ → X) : Prop :=
  ∀ A B : Set ℕ, Disjoint A B → Disjoint (closure (f '' A)) (closure (f '' B))

theorem separates_unit : Separates (stoneCechUnit : ℕ → StoneCech ℕ) := by
  classical
  intro A B hd
  let g (n : ℕ) : Bool := decide (n ∈ A)
  have hg : Continuous g := continuous_of_discreteTopology
  let G := stoneCechExtend hg
  have hc : Continuous G := continuous_stoneCechExtend hg
  have ha : closure (stoneCechUnit '' A) ⊆ G ⁻¹' {true} := by
    refine closure_minimal ?_ (isClosed_singleton.preimage hc)
    rintro _ ⟨n, hn, rfl⟩
    change stoneCechExtend hg (stoneCechUnit n) = true
    rw [stoneCechExtend_stoneCechUnit]
    simp [g, hn]
  have hb : closure (stoneCechUnit '' B) ⊆ G ⁻¹' {false} := by
    refine closure_minimal ?_ (isClosed_singleton.preimage hc)
    rintro _ ⟨n, hn, rfl⟩
    change stoneCechExtend hg (stoneCechUnit n) = false
    rw [stoneCechExtend_stoneCechUnit]
    have hn' : n ∉ A := fun h => Set.disjoint_left.mp hd h hn
    simp [g, hn']
  exact Set.disjoint_left.mpr fun _ hy hz =>
    Bool.false_ne_true ((mem_singleton_iff.mp (hb hz)).symm.trans (mem_singleton_iff.mp (ha hy)))

theorem betaNat_iff_separates [CompactSpace X] [T2Space X] :
    ContainsBetaNat X ↔ ∃ f : ℕ → X, Separates f := by
  constructor
  · rintro ⟨e, he⟩
    have hc := (he.continuous.isClosedEmbedding he.injective).isClosedMap
    refine ⟨e ∘ stoneCechUnit, ?_⟩
    intro A B hab
    rw [Set.image_comp, Set.image_comp, hc.closure_image_eq_of_continuous he.continuous,
      hc.closure_image_eq_of_continuous he.continuous, Set.disjoint_image_iff he.injective]
    exact separates_unit A B hab
  · rintro ⟨f, hf⟩
    have hc : Continuous f := continuous_of_discreteTopology
    let e := stoneCechExtend hc
    have he : Continuous e := continuous_stoneCechExtend hc
    have aux (p : StoneCech ℕ) (U : Set (StoneCech ℕ)) (ho : IsOpen U) (hp : p ∈ U) :
        e p ∈ closure (f '' (stoneCechUnit ⁻¹' U)) := by
      have hh : p ∈ closure (U ∩ range stoneCechUnit) :=
        ho.inter_closure ⟨hp, denseRange_stoneCechUnit p⟩
      change p ∈ e ⁻¹' closure (f '' (stoneCechUnit ⁻¹' U))
      refine closure_minimal ?_ (isClosed_closure.preimage he) hh
      rintro _ ⟨hu, n, rfl⟩
      exact subset_closure ⟨n, hu, (stoneCechExtend_stoneCechUnit hc n).symm⟩
    refine ⟨e, (he.isClosedEmbedding ?_).isEmbedding⟩
    intro p q hpq
    by_contra hn
    obtain ⟨U, V, hu, hv, hp, hq, hd⟩ := t2_separation hn
    have hdis : Disjoint (stoneCechUnit ⁻¹' U) (stoneCechUnit ⁻¹' V) :=
      Set.disjoint_left.mpr fun _ h h' => Set.disjoint_left.mp hd h h'
    exact Set.disjoint_left.mp (hf _ _ hdis) (aux p U hu hp)
      (hpq.symm ▸ aux q V hv hq)

/-- The finite partial assignment condition uses total Boolean assignments
restricted to arbitrary finite sets. Every finite assignment has such an extension. -/
def Dyadic {ι : Type*} (F : ι → Bool → Set X) : Prop :=
  (∀ i b, IsClosed (F i b)) ∧ (∀ i, Disjoint (F i false) (F i true)) ∧
  ∀ (p : ι → Bool) (s : Finset ι), ∃ x, ∀ i ∈ s, x ∈ F i (p i)

theorem realize [CompactSpace X] {ι : Type*} {F : ι → Bool → Set X}
    (h : Dyadic F) (p : ι → Bool) : ∃ x, ∀ i, x ∈ F i (p i) := by
  have hf (s : Finset ι) : (univ ∩ ⋂ i ∈ s, F i (p i)).Nonempty := by
    obtain ⟨x, hx⟩ := h.2.2 p s
    exact ⟨x, mem_univ _, mem_iInter₂.mpr hx⟩
  obtain ⟨x, _, hx⟩ := isCompact_univ.inter_iInter_nonempty (fun i => F i (p i))
    (fun i => h.1 i _) hf
  exact ⟨x, mem_iInter.mp hx⟩

/-- A dyadic system contained in a prescribed set gives a lower bound on
its size, expressed by an embedding of the Boolean cube as a set. -/
theorem cube_injection [CompactSpace X] {ι : Type*} [Nonempty ι]
    {F : ι → Bool → Set X} (h : Dyadic F) {A : Set X}
    (hA : ∀ i b, F i b ⊆ A) : Nonempty ((ι → Bool) ↪ A) := by
  choose f hf using realize h
  let j := Classical.arbitrary ι
  refine ⟨⟨fun p => ⟨f p, hA j _ (hf p j)⟩, ?_⟩⟩
  intro p q he
  have heq : f p = f q := congrArg Subtype.val he
  funext i
  have hp := hf p i
  have hq := hf q i
  rw [← heq] at hq
  cases h1 : p i <;> cases h2 : q i
  · rfl
  · rw [h1] at hp
    rw [h2] at hq
    exact False.elim (Set.disjoint_left.mp (h.2.1 i) hp hq)
  · rw [h1] at hp
    rw [h2] at hq
    exact False.elim (Set.disjoint_left.mp (h.2.1 i) hq hp)
  · rfl

theorem separates_of_dyadic [CompactSpace X] {F : Set ℕ → Bool → Set X}
    (h : Dyadic F) : ∃ f : ℕ → X, Separates f := by
  classical
  choose f hf using fun n : ℕ => realize h (fun A => decide (n ∈ A))
  refine ⟨f, ?_⟩
  intro A B hab
  have ha : closure (f '' A) ⊆ F A true := by
    refine closure_minimal ?_ (h.1 _ _)
    rintro _ ⟨n, hn, rfl⟩
    simpa [hn] using hf n A
  have hb : closure (f '' B) ⊆ F A false := by
    refine closure_minimal ?_ (h.1 _ _)
    rintro _ ⟨n, hn, rfl⟩
    have hn' : n ∉ A := fun h' => Set.disjoint_left.mp hab h' hn
    simpa [hn'] using hf n A
  exact (h.2.1 A).symm.mono ha hb

/-- Countably many tests on subsets of the naturals realize every finite
truth table. Each test reads only the trace on some finite set. -/
theorem finite_boolean_tests :
    ∃ t : ℕ → Set ℕ → Bool, ∀ (p : Set ℕ → Bool) (s : Finset (Set ℕ)),
      ∃ n, ∀ A ∈ s, t n A = p A := by
  classical
  have separate (A B : Set ℕ) : ∃ n : ℕ, (n ∈ A ↔ n ∈ B) → A = B := by
    by_cases h : A = B
    · exact ⟨0, fun _ => h⟩
    · by_contra hn
      exact h (Set.ext fun n => by_contra fun hp => hn ⟨n, fun hm => False.elim (hp hm)⟩)
  choose d hd using separate
  let trace (k : Finset ℕ) (A : Set ℕ) := k.filter fun n => n ∈ A
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset ℕ × Finset (Finset ℕ))
  refine ⟨fun n A => decide (trace (f n).1 A ∈ (f n).2), ?_⟩
  intro p s
  let k := s.biUnion fun A => s.image (d A)
  have he (A : Set ℕ) (ha : A ∈ s) (B : Set ℕ) (hb : B ∈ s)
      (h : trace k A = trace k B) : A = B := by
    have hm : d A B ∈ k := Finset.mem_biUnion.mpr
      ⟨A, ha, Finset.mem_image.mpr ⟨B, hb, rfl⟩⟩
    apply hd A B
    have hh : d A B ∈ trace k A ↔ d A B ∈ trace k B := by rw [h]
    simpa [trace, hm] using hh
  let T := (s.filter fun A => p A = true).image (trace k)
  obtain ⟨n, hn⟩ := hf (k, T)
  refine ⟨n, fun A ha => ?_⟩
  dsimp only
  rw [hn]
  change decide (trace k A ∈ T) = p A
  have ht : trace k A ∈ T ↔ p A = true := by
    constructor
    · intro h
      obtain ⟨B, hb, heq⟩ := Finset.mem_image.mp h
      obtain ⟨hbs, hbp⟩ := Finset.mem_filter.mp hb
      exact (he B hbs A ha heq) ▸ hbp
    · intro hp
      exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨ha, hp⟩, rfl⟩
  simp [ht]

theorem dyadic_of_separates {f : ℕ → X} (hf : Separates f) :
    ∃ F : Set ℕ → Bool → Set X, Dyadic F ∧ ∀ i b, F i b ⊆ closure (range f) := by
  obtain ⟨t, ht⟩ := finite_boolean_tests
  let F (A : Set ℕ) (b : Bool) := closure (f '' {n | t n A = b})
  refine ⟨F, ⟨fun _ _ => isClosed_closure, ?_, ?_⟩, fun _ _ => closure_mono (image_subset_range _ _)⟩
  · intro A
    exact hf _ _ (Set.disjoint_left.mpr fun _ h h' =>
      Bool.false_ne_true (Eq.trans (Eq.symm h) h'))
  · intro p s
    obtain ⟨n, hn⟩ := ht p s
    exact ⟨f n, fun A ha => subset_closure (mem_image_of_mem f (hn A ha))⟩

/-- Conditions (1) and (4) on pp. 172–173. The indices are the subsets
of the naturals, a set of size continuum. -/
theorem betaNat_iff_dyadic [CompactSpace X] [T2Space X] :
    ContainsBetaNat X ↔ ∃ F : Set ℕ → Bool → Set X, Dyadic F := by
  rw [betaNat_iff_separates]
  exact ⟨fun ⟨_, h⟩ => let ⟨F, hf, _⟩ := dyadic_of_separates h; ⟨F, hf⟩, fun ⟨_, h⟩ => separates_of_dyadic h⟩

theorem dichotomy_iff [CompactSpace X] [T2Space X] :
    Dichotomy X ↔ (¬ HasSequence X → ∃ F : Set ℕ → Bool → Set X, Dyadic F) := by
  classical
  rw [Dichotomy, betaNat_iff_dyadic]
  tauto

/-- A point is isolated relative to C if an ambient open set cuts out its singleton. -/
def isolated (C : Set X) : Set X := {x | ∃ U, IsOpen U ∧ U ∩ C = {x}}

/-- Every point of a relatively discrete subset is isolated in its closure.
Conversely an isolated point of a closure belongs to the original set. -/
theorem isolated_closure [T1Space X] {D : Set X} (h : D ⊆ isolated D) :
    isolated (closure D) = D := by
  ext x
  constructor
  · rintro ⟨U, hu, he⟩
    have hx : x ∈ U ∩ closure D := he.symm ▸ mem_singleton x
    obtain ⟨y, hyu, hy⟩ := mem_closure_iff.mp hx.2 U hu hx.1
    have heq : y ∈ U ∩ closure D := ⟨hyu, subset_closure hy⟩
    rw [he, mem_singleton_iff] at heq
    exact heq ▸ hy
  · intro hx
    obtain ⟨U, hu, he⟩ := h hx
    refine ⟨U, hu, Subset.antisymm ?_ ?_⟩
    · have hcl := hu.inter_closure (t := D)
      rw [he, isClosed_singleton.closure_eq] at hcl
      exact hcl
    · rw [← he]
      exact fun _ hy => ⟨hy.1, subset_closure hy.2⟩

/-- Question 7, margin 404. Existence of a full-cardinality discrete
closure is equivalent to a full-cardinality closed subspace with dense
isolated points. Equivalences here compare underlying sets, not topologies. -/
theorem full_discrete_closure_iff [T1Space X] :
    (∃ D : Set X, D ⊆ isolated D ∧ Nonempty (↥(closure D) ≃ X)) ↔
      ∃ C : Set X, IsClosed C ∧ closure (isolated C) = C ∧ Nonempty (↥C ≃ X) := by
  constructor
  · rintro ⟨D, hd, he⟩
    exact ⟨closure D, isClosed_closure, by rw [isolated_closure hd], he⟩
  · rintro ⟨C, _, hc, he⟩
    refine ⟨isolated C, ?_, by rw [hc]; exact he⟩
    intro x hx
    obtain ⟨U, hu, heq⟩ := hx
    refine ⟨U, hu, Subset.antisymm ?_ ?_⟩
    · rw [← heq]
      have hsub : isolated C ⊆ C := subset_closure.trans hc.subset
      exact fun _ hy => ⟨hy.1, hsub hy.2⟩
    · have hh : x ∈ U ∩ C := heq.symm ▸ mem_singleton x
      exact singleton_subset_iff.mpr ⟨hh.1, U, hu, heq⟩

/-- Diagonalization removes the countably many original points without
reducing the lower bound. The remaining closure points all accumulate. -/
theorem separates_many_limits [CompactSpace X] {f : ℕ → X} (hf : Separates f) :
    Nonempty ((Set ℕ → Bool) ↪ ↥(closure (range f) \ range f)) := by
  classical
  obtain ⟨F, hF, hs⟩ := dyadic_of_separates hf
  obtain ⟨i⟩ := cube_injection hF hs
  let g (p : Set ℕ → Bool) : X := i p
  have hg : Function.Injective g := fun _ _ he => i.injective (Subtype.ext he)
  let tag (n : ℕ) : Set ℕ := insert 0 {n.succ}
  have ht : Function.Injective tag := by
    intro m n he
    have hh : m.succ ∈ tag n := he ▸ (show m.succ ∈ tag m from by simp [tag])
    simpa [tag] using hh
  let P (p : Set ℕ → Bool) (A : Set ℕ) :=
    if 0 ∈ A then !(Function.invFun g (f (Function.invFun tag A)) A)
    else p (Nat.succ ⁻¹' A)
  have he (p : Set ℕ → Bool) : g (P p) ∉ range f := by
    rintro ⟨n, hn⟩
    have hh : Function.invFun g (f n) = P p := by
      rw [hn, Function.leftInverse_invFun hg _]
    have hx := (congrFun hh (tag n)).symm
    have hz : 0 ∈ tag n := by simp [tag]
    simp only [P, if_pos hz, Function.leftInverse_invFun ht n, Bool.not_eq_self] at hx
  refine ⟨⟨fun p => ⟨g (P p), (i (P p)).property, he p⟩, ?_⟩⟩
  intro p q eq
  have hh : P p = P q := hg (congrArg (fun x : ↥(closure (range f) \ range f) => x.val) eq)
  funext A
  have hz : 0 ∉ Nat.succ '' A := by simp
  simpa only [P, if_neg hz, preimage_image_eq _ Nat.succ_injective] using
    congrFun hh (Nat.succ '' A)

/-- A positive answer to the second alternative of the main problem
implies the cardinal lower bound sought in Question 5. -/
theorem betaNat_many_limits [CompactSpace X] [T2Space X] (h : ContainsBetaNat X) :
    ∃ D : Set X, Nonempty (ℕ ≃ ↥D) ∧ D ⊆ isolated D ∧
      Nonempty ((Set ℕ → Bool) ↪ ↥(closure D \ D)) := by
  obtain ⟨f, hf⟩ := betaNat_iff_separates.mp h
  have hn (n : ℕ) : f n ∉ closure (f '' {n}ᶜ) :=
    Set.disjoint_left.mp (hf _ _ disjoint_compl_right)
      (subset_closure (mem_image_of_mem f (mem_singleton n)))
  have hi : Function.Injective f := by
    intro n m he
    by_contra hp
    exact hn n (subset_closure ⟨m, Ne.symm hp, he.symm⟩)
  refine ⟨range f, ⟨Equiv.ofInjective f hi⟩, ?_, separates_many_limits hf⟩
  rintro _ ⟨n, rfl⟩
  refine ⟨(closure (f '' {n}ᶜ))ᶜ, isClosed_closure.isOpen_compl,
    Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hn n, mem_range_self n⟩)⟩
  rintro _ ⟨ha, m, rfl⟩
  by_cases hm : m = n
  · exact hm ▸ mem_singleton _
  · exact False.elim (ha (subset_closure ⟨m, hm, rfl⟩))

#print axioms betaNat_many_limits
#print axioms dichotomy_of_seqCompact
#print axioms betaNat_iff_separates
#print axioms cube_injection
#print axioms betaNat_iff_dyadic
#print axioms dichotomy_iff
#print axioms full_discrete_closure_iff

end TopologyII.Efimov
