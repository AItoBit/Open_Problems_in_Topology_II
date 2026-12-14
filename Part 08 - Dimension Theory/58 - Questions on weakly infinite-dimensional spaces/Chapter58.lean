import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.GDelta.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyFinite

/-!
# Chapter 58. Weakly infinite-dimensional spaces

Question 9 (1350). An arbitrary countable sequence of finite disjoint
closed systems in a subspace lifts to a Gδ superspace of it in the ambient
space. This gives hereditary weak m-C, for every allowed bound including ∞.
The argument also yields a Gδ test for the open-cover version.
-/

open Set Topology TopologicalSpace

namespace FedorchukSpaces

universe u v
variable {X : Type u} [TopologicalSpace X]

/-- At each level the indexed sets are pairwise disjoint. -/
def Separate {ι : ℕ → Type v} (F : ∀ n, ι n → Set X) : Prop :=
  ∀ n i j, i ≠ j → Disjoint (F n i) (F n j)

/-- Across levels the chosen sets cover the space. -/
def JointCover {ι : ℕ → Type v} (F : ∀ n, ι n → Set X) : Prop :=
  ∀ x : X, ∃ n i, x ∈ F n i

/-- Weak inessentiality for an indexed sequence of closed systems. -/
def Expandable {ι : ℕ → Type v} (F : ∀ n, ι n → Set X) : Prop :=
  ∃ U : ∀ n, ι n → Set X, (∀ n i, IsOpen (U n i)) ∧
    (∀ n i, F n i ⊆ U n i) ∧ Separate U ∧ JointCover U

/-- The permitted sizes of finite systems are encoded by a predicate. -/
def WeakSelection (b : ℕ → Prop) (Z : Type u) [TopologicalSpace Z] : Prop :=
  ∀ k : ℕ → ℕ, (∀ n, 0 < k n) → (∀ n, b (k n)) → ∀ F : ∀ n, Fin (k n) → Set Z,
    (∀ n i, IsClosed (F n i)) → Separate F → Expandable F

def WeakC (b : ℕ → Prop) (Z : Type u) [TopologicalSpace Z] : Prop :=
  NormalSpace Z ∧ WeakSelection b Z

/-- Normality follows from the expansion of a repeated closed pair. -/
theorem normal_of_selection {b : ℕ → Prop} (hb : b 2)
    (h : WeakSelection b X) : NormalSpace X := by
  constructor
  intro s t hs ht hd
  let F : ∀ _ : ℕ, Fin 2 → Set X := fun _ i ↦ if i = 0 then s else t
  have hc : ∀ n i, IsClosed (F n i) := by
    intro n i
    dsimp [F]
    split <;> assumption
  have hp : Separate F := by
    intro n i j hij
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h ↦ hij (hi.trans h.symm)
      simpa [F, hi, hj] using hd
    · have hj : j = 0 := (by decide : ∀ a b : Fin 2, a ≠ b → a ≠ 0 → b = 0) i j hij hi
      simpa [F, hi, hj] using hd.symm
  obtain ⟨U,ho,he,hu,_⟩ := h (fun _ ↦ 2) (fun _ ↦ Nat.succ_pos 1) (fun _ ↦ hb) F hc hp
  exact ⟨U 0 0, U 0 1, ho 0 0, ho 0 1, by simpa [F] using he 0 0,
    by simpa [F] using he 0 1, hu 0 0 1 (by decide)⟩

/-- Countability of the indices is needed only for Gδ complexity.
The lifted systems have exactly the original traces. -/
theorem closed_system_lift (A : Set X) {ι : ℕ → Type v} [∀ n, Countable (ι n)]
    (F : ∀ n, ι n → Set A) (hf : ∀ n i, IsClosed (F n i)) (hp : Separate F) :
    ∃ B : Set X, IsGδ B ∧ ∃ h : A ⊆ B, ∃ G : ∀ n, ι n → Set B,
      (∀ n i, IsClosed (G n i)) ∧ Separate G ∧
      ∀ n i, inclusion h ⁻¹' G n i = F n i := by
  let C : ∀ n, ι n → Set X := fun n i ↦ closure (Subtype.val '' F n i)
  have hc : ∀ n i, IsClosed (C n i) := fun _ _ ↦ isClosed_closure
  have ht : ∀ n i, (Subtype.val : A → X) ⁻¹' C n i = F n i := by
    intro n i
    exact (IsInducing.subtypeVal.closure_eq_preimage_closure_image _).symm.trans
      (hf n i).closure_eq
  let B : Set X := ⋂ n, ⋂ i : ι n, ⋂ j : ι n, ⋂ (_ : i ≠ j), (C n i ∩ C n j)ᶜ
  have hg : IsGδ B := IsGδ.iInter fun n ↦ IsGδ.iInter fun i ↦
    IsGδ.iInter fun j ↦ IsGδ.iInter fun _ ↦ ((hc n i).inter (hc n j)).isOpen_compl.isGδ
  have hab : A ⊆ B := by
    intro x hx
    simp only [B, mem_iInter, mem_compl_iff, mem_inter_iff]
    intro n i j hij h
    have hdis := disjoint_left.mp (hp n i j hij)
    refine @hdis ⟨x,hx⟩ ?_ ?_
    · rw [← ht]
      exact h.1
    · rw [← ht]
      exact h.2
  refine ⟨B,hg,hab,fun n i ↦ Subtype.val ⁻¹' C n i,
    fun n i ↦ (hc n i).preimage continuous_subtype_val,?_,fun n i ↦ ht n i⟩
  intro n i j hij
  refine disjoint_left.mpr fun x hxi hxj ↦ ?_
  have h := x.property
  simp only [B, mem_iInter, mem_compl_iff] at h
  exact h n i j hij ⟨hxi,hxj⟩

theorem Expandable.pullback {Z : Type v} [TopologicalSpace Z] {ι : ℕ → Type*}
    {F : ∀ n, ι n → Set X} (h : Expandable F) (f : Z → X) (hf : Continuous f) :
    Expandable (fun n i ↦ f ⁻¹' F n i) := by
  obtain ⟨U,ho,he,hd,hu⟩ := h
  refine ⟨fun n i ↦ f ⁻¹' U n i, fun n i ↦ (ho n i).preimage hf,
    fun n i ↦ preimage_mono (he n i), fun n i j hij ↦ (hd n i j hij).preimage f,
    fun x ↦ hu (f x)⟩

theorem weak_selection_of_gdelta {b : ℕ → Prop}
    (h : ∀ B : Set X, IsGδ B → WeakSelection b B) (A : Set X) :
    WeakSelection b A := by
  intro k hn hk F hf hp
  obtain ⟨B,hg,hab,G,hc,hd,ht⟩ := closed_system_lift A F hf hp
  have e : (fun n i ↦ inclusion hab ⁻¹' G n i) = F := funext fun n ↦ funext (ht n)
  rw [← e]
  exact (h B hg k hn hk G hc hd).pullback _ (continuous_inclusion hab)

/-- Question 9. There is no hereditary normality assumption. -/
theorem q9 {b : ℕ → Prop} (hb : b 2)
    (h : ∀ B : Set X, IsGδ B → WeakC b B) (A : Set X) : WeakC b A := by
  have hs := weak_selection_of_gdelta (b := b) (fun B hg ↦ (h B hg).2) A
  exact ⟨normal_of_selection hb hs, hs⟩

theorem q9_finite {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ B : Set X, IsGδ B → WeakC (· ≤ m) B) (A : Set X) : WeakC (· ≤ m) A :=
  q9 hm h A

theorem q9_infty (h : ∀ B : Set X, IsGδ B → WeakC (fun _ ↦ True) B)
    (A : Set X) : WeakC (fun _ ↦ True) A :=
  q9 trivial h A

theorem WeakC.mono {b c : ℕ → Prop} (h : WeakC b X) (hc : ∀ k, c k → b k) :
    WeakC c X :=
  ⟨h.1,fun k hn hk ↦ h.2 k hn fun n ↦ hc _ (hk n)⟩

/-- Weak m-C always passes to closed subspaces. -/
theorem WeakC.closed {b : ℕ → Prop} (h : WeakC b X) {A : Set X} (ha : IsClosed A) :
    WeakC b A := by
  letI : NormalSpace X := h.1
  refine ⟨ha.isClosedEmbedding_subtypeVal.normalSpace,?_⟩
  intro k hn hk F hf hp
  let G : ∀ n, Fin (k n) → Set X := fun n i ↦ Subtype.val '' F n i
  have hc : ∀ n i, IsClosed (G n i) :=
    fun n i ↦ ha.isClosedEmbedding_subtypeVal.isClosedMap _ (hf n i)
  have hd : Separate G := by
    intro n i j hij
    apply disjoint_left.mpr
    rintro x ⟨a,ha',rfl⟩ ⟨a',ha'',hval⟩
    exact disjoint_left.mp (hp n i j hij) ha' (Subtype.ext hval ▸ ha'')
  have e : (fun n i ↦ (Subtype.val : A → X) ⁻¹' G n i) = F := by
    funext n i
    exact preimage_image_eq _ Subtype.val_injective
  rw [← e]
  exact (h.2 k hn hk G hc hd).pullback _ continuous_subtype_val

/-- An open cover at each level, with arbitrary index types. -/
def OpenRows {ι : ℕ → Type v} (U : ∀ n, ι n → Set X) : Prop :=
  (∀ n i, IsOpen (U n i)) ∧ ∀ n x, ∃ i, x ∈ U n i

/-- Disjoint refining families, grouped by the member they refine. -/
def Refinable {ι : ℕ → Type v} (U : ∀ n, ι n → Set X) : Prop :=
  ∃ V : ∀ n, ι n → Set X, (∀ n i, IsOpen (V n i)) ∧
    (∀ n i, V n i ⊆ U n i) ∧ Separate V ∧ JointCover V

theorem Refinable.pullback {Z : Type v} [TopologicalSpace Z] {ι : ℕ → Type*}
    {U : ∀ n, ι n → Set X} (h : Refinable U) (f : Z → X) (hf : Continuous f) :
    Refinable (fun n i ↦ f ⁻¹' U n i) := by
  obtain ⟨V,ho,he,hd,hu⟩ := h
  exact ⟨fun n i ↦ f ⁻¹' V n i, fun n i ↦ (ho n i).preimage hf,
    fun n i ↦ preimage_mono (he n i), fun n i j hij ↦ (hd n i j hij).preimage f,
    fun x ↦ hu (f x)⟩

/-- Open cover systems lift without any cardinality bound on each row. -/
theorem open_rows_lift (A : Set X) {ι : ℕ → Type v} (U : ∀ n, ι n → Set A)
    (hu : OpenRows U) :
    ∃ B : Set X, IsGδ B ∧ ∃ h : A ⊆ B, ∃ V : ∀ n, ι n → Set B,
      OpenRows V ∧ ∀ n i, inclusion h ⁻¹' V n i = U n i := by
  have hl : ∀ n i, ∃ s : Set X, IsOpen s ∧ (Subtype.val : A → X) ⁻¹' s = U n i :=
    fun n i ↦ isOpen_induced_iff.mp (hu.1 n i)
  choose W ho he using hl
  let B : Set X := ⋂ n, ⋃ i, W n i
  have hg : IsGδ B := IsGδ.iInter fun n ↦ (isOpen_iUnion (ho n)).isGδ
  have hab : A ⊆ B := by
    intro x hx
    refine mem_iInter.mpr fun n ↦ ?_
    obtain ⟨i,hi⟩ := hu.2 n ⟨x,hx⟩
    rw [← he] at hi
    exact mem_iUnion.mpr ⟨i,hi⟩
  refine ⟨B,hg,hab,fun n i ↦ Subtype.val ⁻¹' W n i,
    ⟨fun n i ↦ (ho n i).preimage continuous_subtype_val,?_⟩,fun n i ↦ he n i⟩
  intro n x
  change ∃ i, (x : X) ∈ W n i
  exact mem_iUnion.mp (mem_iInter.mp x.property n)

/-- An indexed variant that includes C and each finite cardinality bound. -/
theorem open_selection_of_gdelta {ι : ℕ → Type v}
    (h : ∀ B : Set X, IsGδ B → ∀ V : ∀ n, ι n → Set B, OpenRows V → Refinable V)
    (A : Set X) (U : ∀ n, ι n → Set A) (hu : OpenRows U) : Refinable U := by
  obtain ⟨B,hg,hab,V,hv,ht⟩ := open_rows_lift A U hu
  have e : (fun n i ↦ inclusion hab ⁻¹' V n i) = U := funext fun n ↦ funext (ht n)
  rw [← e]
  exact (h B hg V hv).pullback _ (continuous_inclusion hab)

def LocallyFiniteC (Z : Type u) [TopologicalSpace Z] : Prop :=
  NormalSpace Z ∧ ∀ (ι : ℕ → Type u) (U : ∀ n, ι n → Set Z),
    OpenRows U → (∀ n, LocallyFinite (U n)) → Refinable U

/-- Question 8 for closed retracts. -/
theorem q8_closed_retract (h : LocallyFiniteC X) {A : Set X} (ha : IsClosed A)
    (r : X → A) (hr : Continuous r) (hid : ∀ x : A, r x = x) : LocallyFiniteC A := by
  letI : NormalSpace X := h.1
  refine ⟨ha.isClosedEmbedding_subtypeVal.normalSpace,?_⟩
  intro ι U hu hf
  let V : ∀ n, ι n → Set X := fun n i ↦ r ⁻¹' U n i
  have hv : OpenRows V :=
    ⟨fun n i ↦ (hu.1 n i).preimage hr, fun n x ↦ hu.2 n (r x)⟩
  have he : (fun n i ↦ (Subtype.val : A → X) ⁻¹' V n i) = U := by
    funext n i
    ext x
    change r x ∈ U n i ↔ x ∈ U n i
    rw [hid]
  rw [← he]
  exact (h.2 ι V hv fun n ↦ (hf n).preimage_continuous hr).pullback _ continuous_subtype_val

/-- Questions 18 and 20. Any obstruction embedded as a closed subspace of
the cube embeds as a closed subspace of the square of the square. -/
theorem cube_into_square_square [CompactSpace X] [T2Space X] (x : X) :
    IsClosedEmbedding (fun p : (X × X) × X ↦ (p.1, (p.2, x))) := by
  apply Continuous.isClosedEmbedding
  · exact continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  · intro p q e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg (fun z : (X × X) × (X × X) ↦ z.2.1) e
    exact Prod.ext e₁ e₂

/-- The type of prohibited spaces can encode dimension and the property P. -/
def Avoids (bad : ∀ T : Type u, TopologicalSpace T → Prop) (closedOnly : Bool)
    (Z : Type u) [TopologicalSpace Z] : Prop :=
  ∀ (T : Type u) [t : TopologicalSpace T], bad T t →
    ∀ f : T → Z, IsEmbedding f → (closedOnly = true → IsClosedEmbedding f) → False

/-- Given a closed obstruction in the cube, either X or X² passes the
avoidance test while its square fails it, for either version of the test. -/
theorem square_counterexample [CompactSpace X] [T2Space X] (x : X)
    {bad : ∀ T : Type u, TopologicalSpace T → Prop} {closedOnly : Bool}
    (hx : Avoids bad closedOnly X)
    {T : Type u} [t : TopologicalSpace T] (ht : bad T t)
    {f : T → (X × X) × X} (hf : IsClosedEmbedding f) :
    (Avoids bad closedOnly X ∧ ¬ Avoids bad closedOnly (X × X)) ∨
    (Avoids bad closedOnly (X × X) ∧ ¬ Avoids bad closedOnly ((X × X) × (X × X))) := by
  by_cases hs : Avoids bad closedOnly (X × X)
  · have he := (cube_into_square_square x).comp hf
    exact Or.inr ⟨hs, fun h ↦ h T ht _ he.isEmbedding (fun _ ↦ he)⟩
  · exact Or.inl ⟨hx,hs⟩

/-- Finitely many nonempty members by compactness, at most one empty member. -/
theorem finite_row_of_compact [CompactSpace X] {ι : Type v} {F : ι → Set X}
    (hf : LocallyFinite F) (hi : Function.Injective F) : Finite ι := by
  have he : {i | F i = ∅}.Subsingleton :=
    fun _ h _ k ↦ hi (Eq.trans h (Eq.symm k))
  apply finite_univ_iff.mp
  apply (hf.finite_nonempty_of_compact.union he.finite).subset
  intro i _
  by_cases hn : (F i).Nonempty
  · exact Or.inl hn
  · exact Or.inr (not_nonempty_iff_eq_empty.mp hn)

/-- Question 4, compact case reduction. Discrete closed families are locally
finite and disjoint. Thus weak ∞-C suffices for arbitrary discrete systems. -/
theorem q4_compact_expansion [CompactSpace X] (h : WeakC (fun _ ↦ True) X)
    {ι : ℕ → Type v} [∀ n, Nonempty (ι n)] (F : ∀ n, ι n → Set X)
    (hi : ∀ n, Function.Injective (F n)) (hf : ∀ n, LocallyFinite (F n))
    (hc : ∀ n i, IsClosed (F n i)) (hp : Separate F) : Expandable F := by
  classical
  letI : ∀ n, Finite (ι n) := fun n ↦ finite_row_of_compact (hf n) (hi n)
  letI : ∀ n, Fintype (ι n) := fun n ↦ Fintype.ofFinite _
  let k := fun n ↦ Fintype.card (ι n)
  let e : ∀ n, ι n ≃ Fin (k n) := fun n ↦ Fintype.equivFin _
  let G : ∀ n, Fin (k n) → Set X := fun n i ↦ F n ((e n).symm i)
  have hg : Separate G :=
    fun n _ _ hne ↦ hp n _ _ ((e n).symm.injective.ne hne)
  obtain ⟨U,ho,he,hd,hu⟩ :=
    h.2 k (fun _ ↦ Fintype.card_pos) (fun _ ↦ trivial) G (fun n _ ↦ hc n _) hg
  refine ⟨fun n i ↦ U n (e n i),fun n i ↦ ho n _,?_,
    fun n _ _ hne ↦ hd n _ _ ((e n).injective.ne hne),?_⟩
  · intro n i
    simpa [G] using he n (e n i)
  · intro x
    obtain ⟨n,i,hi'⟩ := hu x
    exact ⟨n,(e n).symm i,by simpa using hi'⟩

/-- Question 5 for two-element covers. Singletons can be repeated to make pairs. -/
theorem q5_binary (h : WeakC (· ≤ 2) X) (U : ℕ → Fin 2 → Set X)
    (hu : OpenRows U) : Refinable U := by
  let swap : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
  have inv : ∀ i, swap (swap i) = i := by unfold swap; decide
  have ne : ∀ i, i ≠ swap i := by unfold swap; decide
  have exhaustive : ∀ i j : Fin 2, i ≠ j → ∀ k, k = swap i ∨ k = swap j := by
    unfold swap
    decide
  let F : ∀ _ : ℕ, Fin 2 → Set X := fun n i ↦ (U n (swap i))ᶜ
  have hc : ∀ n i, IsClosed (F n i) := fun n _ ↦ (hu.1 n _).isClosed_compl
  have hp : Separate F := by
    intro n i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨k,hk⟩ := hu.2 n x
    rcases exhaustive i j hij k with eq | eq
    · exact hxi (eq ▸ hk)
    · exact hxj (eq ▸ hk)
  obtain ⟨V,ho,he,hd,hv⟩ :=
    h.2 (fun _ ↦ 2) (fun _ ↦ Nat.succ_pos 1) (fun _ ↦ le_rfl) F hc hp
  refine ⟨V,ho,?_,hd,hv⟩
  intro n i x hx
  by_contra hn
  apply disjoint_left.mp (hd n i _ (ne i)) hx
  apply he
  simpa [F,inv] using hn

end FedorchukSpaces
