import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Sequences
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Cofinality

/-! Soukup, Chapter 70. Two infinite Cantor–Bendixson levels.
The topology is built from the tree of finite strings and all its branches.
All level computations use relative isolation in the indicated subspace. -/

namespace TopologyII.Universal
open Set Filter Topology
open scoped Cardinal

universe u

variable {X : Type u} [TopologicalSpace X]

def isolated (S : Set X) : Set X :=
  {x | x ∈ S ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ S, y ∈ U → y = x}

def deriv (S : Set X) : Set X := S \ isolated S

def TwoLevels (S : Set X) (κ μ : Cardinal.{u}) : Prop :=
  #(isolated S) = κ ∧ #(isolated (deriv S)) = μ ∧ deriv (deriv S) = ∅

/-- The locally compact tree space. -/
inductive Tree (A : Type u) where
  | node : List A → Tree A
  | tip : (ℕ → A) → Tree A

open Tree
variable {A : Type u}

def initial (b : ℕ → A) (n : ℕ) : List A := List.ofFn fun i : Fin n => b i
@[simp] theorem length_initial (b : ℕ → A) (n : ℕ) : (initial b n).length = n :=
  List.length_ofFn

instance : TopologicalSpace (Tree A) where
  IsOpen U := ∀ b, tip b ∈ U → ∀ᶠ n in atTop, node (initial b n) ∈ U
  isOpen_univ := fun _ _ => Eventually.of_forall fun _ => trivial
  isOpen_inter := fun _ _ hs ht b hb => (hs b hb.1).and (ht b hb.2)
  isOpen_sUnion := by
    intro S h b hb
    obtain ⟨U,hu,hb⟩ := mem_sUnion.mp hb
    exact (h U hu b hb).mono fun _ hn => mem_sUnion_of_mem hn hu

theorem node_open (l : List A) : IsOpen ({node l} : Set (Tree A)) :=
  fun _ h => by cases h

def arm (b : ℕ → A) (k : ℕ) : Set (Tree A) :=
  insert (tip b) (range fun n : ℕ => node (initial b (n+k)))

@[simp] theorem tip_arm {b c : ℕ → A} {k : ℕ} : tip c ∈ arm b k ↔ c = b := by
  simp [arm]

theorem arm_open (b : ℕ → A) (k : ℕ) : IsOpen (arm b k) := by
  intro c hc
  obtain rfl := tip_arm.mp hc
  filter_upwards [eventually_ge_atTop k] with n hn
  exact Or.inr ⟨n-k, by simp only [Nat.sub_add_cancel hn]⟩

theorem arm_compact (b : ℕ → A) (k : ℕ) : IsCompact (arm b k) := by
  have ht : Tendsto (fun n : ℕ => node (initial b (n+k))) atTop (𝓝 (tip b)) := by
    apply tendsto_nhds.mpr
    intro U ho hb
    exact (tendsto_atTop_mono (f := id) (fun n => Nat.le_add_right n k)
      tendsto_id).eventually (ho b hb)
  exact ht.isCompact_insert_range

instance : WeaklyLocallyCompactSpace (Tree A) where
  exists_compact_mem_nhds
    | node l => ⟨_, isCompact_singleton, (node_open l).mem_nhds rfl⟩
    | tip b => ⟨_, arm_compact b 0, (arm_open b 0).mem_nhds (tip_arm.mpr rfl)⟩

theorem node_avoid (l : List A) : IsOpen ({node l}ᶜ : Set (Tree A)) := by
  intro b _
  filter_upwards [eventually_gt_atTop l.length] with n hn
  intro he
  have e := congrArg List.length (node.inj (show node (initial b n) = node l from he))
  exact hn.ne (by simpa using e.symm)

theorem arms_disjoint {b c : ℕ → A} {i : ℕ} (h : b i ≠ c i) :
    Disjoint (arm b (i+1)) (arm c (i+1)) := by
  rw [disjoint_left]
  rintro x (rfl | ⟨n,rfl⟩) hx
  · exact h (congrFun (tip_arm.mp hx) i)
  rcases hx with e | ⟨m,e⟩
  · cases e
  have eq := node.inj e
  have hlen := congrArg List.length eq
  simp at hlen
  subst m
  have hv := congrFun (List.ofFn_injective eq) (⟨i, by omega⟩ : Fin (n + (i+1)))
  exact h hv.symm

instance : T2Space (Tree A) where
  t2 := by
    rintro (l|b) y h
    · exact ⟨_,_, node_open l, node_avoid l, rfl, h.symm, disjoint_compl_right⟩
    cases y with
    | node l => exact ⟨_,_, node_avoid l, node_open l, h, rfl, disjoint_compl_left⟩
    | tip c =>
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ c i := by
        by_contra! h'
        exact h (congrArg tip (funext h'))
      exact ⟨_,_, arm_open b (i+1), arm_open c (i+1),
        tip_arm.mpr rfl, tip_arm.mpr rfl, arms_disjoint hi⟩

theorem local_compact : LocallyCompactSpace (Tree A) := inferInstance

def piece (B : Set (ℕ → A)) : Set (Tree A) := range node ∪ tip '' B

theorem piece_open (B : Set (ℕ → A)) : IsOpen (piece B) :=
  fun _ _ => Eventually.of_forall fun _ => Or.inl ⟨_, rfl⟩

theorem isolates (B : Set (ℕ → A)) : isolated (piece B) = range node := by
  ext x
  constructor
  · rintro ⟨_, U, ho, hx, hi⟩
    cases x with
    | node l => exact ⟨l,rfl⟩
    | tip b =>
      obtain ⟨n, hn⟩ := (ho b hx).exists
      cases hi _ (Or.inl ⟨initial b n,rfl⟩) hn
  · rintro ⟨l,rfl⟩
    exact ⟨Or.inl ⟨_,rfl⟩,_, node_open l, rfl, fun _ _ he => he⟩

theorem derived (B : Set (ℕ → A)) : deriv (piece B) = tip '' B := by
  rw [deriv, isolates, piece]
  ext x
  cases x <;> simp

theorem second (B : Set (ℕ → A)) : isolated (tip '' B) = tip '' B := by
  refine Subset.antisymm (fun _ hx => hx.1) ?_
  rintro _ ⟨b,hb,rfl⟩
  refine ⟨⟨_,hb,rfl⟩, _, arm_open b 0, tip_arm.mpr rfl, ?_⟩
  rintro _ ⟨c,_,rfl⟩ hc
  exact congrArg tip (tip_arm.mp hc)

theorem levels [Infinite A] (B : Set (ℕ → A)) : TwoLevels (piece B) #A #B := by
  unfold TwoLevels
  rw [isolates, derived, second, deriv, second, diff_self, Cardinal.mk_range_eq (node (A := A)) (fun _ _ => node.inj),
    Cardinal.mk_list_eq_mk, Cardinal.mk_image_eq (f := tip (A := A)) (fun _ _ => tip.inj)]
  exact ⟨rfl,rfl,rfl⟩

theorem whole [Infinite A] : TwoLevels (univ : Set (Tree A)) #A (#A ^ ℵ₀) := by
  have he : piece (univ : Set (ℕ → A)) = univ := by
    ext x
    cases x <;> simp [piece]
  have hl := levels (univ : Set (ℕ → A))
  rw [he] at hl
  simpa using hl

/-- All sizes up to the sharp upper bound are realized in the same space. -/
theorem subspaces [Infinite A] (μ : Cardinal.{u}) (hμ : μ ≤ #A ^ ℵ₀) :
    ∃ S : Set (Tree A), IsOpen S ∧ TwoLevels S #A μ := by
  have h : μ ≤ #(ℕ → A) := by simpa using hμ
  obtain ⟨B,hB⟩ := Cardinal.le_mk_iff_exists_set.mp h
  exact ⟨_, piece_open B, hB ▸ levels B⟩

variable [T2Space X] [LocallyCompactSpace X]

/-- Every second-level point can be encoded by a countable sequence
of first-level points. A finite third level is allowed. -/
theorem bound :
    #(isolated (deriv (univ : Set X))) ≤ #(isolated (univ : Set X)) ^ ℵ₀ := by
  let I := isolated (univ : Set X)
  let J := isolated (deriv (univ : Set X))
  have bases (x : J) : ∃ K : Set X, IsCompact K ∧ x.val ∈ interior K ∧
      ∀ y ∈ K, y ∉ I → y = x.val := by
    obtain ⟨U,hu,hx,he⟩ := x.property.2
    obtain ⟨K,hk,hi,hs⟩ := exists_compact_subset hu hx
    exact ⟨K,hk,hi,fun y hy hy' => he y ⟨trivial,hy'⟩ (hs hy)⟩
  choose K hk hx hi using bases
  have inf (x : J) : (K x ∩ I).Infinite := by
    intro hf
    have hn : x.val ∉ I := x.property.1.2
    apply hn
    refine ⟨trivial, _, isOpen_interior.sdiff hf.isClosed,
      ⟨hx x, fun h => hn h.2⟩, ?_⟩
    intro y _ hy
    exact hi x y (interior_subset hy.1) (fun h => hy.2 ⟨interior_subset hy.1,h⟩)
  have fin (x y : J) (hne : x ≠ y) : (K x ∩ K y).Finite := by
    apply ((hk x).inter (hk y)).finite
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro z
    have hz : z.val ∈ I := by
      by_contra hn
      exact hne (Subtype.ext ((hi x z.val z.property.1 hn).symm.trans
        (hi y z.val z.property.2 hn)))
    obtain ⟨U,hu,hz,he⟩ := hz.2
    refine isOpen_induced_iff.mpr ⟨U,hu,?_⟩
    ext a
    exact ⟨fun h => Subtype.ext (he _ trivial h),fun h => (show a = z from h).symm ▸ hz⟩
  let f (x : J) := (inf x).natEmbedding _
  let code (x : J) (n : ℕ) : I := ⟨(f x n).val,(f x n).property.2⟩
  have hinj : Function.Injective code := by
    intro x y he
    by_contra hn
    have hfin := fin x y hn
    let g (n : ℕ) : ↥(K x ∩ K y) :=
      ⟨(f x n).val,(f x n).property.1,by
        have hval : (f x n).val = (f y n).val := congrArg Subtype.val (congrFun he n)
        rw [hval]
        exact (f y n).property.1⟩
    have hg : Function.Injective g := fun _ _ h' =>
      (f x).injective (Subtype.ext (congrArg (fun z : ↥(K x ∩ K y) => z.val) h'))
    haveI := hfin.to_subtype
    exact Infinite.not_finite (Finite.of_injective _ hg)
  simpa [I,J] using Cardinal.mk_le_of_injective hinj

/-- Problem 6 for length two. For any locally compact Hausdorff space with
the specified initial width we realize its first two levels by an open subspace. -/
theorem universal_two [Infinite A] (h : #(isolated (univ : Set X)) = #A) :
    ∃ S : Set (Tree A), IsOpen S ∧ TwoLevels S #A #(isolated (deriv (univ : Set X))) :=
  subspaces _ (by rw [← h]; exact bound)

/-- In length two, successor closure of the set of indices of width κ
is equivalent to the implication from index zero to index one. -/
def SuccClosedTwo (κ μ : Cardinal.{u}) : Prop :=
  ∀ i : Fin 2, i.val + 1 < 2 →
    (if i.val = 0 then κ else μ) = κ → (if i.val + 1 = 0 then κ else μ) = κ

/-- Problems 1 and 2 at κ = ℵ₀ with the printed successor clause. -/
theorem countable_counterexample :
    T2Space (Tree ℕ) ∧ LocallyCompactSpace (Tree ℕ) ∧
    TwoLevels (univ : Set (Tree ℕ)) ℵ₀ 𝔠 ∧ (ℵ₀ : Cardinal.{0}) < 𝔠 ∧
    ¬ SuccClosedTwo (ℵ₀ : Cardinal.{0}) 𝔠 := by
  have hc : (ℵ₀ : Cardinal.{0}) < 𝔠 := by
    rw [← Cardinal.two_power_aleph0]
    exact Cardinal.cantor _
  refine ⟨inferInstance,inferInstance,?_,hc,?_⟩
  · simpa [Cardinal.aleph0_power_aleph0] using (whole (A := ℕ))
  · intro h
    exact hc.ne (h 0 (by decide) rfl).symm

/-- Problem 2 also fails for uncountable cardinals of countable cofinality. -/
theorem cof_counterexample [Infinite A] (h : (#A).ord.cof = ℵ₀) :
    TwoLevels (univ : Set (Tree A)) #A (#A ^ ℵ₀) ∧
    #A < #A ^ ℵ₀ ∧ ¬ SuccClosedTwo #A (#A ^ ℵ₀) := by
  have he := Cardinal.lt_power_cof (Cardinal.aleph0_le_mk A)
  rw [h] at he
  exact ⟨whole,he,fun hs => he.ne (hs 0 (by decide) rfl).symm⟩

#print axioms countable_counterexample
#print axioms cof_counterexample
#print axioms universal_two
end TopologyII.Universal
