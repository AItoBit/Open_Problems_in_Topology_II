import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Separation.Regular

/-! Chapter 42, Question 12. Detecting discontinuous homomorphisms from
unrestricted products using the quotient by the finite-support subgroup. -/
noncomputable section
namespace BohrProduct
open Set Topology Filter
open scoped Classical

variable {ι : Type} {G : ι → Type} [∀ i, Group (G i)]
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K]

def Small (x : ∀ i, G i) : Prop := ∃ S : Finset ι, ∀ i ∉ S, x i = 1

/-- Triviality on the quotient by the direct sum, in homomorphism form. -/
def ReducedTrivial (G : ι → Type) [∀ i, Group (G i)] (K : Type*) [Group K] : Prop :=
  ∀ f : (∀ i, G i) →* K, (∀ x, Small x → f x = 1) → ∀ x, f x = 1

def mask (S : Set ι) : (∀ i, G i) →* (∀ i, G i) := MonoidHom.mk'
  (fun x i => if i ∈ S then x i else 1) (by
    intro x y
    funext i
    by_cases h : i ∈ S <;> simp [h])

theorem mask_apply (S : Set ι) (x : ∀ i, G i) (i : ι) :
    mask S x i = if i ∈ S then x i else 1 := rfl

/-- If each coordinate is eventually omitted, the masked images tend to
the identity. The key step is that any ultralimit is itself a homomorphism. -/
theorem pointwise_mask (ht : ReducedTrivial G K) (f : (∀ i, G i) →* K)
    {A : Type} (l : Filter A) (B : A → Set ι)
    (hB : ∀ i, ∀ᶠ j in l, i ∉ B j) (x : ∀ i, G i) :
    Tendsto (fun j => f (mask (B j) x)) l (𝓝 1) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  let L (y : ∀ i, G i) := (Ultrafilter.map (fun j => f (mask (B j) y)) u).lim
  have conv (y : ∀ i, G i) :
      Tendsto (fun j => f (mask (B j) y)) u.toFilter (𝓝 (L y)) := by
    rw [Tendsto,← Ultrafilter.coe_map]
    exact Ultrafilter.le_nhds_lim _
  have mul (y z : ∀ i, G i) : L (y*z) = L y * L z := by
    apply tendsto_nhds_unique (conv _)
    simpa only [map_mul] using (conv y).mul (conv z)
  let F := MonoidHom.mk' L mul
  have kill : ∀ y, Small y → F y = 1 := by
    rintro y ⟨S,hS⟩
    have hh : ∀ᶠ j in l, ∀ i ∈ S, i ∉ B j := by
      exact (eventually_all_finset S).mpr fun i _ => hB i
    apply tendsto_nhds_unique (conv y)
    apply tendsto_const_nhds.congr'
    filter_upwards [hh.filter_mono hu] with j hj
    have he : mask (B j) y = 1 := by
      funext i
      by_cases hi : i ∈ S
      · simp [mask_apply,hj i hi]
      · simp [mask_apply,hS i hi]
    simp [he]
  have hx : L x = 1 := ht F kill x
  rw [← hx]
  exact conv x

theorem finite_approx (ht : ReducedTrivial G K) (f : (∀ i, G i) →* K)
    (x : ∀ i, G i) :
    Tendsto (fun S : Finset ι => f (mask (S : Set ι) x)) atTop (𝓝 (f x)) := by
  have h := pointwise_mask ht f atTop (fun S : Finset ι => (S : Set ι)ᶜ)
    (fun i => (eventually_ge_atTop ({i} : Finset ι)).mono fun S hS =>
      not_not.mpr (hS (Finset.mem_singleton_self i))) x
  have he (S : Finset ι) : mask (S : Set ι) x = x * (mask (S : Set ι)ᶜ x)⁻¹ := by
    funext i
    by_cases hi : i ∈ S <;> simp [mask_apply,hi]
  simp_rw [he,map_mul,map_inv]
  simpa using (tendsto_const_nhds (x := f x) (f := (atTop : Filter (Finset ι)))).mul h.inv

/-- A disjoint family of bad finite blocks would give a single input
whose restrictions contradict pointwise convergence. -/
private theorem uniform_blocks (ht : ReducedTrivial G K) (f : (∀ i, G i) →* K)
    (U : Set K) (hu : U ∈ 𝓝 1) :
    ∃ S : Finset ι, ∀ B : Finset ι, (∀ i ∈ B, i ∉ S) →
      ∀ x : (∀ i, G i), f (mask (B : Set ι) x) ∈ U := by
  by_contra hn
  push_neg at hn
  choose B hB y hy using hn
  let S : ℕ → Finset ι := Nat.rec ∅ (fun _ s => s ∪ B s)
  have ss (n : ℕ) : S (n+1) = S n ∪ B (S n) := rfl
  have hs : Monotone S := monotone_nat_of_le_succ (by
    intro n
    rw [ss]
    exact Finset.subset_union_left)
  have uniq (i : ι) (n m : ℕ) (hin : i ∈ B (S n)) (him : i ∈ B (S m)) : n = m := by
    rcases lt_trichotomy n m with h|h|h
    · exact (hB _ _ him (hs (Nat.succ_le_of_lt h)
        (show i ∈ S (n+1) by rw [ss]; exact Finset.mem_union.mpr (Or.inr hin)))).elim
    · exact h
    · exact (hB _ _ hin (hs (Nat.succ_le_of_lt h)
        (show i ∈ S (m+1) by rw [ss]; exact Finset.mem_union.mpr (Or.inr him)))).elim
  have ev (i : ι) : ∀ᶠ n in atTop, i ∉ (B (S n) : Set ι) := by
    by_cases he : ∃ n, i ∈ B (S n)
    · obtain ⟨n,hin⟩ := he
      exact (eventually_gt_atTop n).mono fun m hm him => hm.ne (uniq i n m hin him)
    · exact Eventually.of_forall fun m hm => he ⟨m,hm⟩
  let x (i : ι) := if h : ∃ n, i ∈ B (S n) then y (S h.choose) i else 1
  obtain ⟨n,hn⟩ := ((pointwise_mask ht f atTop (fun n => (B (S n) : Set ι)) ev x).eventually
    (show ∀ᶠ t in 𝓝 (1 : K), t ∈ U from hu)).exists
  have he : mask (↑(B (S n)) : Set ι) x = mask (↑(B (S n)) : Set ι) (y (S n)) := by
    funext i
    by_cases hi : i ∈ B (S n)
    · have h : ∃ j, i ∈ B (S j) := ⟨n,hi⟩
      simp only [mask_apply,Finset.mem_coe,if_pos hi,x,dif_pos h,uniq i _ n h.choose_spec hi]
    · simp [mask_apply,hi]
  exact hy (S n) (he ▸ hn)

variable [∀ i, TopologicalSpace (G i)] [∀ i, DiscreteTopology (G i)]

/-- A target-by-target criterion. The factors need only be discrete. -/
theorem reduced_iff_continuous :
    ReducedTrivial G K ↔ ∀ f : (∀ i, G i) →* K, Continuous f := by
  constructor
  · intro ht f
    apply continuous_of_continuousAt_one f
    rw [ContinuousAt,map_one]
    intro U hu
    obtain ⟨V,hv,hc,hVU⟩ := exists_mem_nhds_isClosed_subset hu
    obtain ⟨S,hS⟩ := uniform_blocks ht f V hv
    let W := (S : Set ι).pi (fun i => ({1} : Set (G i)))
    have hw : IsOpen W := isOpen_set_pi S.finite_toSet fun _ _ => isOpen_discrete _
    have h1 : (1 : ∀ i, G i) ∈ W := fun _ _ => rfl
    apply mem_of_superset (hw.mem_nhds h1)
    intro x hx
    apply hVU
    apply hc.mem_of_tendsto (finite_approx ht f x)
    refine Eventually.of_forall fun B => ?_
    have he : mask (B : Set ι) x = mask (↑(B \ S) : Set ι) x := by
      funext i
      by_cases hi : i ∈ S
      · have ho : x i = 1 := hx i hi
        simp [mask_apply,ho]
      · simp [mask_apply,hi]
    rw [he]
    exact hS (B \ S) (fun _ hi => (Finset.mem_sdiff.mp hi).2) x
  · intro h f hf x
    have ht : Tendsto (fun S : Finset ι => mask (S : Set ι) x) atTop (𝓝 x) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with S hS
      have hi := hS (Finset.mem_singleton_self i)
      simp [mask_apply,hi]
    apply tendsto_nhds_unique ((h f).continuousAt.tendsto.comp ht)
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun S =>
      (hf (mask (S : Set ι) x) ⟨S,fun i hi => by simp [mask_apply,hi]⟩).symm

/-- An infinite list of epimorphisms onto one nontrivial finite group
produces a discontinuous abstract homomorphism on the product. -/
theorem repeated_quotient [Infinite ι] [Nontrivial K] [Finite K]
    (p : ∀ i, G i →* K) (hp : ∀ i, Function.Surjective (p i)) :
    ∃ f : (∀ i, G i) →* K, ¬ Continuous f := by
  by_contra hn
  push_neg at hn
  have ht := reduced_iff_continuous.mpr hn
  let u := hyperfilter ι
  let L (x : ∀ i, G i) := (Ultrafilter.map (fun i => p i (x i)) u).lim
  have conv (x : ∀ i, G i) : Tendsto (fun i => p i (x i)) u.toFilter (𝓝 (L x)) := by
    rw [Tendsto,← Ultrafilter.coe_map]
    exact Ultrafilter.le_nhds_lim _
  let f : (∀ i, G i) →* K := MonoidHom.mk' L (by
    intro x y
    apply tendsto_nhds_unique (conv _)
    simpa only [Pi.mul_apply,map_mul] using (conv x).mul (conv y))
  have kill : ∀ x, Small x → f x = 1 := by
    rintro x ⟨S,hS⟩
    apply tendsto_nhds_unique (conv x)
    apply tendsto_const_nhds.congr'
    have hh : ∀ᶠ i in u.toFilter, i ∉ S :=
      hyperfilter_le_cofinite S.finite_toSet.compl_mem_cofinite
    filter_upwards [hh] with i hi
    simp [hS i hi]
  obtain ⟨b,hb⟩ := exists_ne (1 : K)
  choose x hx using fun i => hp i b
  have he : f x = b :=
    tendsto_nhds_unique (conv x)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hx i).symm))
  exact hb (he.symm.trans (ht f kill x))

#print axioms reduced_iff_continuous
#print axioms repeated_quotient
end BohrProduct
