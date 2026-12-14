import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Algebra.Group.Pi.Lemmas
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


/- An isomorphism of compact groups need not respect the original
compactification map. Count finite-target homomorphisms to recover continuity. -/
open Function

def Active (G : ι → Type) [∀ i, Group (G i)] (H : Type) [Group H] :=
  {i : ι // ∃ (p : G i →* H) (a : G i), p a ≠ 1}

variable {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
abbrev CHom (G : ι → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (H : Type) [Group H] [TopologicalSpace H] :=
  {f : (∀ i, G i) →* H // Continuous f}

def atCoord (f : CHom G H) (i : Active G H) (x : G i.val) : H :=
  f.val (Pi.mulSingle i.val x)

omit [∀ i, DiscreteTopology (G i)] [Finite H] in
/-- Restrictions to active single factors determine a continuous map. -/
theorem coords_injective : Injective (atCoord (G := G) (H := H)) := by
  intro f g e
  have eq (i : ι) (x : G i) : f.val (Pi.mulSingle i x) = g.val (Pi.mulSingle i x) := by
    by_cases h : ∃ (p : G i →* H) (a : G i), p a ≠ 1
    · exact congrFun (congrFun e ⟨i,h⟩) x
    · push_neg at h
      exact (h (f.val.comp (MonoidHom.mulSingle G i)) x).trans
        (h (g.val.comp (MonoidHom.mulSingle G i)) x).symm
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  have hm (S : Finset ι) : f.val (mask (S : Set ι) x) = g.val (mask (S : Set ι) x) := by
    induction S using Finset.induction_on with
    | empty =>
      have he : mask ((∅ : Finset ι) : Set ι) x = 1 := by ext; simp [mask_apply]
      rw [he,map_one,map_one]
    | @insert i S hi ih =>
      have hi' : mask (↑(insert i S) : Set ι) x = Pi.mulSingle i (x i) * mask (S : Set ι) x := by
        funext k
        by_cases h : k = i
        · subst k; simp [mask_apply,hi]
        · simp [mask_apply,h]
      rw [hi',map_mul,map_mul,eq,ih]
  have ht : Tendsto (fun S : Finset ι => mask (S : Set ι) x) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with S hS
    have hi := hS (Finset.mem_singleton_self i)
    simp [mask_apply,hi]
  apply tendsto_nhds_unique ((f.property.tendsto x).comp ht)
  exact ((g.property.tendsto x).comp ht).congr' (Eventually.of_forall fun S => (hm S).symm)

omit [∀ i, DiscreteTopology (G i)] [Finite H] in
/-- Only finitely many restrictions of a continuous map can be nontrivial. -/
theorem coords_finite (f : CHom G H) :
    ∃ S : Finset (Active G H), ∀ i ∉ S, ∀ x, atCoord f i x = 1 := by
  by_contra hn
  push_neg at hn
  have bad : {i : Active G H | ∃ x, atCoord f i x ≠ 1}.Infinite := by
    intro h
    obtain ⟨i,hi,x,hx⟩ := hn h.toFinset
    exact hi (h.mem_toFinset.mpr ⟨x,hx⟩)
  let a (i : Active G H) : G i.val :=
    if h : ∃ x, atCoord f i x ≠ 1 then h.choose else 1
  have ht : Tendsto (fun i : Active G H => Pi.mulSingle (M := G) i.val (a i))
      cofinite (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro k
    apply tendsto_const_nhds.congr'
    have hne : ∀ᶠ i : Active G H in cofinite, k ≠ i.val := by
      rw [eventually_cofinite]
      apply Set.Subsingleton.finite
      intro i hi j hj
      exact Subtype.ext ((not_not.mp hi).symm.trans (not_not.mp hj))
    filter_upwards [hne] with i hi
    simp [hi]
  have ev : ∀ᶠ i in cofinite, atCoord f i (a i) = 1 := by
    have tt := (f.property.tendsto 1).comp ht
    rw [map_one,nhds_discrete] at tt
    exact tendsto_pure.mp tt
  apply bad
  refine (eventually_cofinite.mp ev).subset ?_
  intro i hi
  change ∃ x, atCoord f i x ≠ 1 at hi
  change atCoord f i (a i) ≠ 1
  simpa only [a,dif_pos hi] using hi.choose_spec

open Cardinal in
theorem pair_codes (A : Type) [Infinite A] : Nonempty ((Finset A × Finset A) ≃ A) := by
  apply Cardinal.eq.mp
  rw [mk_prod,lift_id,mk_finset_of_infinite,mul_eq_self (aleph0_le_mk A)]

variable [∀ i, Finite (G i)]

omit [∀ i, DiscreteTopology (G i)] in
/-- Record the support and a natural number specifying the finite table. -/
theorem continuous_codes [Infinite (Active G H)] :
    ∃ e : CHom G H → Active G H, Injective e := by
  let J := Active G H
  choose S hs using (coords_finite (G := G) (H := H))
  choose code hc using fun T : Finset J =>
    Countable.exists_injective_nat ((i : T) → G i.val.val → H)
  let w (f : CHom G H) := code (S f) (fun i => atCoord f i.val)
  obtain ⟨enc⟩ := pair_codes (Active G H)
  let k := Infinite.natEmbedding (Active G H)
  refine ⟨fun f => enc (S f,{k (w f)}),?_⟩
  intro f g h
  have hp := enc.injective h
  have he : S f = S g := congrArg Prod.fst hp
  have hw : w f = w g := k.injective (Finset.singleton_inj.mp (congrArg Prod.snd hp))
  have aux (T U : Finset J) (e : T = U)
      (hw' : code T (fun i => atCoord f i.val) = code U (fun i => atCoord g i.val))
      (i : J) (hi : i ∈ T) : atCoord f i = atCoord g i := by
    subst U
    exact congrFun (hc T hw') ⟨i,hi⟩
  apply coords_injective
  funext i x
  by_cases hi : i ∈ S f
  · exact congrFun (aux _ _ he hw i hi) x
  · rw [hs f i hi x,hs g i (he ▸ hi) x]

/- Encode every subset of the active indices as a distinct abstract
homomorphism. Finite membership patterns are read along one ultrafilter. -/
omit [∀ i, TopologicalSpace (G i)] [∀ i, DiscreteTopology (G i)] [∀ i, Finite (G i)] in
theorem abstract_codes [Infinite (Active G H)] :
    ∃ c : Set (Active G H) → ((∀ i, G i) →* H), Injective c := by
  let J := Active G H
  choose p y hy using fun i : Active G H => i.property
  obtain ⟨enc⟩ := pair_codes (Active G H)
  let u := Ultrafilter.of (atTop : Filter (Finset J))
  let read (A : Set J) (S : Finset J) := enc (S,S.filter (· ∈ A))
  let v (A : Set J) (x : ∀ i, G i) (S : Finset J) := p (read A S) (x (read A S).val)
  let L (A : Set J) (x : ∀ i, G i) := (Ultrafilter.map (v A x) u).lim
  have conv (A : Set J) (x : ∀ i, G i) :
      Tendsto (v A x) u.toFilter (𝓝 (L A x)) := by
    rw [Tendsto,← Ultrafilter.coe_map]
    exact Ultrafilter.le_nhds_lim _
  let c (A : Set J) : (∀ i, G i) →* H := MonoidHom.mk' (L A) (by
    intro x z
    apply tendsto_nhds_unique (conv A _)
    simpa only [v,Pi.mul_apply,map_mul] using (conv A x).mul (conv A z))
  refine ⟨c,?_⟩
  let probe (j : J) (i : ι) : G i :=
    if h : ∃ (q : G i →* H) (a : G i), q a ≠ 1 then
      if j ∈ (enc.symm ⟨i,h⟩).2 then y ⟨i,h⟩ else 1
    else 1
  have test (A : Set J) (j : J) : c A (probe j) ≠ 1 ↔ j ∈ A := by
    have hu : ∀ᶠ S in u.toFilter, j ∈ S :=
      ((eventually_ge_atTop ({j} : Finset J)).mono
        (fun _ hs => hs (Finset.mem_singleton_self j))).filter_mono (Ultrafilter.of_le _)
    have he := conv A (probe j)
    rw [nhds_discrete,tendsto_pure] at he
    obtain ⟨S,hS,h⟩ := (hu.and he).exists
    change L A (probe j) ≠ 1 ↔ _
    rw [← h]
    have hr : probe j (read A S).val =
        if j ∈ A then y (read A S) else 1 := by
      simp only [probe,dif_pos (read A S).property,Subtype.coe_eta,read,
        Equiv.symm_apply_apply,Finset.mem_filter,hS,true_and]
      rfl
    change p (read A S) (probe j (read A S).val) ≠ 1 ↔ _
    rw [hr]
    by_cases hj : j ∈ A
    · simp [hj,hy]
    · simp [hj]
  intro A B eq
  ext j
  rw [← test,← test,eq]

/- Every homomorphism to a finite group is continuous if precomposition
with a single endomorphism maps continuous homomorphisms onto all of them. -/
omit [∀ i, DiscreteTopology (G i)] in
theorem finite_target (j : (∀ i, G i) →* (∀ i, G i))
    (h : ∀ f : (∀ i, G i) →* H, ∃ g : CHom G H, g.val.comp j = f) :
    ∀ f : (∀ i, G i) →* H, Continuous f := by
  choose lift hl using h
  have inj : Injective lift := fun f g e => by rw [← hl f,← hl g,e]
  rcases finite_or_infinite (Active G H) with hf | hi
  · haveI : Finite (CHom G H) := Finite.of_injective atCoord coords_injective
    haveI : Finite ((∀ i, G i) →* H) := Finite.of_injective lift inj
    have hs := Finite.surjective_of_injective (Subtype.val_injective.comp inj)
    intro f
    obtain ⟨g,hg⟩ := hs f
    change (lift g).val = f at hg
    exact hg ▸ (lift g).property
  · obtain ⟨d,hd⟩ := continuous_codes (G := G) (H := H)
    obtain ⟨c,hc⟩ := abstract_codes (G := G) (H := H)
    exact (Function.cantor_injective _ (hd.comp (inj.comp hc))).elim

/-- The defining universal property of a Bohr compactification of a
discrete group. Density guarantees uniqueness of the continuous extension. -/
def IsBohr {A B : Type} [Group A] [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [CompactSpace B] [T2Space B] (b : A →* B) : Prop :=
  DenseRange b ∧ ∀ (T : Type) [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [CompactSpace T] [T2Space T], ∀ f : A →* T, ∃ g : B →* T, Continuous g ∧ g.comp b = f

/-- The test involves only homomorphisms out of the product that kill
its finite-support subgroup. -/
def QuotientTest (G : ι → Type) [∀ i, Group (G i)] : Prop :=
  ∀ (T : Type) [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [CompactSpace T] [T2Space T], ReducedTrivial G T

variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [CompactSpace B] [T2Space B]

/-- Question 12, margin 976. The isomorphism on the left need not be
compatible with the compactification map. -/
theorem question12 (b : (∀ i, G i) →* B) (hb : IsBohr b) :
    (∃ e : B ≃* (∀ i, G i), Continuous e ∧ Continuous e.symm) ↔ QuotientTest G := by
  constructor
  · rintro ⟨e,_,he⟩
    let j := e.toMonoidHom.comp b
    have hc : Continuous j := by
      apply continuous_pi
      intro i
      suffices hh : ∀ f : (∀ k, G k) →* G i, Continuous f from
        hh ((Pi.evalMonoidHom G i).comp j)
      apply finite_target j
      intro f
      obtain ⟨g,hg,hgf⟩ := hb.2 (G i) f
      refine ⟨⟨g.comp e.symm.toMonoidHom,hg.comp he⟩,?_⟩
      change (g.comp e.symm.toMonoidHom).comp (e.toMonoidHom.comp b) = f
      ext x
      simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
      exact DFunLike.congr_fun hgf x
    have hbc : Continuous b := by
      have hh : e.symm ∘ j = b := funext fun x => e.symm_apply_apply (b x)
      rw [← hh]
      exact he.comp hc
    intro T _ _ _ _ _
    apply reduced_iff_continuous.mpr
    intro f
    obtain ⟨g,hg,hgf⟩ := hb.2 T f
    rw [← hgf]
    exact hg.comp hbc
  · intro test
    have hbc : Continuous b := reduced_iff_continuous.mp (test B) b
    obtain ⟨r,hr,hrb⟩ := hb.2 (∀ i, G i) (MonoidHom.id _)
    have hleft (x : ∀ i, G i) : r (b x) = x := DFunLike.congr_fun hrb x
    have hright : b ∘ r = id := by
      apply hb.1.equalizer (hbc.comp hr) continuous_id
      funext x
      exact congrArg b (hleft x)
    exact ⟨⟨⟨r,b,congrFun hright,hleft⟩,map_mul r⟩,hr,hbc⟩

/-- A formulation without any chosen compactification. When the test
holds, the identity itself has the required universal property. -/
theorem exists_bohr_map_iff :
    (∃ j : (∀ i, G i) →* (∀ i, G i), IsBohr j) ↔ QuotientTest G := by
  constructor
  · rintro ⟨j,hj⟩
    exact (question12 j hj).mp ⟨MulEquiv.refl _,continuous_id,continuous_id⟩
  · intro test
    refine ⟨MonoidHom.id _,denseRange_id,?_⟩
    intro T _ _ _ _ _ f
    exact ⟨f,reduced_iff_continuous.mp (test T) f,rfl⟩

/-- A necessary condition on the factors. For each fixed finite target,
only finitely many factors have a nontrivial homomorphism to it. -/
theorem finite_active (test : QuotientTest G) (H : Type) [Group H] [Finite H] :
    Finite (Active G H) := by
  letI : TopologicalSpace H := ⊥
  letI : DiscreteTopology H := ⟨rfl⟩
  by_contra hn
  haveI := not_finite_iff_infinite.mp hn
  obtain ⟨d,hd⟩ := continuous_codes (G := G) (H := H)
  obtain ⟨c,hc⟩ := abstract_codes (G := G) (H := H)
  let lift (f : (∀ i, G i) →* H) : CHom G H :=
    ⟨f,reduced_iff_continuous.mp (test H) f⟩
  have hl : Injective lift := fun _ _ he => congrArg Subtype.val he
  exact Function.cantor_injective _ (hd.comp (hl.comp hc))

#print axioms finite_active
#print axioms exists_bohr_map_iff
#print axioms reduced_iff_continuous
#print axioms repeated_quotient
#print axioms continuous_codes
#print axioms abstract_codes
#print axioms finite_target
#print axioms question12
end BohrProduct
