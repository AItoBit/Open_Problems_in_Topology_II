import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.Set.Finite.Lattice

/-! Chapter 24. Clopen traces, strong Q-sequences, and the stick obstruction. -/
noncomputable section
namespace Katowice
open Set Filter Cardinal Topology
abbrev Rest (α : Type) := {u : Ultrafilter α // u ∉ range (pure : α → Ultrafilter α)}
variable {α ι : Type}

private theorem pure_open {S : Set (Ultrafilter α)} (h : S ⊆ range (pure : α → (Ultrafilter α))) :
    IsOpen S := by
  apply isOpen_iff_forall_mem_open.mpr
  intro u hu
  obtain ⟨n,rfl⟩ := h hu
  refine ⟨_, ?_, ultrafilter_isOpen_basic {n}, Ultrafilter.mem_pure.mpr rfl⟩
  intro v hv
  obtain ⟨x,hx,hvx⟩ := Ultrafilter.eq_pure_of_finite_mem (finite_singleton n) hv
  rw [mem_singleton_iff] at hx
  rwa [hvx,hx]

instance (α : Type) : CompactSpace (Rest α) :=
  isCompact_iff_compactSpace.mp
    (pure_open (Subset.rfl : range (pure : α → (Ultrafilter α)) ⊆ _)).isClosed_compl.isCompact

theorem free_large (u : (Rest α)) {s : Set α} (h : s ∈ u.val) : s.Infinite := by
  intro hs
  obtain ⟨x,_,he⟩ := Ultrafilter.eq_pure_of_finite_mem hs h
  exact u.property ⟨x,he.symm⟩

theorem free_on {S : Set α} (h : S.Infinite) : ∃ u : (Rest α), S ∈ u.val := by
  letI : Infinite S := h.to_subtype
  let u := Ultrafilter.map (Subtype.val : S → α) (hyperfilter S)
  have hu : u ∉ range (pure : α → (Ultrafilter α)) := by
    rintro ⟨n,he⟩
    have hh : {n} ∈ u := he ▸ Ultrafilter.mem_pure.mpr rfl
    have hn : (Subtype.val : S → α) ⁻¹' {n} ∈ hyperfilter S :=
      Ultrafilter.mem_map.mp hh
    have fin := (finite_singleton n).preimage
      (Subtype.val_injective.injOn (s := (Subtype.val : S → α) ⁻¹' {n}))
    exact (Ultrafilter.compl_mem_iff_notMem.mp
      (hyperfilter_le_cofinite fin.compl_mem_cofinite : _ ∈ hyperfilter S)) hn
  refine ⟨⟨u,hu⟩,Ultrafilter.mem_map.mpr ?_⟩
  exact mem_of_superset univ_mem fun x _ => x.property

def basic (A : Set α) := {u : Rest α | A ∈ u.val}

theorem clopen_basic (A : Set α) : IsClopen (basic A) :=
  ⟨(ultrafilter_isClosed_basic A).preimage continuous_subtype_val,
   (ultrafilter_isOpen_basic A).preimage continuous_subtype_val⟩

theorem has_basic {U : Set (Rest α)} (ho : IsOpen U) {x : Rest α} (hx : x ∈ U) :
    ∃ B, x ∈ basic B ∧ basic B ⊆ U := by
  obtain ⟨O,hO,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨_,⟨B,rfl⟩,hb,hsub⟩ :=
    ultrafilterBasis_is_basis.exists_subset_of_mem_open (show x.val ∈ O from hx) hO
  exact ⟨B,hb,fun y hy => hsub hy⟩

theorem basic_inter (A B : Set α) : basic (A ∩ B) = basic A ∩ basic B := by
  ext x
  exact inter_mem_iff (f := x.val.toFilter)

theorem basic_union (A B : Set α) : basic (A ∪ B) = basic A ∪ basic B := by
  ext x
  exact Ultrafilter.union_mem_iff (f := x.val)

theorem basic_empty : basic (∅ : Set α) = ∅ := by
  ext x
  exact iff_of_false (fun h => free_large x (s := ∅) h finite_empty) id

theorem basic_finite_union (F : Set (Set α)) (hf : F.Finite) :
    basic (⋃₀ F) = ⋃ A ∈ F, basic A := by
  induction F, hf using Set.Finite.induction_on with
  | empty => simp [basic_empty]
  | insert _ _ ih => rw [sUnion_insert,basic_union,ih,biUnion_insert]

theorem represent {U : Set (Rest α)} (h : IsClopen U) : ∃ A, basic A = U := by
  let F := {A : Set α | basic A ⊆ U}
  have cover : U ⊆ ⋃ A ∈ F, basic A := by
    intro x hx
    obtain ⟨A,hA,hAU⟩ := has_basic h.isOpen hx
    exact mem_iUnion₂.mpr ⟨A,hAU,hA⟩
  obtain ⟨G,hG,hg,hcover⟩ := h.isClosed.isCompact.elim_finite_subcover_image
    (fun A _ => (clopen_basic A).isOpen) cover
  exact ⟨⋃₀ G, by rw [basic_finite_union G hg]
                  exact Subset.antisymm (iUnion₂_subset fun A hA => hG hA) hcover⟩

theorem basic_subset_iff {A B : Set α} : basic A ⊆ basic B ↔ (A \ B).Finite := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨u,hu⟩ := free_on hn
    have ha : A ∈ u.val := mem_of_superset hu diff_subset
    have hb : Bᶜ ∈ u.val := mem_of_superset hu (fun _ hx => hx.2)
    exact Ultrafilter.compl_mem_iff_notMem.mp hb (h ha)
  · intro hf u hu
    change B ∈ u.val
    by_contra hn
    exact free_large u (s := A \ B) (inter_mem hu
      (Ultrafilter.compl_mem_iff_notMem.mpr hn)) hf

theorem finite_of_basic_empty {A : Set α} (h : basic A = ∅) : A.Finite := by
  by_contra hn
  obtain ⟨u,hu⟩ := free_on hn
  exact (show u ∈ basic A from hu) |> (fun x => by rw [h] at x; exact x)

def StrongQ (A : ι → Set ℕ) : Prop :=
  (∀ i, (A i).Infinite) ∧ (∀ i j, i ≠ j → (A i ∩ A j).Finite) ∧
  ∀ f : ι → Set ℕ, ∃ g : Set ℕ, ∀ i,
    ((A i ∩ g) \ f i).Finite ∧ ((A i ∩ f i) \ g).Finite

/-- Nyikos's Theorem 3.2, for arbitrarily many infinite fibers. -/
theorem strongQ_of_homeomorph (h : Rest ℕ ≃ₜ Rest α)
    (p : α → ι) (hp : ∀ i, {x | p x = i}.Infinite) :
    ∃ A : ι → Set ℕ, StrongQ A := by
  let R (i : ι) := {x | p x = i}
  choose A hA using fun i => represent ((clopen_basic (R i)).preimage h.continuous)
  refine ⟨A,?_,?_,?_⟩
  · intro i
    obtain ⟨u,hu⟩ := free_on (hp i)
    apply free_large (h.symm u)
    change h.symm u ∈ basic (A i)
    rw [hA,mem_preimage,h.apply_symm_apply]
    exact hu
  · intro i j hij
    apply finite_of_basic_empty
    rw [basic_inter,hA,hA,← preimage_inter,← basic_inter]
    have he : R i ∩ R j = ∅ := eq_empty_of_forall_notMem
      fun x hx => hij (hx.1.symm.trans hx.2)
    rw [he,basic_empty,preimage_empty]
  · intro f
    choose B hB using fun i => represent ((clopen_basic (f i)).preimage h.symm.continuous)
    let T := {x | x ∈ B (p x)}
    obtain ⟨g,hg⟩ := represent ((clopen_basic T).preimage h.continuous)
    refine ⟨g,fun i => ?_⟩
    have he : R i ∩ T = R i ∩ B i := by
      ext x
      change p x = i ∧ x ∈ B (p x) ↔ p x = i ∧ x ∈ B i
      by_cases hx : p x = i <;> simp [hx]
    have eq : basic (A i ∩ g) = basic (A i ∩ f i) := by
      rw [basic_inter,hA,hg,← preimage_inter,← basic_inter,he,basic_inter,hB,
        preimage_inter,preimage_preimage,basic_inter,hA]
      simp
    constructor
    · apply basic_subset_iff.mp
      rw [eq,basic_inter]
      exact inter_subset_right
    · apply basic_subset_iff.mp
      rw [← eq,basic_inter]
      exact inter_subset_right

theorem omega_strongQ (h : Rest ℕ ≃ₜ Rest ι) (hi : #ι = ℵ₁) :
    ∃ A : ι → Set ℕ, StrongQ A := by
  have he : #ι = #(ι × ℕ) := by
    rw [mk_prod,lift_id,lift_id,mk_nat,hi,
      mul_eq_left aleph0_lt_aleph_one.le aleph0_lt_aleph_one.le aleph0_ne_zero]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  refine strongQ_of_homeomorph h (fun x => (e x).1) (fun i => ?_)
  let b (n : ℕ) := e.symm (i,n)
  have hb : Function.Injective b := by
    intro m n hm
    exact (Prod.mk.inj (e.symm.injective hm)).2
  apply (infinite_range_of_injective hb).mono
  rintro _ ⟨n,rfl⟩
  simp [b]

theorem StrongQ.power_bound {A : ι → Set ℕ} (h : StrongQ A) : 2 ^ #ι ≤ 𝔠 := by
  classical
  let f (s : Set ι) (i : ι) : Set ℕ := {n | i ∈ s}
  choose g hg using fun s => h.2.2 (f s)
  have decode (s : Set ι) (i : ι) : i ∈ s ↔ (A i ∩ g s).Infinite := by
    constructor
    · intro hi hf
      apply h.1 i
      apply (hf.union (hg s i).2).subset
      intro n hn
      by_cases hg' : n ∈ g s
      · exact Or.inl ⟨hn,hg'⟩
      · exact Or.inr ⟨⟨hn,hi⟩,hg'⟩
    · intro hi
      by_contra hn
      exact hi ((hg s i).1.subset (fun _ hx => ⟨hx,hn⟩))
  have inj : Function.Injective g := by
    intro s t e
    ext i
    rw [decode s i,decode t i,e]
  rw [← mk_set,← mk_set_nat]
  exact mk_le_of_injective inj

theorem omega_not_CH (h : Rest ℕ ≃ₜ Rest ι) (hi : #ι = ℵ₁) : (ℵ₁ : Cardinal.{0}) < 𝔠 := by
  obtain ⟨A,hA⟩ := omega_strongQ h hi
  rw [← hi]
  exact lt_of_lt_of_le (cantor _) hA.power_bound

theorem omega_power (h : Rest ℕ ≃ₜ Rest ι) (hi : #ι = ℵ₁) :
    (2 : Cardinal.{0}) ^ ℵ₁ = 𝔠 := by
  obtain ⟨A,hA⟩ := omega_strongQ h hi
  refine le_antisymm (by rw [← hi]; exact hA.power_bound) ?_
  rw [← two_power_aleph0]
  exact power_le_power_left two_ne_zero aleph0_lt_aleph_one.le

/-- Problem 5. The continuum must have cofinality strictly above aleph one. -/
theorem omega_cofinality (h : Rest ℕ ≃ₜ Rest ι) (hi : #ι = ℵ₁) :
    (ℵ₁ : Cardinal.{0}) < (𝔠 : Cardinal.{0}).ord.cof := by
  rw [← omega_power h hi]
  exact lt_cof_power aleph0_lt_aleph_one.le one_lt_two

/-- On a set of size aleph one, uniform means avoiding every countable set. -/
def Large (u : Rest ι) : Prop := ∀ S ∈ u.val, ¬S.Countable

def PPoint (u : Rest ι) : Prop :=
  ∀ O : ℕ → Set (Rest ι), (∀ n, IsOpen (O n)) → (∀ n, u ∈ O n) →
    ∃ V, IsOpen V ∧ u ∈ V ∧ ∀ n, V ⊆ O n

/-- On any base of size at most continuum, P-points of the full
remainder must concentrate on a countable set. -/
theorem large_not_PPoint (h : #ι ≤ 𝔠) (u : Rest ι) (hu : Large u) : ¬PPoint u := by
  rw [← mk_set_nat] at h
  obtain ⟨e⟩ := h
  let B (n : ℕ) := {i | n ∈ e i}
  have dec (n : ℕ) : ∃ S ∈ u.val, S = B n ∨ S = (B n)ᶜ := by
    rcases u.val.mem_or_compl_mem (B n) with ht|ht
    · exact ⟨B n,ht,Or.inl rfl⟩
    · exact ⟨(B n)ᶜ,ht,Or.inr rfl⟩
  choose S hm hd using dec
  intro hp
  obtain ⟨V,hV,hv,hsub⟩ := hp (fun n => basic (S n))
    (fun n => (clopen_basic _).isOpen) hm
  obtain ⟨A,ha,hA⟩ := has_basic hV hv
  have hf (n : ℕ) : (A \ S n).Finite := basic_subset_iff.mp (hA.trans (hsub n))
  have ss : (⋂ n, S n).Subsingleton := by
    intro i hi j hj
    apply e.injective
    ext n
    have xi := mem_iInter.mp hi n
    have xj := mem_iInter.mp hj n
    rcases hd n with ht|ht <;> rw [ht] at xi xj
    · exact iff_of_true xi xj
    · exact iff_of_false xi xj
  apply hu A ha
  apply (ss.countable.union (countable_iUnion (fun n => (hf n).countable))).mono
  intro i hi
  by_cases hh : ∀ n, i ∈ S n
  · exact Or.inl (mem_iInter.mpr hh)
  · obtain ⟨n,hn⟩ := not_forall.mp hh
    exact Or.inr (mem_iUnion.mpr ⟨n,hi,hn⟩)

/-- The clopen family in Problem 9 rules out even a stick family of
arbitrary infinite members. The argument does not require Omega. -/
theorem clopens_refute_stick {κ : Type} (hk : #ι < #κ)
    (C : κ → Set (Rest ι)) (hc : ∀ i, IsClopen (C i))
    (hd : ∀ i j, i ≠ j → C i ∩ C j = ∅)
    (hu : ∀ i, ∃ u ∈ C i, Large u)
    (L : ι → Set ι) (hl : ∀ i, (L i).Infinite) :
    ¬∀ S : Set ι, ¬S.Countable → ∃ j, L j ⊆ S := by
  intro hs
  choose F hF using fun i => represent (hc i)
  have hf (i : κ) : ¬(F i).Countable := by
    obtain ⟨u,hU,hL⟩ := hu i
    rw [← hF i] at hU
    exact hL _ hU
  choose b hb using fun i => hs _ (hf i)
  have inj : Function.Injective b := by
    intro i j e
    by_contra hn
    have fin : (F i ∩ F j).Finite := by
      apply finite_of_basic_empty
      rw [basic_inter,hF,hF,hd i j hn]
    exact hl (b i) (fin.subset (subset_inter (hb i) (by rw [e]; exact hb j)))
  exact (not_le_of_gt hk) (mk_le_of_injective inj)

#print axioms omega_strongQ
#print axioms omega_not_CH
#print axioms omega_cofinality
#print axioms large_not_PPoint
#print axioms clopens_refute_stick

/- Problem 4 has two readings. The following argument concerns only the
literal exclusion of a total one-to-one function in the printed definition.
The inverse shift is trivial in the more usual cofinite-bijection convention. -/
private def liftMap (f : ℕ → ℕ) (hf : ∀ i, (f ⁻¹' {i}).Finite)
    (u : Rest ℕ) : Rest ℕ := by
  refine ⟨Ultrafilter.map f u.val,?_⟩
  rintro ⟨n,he⟩
  have hh : {n} ∈ Ultrafilter.map f u.val := he ▸ Ultrafilter.mem_pure.mpr rfl
  exact free_large u (Ultrafilter.mem_map.mp hh) (hf n)

private theorem lift_continuous (f : ℕ → ℕ) (hf : ∀ i, (f ⁻¹' {i}).Finite) :
    Continuous (liftMap f hf) := by
  have h : Continuous (fun u : Rest ℕ => Ultrafilter.map f u.val) := by
    apply ultrafilterBasis_is_basis.continuous_iff.mpr
    rintro _ ⟨A,rfl⟩
    exact (clopen_basic (f ⁻¹' A)).isOpen
  exact h.subtype_mk _

private theorem pred_fin (n : ℕ) : (Nat.pred ⁻¹' {n}).Finite := by
  apply ((finite_singleton 0).union (finite_singleton (n+1))).subset
  intro x hx
  change x.pred = n at hx
  change x = 0 ∨ x = n + 1
  cases x with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr (congrArg Nat.succ hx)

private theorem succ_fin (n : ℕ) : (Nat.succ ⁻¹' {n}).Finite :=
  (finite_singleton n).preimage Nat.succ_injective.injOn

def leftShift : Rest ℕ ≃ₜ Rest ℕ where
  toFun := liftMap Nat.pred pred_fin
  invFun := liftMap Nat.succ succ_fin
  left_inv := by
    intro u
    apply Subtype.ext
    change Ultrafilter.map Nat.succ (Ultrafilter.map Nat.pred u.val) = u.val
    rw [Ultrafilter.map_map]
    apply Ultrafilter.coe_injective
    rw [Ultrafilter.coe_map]
    refine (Filter.map_congr (m₂ := id) ?_).trans Filter.map_id
    have cp : {0}ᶜ ∈ u.val := Ultrafilter.compl_mem_iff_notMem.mpr
      fun ht => free_large u ht (finite_singleton 0)
    exact mem_of_superset cp fun n hn => Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hn)
  right_inv := by
    intro u
    apply Subtype.ext
    change Ultrafilter.map Nat.pred (Ultrafilter.map Nat.succ u.val) = u.val
    rw [Ultrafilter.map_map]
    exact Ultrafilter.map_id _
  continuous_toFun := lift_continuous _ _
  continuous_invFun := lift_continuous _ _

private theorem missing_orbit (f : ℕ → ℕ) (hf : Function.Injective f)
    (a : ℕ) (ha : ∀ x, f x ≠ a) :
    ∃ u : Rest ℕ, Ultrafilter.map f u.val ≠ u.val := by
  let b (n : ℕ) := f^[n] a
  have bs (n : ℕ) : b (n+1) = f (b n) := Function.iterate_succ_apply' _ _ _
  have hb : Function.Injective b := by
    intro m n e
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => rfl
      | succ n => rw [bs] at e; exact (ha _ e.symm).elim
    | succ m ih =>
      rw [bs] at e
      cases n with
      | zero => exact (ha _ e).elim
      | succ n => rw [bs] at e; exact congrArg Nat.succ (ih (hf e))
  let S := range (fun n => b (2*n))
  have hs : S.Infinite := infinite_range_of_injective (fun m n h => by
    have := hb h
    omega)
  obtain ⟨u,hu⟩ := free_on hs
  refine ⟨u,fun e => ?_⟩
  have hh : f ⁻¹' S ∈ u.val := Ultrafilter.mem_map.mp (by rw [e]; exact hu)
  obtain ⟨_,⟨m,rfl⟩,n,hn⟩ := Filter.nonempty_of_mem (inter_mem hu hh)
  change b (2*n) = f (b (2*m)) at hn
  rw [← bs] at hn
  have := hb hn
  omega

theorem problem4_total : ∃ H : Rest ℕ ≃ₜ Rest ℕ, ¬∃ g : ℕ → ℕ,
    Function.Injective g ∧ ∀ u : Rest ℕ, Ultrafilter.map g u.val = (H u).val := by
  refine ⟨leftShift,?_⟩
  rintro ⟨g,hg,he⟩
  obtain ⟨u,hu⟩ := missing_orbit (g ∘ Nat.succ) (hg.comp Nat.succ_injective)
    (g 0) (fun n h => Nat.succ_ne_zero n (hg h))
  apply hu
  rw [← Ultrafilter.map_map]
  exact (he (leftShift.symm u)).trans (congrArg Subtype.val (leftShift.apply_symm_apply u))

#print axioms problem4_total
end Katowice
