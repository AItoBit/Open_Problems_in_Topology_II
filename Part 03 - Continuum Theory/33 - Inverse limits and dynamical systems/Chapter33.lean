import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Ingram, Chapter 33. Tent heights, two-branch inverse limits and the shift. -/
namespace Ingram
open Set Topology TopologicalSpace

abbrev I := Icc (0 : ℝ) 1

/-- The parameter s in Chapter 33 is the height, half the absolute slope. -/
def tent (s : I) (x : I) : I :=
  ⟨2 * s.val * min x.val (1 - x.val), by
    have hs := s.property
    have hx := x.property
    have h : min x.val (1 - x.val) ≤ 1 / 2 := by
      rcases le_total x.val (1 - x.val) with he|he
      · rw [min_eq_left he]
        linarith
      · rw [min_eq_right he]
        linarith
    have hp : 0 ≤ 2 * s.val := mul_nonneg (by norm_num) hs.1
    exact ⟨mul_nonneg hp (le_min hx.1 (sub_nonneg.mpr hx.2)),
      (mul_le_mul_of_nonneg_left h hp).trans (by linarith [hs.2])⟩⟩

theorem tent_continuous (s : I) : Continuous (tent s) :=
  (continuous_const.mul (continuous_subtype_val.min
    (continuous_const.sub continuous_subtype_val))).subtype_mk _

variable {X : Type}

def invLim (f : ℕ → X → X) : Set (ℕ → X) := {u | ∀ n, u n = f n (u (n+1))}

def tentLimit (s : I) := invLim (fun _ => tent s)

theorem low_tent (s : I) (hs : 2 * s.val < 1) :
    tentLimit s = {fun _ => (⟨0, le_rfl, zero_le_one⟩ : I)} := by
  ext u
  constructor
  · intro hu
    let a (n : ℕ) := (u n).val
    let M := sSup (range a)
    have hbound : BddAbove (range a) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (u n).property.2
    have hle (n : ℕ) : a n ≤ M := le_csSup hbound (mem_range_self n)
    have h : M ≤ 2 * s.val * M := by
      apply csSup_le (range_nonempty a)
      rintro _ ⟨n, rfl⟩
      dsimp only [a]
      rw [hu n]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hle (n+1)))
        (mul_nonneg (by norm_num) s.property.1)
    have hm : M ≤ 0 := by
      by_contra! hpos
      exact (not_lt_of_ge h) ((mul_lt_mul_of_pos_right hs hpos).trans_eq (one_mul M))
    apply mem_singleton_iff.mpr
    funext n
    exact Subtype.ext (le_antisymm ((hle n).trans hm) (u n).property.1)
  · rintro rfl n
    apply Subtype.ext
    simp [tent]

/-- Problem 4 as printed, including positive heights below one half. -/
theorem problem4 : ∃ s t : I, 0 < s.val ∧ 0 < t.val ∧ s ≠ t ∧
    Continuous (tent s) ∧ Continuous (tent t) ∧ Nonempty (tentLimit s ≃ₜ tentLimit t) := by
  let s : I := ⟨1/4, by constructor <;> norm_num⟩
  let t : I := ⟨1/8, by constructor <;> norm_num⟩
  refine ⟨s, t, by norm_num [s], by norm_num [t], ?_, tent_continuous s, tent_continuous t,
    ⟨Homeomorph.setCongr ((low_tent s (by norm_num [s])).trans
      (low_tent t (by norm_num [t])).symm)⟩⟩
  intro h
  have he := congrArg Subtype.val h
  norm_num [s, t] at he

/-- Impose a finite number of inverse-limit equations by updating right to left. -/
def impose (f : ℕ → X → X) : ℕ → (ℕ → X) → (ℕ → X)
  | 0, u => u
  | n+1, u => impose f n (Function.update u n (f n (u (n+1))))

theorem tail_unchanged (f : ℕ → X → X) (n i : ℕ) (u : ℕ → X) (h : n ≤ i) :
    impose f n u i = u i := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [impose, ih _ (Nat.le_of_succ_le h), Function.update_of_ne (Nat.ne_of_gt h)]

theorem imposed (f : ℕ → X → X) (n : ℕ) (u : ℕ → X) (i : ℕ) (hi : i < n) :
    impose f n u i = f i (impose f n u (i+1)) := by
  induction n generalizing u with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · rw [impose, tail_unchanged _ _ _ _ le_rfl, Function.update_self,
        tail_unchanged _ _ _ _ (Nat.le_succ i), Function.update_of_ne (Nat.succ_ne_self i)]
    · exact ih _ hl

theorem fixed (f : ℕ → X → X) (n : ℕ) (u : ℕ → X) (hu : ∀ i < n, u i = f i (u (i+1))) :
    impose f n u = u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [impose, ← hu n (Nat.lt_succ_self n), Function.update_eq_self]
    exact ih fun i h => hu i (Nat.lt_succ_of_lt h)

variable [TopologicalSpace X]

theorem continuous_impose (f : ℕ → X → X) (hc : ∀ n, Continuous (f n)) (n : ℕ) :
    Continuous (impose f n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    exact ih.comp ((continuous_id (X := ℕ → X)).update n
      ((hc n).comp (continuous_apply (A := fun _ : ℕ => X) (n+1))))

theorem nested [CompactSpace X] [T2Space X] (K : ℕ → Set X)
    (hdec : ∀ n, K (n+1) ⊆ K n) (hcl : ∀ n, IsClosed (K n))
    (hc : ∀ n, IsConnected (K n)) : IsConnected (⋂ n, K n) := by
  have hnon := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hdec (fun n => (hc n).nonempty) (hcl 0).isCompact hcl
  refine ⟨hnon, isPreconnected_iff_subset_of_disjoint_closed.mpr ?_⟩
  intro A B ha hb hs hd
  have ht := isClosed_iInter hcl
  have hdis : Disjoint ((⋂ n, K n) ∩ A) ((⋂ n, K n) ∩ B) := by
    apply disjoint_left.mpr
    intro x hxa hxb
    have h : x ∈ (⋂ n, K n) ∩ (A ∩ B) := ⟨hxa.1, hxa.2, hxb.2⟩
    rw [hd] at h
    exact h
  obtain ⟨U,V,hu,hv,hau,hbv,huv⟩ := normal_separation (ht.inter ha) (ht.inter hb) hdis
  have hsub : (⋂ n, K n) ⊆ U ∪ V := fun x hx =>
    (hs hx).imp (fun h => hau ⟨hx,h⟩) (fun h => hbv ⟨hx,h⟩)
  have he : ∃ n, K n ⊆ U ∪ V := by
    by_contra h
    push_neg at h
    let T (n : ℕ) := K n \ (U ∪ V)
    have hn (n : ℕ) : (T n).Nonempty := by
      obtain ⟨x,hx,hx'⟩ := not_subset.mp (h n)
      exact ⟨x,hx,hx'⟩
    have ht (n : ℕ) : IsClosed (T n) := (hcl n).sdiff (hu.union hv)
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      T (fun n _ h => ⟨hdec n h.1, h.2⟩) hn (ht 0).isCompact ht
    exact (mem_iInter.mp hx 0).2 (hsub (mem_iInter.mpr fun n => (mem_iInter.mp hx n).1))
  obtain ⟨n, hn⟩ := he
  rcases (hc n).isPreconnected.subset_or_subset hu hv huv hn with h | h
  · exact Or.inl fun x hx => (hs hx).resolve_right fun hxb =>
      disjoint_left.mp huv (h (mem_iInter.mp hx n)) (hbv ⟨hx,hxb⟩)
  · exact Or.inr fun x hx => (hs hx).resolve_left fun hxa =>
      disjoint_left.mp huv (hau ⟨hx,hxa⟩) (h (mem_iInter.mp hx n))

theorem invLim_continuum [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (f : ℕ → X → X) (hc : ∀ n, Continuous (f n)) :
    IsCompact (invLim f) ∧ IsConnected (invLim f) := by
  let K (n : ℕ) := range (impose f n)
  have he (n : ℕ) (u : ℕ → X) : u ∈ K n ↔ ∀ i < n, u i = f i (u (i+1)) := by
    constructor
    · rintro ⟨v,rfl⟩
      exact imposed f n v
    · exact fun h => ⟨u, fixed f n u h⟩
  have hc' (n : ℕ) : IsClosed (K n) := (isCompact_range (continuous_impose f hc n)).isClosed
  have hd (n : ℕ) : K (n+1) ⊆ K n := fun u hu =>
    (he n u).mpr fun i hi => (he _ u).mp hu i (Nat.lt_succ_of_lt hi)
  have hlim : invLim f = ⋂ n, K n := by
    ext u
    exact ⟨fun h => mem_iInter.mpr fun n => (he n u).mpr (fun i _ => h i),
      fun h n => (he (n+1) u).mp (mem_iInter.mp h _) n (Nat.lt_succ_self n)⟩
  rw [hlim]
  exact ⟨(isClosed_iInter hc').isCompact,
    nested K hd hc' (fun n => isConnected_range (continuous_impose f hc n))⟩

/-- Two continuous branches, with or without coincidences. -/
def two (f : Bool → X → X) : Set (ℕ → X) :=
  {u | ∀ n, ∃ b, u n = f b (u (n+1))}

def piece (f : Bool → X → X) (b : ℕ → Bool) := invLim (fun n => f (b n))

omit [TopologicalSpace X] in
theorem decomposition (f : Bool → X → X) :
    two f = ⋃ b, piece f b := by
  ext u
  constructor
  · intro hu
    choose b hb using (show ∀ n, ∃ b, u n = f b (u (n+1)) from hu)
    exact mem_iUnion.mpr ⟨b, hb⟩
  · intro hu
    obtain ⟨b,hb⟩ := mem_iUnion.mp hu
    exact fun n => ⟨b n, hb n⟩

theorem two_compact [CompactSpace X] [T2Space X] (f : Bool → X → X)
    (hc : ∀ i, Continuous (f i)) : IsCompact (two f) := by
  let E (n : ℕ) (b : Bool) := {u : ℕ → X | u n = f b (u (n+1))}
  have h : two f = ⋂ n, ⋃ b, E n b := by
    ext u
    simp [two, E]
  rw [h]
  exact (isClosed_iInter fun n => isClosed_iUnion_of_finite fun b =>
    isClosed_eq (continuous_apply (A := fun _ : ℕ => X) n) ((hc b).comp
      (continuous_apply (A := fun _ : ℕ => X) (n+1)))).isCompact

omit [TopologicalSpace X] in
theorem branches_disjoint (f : Bool → X → X) (hne : ∀ x, f false x ≠ f true x)
    (a b : ℕ → Bool) (hab : a ≠ b) : Disjoint (piece f a) (piece f b) := by
  apply disjoint_left.mpr
  intro u hua hub
  apply hab
  funext n
  have h : f (a n) (u (n+1)) = f (b n) (u (n+1)) := (hua n).symm.trans (hub n)
  cases ha : a n <;> cases hb : b n <;> try rfl
  all_goals rw [ha, hb] at h
  · exact (hne _ h).elim
  · exact (hne _ h.symm).elim

/-- Problem 12. The pieces are precisely the components for pointwise
distinct branches. With coincidences the compact connected cover persists. -/
theorem piece_component [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (f : Bool → X → X) (hc : ∀ i, Continuous (f i))
    (hne : ∀ x, f false x ≠ f true x) (b : ℕ → Bool) {u : ℕ → X} (hu : u ∈ piece f b) :
    connectedComponentIn (two f) u = piece f b := by
  have hsub : piece f b ⊆ two f := fun _ h n => ⟨b n, h n⟩
  have hconn := (invLim_continuum (fun n => f (b n)) (fun n => hc (b n))).2
  refine Subset.antisymm ?_ (hconn.isPreconnected.subset_connectedComponentIn hu hsub)
  intro v hv n
  let E (a : Bool) := {w : ℕ → X | w n = f a (w (n+1))}
  have he (a : Bool) : IsClosed (E a) :=
    isClosed_eq (continuous_apply (A := fun _ : ℕ => X) n) ((hc a).comp
      (continuous_apply (A := fun _ : ℕ => X) (n+1)))
  have hdis : Disjoint (E false) (E true) := disjoint_left.mpr fun w hf ht =>
    hne _ ((show w n = f false (w (n+1)) from hf).symm.trans ht)
  let C := connectedComponentIn (two f) u
  have hcu : u ∈ C := mem_connectedComponentIn (hsub hu)
  have hcov : C ⊆ E false ∪ E true := by
    intro w hw
    obtain ⟨a, ha⟩ := connectedComponentIn_subset (two f) u hw n
    cases a
    · exact Or.inl ha
    · exact Or.inr ha
  have hsep : C ∩ (E false ∩ E true) = ∅ := by
    rw [disjoint_iff_inter_eq_empty.mp hdis, inter_empty]
  have hub : u ∈ E (b n) := hu n
  change v ∈ E (b n)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
    _ _ (he false) (he true) hcov hsep with hf|ht
  · cases hbn : b n
    · exact hf hv
    · rw [hbn] at hub
      exact (disjoint_left.mp hdis (hf hcu) hub).elim
  · cases hbn : b n
    · rw [hbn] at hub
      exact (disjoint_left.mp hdis hub (ht hcu)).elim
    · exact ht hv

theorem problem12 (f : Bool → I → I) (hc : ∀ i, Continuous (f i)) :
    IsCompact (two f) ∧ two f = ⋃ b, piece f b ∧
    (∀ b, IsCompact (piece f b) ∧ IsConnected (piece f b)) ∧
    ((∀ x, f false x ≠ f true x) →
      (∀ a b, a ≠ b → Disjoint (piece f a) (piece f b)) ∧
      ∀ b, ∀ u ∈ piece f b, connectedComponentIn (two f) u = piece f b) := by
  haveI : ConnectedSpace I := isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
  exact ⟨two_compact f hc, decomposition f,
    fun b => invLim_continuum _ (fun n => hc (b n)),
    fun h => ⟨branches_disjoint f h, fun b _ hu => piece_component f hc h b hu⟩⟩

#print axioms problem4
#print axioms invLim_continuum
#print axioms problem12

/-! Literal conventions on p. 299. The text defines "nowhere dense" by
empty interior alone and compares with every *other* closed invariant set.
The following predicates deliberately keep those conventions visible. -/

def omegaSet (F : X → X) (x : X) :=
  ⋂ n : ℕ, closure {y | ∃ m ≥ n, F^[m] x = y}

def basin (F : X → X) (A : Set X) := {x | omegaSet F x ⊆ A}

def invariant (F : X → X) (A : Set X) := IsClosed A ∧ F '' A = A

def smallPrinted (S : Set X) : Prop :=
  ∃ D : ℕ → Set X, (∀ n, interior (D n) = ∅) ∧ S = ⋃ n, D n

def printedAttractor (F : X → X) (A : Set X) : Prop :=
  invariant F A ∧ (∃ R ⊆ basin F A, smallPrinted Rᶜ) ∧
    ∀ B, invariant F B → B ≠ A → smallPrinted (basin F A ∩ basin F B)

theorem all_small [PreconnectedSpace X] [T1Space X] [Nontrivial X] [SeparableSpace X]
    (S : Set X) : smallPrinted S := by
  obtain ⟨u, hu⟩ := exists_dense_seq X
  have hs (x : X) : interior ({x} : Set X) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    have hxy : y = x := mem_singleton_iff.mp (interior_subset hy)
    subst y
    have he : interior ({x} : Set X) = {x} :=
      Subset.antisymm interior_subset (singleton_subset_iff.mpr hy)
    have ho : IsOpen ({x} : Set X) := he ▸ isOpen_interior
    exact singleton_ne_univ x ((show IsClopen ({x} : Set X) from ⟨isClosed_singleton, ho⟩).eq_univ
      (singleton_nonempty x))
  let D : ℕ → Set X
    | 0 => S \ range u
    | n+1 => S ∩ {u n}
  refine ⟨D, ?_, ?_⟩
  · intro n
    apply subset_empty_iff.mp
    cases n with
    | zero =>
      have he := Dense.interior_compl (s := range u) hu
      exact (interior_mono (show D 0 ⊆ (range u)ᶜ from fun _ h => h.2)).trans he.subset
    | succ n =>
      exact (interior_mono (show D (n+1) ⊆ {u n} from inter_subset_right)).trans (hs _).subset
  · ext x
    constructor
    · intro hx
      by_cases h : x ∈ range u
      · obtain ⟨n,rfl⟩ := h
        exact mem_iUnion.mpr ⟨n+1,hx,rfl⟩
      · exact mem_iUnion.mpr ⟨0,hx,h⟩
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      cases n <;> exact hn.1

theorem printed_iff [ConnectedSpace X] [T1Space X] [SeparableSpace X]
    (F : X → X) (A : Set X) :
    printedAttractor F A ↔ invariant F A ∧ (Nontrivial X ∨ A = univ) := by
  rcases subsingleton_or_nontrivial X with hs | hn
  · have hsmall (S : Set X) : smallPrinted S ↔ S = ∅ := by
      constructor
      · rintro ⟨D,hd,rfl⟩
        have h (n : ℕ) : D n = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x hx
          have he : D n = univ := eq_univ_of_forall fun y => (hs.elim x y) ▸ hx
          have hc := hd n
          rw [he, interior_univ] at hc
          exact univ_nonempty.ne_empty hc
        simp [h]
      · rintro rfl
        exact ⟨fun _ => ∅, by simp⟩
    constructor
    · rintro ⟨hi, ⟨R,hr,hr'⟩, -⟩
      refine ⟨hi, Or.inr (eq_univ_of_forall fun x => ?_)⟩
      have hxr : x ∈ R := by
        by_contra h
        exact (nonempty_of_mem (show x ∈ Rᶜ from h)).ne_empty ((hsmall _).mp hr')
      apply hr hxr
      exact mem_iInter.mpr fun n => subset_closure ⟨n,le_rfl,hs.elim _ _⟩
    · rintro ⟨hi, h | rfl⟩
      · exact (not_nontrivial_iff_subsingleton.mpr hs h).elim
      refine ⟨hi, ⟨univ, fun x _ => subset_univ _, (hsmall _).mpr compl_univ⟩, ?_⟩
      intro B _ hb
      apply (hsmall _).mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      exact hb (eq_univ_of_forall fun y => (hs.elim x y) ▸
        (show x ∈ B from hx.2 (mem_iInter.mpr fun n => subset_closure ⟨n,le_rfl,hs.elim _ _⟩)))
  · exact ⟨fun ha => ⟨ha.1, Or.inl hn⟩, fun h =>
      ⟨h.1, ⟨∅, empty_subset _, all_small _⟩, fun _ _ _ => all_small _⟩⟩

abbrev paths (f : X → X) := ↥(invLim (fun _ => f))
def shift (f : X → X) (u : paths f) : paths f :=
  ⟨fun n => u.val (n+1), fun n => u.property (n+1)⟩

omit [TopologicalSpace X] in
theorem shift_surjective (f : X → X) : Function.Surjective (shift f) := by
  intro u
  let v : ℕ → X
    | 0 => f (u.val 0)
    | n+1 => u.val n
  have hv : v ∈ invLim (fun _ => f) := by
    rintro (_|n)
    · rfl
    · exact u.property n
  exact ⟨⟨v,hv⟩, rfl⟩

/-- Under the printed definition, a proper attractor exists precisely in
the nondegenerate interval inverse limit. A singleton fixed point suffices. -/
theorem problem18_printed (f : I → I) (hc : Continuous f) :
    (∃ A : Set (paths f), A.Nonempty ∧ A ≠ univ ∧ printedAttractor (shift f) A) ↔
      Nontrivial (paths f) := by
  haveI : ConnectedSpace I := isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
  haveI : ConnectedSpace (paths f) :=
    isConnected_iff_connectedSpace.mp (invLim_continuum (fun _ => f) (fun _ => hc)).2
  constructor
  · rintro ⟨A, -, hne, h⟩
    exact ((printed_iff _ _).mp h).2.resolve_right hne
  · intro hn
    let a : I := ⟨0,le_rfl,zero_le_one⟩
    let b : I := ⟨1,zero_le_one,le_rfl⟩
    obtain ⟨x,hx⟩ := intermediate_value_univ₂ (a := a) (b := b) continuous_id hc
      (f a).property.1 (f b).property.2
    let u : paths f := ⟨fun _ => x, fun _ => hx⟩
    refine ⟨{u}, singleton_nonempty _, singleton_ne_univ _, (printed_iff _ _).mpr ?_⟩
    exact ⟨⟨isClosed_singleton, by rw [image_singleton]; rfl⟩, Or.inl hn⟩

/-- Specialize N to the predicate that a set has measure zero.
The chapter compares a candidate even with the whole invariant space. -/
def measuredAttractor (F : X → X) (N : Set X → Prop) (A : Set X) : Prop :=
  invariant F A ∧ ¬ N (basin F A) ∧
    ∀ B, invariant F B → B ≠ A → N (basin F A ∩ basin F B)

theorem measured_iff {F : X → X} (hs : Function.Surjective F) (N : Set X → Prop) (A : Set X) :
    measuredAttractor F N A ↔
      A = univ ∧ ¬ N univ ∧ ∀ B, invariant F B → B ≠ univ → N (basin F B) := by
  have he : basin F univ = univ := eq_univ_of_forall fun _ => subset_univ _
  have hi : invariant F univ := ⟨isClosed_univ, image_univ_of_surjective hs⟩
  constructor
  · rintro ⟨_, hn, h⟩
    have ha : A = univ := by
      by_contra hne
      have hb := h univ hi (Ne.symm hne)
      rw [he, inter_univ] at hb
      exact hn hb
    subst A
    rw [he] at hn h
    exact ⟨rfl, hn, fun B hb hne => by simpa using h B hb hne⟩
  · rintro ⟨rfl, hn, h⟩
    exact ⟨hi, by rwa [he], fun B hb hne => by simpa [he] using h B hb hne⟩

theorem problem21_printed (f : X → X) (N : Set (paths f) → Prop) (A : Set (paths f)) :
    measuredAttractor (shift f) N A ↔ A = univ ∧ ¬ N univ ∧
      ∀ B, invariant (shift f) B → B ≠ univ → N (basin (shift f) B) :=
  measured_iff (shift_surjective f) N A

#print axioms printed_iff
#print axioms problem18_printed
#print axioms problem21_printed
end Ingram
