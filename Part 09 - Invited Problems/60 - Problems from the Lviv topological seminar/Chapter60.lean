import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Set.Finite.Lattice

/-! Chapter 60, Questions 1.3 and 1.4. Covers, products and ordinal bounds. -/
noncomputable section
namespace Lviv
open Set
open scoped Classical
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- Every layer is uniformly bounded and separated at the requested scale.
The positive gap is common to all distinct members of the layer. -/
def Layer (r : ℕ) (F : Set (Set X)) : Prop :=
  (∃ M : ℝ, ∀ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M) ∧
  ∃ d : ℝ, (r : ℝ) < d ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B →
    ∀ x ∈ A, ∀ y ∈ B, d ≤ dist x y

def rectangles (F : Set (Set X)) (G : Set (Set Y)) : Set (Set (X × Y)) :=
  {C | ∃ A ∈ F, ∃ B ∈ G, A ×ˢ B = C}

theorem layer_prod {r s : ℕ} {F : Set (Set X)} {G : Set (Set Y)}
    (hf : Layer r F) (hg : Layer s G) (h : s ≤ r) :
    Layer s (rectangles F G) := by
  obtain ⟨⟨M,hm⟩,d,hd,hs⟩ := hf
  obtain ⟨⟨N,hn⟩,e,he,ht⟩ := hg
  constructor
  · refine ⟨max M N,?_⟩
    rintro _ ⟨A,ha,B,hb,rfl⟩ x hx y hy
    rw [Prod.dist_eq]
    exact max_le_max (hm _ ha _ hx.1 _ hy.1) (hn _ hb _ hx.2 _ hy.2)
  · refine ⟨min d e,lt_min (lt_of_le_of_lt (Nat.cast_le.mpr h) hd) he,?_⟩
    rintro _ ⟨A,ha,B,hb,rfl⟩ _ ⟨C,hc,D,hD,rfl⟩ hne x hx y hy
    rw [Prod.dist_eq]
    by_cases hAC : A = C
    · have hBD : B ≠ D := fun heq => hne (by rw [hAC,heq])
      exact (min_le_right _ _).trans ((ht B hb D hD hBD _ hx.2 _ hy.2).trans (le_max_right _ _))
    · exact (min_le_left _ _).trans ((hs A ha C hc hAC _ hx.1 _ hy.1).trans (le_max_left _ _))

omit [MetricSpace X] [MetricSpace Y] in
theorem rect_union (F : Set (Set X)) (G : Set (Set Y)) :
    ⋃₀ rectangles F G = (⋃₀ F) ×ˢ (⋃₀ G) := by
  ext x
  constructor
  · rintro ⟨_,⟨A,ha,B,hb,rfl⟩,hx⟩
    exact ⟨⟨A,ha,hx.1⟩,⟨B,hb,hx.2⟩⟩
  · rintro ⟨⟨A,ha,hx⟩,⟨B,hb,hy⟩⟩
    exact ⟨_,⟨A,ha,B,hb,rfl⟩,hx,hy⟩

/-- Finite indices need not be consecutive, as gaps may carry empty layers. -/
def APC (X : Type*) [MetricSpace X] : Prop :=
  ∀ r : ℕ → ℕ, ∃ (I : Finset ℕ) (F : ℕ → Set (Set X)),
    (∀ i ∈ I, Layer (r i) (F i)) ∧ ∀ x : X, ∃ i ∈ I, x ∈ ⋃₀ F i

theorem question13 (hx : APC X) (hy : APC Y) : APC (X × Y) := by
  intro r
  choose J G hG hY using fun i => hy (fun j => r (Nat.pair i j))
  let s (i : ℕ) := (J i).sup (fun j => r (Nat.pair i j))
  obtain ⟨I,F,hF,hX⟩ := hx s
  refine ⟨I.biUnion (fun i => (J i).image (Nat.pair i)),
    fun n => rectangles (F (Nat.unpair n).1) (G (Nat.unpair n).1 (Nat.unpair n).2),?_,?_⟩
  · intro n hn
    obtain ⟨i,hi,hmem⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hmem
    simp only [Nat.unpair_pair]
    exact layer_prod (hF i hi) (hG i j hj)
      (Finset.le_sup (f := fun j => r (Nat.pair i j)) hj)
  · intro x
    obtain ⟨i,hi,ha⟩ := hX x.1
    obtain ⟨j,hj,hb⟩ := hY i x.2
    exact ⟨Nat.pair i j,Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ hj⟩,
      by simp only [Nat.unpair_pair,rect_union]; exact ⟨ha,hb⟩⟩

/-- Histories are written newest first. -/
inductive Layers (X : Type*) [MetricSpace X] : List ℕ → Set X → Prop where
  | nil : Layers X [] ∅
  | cons {r rs A F} (h : Layer r F) (t : Layers X rs A) :
      Layers X (r :: rs) ((⋃₀ F) ∪ A)

theorem prepend {rs : List ℕ} {A : Set X} (h : Layers X rs A) (ts : List ℕ) :
    Layers X (ts ++ rs) A := by
  induction ts with
  | nil => exact h
  | cons r ts ih =>
    have he : Layer r (∅ : Set (Set X)) :=
      ⟨⟨0,fun _ ha => ha.elim⟩,r+1,lt_add_one _,fun _ ha => ha.elim⟩
    simpa using Layers.cons he ih

theorem join_block {m : ℕ} {F : Set (Set X)} (hF : Layer m F)
    {rs : List ℕ} {B : Set Y} (hb : Layers Y rs B) (hm : ∀ i ∈ rs, i ≤ m)
    {ts : List ℕ} {C : Set (X × Y)} (hc : Layers (X × Y) ts C) :
    Layers (X × Y) (rs ++ ts) (((⋃₀ F) ×ˢ B) ∪ C) := by
  induction hb with
  | nil => simpa
  | @cons r rs A G hG t ih =>
    have hh := Layers.cons (layer_prod hF hG (hm r (by simp)))
      (ih (fun i hi => hm i (by simp [hi])))
    rw [rect_union] at hh
    simpa only [List.cons_append,prod_union,union_assoc] using hh

def topScale : List ℕ → ℕ
  | [] => 0
  | r :: rs => max r (topScale rs)

theorem topScale_bound (rs : List ℕ) : ∀ i ∈ rs, i ≤ topScale rs := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro i hi
    rw [topScale]
    rcases List.mem_cons.mp hi with rfl|ht
    · exact le_max_left _ _
    · exact (ih i ht).trans (le_max_right _ _)

structure State where
  pending : List ℕ
  used : List ℕ
  levels : List ℕ

def step (Y : Type*) [MetricSpace Y] (s : State) (r : ℕ) : State :=
  let B := r :: s.pending
  if Layers Y B univ then ⟨[], B ++ s.used, topScale B :: s.levels⟩
  else ⟨B, s.used, s.levels⟩

def parse (Y : Type*) [MetricSpace Y] : List ℕ → State
  | [] => ⟨[],[],[]⟩
  | r :: rs => step Y (parse Y rs) r

theorem assembly (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] (rs : List ℕ) :
    (parse Y rs).pending ++ (parse Y rs).used = rs ∧
    ∀ A, Layers X (parse Y rs).levels A →
      Layers (X × Y) (parse Y rs).used (A ×ˢ univ) := by
  induction rs with
  | nil =>
    refine ⟨rfl,?_⟩
    intro A h
    change Layers X [] A at h
    cases h
    rw [empty_prod]
    exact Layers.nil
  | cons r rs ih =>
    rw [parse,step]
    split
    · rename_i h
      constructor
      · simp [ih.1]
      · intro A hA
        cases hA with
        | cons hF t =>
          rw [union_prod]
          exact join_block hF h (topScale_bound _) (ih.2 _ t)
    · exact ⟨by simp [ih.1],ih.2⟩

theorem parse_good {rs : List ℕ} (h : Layers X (parse Y rs).levels univ) :
    Layers (X × Y) rs univ := by
  obtain ⟨he,ha⟩ := assembly X Y rs
  have hh := prepend (ha _ h) (parse Y rs).pending
  rwa [he,univ_prod_univ] at hh

def RankBound (X : Type*) [MetricSpace X] (ξ : Ordinal.{0}) : Prop :=
  ∃ ρ : List ℕ → Ordinal.{0}, (∀ rs, ρ rs ≤ ξ) ∧
    ∀ rs r, ¬Layers X (r :: rs) univ → ρ (r :: rs) < ρ rs

/-- Lexicographic block rank for Question 1.4. -/
theorem question14 {α β : Ordinal.{0}} (hx : RankBound X α) (hy : RankBound Y β) :
    RankBound (X × Y) (Order.succ β * α + β) := by
  obtain ⟨p,hp,x⟩ := hx
  obtain ⟨q,hq,y⟩ := hy
  let d := Order.succ β
  have hd : 0 < d := lt_of_le_of_lt (zero_le _) (Order.lt_succ β)
  let score (s : State) := d * p s.levels + q s.pending
  refine ⟨fun rs => score (parse Y rs),?_,?_⟩
  · exact fun _ => add_le_add ((mul_le_mul_iff_right₀ hd).mpr (hp _)) (hq _)
  · intro rs r h
    have hn : ¬ Layers X (parse Y (r::rs)).levels univ := fun hg => h (parse_good hg)
    simp only [parse,step] at hn ⊢
    split
    · rename_i he
      rw [if_pos he] at hn
      have drop := x _ _ hn
      unfold score
      simp only
      calc
        _ < d * p (topScale (r :: (parse Y rs).pending) :: (parse Y rs).levels) + d :=
          add_lt_add_left (lt_of_le_of_lt (hq []) (Order.lt_succ β)) _
        _ = d * Order.succ (p (topScale (r :: (parse Y rs).pending) :: (parse Y rs).levels)) :=
          (Ordinal.mul_succ _ _).symm
        _ ≤ d * p (parse Y rs).levels :=
          (mul_le_mul_iff_right₀ hd).mpr (Order.succ_le_of_lt drop)
        _ ≤ _ := le_self_add
    · rename_i he
      exact add_lt_add_left (y _ _ he) _

/-! ## Property C in the increasing real scale convention -/

/-- Uniform boundedness and distance at least `r` between distinct members. -/
def DisjointLayer (r : ℝ) (F : Set (Set X)) : Prop :=
  (∃ M : ℝ, ∀ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M) ∧
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, r ≤ dist x y

theorem Layer.weaken {n : ℕ} {r : ℝ} {F : Set (Set X)} (h : Layer n F)
    (hr : r ≤ n) : DisjointLayer r F := by
  obtain ⟨hb,d,hd,hs⟩ := h
  exact ⟨hb, fun A ha B hb' ne x hx y hy =>
    (hr.trans hd.le).trans (hs A ha B hb' ne x hx y hy)⟩

theorem DisjointLayer.strengthen {n : ℕ} {r : ℝ} {F : Set (Set X)}
    (h : DisjointLayer r F) (hr : (n : ℝ) < r) : Layer n F :=
  ⟨h.1, r, hr, h.2⟩

theorem empty_disjointLayer (r : ℝ) : DisjointLayer r (∅ : Set (Set X)) :=
  ⟨⟨0,fun _ ha => ha.elim⟩,fun _ ha => ha.elim⟩

/-- A finite initial segment of the given increasing sequence suffices. -/
def AsymptoticPropertyC (X : Type*) [MetricSpace X] : Prop :=
  ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → StrictMono r →
    ∃ (m : ℕ) (F : ℕ → Set (Set X)),
      (∀ i < m, DisjointLayer (r i) (F i)) ∧ ∀ x : X, ∃ i < m, x ∈ ⋃₀ F i

theorem apc_iff : AsymptoticPropertyC X ↔ APC X := by
  constructor
  · intro h r
    let s : ℕ → ℕ := Nat.rec (r 0 + 1) (fun i a => max a (r (i+1)) + 1)
    have hs : ∀ i, r i < s i := by
      intro i
      cases i with
      | zero => exact Nat.lt_succ_self _
      | succ i => exact Nat.lt_succ_of_le (le_max_right _ _)
    have hmono : StrictMono s := strictMono_nat_of_lt_succ fun i =>
      Nat.lt_succ_of_le (le_max_left _ _)
    have hp : ∀ i, 0 < (Nat.cast (s i) : ℝ) :=
      fun i => Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (hs i))
    have hm : StrictMono (fun i => (Nat.cast (s i) : ℝ)) :=
      fun _ _ hij => Nat.cast_lt.mpr (hmono hij)
    obtain ⟨m,F,hF,hc⟩ := h _ hp hm
    refine ⟨Finset.range m,F,fun i hi =>
      (hF i (Finset.mem_range.mp hi)).strengthen (Nat.cast_lt.mpr (hs i)),?_⟩
    simpa only [Finset.mem_range] using hc
  · intro h r _ _
    choose s hs using fun i => exists_nat_gt (r i)
    obtain ⟨I,F,hF,hc⟩ := h s
    refine ⟨I.sup id + 1, fun i => if i ∈ I then F i else ∅,?_,?_⟩
    · intro i _
      simp only
      split
      · rename_i hi
        exact (hF _ hi).weaken (hs i).le
      · exact empty_disjointLayer _
    · intro x
      obtain ⟨i,hi,hx⟩ := hc x
      exact ⟨i,Nat.lt_succ_of_le (Finset.le_sup (f := id) hi),by simpa only [if_pos hi] using hx⟩

theorem question13_real (hx : AsymptoticPropertyC X) (hy : AsymptoticPropertyC Y) :
    AsymptoticPropertyC (X × Y) :=
  apc_iff.mpr (question13 (apc_iff.mp hx) (apc_iff.mp hy))

/-! ## Radul's finite-set ordinal and the list scores -/

/-- The label `n` stands for the positive integer radius `n+1`. -/
def Covers (X : Type*) [MetricSpace X] (s : Finset ℕ) : Prop :=
  ∃ F : ℕ → Set (Set X), (∀ n ∈ s, DisjointLayer (↑(n+1 : ℕ)) (F n)) ∧
    ∀ x : X, ∃ n ∈ s, x ∈ ⋃₀ F n

theorem Covers.mono {s t : Finset ℕ} (h : Covers X s) (hst : s ⊆ t) : Covers X t := by
  obtain ⟨F,hF,hc⟩ := h
  refine ⟨fun i => if i ∈ s then F i else ∅,?_,?_⟩
  · intro i _
    simp only
    split
    · exact hF i (by assumption)
    · exact empty_disjointLayer _
  · intro x
    obtain ⟨i,hi,hx⟩ := hc x
    exact ⟨i,hst hi,by simpa only [if_pos hi] using hx⟩

/-- Derivative on families of nonempty finite subsets. -/
def derivative (M : Set (Finset ℕ)) (n : ℕ) : Set (Finset ℕ) :=
  {t | t.Nonempty ∧ n ∉ t ∧ insert n t ∈ M}

/-- The recursive inequality Ord M ≤ ξ. The empty family has rank zero. -/
def OrdLE (M : Set (Finset ℕ)) (ξ : Ordinal.{0}) : Prop :=
  M = ∅ ∨ ∀ n : ℕ, ∃ η : Iio ξ, OrdLE (derivative M n) η.val
termination_by ξ
decreasing_by exact η.property

/-- Bad finite extensions disjoint from a given set. At ∅ this is A(X). -/
def badAfter (X : Type*) [MetricSpace X] (s : Finset ℕ) : Set (Finset ℕ) :=
  {t | t.Nonempty ∧ Disjoint s t ∧ ¬ Covers X (s ∪ t)}

def TrasdimLE (X : Type*) [MetricSpace X] (ξ : Ordinal.{0}) : Prop :=
  OrdLE (badAfter X ∅) ξ

theorem derivative_badAfter {s : Finset ℕ} {n : ℕ} (hn : n ∉ s) :
    derivative (badAfter X s) n = badAfter X (insert n s) := by
  ext t
  simp only [derivative, badAfter, mem_setOf_eq, Finset.disjoint_insert_left,
    Finset.disjoint_insert_right, Finset.insert_union, Finset.union_insert,
    Finset.insert_nonempty, hn, not_false_eq_true, true_and, and_assoc]

/-- For the hereditary bad family, the only steps requiring a decrease
are precisely the fresh labels whose addition still gives a bad set. -/
theorem ordLE_badAfter_iff {s : Finset ℕ} {ξ : Ordinal.{0}} :
    OrdLE (badAfter X s) ξ ↔ ∀ n ∉ s, ¬ Covers X (insert n s) →
      ∃ η < ξ, OrdLE (badAfter X (insert n s)) η := by
  rw [OrdLE.eq_def]
  constructor
  · intro h n hn hb
    rcases h with he | h
    · have hmem : ({n} : Finset ℕ) ∈ badAfter X s :=
        ⟨Finset.singleton_nonempty _, Finset.disjoint_singleton_right.mpr hn,
          by simpa using hb⟩
      rw [he] at hmem
      exact hmem.elim
    · obtain ⟨η,hη⟩ := h n
      rw [derivative_badAfter hn] at hη
      exact ⟨η.val,η.property,hη⟩
  · intro h
    by_cases he : badAfter X s = ∅
    · exact Or.inl he
    obtain ⟨t,⟨⟨k,hk⟩,hd,hb⟩⟩ := Set.nonempty_iff_ne_empty.mpr he
    have hk' : k ∉ s := fun hs => Finset.disjoint_left.mp hd hs hk
    have hkbad : ¬ Covers X (insert k s) := fun hc =>
      hb (hc.mono (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_right _ hk, Finset.subset_union_left⟩))
    obtain ⟨ζ,hζ,_⟩ := h k hk' hkbad
    right
    intro n
    by_cases hd' : derivative (badAfter X s) n = ∅
    · exact ⟨⟨ζ,hζ⟩,by rw [OrdLE.eq_def]; exact Or.inl hd'⟩
    obtain ⟨u,_,_,_,hdis,hbad⟩ := Set.nonempty_iff_ne_empty.mpr hd'
    have hn := (Finset.disjoint_insert_right.mp hdis).1
    have hnot : ¬ Covers X (insert n s) := by
      intro hc
      apply hbad
      rw [Finset.union_insert, ← Finset.insert_union]
      exact hc.mono Finset.subset_union_left
    obtain ⟨η,hη,hord⟩ := h n hn hnot
    rw [derivative_badAfter hn]
    exact ⟨⟨η,hη⟩,hord⟩

/-- Replace a new request by a fresh label with strictly larger radius. -/
def fresh (r : ℕ) (s : Finset ℕ) : ℕ := max r (s.sup id + 1)

theorem fresh_notMem (r : ℕ) (s : Finset ℕ) : fresh r s ∉ s := by
  intro h
  have hle : fresh r s ≤ s.sup id := Finset.le_sup (f := id) h
  exact Nat.not_succ_le_self _ ((le_max_right _ _).trans hle)

def enlarge : List ℕ → Finset ℕ
  | [] => ∅
  | r :: rs => insert (fresh r (enlarge rs)) (enlarge rs)

theorem enlarge_layers (rs : List ℕ) (F : ℕ → Set (Set X))
    (hf : ∀ i ∈ enlarge rs, DisjointLayer (↑(i+1 : ℕ)) (F i)) :
    ∃ A, Layers X rs A ∧ ∀ i ∈ enlarge rs, ⋃₀ F i ⊆ A := by
  induction rs with
  | nil => exact ⟨∅,Layers.nil,by simp [enlarge]⟩
  | cons r rs ih =>
    let k := fresh r (enlarge rs)
    rw [enlarge] at hf ⊢
    obtain ⟨A,hA,hsub⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hr : r < k + 1 := Nat.lt_succ_of_le (le_max_left _ _)
    have hF := (hf k (Finset.mem_insert_self _ _)).strengthen (Nat.cast_lt.mpr hr)
    refine ⟨_,Layers.cons hF hA,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact Set.subset_union_left
    · exact (hsub _ h).trans Set.subset_union_right

theorem enlarge_good {rs : List ℕ} (h : Covers X (enlarge rs)) : Layers X rs univ := by
  obtain ⟨F,hF,hc⟩ := h
  obtain ⟨A,hA,hsub⟩ := enlarge_layers rs F hF
  have he : A = univ := Set.eq_univ_of_forall fun x => by
    obtain ⟨i,hi,hx⟩ := hc x
    exact hsub i hi hx
  rwa [he] at hA

theorem TrasdimLE.rankBound {ξ : Ordinal.{0}} (h : TrasdimLE X ξ) : RankBound X ξ := by
  let R (rs : List ℕ) := {η : Ordinal.{0} | OrdLE (badAfter X (enlarge rs)) η}
  have hex : ∀ rs, ∃ η ∈ R rs, η ≤ ξ := by
    intro rs
    induction rs with
    | nil => exact ⟨ξ, h, le_rfl⟩
    | cons r rs ih =>
      obtain ⟨η,hη,hξ⟩ := ih
      by_cases hg : Covers X (enlarge (r :: rs))
      · refine ⟨0, ordLE_badAfter_iff.mpr ?_, zero_le _⟩
        intro n _ hb
        exact (hb (hg.mono (Finset.subset_insert _ _))).elim
      · obtain ⟨ζ,hζ,hord⟩ :=
          ordLE_badAfter_iff.mp hη _ (fresh_notMem r (enlarge rs)) hg
        exact ⟨ζ,hord,hζ.le.trans hξ⟩
  refine ⟨fun rs => sInf (R rs),?_,?_⟩
  · intro rs
    obtain ⟨η,hη,hξ⟩ := hex rs
    exact (csInf_le' hη).trans hξ
  · intro rs r hb
    obtain ⟨η,hη,_⟩ := hex rs
    have hm : sInf (R rs) ∈ R rs := csInf_mem ⟨η,hη⟩
    have hbad : ¬ Covers X (enlarge (r :: rs)) := fun hcov => hb (enlarge_good hcov)
    obtain ⟨ζ,hζ,hord⟩ :=
      ordLE_badAfter_iff.mp hm _ (fresh_notMem r (enlarge rs)) hbad
    exact (csInf_le' (show ζ ∈ R (r :: rs) from hord)).trans_lt hζ

/-- Distinct labels permit indexing each layer by its label. -/
theorem layers_indexed {rs : List ℕ} (hnd : rs.Nodup) {A : Set X}
    (h : Layers X (rs.map Nat.succ) A) :
    ∃ F : ℕ → Set (Set X), (∀ n ∈ rs, DisjointLayer (↑(n+1 : ℕ)) (F n)) ∧
      ∀ x ∈ A, ∃ n ∈ rs, x ∈ ⋃₀ F n := by
  induction rs generalizing A with
  | nil =>
    cases h
    exact ⟨fun _ => ∅,by simp,by simp⟩
  | cons r rs ih =>
    obtain ⟨hr,ht⟩ := List.nodup_cons.mp hnd
    cases h with
    | @cons _ _ B G hG hB =>
      obtain ⟨F,hF,hc⟩ := ih ht hB
      have hne : ∀ i ∈ rs, i ≠ r := fun i hi e => hr (e ▸ hi)
      refine ⟨fun i => if i = r then G else F i,?_,?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · simpa only [if_true] using hG.weaken le_rfl
        · simpa only [if_neg (hne i hi)] using hF i hi
      · intro x hx
        rcases hx with hx | hx
        · exact ⟨r,List.mem_cons_self,by simpa only [if_true] using hx⟩
        · obtain ⟨i,hi,hx⟩ := hc x hx
          exact ⟨i,List.mem_cons_of_mem _ hi,by simpa only [if_neg (hne i hi)] using hx⟩

theorem RankBound.trasdimLE {ξ : Ordinal.{0}} (h : RankBound X ξ) : TrasdimLE X ξ := by
  obtain ⟨ρ,hρ,drop⟩ := h
  have aux : ∀ a : Ordinal.{0}, ∀ rs : List ℕ, rs.Nodup → ρ (rs.map Nat.succ) ≤ a →
      OrdLE (badAfter X rs.toFinset) a := by
    intro a
    induction a using Ordinal.induction with
    | _ a ih =>
      intro rs hnd ha
      apply ordLE_badAfter_iff.mpr
      intro n hn hb
      have ht : (n :: rs).Nodup := List.nodup_cons.mpr ⟨by simpa using hn, hnd⟩
      have hbad : ¬ Layers X ((n :: rs).map Nat.succ) univ := by
        intro hg
        obtain ⟨F,hF,hc⟩ := layers_indexed ht hg
        apply hb
        rw [← List.toFinset_cons]
        exact ⟨F, by simpa only [List.mem_toFinset] using hF,
          by simpa only [List.mem_toFinset, mem_univ, forall_const] using hc⟩
      have hd : ρ ((n :: rs).map Nat.succ) < a :=
        (drop (rs.map Nat.succ) (n+1) hbad).trans_le ha
      exact ⟨_,hd,by rw [← List.toFinset_cons]; exact ih _ hd _ ht le_rfl⟩
  exact aux ξ [] (by simp) (hρ _)

theorem trasdimLE_iff_rankBound {ξ : Ordinal.{0}} : TrasdimLE X ξ ↔ RankBound X ξ :=
  ⟨TrasdimLE.rankBound, RankBound.trasdimLE⟩

theorem trasdimLE_prod {α β : Ordinal.{0}} (hx : TrasdimLE X α) (hy : TrasdimLE Y β) :
    TrasdimLE (X × Y) (Order.succ β * α + β) :=
  (question14 hx.rankBound hy.rankBound).trasdimLE

open Ordinal Cardinal

/-- Countable ordinals, represented by the initial segment below ω₁. -/
abbrev CountableOrdinal := Set.Iio (ω₁ : Ordinal.{0})

theorem product_bound_lt_omega1 {a b : Ordinal.{0}} (ha : a < ω₁) (hb : b < ω₁) :
    Order.succ b * a + b < ω₁ := by
  rw [lt_omega_iff_card_lt, ← succ_aleph0, Order.lt_succ_iff] at ha hb ⊢
  rw [card_add,card_mul,card_succ]
  refine add_le_aleph0.mpr ⟨?_,hb⟩
  exact (mul_le_mul' (add_le_aleph0.mpr ⟨hb, one_le_aleph0⟩) ha).trans
    aleph0_mul_aleph0.le

def productBound (ξ : CountableOrdinal) : CountableOrdinal :=
  ⟨Order.succ ξ.val * ξ.val + ξ.val, product_bound_lt_omega1 ξ.property ξ.property⟩

/-- A single function on ω₁ works simultaneously for every pair of spaces. -/
theorem question14_countable :
    ∃ α : CountableOrdinal → CountableOrdinal, ∀ ξ : CountableOrdinal,
      ∀ (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y],
        TrasdimLE X ξ.val → TrasdimLE Y ξ.val → TrasdimLE (X × Y) (α ξ).val :=
  ⟨productBound, fun _ _ _ _ _ hx hy => trasdimLE_prod hx hy⟩

#print axioms question13
#print axioms question13_real
#print axioms question14
#print axioms trasdimLE_iff_rankBound
#print axioms question14_countable
end Lviv
