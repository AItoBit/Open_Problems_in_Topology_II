import Mathlib.Order.Zorn
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Chapter 64, de Jager and Künzi. The order used here is inclusion of
the entourage families, as on pp. 691–696. -/
namespace TopologyII.Quasi
open Set Filter

variable {X : Type*}
abbrev R (X : Type*) := Set (X × X)
abbrev Family (X : Type*) := Set (R X)
def diag : R X := {p | p.1 = p.2}
def sq (s t : R X) : Prop := ∀ x y z, (x,y) ∈ s → (y,z) ∈ s → (x,z) ∈ t
def pre (t : R X) : Prop := diag ⊆ t ∧ sq t t

structure QU (U : Family X) : Prop where
  full : univ ∈ U
  refl : ∀ {s}, s ∈ U → diag ⊆ s
  up : ∀ {s t}, s ∈ U → s ⊆ t → t ∈ U
  inter : ∀ {s t}, s ∈ U → t ∈ U → s ∩ t ∈ U
  root : ∀ {s}, s ∈ U → ∃ t ∈ U, sq t s

def Anti (U : Family X) : Prop := Maximal (fun V => QU V ∧ diag ∉ V) U

variable {U V : Family X} {s t : R X}

theorem extend (h : QU U) (hn : diag ∉ U) : ∃ V, U ⊆ V ∧ Anti V := by
  refine zorn_subset_nonempty {V : Family X | QU V ∧ diag ∉ V} ?_ U ⟨h,hn⟩
  intro c hc chain ne
  have good (A) (ha : A ∈ c) : QU A := (hc ha).1
  refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ ha => subset_sUnion_of_mem ha⟩
  · constructor
    · obtain ⟨A,ha⟩ := ne
      exact mem_sUnion_of_mem (good A ha).full ha
    · rintro _ ⟨A, ha, he⟩
      exact (good A ha).refl he
    · rintro _ _ ⟨A,ha,he⟩ hs
      exact mem_sUnion_of_mem ((good A ha).up he hs) ha
    · rintro _ _ ⟨A,ha,he⟩ ⟨B,hb,hf⟩
      obtain ⟨C,hc',hA,hB⟩ := chain.directedOn A ha B hb
      exact mem_sUnion_of_mem ((good C hc').inter (hA he) (hB hf)) hc'
    · rintro _ ⟨A, ha, he⟩
      obtain ⟨a,h1,h2⟩ := (good A ha).root he
      exact ⟨a,mem_sUnion_of_mem h1 ha,h2⟩
  · rintro ⟨A,ha,he⟩
    exact (hc ha).2 he

def addRel (U : Family X) (s : R X) : Family X := {t | ∃ e ∈ U, e ∩ s ⊆ t}

theorem added (h : QU U) (p : pre s) : QU (addRel U s) := by
  constructor
  · exact ⟨_,h.full,subset_univ _⟩
  · rintro _ ⟨e,he,hsub⟩ x hx
    exact hsub ⟨h.refl he hx, p.1 hx⟩
  · rintro _ _ ⟨e,he,hsub⟩ ht
    exact ⟨_,he,hsub.trans ht⟩
  · rintro _ _ ⟨e,he,hsub⟩ ⟨f,hf,hsub'⟩
    exact ⟨_,h.inter he hf, fun _ hm => ⟨hsub ⟨hm.1.1, hm.2⟩,hsub' ⟨hm.1.2,hm.2⟩⟩⟩
  · rintro _ ⟨e,he,hsub⟩
    obtain ⟨a,ha,har⟩ := h.root he
    exact ⟨a ∩ s, ⟨a,ha,Subset.rfl⟩, fun x y z h1 h2 =>
      hsub ⟨har x y z h1.1 h2.1, p.2 x y z h1.2 h2.2⟩⟩

theorem sub_add : U ⊆ addRel U s := fun _ he => ⟨_,he,inter_subset_left⟩
theorem mem_add (h : QU U) : s ∈ addRel U s := ⟨_,h.full,inter_subset_right⟩

theorem avoids (h : QU U) (p : pre s) (hn : s ∉ U) :
    diag ∉ addRel U (diag ∪ sᶜ) := by
  rintro ⟨e,he,hs⟩
  refine hn (h.up he fun x hx => ?_)
  by_contra ht
  exact ht (p.1 (hs ⟨hx,Or.inr ht⟩))

def Total (s : R X) : Prop := ∀ x y, (x,y) ∈ s ∨ (y,x) ∈ s

theorem neg_pre (p : pre s) (ht : Total s) : pre (diag ∪ sᶜ) := by
  refine ⟨subset_union_left, ?_⟩
  intro x y z hx hy
  rcases hx with he|hx
  · exact (show x = y from he).symm ▸ hy
  rcases hy with he|hy
  · exact (show y = z from he) ▸ (Or.inr hx : (x,y) ∈ diag ∪ sᶜ)
  exact Or.inr fun hxz => hx (p.2 x z y hxz ((ht y z).resolve_left hy))

/-- Question 4. A single missing total preorder above T suffices.
In particular, this covers every finite intersection of total preorders. -/
theorem maximal_omitting (hm : Maximal (fun V => QU V ∧ t ∉ V) U)
    (ht : t ⊆ s) (p : pre s) (hT : Total s) (hn : s ∉ U) : Anti U := by
  have h := hm.1.1
  have om : t ∉ addRel U (diag ∪ sᶜ) := by
    rintro ⟨e,he,hsub⟩
    exact hn (h.up he fun _ hx => by_contra fun hx' => hx' (ht (hsub ⟨hx, Or.inr hx'⟩)))
  have he := hm.eq_of_le (y := addRel U (diag ∪ sᶜ))
    ⟨added h (neg_pre p hT),om⟩ sub_add
  have hc : diag ∪ sᶜ ∈ U := he.symm ▸ mem_add h
  refine ⟨⟨h,fun hd => hn (h.up hd p.1)⟩,?_⟩
  intro V hv hsub
  apply hm.2 ⟨hv.1,?_⟩ hsub
  intro htv
  refine hv.2 (hv.1.up (hv.1.inter (hv.1.up htv ht) (hsub hc)) ?_)
  exact fun _ hx => hx.2.resolve_right (not_not.mpr hx.1)

theorem finite_intersection (hm : Maximal (fun V => QU V ∧ t ∉ V) U)
    {F : Set (R X)} (hF : F.Finite) (he : t = ⋂₀ F)
    (hp : ∀ s ∈ F, pre s ∧ Total s) : Anti U := by
  have missing : ∃ s ∈ F, s ∉ U := by
    by_contra! h
    apply hm.1.2
    rw [he]
    clear hp he
    induction F, hF using Set.Finite.induction_on with
    | empty => simpa using hm.1.1.full
    | @insert s F _ _ ih =>
      rw [sInter_insert]
      exact hm.1.1.inter (h _ (mem_insert _ _)) (ih fun _ hx => h _ (mem_insert_of_mem _ hx))
  obtain ⟨s,hs,hn⟩ := missing
  exact maximal_omitting hm (he ▸ sInter_subset_of_mem hs) (hp s hs).1 (hp s hs).2 hn

def Symm (U : Family X) : Prop := ∀ s ∈ U, Prod.swap ⁻¹' s ∈ U

/-- Question 5. A total preorder witnessing strictness gives a nonsymmetric
intermediate quasi-uniformity without any cardinality assumptions. -/
theorem between (hu : QU U) (hs : Symm U) (hv : QU V) (hle : U ⊆ V)
    (hsv : s ∈ V) (hsu : s ∉ U) (p : pre s) (hT : Total s) :
    ∃ W, QU W ∧ U ⊆ W ∧ W ⊆ V ∧ ¬ Symm W := by
  refine ⟨_,added hu p, sub_add,?_,?_⟩
  · rintro _ ⟨e,he,hsub⟩
    exact hv.up (hv.inter (hle he) hsv) hsub
  intro hw
  obtain ⟨e,he,hsub⟩ := hw _ (mem_add hu)
  apply hsu
  refine hu.up (hs _ he) ?_
  rintro ⟨x,y⟩ h
  exact (hT x y).elim id (fun hy => hsub (a := (y,x)) ⟨h,hy⟩)

/-- The diagonal together with a directed clique on a filter member. -/
def cone (F : Ultrafilter X) (s : R X) : Family X :=
  {e | diag ⊆ e ∧ ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, (x,y) ∈ s → (x,y) ∈ e}

def Above (F : Ultrafilter X) (U : Family X) : Prop :=
  Anti U ∧ cone F univ ⊆ U

def Free (F : Ultrafilter X) : Prop := ∀ A ∈ F, (A : Set X).Infinite

/-- Pair Ramsey property, stated relative to the chosen orientation. -/
def Ramsey (F : Ultrafilter X) (s : R X) : Prop :=
  ∀ c : R X, ∃ A ∈ F, ∃ b : Prop, ∀ x ∈ A, ∀ y ∈ A,
    x ≠ y → (x,y) ∈ s → ((x,y) ∈ c ↔ b)

variable {F : Ultrafilter X}

theorem cone_qu (F : Ultrafilter X) (p : pre s) : QU (cone F s) := by
  constructor
  · exact ⟨subset_univ _,univ,Filter.univ_mem,fun _ _ _ _ _ => trivial⟩
  · exact fun h => h.1
  · rintro _ _ ⟨hr,A,ha,hA⟩ hs
    exact ⟨hr.trans hs,A,ha,fun x hx y hy h => hs (hA x hx y hy h)⟩
  · rintro _ _ ⟨hr,A,ha,hA⟩ ⟨hr',B,hb,hB⟩
    refine ⟨subset_inter hr hr', A ∩ B, Filter.inter_mem ha hb, ?_⟩
    exact fun x hx y hy h => ⟨hA x hx.1 y hy.1 h,hB x hx.2 y hy.2 h⟩
  · rintro _ ⟨hr,A,ha,hA⟩
    refine ⟨diag ∪ ((A ×ˢ A) ∩ s), ⟨subset_union_left, A, ha,
      fun x hx y hy h => Or.inr ⟨⟨hx,hy⟩,h⟩⟩, ?_⟩
    have le : diag ∪ ((A ×ˢ A) ∩ s) ⊆ _ :=
      union_subset hr (fun ⟨x,y⟩ he => hA x he.1.1 y he.1.2 he.2)
    intro x y z hx hy
    rcases hx with hh|hx
    · exact (show x = y from hh).symm ▸ le hy
    rcases hy with hh|hy
    · exact (show y = z from hh) ▸ le (Or.inr hx)
    exact hA x hx.1.1 z hy.1.2 (p.2 x y z hx.2 hy.2)

theorem cone_proper (hf : Free F) (ht : Total s) : diag ∉ cone F s := by
  rintro ⟨_,A,ha,hA⟩
  obtain ⟨x,hx,y,hy,hn⟩ := (hf A ha).nontrivial
  exact (ht x y).elim (fun h => hn (hA x hx y hy h)) (fun h => hn.symm (hA y hy x hx h))

theorem cone_le (h : Above F U) (hs : s ∈ U) : cone F s ⊆ U := by
  rintro e ⟨hr,A,ha,hA⟩
  have ha' : diag ∪ (A ×ˢ A) ∈ U :=
    h.2 ⟨subset_union_left,A,ha,fun x hx y hy _ => Or.inr ⟨hx,hy⟩⟩
  refine h.1.1.1.up (h.1.1.1.inter ha' hs) ?_
  rintro ⟨x,y⟩ ⟨he,hs'⟩
  exact he.elim (fun h => hr h) (fun h => hA x h.1 y h.2 hs')

theorem direction (hf : Free F) (p : pre s) (ht : Total s) :
    ∃ U, Above F U ∧ s ∈ U := by
  obtain ⟨U,hu,h⟩ := extend (cone_qu F p) (cone_proper hf ht)
  refine ⟨U,⟨h,?_⟩, hu ⟨p.1,univ,Filter.univ_mem,fun _ _ _ _ h => h⟩⟩
  rintro _ ⟨hr,A,ha,hA⟩
  exact hu ⟨hr,A,ha,fun x hx y hy _ => hA x hx y hy trivial⟩

theorem unique_direction (h : Above F U) (hs : s ∈ U) (hr : Ramsey F s) :
    U = cone F s := by
  refine Subset.antisymm ?_ (cone_le h hs)
  intro e he
  obtain ⟨A,ha,b,hb⟩ := hr e
  have hu := h.1.1.1
  by_cases ht : b
  · refine ⟨hu.refl he,A,ha,?_⟩
    intro x hx y hy hxy
    by_cases hn : x = y
    · exact hu.refl he (show (x,y) ∈ diag from hn)
    exact (hb x hx y hy hn hxy).mpr ht
  have hA : diag ∪ ((A ×ˢ A) ∩ s) ∈ U :=
    cone_le h hs ⟨subset_union_left,A,ha,fun _ hx _ hy h => Or.inr ⟨⟨hx,hy⟩,h⟩⟩
  exfalso
  refine h.1.1.2 (hu.up (hu.inter hA he) ?_)
  rintro ⟨x,y⟩ ⟨hd,hxy⟩
  rcases hd with hd|hd
  · exact hd
  exact (show x = y from by_contra fun hn =>
    ht ((hb x hd.1.1 y hd.1.2 hn hd.2).mp hxy))

/-- Question 1. There are always two distinct extensions, and the two
exhaust the possibilities on a Ramsey ultrafilter. -/
theorem question1 [LinearOrder X] (hf : Free F) :
    ∃ U V, Above F U ∧ Above F V ∧ U ≠ V ∧
      (Ramsey F {p | p.1 ≤ p.2} → ∀ W, Above F W → W = U ∨ W = V) := by
  let L : R X := {p | p.1 ≤ p.2}
  let G : R X := {p | p.2 ≤ p.1}
  have pl : pre L := ⟨fun _ h => le_of_eq h, fun _ _ _ a b => le_trans a b⟩
  have pg : pre G := ⟨fun _ h => le_of_eq (Eq.symm h), fun _ _ _ a b => le_trans b a⟩
  obtain ⟨U,hu,hL⟩ := direction hf pl (fun x y => le_total x y)
  obtain ⟨V,hv,hG⟩ := direction hf pg (fun x y => le_total y x)
  refine ⟨U,V,hu,hv,?_,?_⟩
  · intro he
    rw [← he] at hG
    exact hu.1.1.2 (hu.1.1.1.up (hu.1.1.1.inter hL hG) fun _ hx => le_antisymm hx.1 hx.2)
  intro hr W hw
  have hW := hw.1.1.1
  by_cases hl : L ∈ W
  · exact Or.inl ((unique_direction hw hl hr).trans (unique_direction hu hL hr).symm)
  have he := hw.1.eq_of_le (y := addRel W (diag ∪ Lᶜ))
    ⟨added hW (neg_pre pl (fun x y => le_total x y)), avoids hW pl hl⟩ sub_add
  have hg : G ∈ W := by
    have hm : diag ∪ Lᶜ ∈ W := he.symm ▸ mem_add hW
    exact hW.up hm fun _ h => h.elim (fun h => pg.1 h) (fun h => le_of_not_ge h)
  have hr' : Ramsey F G := by
    intro c
    obtain ⟨A,ha,b,hb⟩ := hr (Prod.swap ⁻¹' c)
    exact ⟨A,ha,b,fun x hx y hy hn hg => hb y hy x hx hn.symm hg⟩
  exact Or.inr ((unique_direction hw hg hr').trans (unique_direction hv hG hr').symm)

/-- The relations admitting a countable chain of successive square roots
inside a given ultrafilter. No quasi-uniformity occurs in this definition. -/
def roots (p : Ultrafilter (X × X)) : Family X :=
  {s | ∃ e : ℕ → R X, e 0 ⊆ s ∧ (∀ n, e n ∈ p) ∧ (∀ n, diag ⊆ e n) ∧
    ∀ n, sq (e (n+1)) (e n)}

def Saturated (p : Ultrafilter (X × X)) : Prop :=
  diag ∉ p ∧ ∀ q : Ultrafilter (X × X), diag ∉ q →
    (∀ e ∈ roots p, e ∈ q) → roots q ⊆ roots p

theorem roots_qu (p : Ultrafilter (X × X)) : QU (roots p) := by
  constructor
  · exact ⟨fun _ => univ,Subset.rfl,fun _ => Filter.univ_mem,fun _ => subset_univ _,
      fun _ _ _ _ _ _ => trivial⟩
  · rintro _ ⟨e,hs,_,hd,_⟩
    exact (hd 0).trans hs
  · rintro _ _ ⟨e,hs,hm,hd,hq⟩ h
    exact ⟨e,hs.trans h,hm,hd,hq⟩
  · rintro _ _ ⟨e,he,hm,hd,hq⟩ ⟨f,hf,hn,hc,hr⟩
    exact ⟨fun n => e n ∩ f n,inter_subset_inter he hf, fun n => Filter.inter_mem (hm n) (hn n),
      fun n => subset_inter (hd n) (hc n),
      fun n x y z ha hb => ⟨hq n x y z ha.1 hb.1, hr n x y z ha.2 hb.2⟩⟩
  · rintro _ ⟨e,he,hm,hd,hq⟩
    exact ⟨e 1, ⟨fun n => e (n+1),Subset.rfl,fun n => hm _, fun n => hd _,fun n => hq _⟩,
      fun x y z ha hb => he (hq 0 x y z ha hb)⟩

theorem roots_mem (p : Ultrafilter (X × X)) (a : R X) (ha : a ∈ roots p) : a ∈ p := by
  obtain ⟨e,he,hm,_⟩ := ha
  exact Filter.mem_of_superset (hm 0) he

theorem roots_max (h : QU U) (p : Ultrafilter (X × X)) (le : ∀ a ∈ U, a ∈ p) :
    U ⊆ roots p := by
  classical
  have step (a : U) : ∃ b : U, sq b.val a.val := by
    obtain ⟨t,ht,hs⟩ := h.root a.property
    exact ⟨⟨t,ht⟩,hs⟩
  choose f hf using step
  intro s hs
  let e : ℕ → U := Nat.rec ⟨s,hs⟩ (fun _ x => f x)
  exact ⟨fun n => (e n).val,Subset.rfl,fun n => le _ (e n).property,
    fun n => h.refl (e n).property,fun n => hf (e n)⟩

theorem witness (h : QU U) (hd : diag ∉ U) :
    ∃ p : Ultrafilter (X × X), diag ∉ p ∧ U ⊆ roots p := by
  let f : Filter (X × X) := ⟨U,h.full,h.up,h.inter⟩
  haveI : (f ⊓ Filter.principal diagᶜ).NeBot := by
    apply Filter.inf_principal_neBot_iff.mpr
    intro E he
    by_contra hn
    exact hd (h.up he fun a ha => by_contra fun hm => hn ⟨a,ha,hm⟩)
  obtain ⟨p,hp⟩ := Ultrafilter.exists_le (f ⊓ Filter.principal diagᶜ)
  have hc : diagᶜ ∈ (p : Filter (X × X)) := (hp.trans inf_le_right) (by exact Subset.rfl)
  refine ⟨p,?_,roots_max h p (fun _ ha => (hp.trans inf_le_left) ha)⟩
  intro hm
  obtain ⟨a,h1,h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hc hm)
  exact h1 h2

theorem anti_iff : Anti U ↔ ∃ p : Ultrafilter (X × X), Saturated p ∧ U = roots p := by
  constructor
  · intro h
    obtain ⟨p,hd,hp⟩ := witness h.1.1 h.1.2
    have he := h.eq_of_le (y := roots p) ⟨roots_qu p,fun h => hd (roots_mem _ _ h)⟩ hp
    refine ⟨p,⟨hd,?_⟩,he⟩
    intro q hq hle
    rw [← he] at hle ⊢
    exact h.2 ⟨roots_qu q, fun hm => hq (roots_mem _ _ hm)⟩ (roots_max h.1.1 q hle)
  rintro ⟨p,hp,rfl⟩
  refine ⟨⟨roots_qu p,fun h => hp.1 (roots_mem _ _ h)⟩,?_⟩
  intro V hv hsub
  obtain ⟨q,hq,hv'⟩ := witness hv.1 hv.2
  exact hv'.trans (hp.2 q hq fun _ ha => roots_mem _ _ (hv' (hsub ha)))

/-- The greatest lower bound in q(X) is taken among quasi-uniformities.
A raw intersection of filters need not have the square root property. -/
def InfOfAnti (U : Family X) : Prop :=
  ∃ A : Set (Family X), (∀ V ∈ A, Anti V ∧ U ⊆ V) ∧
    ∀ W, QU W → (∀ V ∈ A, W ⊆ V) → W ⊆ U

def tower (e : ℕ → R X) : Family X := {s | ∃ n, e n ⊆ s}

theorem tower_qu (e : ℕ → R X) (hd : ∀ n, diag ⊆ e n)
    (hs : ∀ n, sq (e (n+1)) (e n)) : QU (tower e) := by
  have hm : Antitone e := by
    apply antitone_nat_of_succ_le
    rintro n ⟨x,y⟩ h
    exact hs n x x y (hd _ (show (x,x) ∈ diag from rfl)) h
  constructor
  · exact ⟨0, subset_univ _⟩
  · rintro _ ⟨n,h⟩
    exact (hd n).trans h
  · rintro _ _ ⟨n,h⟩ h'
    exact ⟨n,h.trans h'⟩
  · rintro _ _ ⟨n,h⟩ ⟨m,h'⟩
    exact ⟨max n m,subset_inter ((hm (le_max_left _ _)).trans h)
      ((hm (le_max_right _ _)).trans h')⟩
  · rintro _ ⟨n,h⟩
    exact ⟨e (n+1),⟨_,Subset.rfl⟩,fun x y z u v => h (hs n x y z u v)⟩

/-- Question 3. An ultrafilter separation criterion using countable
chains of binary relations. -/
theorem question3 (h : QU U) : InfOfAnti U ↔
    ∀ e : ℕ → R X, (∀ n, diag ⊆ e n) → (∀ n, sq (e (n+1)) (e n)) → e 0 ∉ U →
      ∃ q : Ultrafilter (X × X), Saturated q ∧ (∀ a ∈ U, a ∈ q) ∧ ∃ n, e n ∉ q := by
  constructor
  · rintro ⟨A,ha,hg⟩ e hd hs hn
    by_contra! no
    apply hn
    refine hg _ (tower_qu e hd hs) ?_ (show e 0 ∈ tower e from ⟨0,Subset.rfl⟩)
    intro V hv
    obtain ⟨q,hq,rfl⟩ := anti_iff.mp (ha V hv).1
    have hc := no q hq (fun _ hx => roots_mem _ _ ((ha _ hv).2 hx))
    refine roots_max (tower_qu e hd hs) q ?_
    rintro _ ⟨n,he⟩
    exact Filter.mem_of_superset (hc n) he
  intro hs
  refine ⟨{V | Anti V ∧ U ⊆ V},fun _ hv => hv,?_⟩
  intro W hw he a ha
  by_contra hn
  have step (b : W) : ∃ c : W, sq c.val b.val := by
    obtain ⟨t,ht,ht'⟩ := hw.root b.property
    exact ⟨⟨t,ht⟩,ht'⟩
  choose f hf using step
  let e : ℕ → W := Nat.rec ⟨a,ha⟩ (fun _ x => f x)
  obtain ⟨q,hq,h1,n,hn'⟩ := hs (fun n => (e n).val)
    (fun n => hw.refl (e n).property) (fun n => hf (e n)) hn
  exact hn' (roots_mem q _ (he _ ⟨anti_iff.mpr ⟨q,hq,rfl⟩,roots_max h q h1⟩ (e n).property))

def principalRel (s : R X) : Family X := {a | s ⊆ a}

def Complement (U V : Family X) : Prop :=
  QU U ∧ QU V ∧ (∃ e ∈ U, ∃ f ∈ V, e ∩ f ⊆ diag) ∧
  ∀ W, QU W → W ⊆ U → W ⊆ V → ∀ e ∈ W, e = univ

/-- Question 6. Only the V-entourage witnessing discreteness of the join
needs a transitive refinement. -/
theorem complement (h : Complement U V)
    (he : ∃ e ∈ U, ∃ f ∈ V, e ∩ f ⊆ diag ∧ ∃ s ∈ V, pre s ∧ s ⊆ f) :
    ∃ s, pre s ∧ Complement U (principalRel s) := by
  obtain ⟨e,he,f,_,hs,s,hm,hp,hsub⟩ := he
  have hq : QU (principalRel s) := by
    constructor
    · exact subset_univ _
    · exact fun h => hp.1.trans h
    · exact fun h ht => Subset.trans h ht
    · exact fun ha hb => subset_inter ha hb
    · exact fun ht => ⟨s,Subset.rfl,fun x y z a b => ht (hp.2 x y z a b)⟩
  refine ⟨s,hp,h.1,hq,⟨e,he,s,Subset.rfl,(inter_subset_inter Subset.rfl hsub).trans hs⟩,?_⟩
  intro W hw hu hv
  exact h.2.2.2 W hw hu fun _ ha => h.2.1.up hm (hv ha)

#print axioms question1
#print axioms question3
#print axioms finite_intersection
#print axioms between
#print axioms complement
end TopologyII.Quasi
