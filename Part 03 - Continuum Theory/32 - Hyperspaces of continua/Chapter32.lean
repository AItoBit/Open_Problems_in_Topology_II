import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperspaces of continua (Illanes, Chapter 32)

The Hausdorff metric on nonempty compact sets is supplied by Mathlib.
In a compact metric space these are exactly the nonempty closed sets.
-/

open Topology Set Metric TopologicalSpace

namespace TopologyII.Hyperspaces

universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace X] [MetricSpace Y]

abbrev Hyp (X : Type*) [MetricSpace X] := TopologicalSpace.NonemptyCompacts X
abbrev Continua (X : Type*) [MetricSpace X] :=
  {A : Hyp X // IsConnected (A : Set X)}
abbrev F₂ (X : Type*) [MetricSpace X] :=
  {A : Hyp X // ∃ x y : X, (A : Set X) = {x, y}}

/-- The fixed-metric strict inclusion condition from Problem 1. -/
def StrictDiam (X : Type*) [MetricSpace X] : Prop :=
  ∀ A B : Set X, IsCompact A → IsConnected A → IsCompact B → IsConnected B →
    A ⊂ B → diam A < diam B

/-- Every pair realizing the diameter of B is a pair of irreducibility for B. -/
theorem diam_pair (h : StrictDiam X) {A B : Set X} (ca : IsCompact A) (ka : IsConnected A)
    (cb : IsCompact B) (kb : IsConnected B) (sub : A ⊆ B)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (eq : dist x y = diam B) : A = B := by
  apply Subset.antisymm sub
  by_contra hn
  have lt := h A B ca ka cb kb ⟨sub,hn⟩
  exact lt.not_ge (eq ▸ dist_le_diam_of_mem ca.isBounded hx hy : diam B ≤ diam A)

/-- Problem 1 for arcwise connected continua. The arc hypothesis gives a
continuous injection of the unit interval whose range contains the two points. -/
theorem arc_case [CompactSpace X] [ConnectedSpace X] [Nontrivial X] (h : StrictDiam X)
    (arc : ∀ x y : X, x ≠ y → ∃ a : Icc (0 : ℝ) 1 → X,
      Continuous a ∧ Function.Injective a ∧ x ∈ range a ∧ y ∈ range a) :
    Nonempty (Icc (0 : ℝ) 1 ≃ₜ X) := by
  obtain ⟨⟨x,y⟩,_,hmax⟩ := (isCompact_univ (X := X × X)).exists_isMaxOn univ_nonempty
    (continuous_fst.dist continuous_snd).continuousOn
  have upper : ∀ u v : X, dist u v ≤ dist x y := fun u v => hmax (mem_univ (u,v))
  have ne : x ≠ y := by
    obtain ⟨u,v,huv⟩ := exists_pair_ne X
    exact dist_pos.mp (lt_of_lt_of_le (dist_pos.mpr huv) (upper u v))
  obtain ⟨a,ha,inj,ax,ay⟩ := arc x y ne
  have eq : dist x y = diam (univ : Set X) :=
    le_antisymm (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y))
      (diam_le_of_forall_dist_le dist_nonneg fun u _ v _ => upper u v)
  letI : ConnectedSpace (Icc (0 : ℝ) 1) := isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
  have onto := diam_pair h (isCompact_range ha) (isConnected_range ha)
    isCompact_univ isConnected_univ (subset_univ _) ax ay eq
  exact ⟨(Equiv.ofBijective a ⟨inj,range_eq_univ.mp onto⟩).toHomeomorphOfContinuousClosed ha ha.isClosedMap⟩

/-- The direct image map on nonempty compacta. -/
def push (f : X → Y) (hf : Continuous f) (A : Hyp X) : Hyp Y :=
  ⟨⟨f '' (A : Set X), A.isCompact.image hf⟩,A.nonempty.image f⟩

theorem continuous_push [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    Continuous (push f hf) := by
  refine Metric.uniformContinuous_iff.mpr ?_ |>.continuous
  intro ε pos
  obtain ⟨δ,dp,bd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos pos)
  have one : ∀ A B : Hyp X, dist A B < δ →
      ∀ a ∈ (push f hf A : Set Y), ∃ b ∈ (push f hf B : Set Y), dist a b ≤ ε / 2 := by
    rintro A B h _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,d⟩ := exists_dist_lt_of_hausdorffDist_lt ha
      (show hausdorffDist (A : Set X) (B : Set X) < δ from h)
      (hausdorffEdist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
        A.isCompact.isBounded B.isCompact.isBounded)
    exact ⟨f b,mem_image_of_mem f hb,(bd d).le⟩
  refine ⟨δ,dp,fun A B h => lt_of_le_of_lt ?_ (half_lt_self pos)⟩
  exact hausdorffDist_le_of_mem_dist (half_pos pos).le (one A B h)
    (one B A (by rwa [dist_comm]))

def pushC (f : X → Y) (hf : Continuous f) (A : Continua X) : Continua Y :=
  ⟨push f hf A.val, A.property.image f hf.continuousOn⟩

theorem continuous_pushC [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    Continuous (pushC f hf) :=
  ((continuous_push hf).comp continuous_subtype_val).subtype_mk _

/-- No injectivity of f is required, only connected fibers. -/
theorem preimage_connected {f : X → Y} (closed : IsClosedMap f)
    (fib : ∀ y, IsConnected (f ⁻¹' {y})) {S : Set Y} (hs : IsConnected S) :
    IsConnected (f ⁻¹' S) := by
  constructor
  · obtain ⟨y,hy⟩ := hs.nonempty
    obtain ⟨x,hx⟩ := (fib y).nonempty
    exact ⟨x,show f x ∈ S from (show f x = y from hx).symm ▸ hy⟩
  apply isPreconnected_closed_iff.mpr
  rintro U V cu cv cov ⟨u,hu,uu⟩ ⟨v,hv,vv⟩
  have im : S ⊆ f '' U ∪ f '' V := by
    intro y hy
    obtain ⟨x,hx⟩ := (fib y).nonempty
    have e : f x = y := hx
    rcases cov (show x ∈ f ⁻¹' S by change f x ∈ S; rw [e]; exact hy) with l | r
    · exact Or.inl ⟨x,l,e⟩
    · exact Or.inr ⟨x,r,e⟩
  obtain ⟨y,hy,⟨x,hx,ex⟩,⟨z,hz,ez⟩⟩ :=
    isPreconnected_closed_iff.mp hs.isPreconnected _ _ (closed U cu) (closed V cv) im
      ⟨f u,hu,mem_image_of_mem _ uu⟩ ⟨f v,hv,mem_image_of_mem _ vv⟩
  have sub : f ⁻¹' {y} ⊆ f ⁻¹' S := preimage_mono (singleton_subset_iff.mpr hy)
  obtain ⟨p,hp,pUV⟩ := isPreconnected_closed_iff.mp (fib y).isPreconnected _ _ cu cv
    (sub.trans cov) ⟨x,ex,hx⟩ ⟨z,ez,hz⟩
  exact ⟨p,sub hp,pUV⟩

/-- Problem 30, affirmative for monotone surjections. -/
theorem monotone_surjection [CompactSpace X] {f : X → Y} (hf : Continuous f)
    (fib : ∀ y, IsConnected (f ⁻¹' {y})) :
    Continuous (pushC f hf) ∧ Function.Surjective (pushC f hf) := by
  refine ⟨continuous_pushC hf,fun B => ?_⟩
  have onto : Function.Surjective f := fun y => (fib y).nonempty
  have con := preimage_connected hf.isClosedMap fib B.property
  have cmp := (B.val.isCompact.isClosed.preimage hf).isCompact
  refine ⟨⟨⟨⟨_,cmp⟩,con.nonempty⟩,con⟩,Subtype.ext (TopologicalSpace.NonemptyCompacts.ext ?_)⟩
  exact image_preimage_eq_of_subset (by rw [onto.range_eq]; exact subset_univ _)

def pair (p : X × X) : F₂ X :=
  ⟨⟨⟨{p.1,p.2}, isCompact_singleton.insert _⟩,insert_nonempty _ _⟩,p.1,p.2,rfl⟩

theorem continuous_pair : Continuous (pair (X := X)) := by
  have side : ∀ p q : X × X, ∀ x ∈ (pair p).val,
      ∃ y ∈ (pair q).val, dist x y ≤ dist p q := by
    rintro p q x hx
    rw [Prod.dist_eq]
    change x = p.1 ∨ x = p.2 at hx
    rcases hx with rfl | rfl
    · exact ⟨q.1,Or.inl rfl,le_max_left _ _⟩
    · exact ⟨q.2,Or.inr rfl,le_max_right _ _⟩
  refine Metric.continuous_iff.mpr fun p ε ep => ⟨ε,ep,fun q h => lt_of_le_of_lt ?_ h⟩
  exact hausdorffDist_le_of_mem_dist dist_nonneg (side q p)
    (by rw [dist_comm q p]; exact side p q)

/-- Problem 43. Any two disjointly embedded spaces contribute their full
Cartesian product as a subspace of the second symmetric product. -/
theorem product_in_F₂ {A : Type v} {B : Type w} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] {i : A → X} {j : B → X}
    (hi : IsEmbedding i) (hj : IsEmbedding j) (apart : Disjoint (range i) (range j)) :
    IsEmbedding (fun p : A × B => pair (i p.1,j p.2)) := by
  have cont : Continuous (fun p : A × B => pair (i p.1,j p.2)) :=
    continuous_pair.comp ((hi.continuous.comp continuous_fst).prodMk
      (hj.continuous.comp continuous_snd))
  apply (cont.isClosedEmbedding ?_).isEmbedding
  intro p q eq
  change pair (i p.1,j p.2) = pair (i q.1,j q.2) at eq
  have l : i p.1 = i q.1 ∨ i p.1 = j q.2 :=
    show i p.1 ∈ (pair (i q.1,j q.2)).val from
      eq ▸ (show i p.1 ∈ (pair (i p.1,j p.2)).val from Or.inl rfl)
  have r : j p.2 = i q.1 ∨ j p.2 = j q.2 :=
    show j p.2 ∈ (pair (i q.1,j q.2)).val from
      eq ▸ (show j p.2 ∈ (pair (i p.1,j p.2)).val from Or.inr rfl)
  exact Prod.ext (hi.injective (l.resolve_right fun h =>
    disjoint_left.mp apart (mem_range_self _) ⟨_,h.symm⟩))
    (hj.injective (r.resolve_left fun h => disjoint_left.mp apart ⟨_,h.symm⟩ (mem_range_self _)))

theorem obstruction_F₂ {A : Type v} [TopologicalSpace A] [CompactSpace A]
    {i j : A → X} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (apart : Disjoint (range i) (range j))
    (product_obstruction : ¬ ∃ g : A × A → Fin 4 → ℝ, IsEmbedding g) :
    ¬ ∃ g : F₂ X → Fin 4 → ℝ, IsEmbedding g := by
  rintro ⟨g,hg⟩
  exact product_obstruction ⟨_,hg.comp (product_in_F₂ hi hj apart)⟩

def point (x : X) : Hyp X := ⟨⟨{x},isCompact_singleton⟩,singleton_nonempty x⟩

theorem point_embedding [CompactSpace X] : IsEmbedding (point (X := X)) := by
  have eq : point (X := X) = fun x => (pair (x,x)).val := by
    funext x
    apply TopologicalSpace.NonemptyCompacts.ext
    change {x} = ({x,x} : Set X)
    simp
  have cont : Continuous (point (X := X)) := by
    rw [eq]
    exact continuous_subtype_val.comp (continuous_pair.comp (continuous_id.prodMk continuous_id))
  apply (cont.isClosedEmbedding ?_).isEmbedding
  intro x y he
  show x ∈ (point y : Set X)
  rw [← he]
  exact mem_singleton x

theorem point_minimal {x : X} {A : Hyp X} (sub : A ≤ point x) : A = point x := by
  obtain ⟨y,hy⟩ := A.nonempty
  have eq : y = x := sub hy
  exact le_antisymm sub (singleton_subset_iff.mpr (eq ▸ hy))

/-- Problem 46. Being induced is equivalent to preserving the inclusion
order in both directions. No indecomposability assumption is needed here. -/
theorem induced_iff_order [CompactSpace X] [CompactSpace Y] (F : Hyp X ≃ₜ Hyp Y) :
    (∃ f : X ≃ₜ Y, ∀ A : Hyp X, (F A : Set Y) = f '' (A : Set X)) ↔
      (∀ A B, F A ≤ F B ↔ A ≤ B) := by
  constructor
  · rintro ⟨f,h⟩ A B
    change (F A : Set Y) ⊆ (F B : Set Y) ↔ (A : Set X) ⊆ (B : Set X)
    rw [h,h]
    exact image_subset_image_iff f.injective
  intro ord
  have im : ∀ x : X, ∃ y : Y, F (point x) = point y := by
    intro x
    obtain ⟨y,hy⟩ := (F (point x)).nonempty
    obtain ⟨B,hB⟩ := F.surjective (point y)
    have sub : F B ≤ F (point x) := by
      rw [hB]
      exact singleton_subset_iff.mpr hy
    exact ⟨y, (point_minimal ((ord _ _).mp sub)) ▸ hB⟩
  choose f hf using im
  have inj : Function.Injective f := by
    intro x y e
    apply point_embedding.injective
    apply F.injective
    rw [hf,hf,e]
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨A,hA⟩ := F.surjective (point y)
    obtain ⟨x,hx⟩ := A.nonempty
    have le : F (point x) ≤ F A := (ord _ _).mpr (singleton_subset_iff.mpr hx)
    rw [hf,hA] at le
    exact ⟨x,point_embedding.injective (point_minimal le)⟩
  have cont : Continuous f := by
    apply point_embedding.isInducing.continuous_iff.mpr
    rw [show point ∘ f = F ∘ point from funext (fun x => (hf x).symm)]
    exact F.continuous.comp point_embedding.continuous
  let e := (Equiv.ofBijective f ⟨inj,onto⟩).toHomeomorphOfContinuousClosed cont cont.isClosedMap
  refine ⟨e,fun A => ?_⟩
  change (F A : Set Y) = f '' (A : Set X)
  ext y
  obtain ⟨x,rfl⟩ := onto y
  rw [show f x ∈ f '' (A : Set X) ↔ x ∈ (A : Set X) from
    ⟨fun ⟨_,hb,h⟩ => inj h ▸ hb,fun hx => mem_image_of_mem _ hx⟩]
  have he := ord (point x) A
  rw [hf] at he
  exact singleton_subset_iff.symm.trans (he.trans singleton_subset_iff)

#print axioms diam_pair
#print axioms arc_case
#print axioms continuous_push
#print axioms continuous_pushC
#print axioms preimage_connected
#print axioms monotone_surjection
#print axioms continuous_pair
#print axioms product_in_F₂
#print axioms obstruction_F₂
#print axioms point_embedding
#print axioms point_minimal
#print axioms induced_iff_order

end TopologyII.Hyperspaces
