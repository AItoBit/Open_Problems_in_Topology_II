import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Compactness.Compact

/-!
# Function space topologies, Chapter 3

All topologies on the carrier of continuous functions are supplied explicitly.
No separation or compactness assumptions are made on the spaces unless stated.
-/

open Set TopologicalSpace
open scoped Topology

namespace TopologyII.FunctionSpaces

universe u v w
variable {Y : Type u} {Z : Type v} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Joint continuity of a family. Every continuous map on the product gives such
a family by currying, since its sections are continuous. -/
def Joint {X : Type w} [TopologicalSpace X] (h : X → C(Y, Z)) : Prop :=
  Continuous (fun p : X × Y => h p.1 p.2)

/-- A topology is splitting for test spaces in the indicated universe. -/
def Splitting (t : TopologicalSpace C(Y, Z)) : Prop :=
  ∀ (X : Type w) [tX : TopologicalSpace X] (h : X → C(Y, Z)),
    Joint h → @Continuous _ _ tX t h

/-- The transpose of a continuous product map. -/
def transpose {X : Type w} [TopologicalSpace X] (g : C(X × Y, Z)) (x : X) : C(Y, Z) :=
  ⟨fun y => g (x,y), (map_continuous g).comp (continuous_const.prodMk continuous_id)⟩

/-- Check the family formulation against the product-map definition on p. 15. -/
theorem splitting_iff_transpose (t : TopologicalSpace C(Y, Z)) :
    Splitting.{u,v,w} t ↔
      ∀ (X : Type w) [tX : TopologicalSpace X] (g : C(X × Y,Z)),
        @Continuous _ _ tX t (transpose g) := by
  constructor
  · intro test X tX g
    exact @test X tX (transpose g) (map_continuous g)
  · intro check X tX h hh
    exact @check X tX ⟨_, hh⟩

/-- The box of maps taking the first set into the second. -/
def box (p : Set Y × Set Z) : Set C(Y, Z) := {g | MapsTo g p.1 p.2}

/-- A collection of local tests for the map f. -/
def Tests (f : C(Y, Z)) (R : Set (Set Y × Set Z)) : Prop :=
  (∀ p ∈ R, IsOpen p.1 ∧ IsOpen p.2 ∧ f ∈ box p) ∧
  ∀ y : Y, ∀ U : Set Z, IsOpen U → f y ∈ U →
    ∃ V : Set Y, y ∈ V ∧ (V, U) ∈ R

/-- The finite test criterion uses only open sets of Y and Z and inclusions. -/
def DirectOpen (W : Set C(Y, Z)) : Prop :=
  ∀ f ∈ W, ∀ R, Tests f R →
    ∃ F : Set (Set Y × Set Z), F.Finite ∧ F ⊆ R ∧
      ∀ g : C(Y, Z), (∀ p ∈ F, g ∈ box p) → g ∈ W

private def probe (f : C(Y, Z)) (R : Set (Set Y × Set Z)) :
    TopologicalSpace C(Y, Z) where
  IsOpen W := f ∈ W →
    ∃ F : Set (Set Y × Set Z), F.Finite ∧ F ⊆ R ∧
      ∀ g : C(Y, Z), (∀ p ∈ F, g ∈ box p) → g ∈ W
  isOpen_univ _ := ⟨∅, finite_empty, empty_subset _, fun _ _ => mem_univ _⟩
  isOpen_inter _ _ h₁ h₂ hf := by
    obtain ⟨F, hF, sF, gF⟩ := h₁ hf.1
    obtain ⟨G, hG, sG, gG⟩ := h₂ hf.2
    exact ⟨F ∪ G, hF.union hG, union_subset sF sG, fun g hg =>
      ⟨gF g (fun p hp => hg p (Or.inl hp)), gG g (fun p hp => hg p (Or.inr hp))⟩⟩
  isOpen_sUnion _ h hf := by
    obtain ⟨W, hW, hfW⟩ := mem_sUnion.mp hf
    obtain ⟨F, hF, sF, gF⟩ := h W hW hfW
    exact ⟨F, hF, sF, fun g hg => mem_sUnion.mpr ⟨W, hW, gF g hg⟩⟩

private theorem probe_joint (f : C(Y, Z)) (R : Set (Set Y × Set Z)) (hR : Tests f R) :
    @Joint Y Z _ _ C(Y, Z) (probe f R) id := by
  letI : TopologicalSpace C(Y, Z) := probe f R
  apply continuous_def.mpr
  intro U hU
  refine isOpen_prod_iff.mpr fun g y hy => ?_
  change g y ∈ U at hy
  by_cases eq : g = f
  · subst g
    obtain ⟨V, hyV, hV⟩ := hR.2 y U hU hy
    refine ⟨box (V, U), V, ?_, (hR.1 _ hV).1, (hR.1 _ hV).2.2, hyV, ?_⟩
    · intro _
      exact ⟨{(V, U)}, finite_singleton _, singleton_subset_iff.mpr hV,
        fun k hk => hk _ (mem_singleton _)⟩
    · exact fun _ hp => hp.1 hp.2
  · refine ⟨{g}, g ⁻¹' U, ?_, hU.preimage (map_continuous g), mem_singleton _, hy, ?_⟩
    · intro hf
      exact (eq (mem_singleton_iff.mp hf).symm).elim
    · rintro ⟨k, z⟩ ⟨hk, hz⟩
      change k = g at hk
      subst k
      exact hz

/-- Necessity follows by testing the identity family in a topology with at
most one non-isolated point. -/
theorem directOpen_of_splitting (t : TopologicalSpace C(Y, Z))
    (ht : Splitting.{u,v,max u v} t) (W : Set C(Y, Z)) (hW : @IsOpen _ t W) :
    DirectOpen W := by
  intro f hf R hR
  exact @Continuous.isOpen_preimage _ _ (probe f R) t id
    (@ht C(Y, Z) (probe f R) id (probe_joint f R hR)) W hW hf

/-- Sufficiency works for test spaces of *any* universe. -/
theorem DirectOpen.preimage {W : Set C(Y, Z)} (hW : DirectOpen W)
    {X : Type w} [TopologicalSpace X] {h : X → C(Y, Z)} (hh : Joint h) :
    IsOpen (h ⁻¹' W) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let R : Set (Set Y × Set Z) := {p | IsOpen p.1 ∧ IsOpen p.2 ∧ h ⁻¹' box p ∈ 𝓝 x}
  have hR : Tests (h x) R := by
    refine ⟨fun p hp => ⟨hp.1, hp.2.1, @mem_of_mem_nhds X _ x (h ⁻¹' box p) hp.2.2⟩, ?_⟩
    intro y U hU hy
    obtain ⟨A, V, hA, hV, hxA, hyV, hs⟩ :=
      isOpen_prod_iff.mp (hU.preimage hh) x y hy
    refine ⟨V, hyV, hV, hU, Filter.mem_of_superset (hA.mem_nhds hxA) ?_⟩
    exact fun a ha b hb => hs (show (a,b) ∈ A ×ˢ V from ⟨ha,hb⟩)
  obtain ⟨F, hF, sF, gF⟩ := hW (h x) hx R hR
  have hn : (⋂ p ∈ F, h ⁻¹' box p) ∈ 𝓝 x :=
    (Filter.biInter_mem hF).mpr (fun p hp => (sF hp).2.2)
  exact Filter.mem_of_superset hn fun a ha =>
    gF (h a) fun p hp => mem_iInter₂.mp ha p hp

/-- The topology given directly by the finite test. -/
def finest (Y : Type u) (Z : Type v) [TopologicalSpace Y] [TopologicalSpace Z] :
    TopologicalSpace C(Y, Z) where
  IsOpen := DirectOpen
  isOpen_univ f _ R _ := (probe f R).isOpen_univ (mem_univ f)
  isOpen_inter A B hA hB f hf R hR :=
    (probe f R).isOpen_inter A B (fun h => hA f h R hR) (fun h => hB f h R hR) hf
  isOpen_sUnion S hS f hf R hR :=
    (probe f R).isOpen_sUnion S (fun A hA h => hS A hA f h R hR) hf

theorem finest_splitting : Splitting.{u,v,w} (finest Y Z) :=
  fun _ tX h hh => @Continuous.mk _ _ tX (finest Y Z) h (fun _ hW => DirectOpen.preimage hW hh)

/-- Problem 1. Mathlib orders topologies by reverse inclusion of opens. -/
theorem finest_is_greatest (t : TopologicalSpace C(Y, Z)) :
    Splitting.{u,v,max u v} t ↔ finest Y Z ≤ t := by
  constructor
  · intro ht W hW
    exact directOpen_of_splitting t ht W hW
  · intro h _ _ _ hh
    exact ⟨fun _ hW => DirectOpen.preimage (h _ hW) hh⟩

/-- Scott-open family on the opens of Y, in the form given on p. 17. -/
structure CompactFamily (H : Set (Set Y)) : Prop where
  opens : ∀ A ∈ H, IsOpen A
  upper : ∀ A ∈ H, ∀ B, IsOpen B → A ⊆ B → B ∈ H
  finite : ∀ S : Set (Set Y), (∀ A ∈ S, IsOpen A) → ⋃₀ S ∈ H →
    ∃ F : Set (Set Y), F.Finite ∧ F ⊆ S ∧ ⋃₀ F ∈ H

def coBasis (Y : Type u) (Z : Type v) [TopologicalSpace Y] [TopologicalSpace Z] :
    Set (Set C(Y, Z)) := {B | ∃ K : Set Y, ∃ U : Set Z, IsCompact K ∧ IsOpen U ∧ B = box (K, U)}

def co (Y : Type u) (Z : Type v) [TopologicalSpace Y] [TopologicalSpace Z] :
    TopologicalSpace C(Y, Z) := generateFrom (coBasis Y Z)

def ibBasis (Y : Type u) (Z : Type v) [TopologicalSpace Y] [TopologicalSpace Z] :
    Set (Set C(Y, Z)) := {B | ∃ H : Set (Set Y), ∃ U : Set Z,
      CompactFamily H ∧ IsOpen U ∧ B = {f : C(Y, Z) | f ⁻¹' U ∈ H}}

def ib (Y : Type u) (Z : Type v) [TopologicalSpace Y] [TopologicalSpace Z] :
    TopologicalSpace C(Y, Z) := generateFrom (ibBasis Y Z)

/-- A compact set gives a Scott-open family of open supersets. -/
theorem compact_supersets {K : Set Y} (hK : IsCompact K) :
    CompactFamily {A | IsOpen A ∧ K ⊆ A} where
  opens _ h := h.1
  upper _ h _ hb hs := ⟨hb, h.2.trans hs⟩
  finite S op h := by
    have hc : K ⊆ ⋃₀ S := h.2
    rw [sUnion_eq_biUnion] at hc
    obtain ⟨F, sub, fin, cov⟩ := hK.elim_finite_subcover_image (c := id) op hc
    exact ⟨F, fin, sub, isOpen_sUnion (fun A hA => op A (sub hA)),
      by rw [sUnion_eq_biUnion]; exact cov⟩

/-- All compact-open opens are Isbell-open. -/
theorem ib_le_co : ib Y Z ≤ co Y Z := by
  apply le_generateFrom_iff_subset_isOpen.mpr
  rintro B ⟨K, U, hK, hU, rfl⟩
  refine @isOpen_generateFrom_of_mem _ (ibBasis Y Z) _ ⟨_, U, compact_supersets hK, hU, ?_⟩
  ext f
  exact ⟨fun h => ⟨hU.preimage (map_continuous f), h⟩, fun h => h.2⟩

/-- All Isbell opens satisfy the finite test. -/
theorem finest_le_ib : finest Y Z ≤ ib Y Z := by
  apply le_generateFrom_iff_subset_isOpen.mpr
  rintro B ⟨H, U, hH, hU, rfl⟩
  change DirectOpen _
  intro f hf R hR
  let S : Set (Set Y) := {V | (V, U) ∈ R}
  have eq : ⋃₀ S = f ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨V, hV, hy⟩
      exact (hR.1 _ hV).2.2 hy
    · intro hy
      obtain ⟨V, hyV, hV⟩ := hR.2 y U hU hy
      exact mem_sUnion.mpr ⟨V, hV, hyV⟩
  obtain ⟨F, fin, sub, cov⟩ :=
    hH.finite S (fun V hV => (hR.1 _ hV).1) (eq.symm ▸ (show f ⁻¹' U ∈ H from hf))
  refine ⟨(fun V => (V,U)) '' F, fin.image _, image_subset_iff.mpr sub, ?_⟩
  intro g hg
  refine hH.upper _ cov _ (hU.preimage (map_continuous g)) ?_
  rintro y ⟨V, hV, hy⟩
  exact hg _ (mem_image_of_mem _ hV) hy

/-- No Hausdorff condition is required for this compact neighborhood criterion. -/
def CompactBuffers (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, ∀ U : Set Y, IsOpen U → y ∈ U →
    ∃ V K : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ K ∧ IsCompact K ∧ K ⊆ U

theorem compactOpen_joint (h : CompactBuffers Y) :
    @Joint Y Z _ _ C(Y, Z) (co Y Z) id := by
  letI : TopologicalSpace C(Y, Z) := co Y Z
  apply continuous_def.mpr
  intro U hU
  refine isOpen_prod_iff.mpr fun f y hy => ?_
  obtain ⟨V, K, op, hyV, sub, comp, inner⟩ :=
    h y (f ⁻¹' U) (hU.preimage (map_continuous f)) hy
  exact ⟨box (K,U), V, @isOpen_generateFrom_of_mem _ (coBasis Y Z) _ ⟨K,U,comp,hU,rfl⟩,
    op, inner, hyV, fun _ hp => hp.1 (sub hp.2)⟩

/-- Problem 12. The three topologies agree for every target, in particular ℝ. -/
theorem harmonic_of_compactBuffers (h : CompactBuffers Y) :
    co Y Z = ib Y Z ∧ ib Y Z = finest Y Z := by
  have cmp : co Y Z ≤ finest Y Z := by
    intro W hW
    exact @DirectOpen.preimage Y Z _ _ W hW C(Y, Z) (co Y Z) id (compactOpen_joint h)
  exact ⟨le_antisymm (cmp.trans finest_le_ib) ib_le_co,
    le_antisymm (ib_le_co.trans cmp) finest_le_ib⟩

/-- The subspace on the two witnesses is homeomorphic to the Sierpiński space.
The open set U distinguishes them and the last condition excludes the reverse open. -/
def HasSierpinski (Z : Type v) [TopologicalSpace Z] : Prop :=
  ∃ a b : Z, ∃ U : Set Z, IsOpen U ∧ a ∈ U ∧ b ∉ U ∧
    ∀ B : Set Z, IsOpen B → b ∈ B → a ∈ B

variable {W : Type w} [TopologicalSpace W]

private theorem classifier (h : HasSierpinski Z) {U : Set W} (hU : IsOpen U) :
    ∃ e : W → Z, Continuous e ∧ ∃ D : Set Z, IsOpen D ∧ e ⁻¹' D = U := by
  classical
  obtain ⟨a,b,D,op,ha,hb,sp⟩ := h
  let e : W → Z := fun x => if x ∈ U then a else b
  refine ⟨e, continuous_def.mpr ?_, D, op, ?_⟩
  · intro B hB
    by_cases h₁ : b ∈ B
    · have eq : e ⁻¹' B = univ := by
        ext x
        by_cases hx : x ∈ U <;> simp [e, hx, h₁, sp B hB h₁]
      rw [eq]
      exact isOpen_univ
    · by_cases h₂ : a ∈ B
      · have eq : e ⁻¹' B = U := by
          ext x
          by_cases hx : x ∈ U <;> simp [e, hx, h₁, h₂]
        rwa [eq]
      · have eq : e ⁻¹' B = ∅ := by
          ext x
          by_cases hx : x ∈ U <;> simp [e, hx, h₁, h₂]
        rw [eq]
        exact isOpen_empty
  · ext x
    by_cases hx : x ∈ U <;> simp [e, hx, ha, hb]

private theorem post_co {e : W → Z} (he : Continuous e) :
    @Continuous _ _ (co Y W) (co Y Z)
      (fun f : C(Y, W) => (⟨e ∘ f, he.comp (map_continuous f)⟩ : C(Y, Z))) := by
  apply (@continuous_generateFrom_iff _ _ _ (co Y W) (coBasis Y Z)).mpr
  rintro _ ⟨K,D,hK,hD,rfl⟩
  exact @isOpen_generateFrom_of_mem _ (coBasis Y W) _
    ⟨K,e ⁻¹' D,hK,hD.preimage he,rfl⟩

/-- Problems 8 and 16(1). A Sierpiński subspace suffices without local finiteness.
The conclusion holds with any other target W. -/
theorem consonance_transfer (hs : HasSierpinski Z) (h : co Y Z = ib Y Z) :
    co Y W = ib Y W := by
  refine le_antisymm (le_generateFrom_iff_subset_isOpen.mpr ?_) ib_le_co
  rintro B ⟨H,U,hH,hU,rfl⟩
  obtain ⟨e,he,D,hD,eq⟩ := classifier hs hU
  have hB : @IsOpen _ (co Y Z) {f : C(Y,Z) | f ⁻¹' D ∈ H} := by
    rw [h]
    exact @isOpen_generateFrom_of_mem _ (ibBasis Y Z) _ ⟨H,D,hH,hD,rfl⟩
  rw [← eq]
  exact @Continuous.isOpen_preimage _ _ (co Y W) (co Y Z) _ (post_co he) _ hB

/-- Problem 14. The same condition on Z makes Z-harmonicity sufficient. -/
theorem consonance_of_harmonic (hs : HasSierpinski Z)
    (h : co Y Z = ib Y Z ∧ ib Y Z = finest Y Z) : co Y W = ib Y W :=
  consonance_transfer hs h.1

/-- If the source has a generic point and the target has no Sierpiński
pair, every open target set has empty or total preimage. Thus evaluation
for the compact-open topology reduces to evaluation at one point. -/
theorem harmonic_of_generic (hn : ¬ HasSierpinski Z) (p : Y)
    (hp : ∀ A : Set Y, IsOpen A → ∀ y ∈ A, p ∈ A) :
    co Y Z = ib Y Z ∧ ib Y Z = finest Y Z := by
  have hj : @Joint Y Z _ _ C(Y, Z) (co Y Z) id := by
    letI : TopologicalSpace C(Y, Z) := co Y Z
    apply continuous_def.mpr
    intro U hU
    have eq : (fun q : C(Y, Z) × Y => q.1 q.2) ⁻¹' U = Prod.fst ⁻¹' box ({p},U) := by
      ext ⟨g,y⟩
      constructor
      · intro hy x hx
        obtain rfl : x = p := hx
        exact hp _ (hU.preimage (map_continuous g)) y hy
      · intro h
        by_contra hy
        exact hn ⟨g p, g y, U, hU, h (mem_singleton _), hy,
          fun V op hV => hp _ (op.preimage (map_continuous g)) y hV⟩
    change IsOpen ((fun q : C(Y, Z) × Y => q.1 q.2) ⁻¹' U)
    rw [eq]
    exact (@isOpen_generateFrom_of_mem _ (coBasis Y Z) _
      ⟨{p},U,isCompact_singleton,hU,rfl⟩).preimage continuous_fst
  have cmp : co Y Z ≤ finest Y Z := by
    intro W hW
    exact @DirectOpen.preimage Y Z _ _ W hW C(Y, Z) (co Y Z) id hj
  exact ⟨le_antisymm (cmp.trans finest_le_ib) ib_le_co,
    le_antisymm (ib_le_co.trans cmp) finest_le_ib⟩

theorem co_eq_ib_of_generic (hn : ¬ HasSierpinski Z) (p : Y)
    (hp : ∀ A : Set Y, IsOpen A → ∀ y ∈ A, p ∈ A) : co Y Z = ib Y Z :=
  (harmonic_of_generic hn p hp).1

/-- Preimages along a continuous map pull a Scott test on the domain back to
a Scott test on the codomain. -/
theorem CompactFamily.lift {H : Set (Set Y)} (hH : CompactFamily H)
    {j : Y → W} (hj : Continuous j) :
    CompactFamily {V : Set W | IsOpen V ∧ j ⁻¹' V ∈ H} where
  opens _ h := h.1
  upper _ h _ op sub := ⟨op, hH.upper _ h.2 _ (op.preimage hj) (preimage_mono sub)⟩
  finite S op h := by
    let r : Set W → Set Y := fun V => j ⁻¹' V
    have eq (s : Set (Set W)) : ⋃₀ (r '' s) = j ⁻¹' (⋃₀ s) := by
      rw [sUnion_image, preimage_sUnion]
    obtain ⟨F, fin, sub, inH⟩ := hH.finite (r '' S)
      (by rintro _ ⟨V,hV,rfl⟩; exact (op V hV).preimage hj) (by rw [eq]; exact h.2)
    have sel : ∀ A : F, ∃ V ∈ S, r V = A.val := fun A => sub A.property
    choose k hk hke using sel
    letI : Finite F := fin
    refine ⟨range k, finite_range k, range_subset_iff.mpr hk,
      isOpen_sUnion (fun V hV => op V (range_subset_iff.mpr hk hV)), ?_⟩
    rw [← eq, show r '' range k = F from ?_]
    · exact inH
    ext A
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      rw [hke]
      exact a.property
    · exact fun hA => ⟨_,mem_range_self (⟨A,hA⟩ : F),hke _⟩

/-- Adjoin a generic point, retaining Y as a closed subspace. -/
def plus (Y : Type u) [TopologicalSpace Y] : TopologicalSpace (Option Y) where
  IsOpen U := IsOpen (some ⁻¹' U) ∧ ∀ x ∈ U, none ∈ U
  isOpen_univ := ⟨isOpen_univ, fun _ _ => mem_univ _⟩
  isOpen_inter _ _ h g :=
    ⟨h.1.inter g.1, fun x hx => ⟨h.2 x hx.1, g.2 x hx.2⟩⟩
  isOpen_sUnion S h := by
    constructor
    · rw [preimage_sUnion]
      exact isOpen_iUnion fun A => isOpen_iUnion fun hA => (h A hA).1
    · rintro x ⟨V,hV,hx⟩
      exact mem_sUnion.mpr ⟨V,hV,(h V hV).2 x hx⟩

section Generic

local instance instPlus : TopologicalSpace (Option Y) := plus Y

private theorem some_closed : Topology.IsClosedEmbedding (some : Y → Option Y) := by
  refine ⟨⟨⟨?_⟩, fun _ _ h => Option.some.inj h⟩, ⟨?_, ?_⟩⟩
  · apply TopologicalSpace.ext
    funext V
    apply propext
    constructor
    · intro hV
      refine ⟨insert none (some '' V), ⟨?_, fun _ _ => mem_insert _ _⟩, ?_⟩
      · rw [show some ⁻¹' insert none (some '' V) = V from by ext; simp]
        exact hV
      · ext y
        simp
    · rintro ⟨U, hU, rfl⟩
      exact hU.1
  · rw [show some ⁻¹' (range (some : Y → Option Y))ᶜ = ∅ from by ext; simp]
    exact isOpen_empty
  · simp

private def extendOpen (f : C(Y,Prop)) : C(Option Y,Prop) where
  toFun := fun x => match x with | none => True | some a => f a
  continuous_toFun := continuous_Prop.mpr ⟨continuous_Prop.mp (map_continuous f), fun _ _ => trivial⟩

private theorem extend_co :
    @Continuous _ _ (co Y Prop) (co (Option Y) Prop) extendOpen := by
  apply (@continuous_generateFrom_iff _ _ _ (co Y Prop) (coBasis (Option Y) Prop)).mpr
  rintro _ ⟨K,U,hK,hU,rfl⟩
  by_cases hn : none ∈ K → True ∈ U
  · have eq : extendOpen ⁻¹' box (K,U) = box (some ⁻¹' K,U) := by
      ext f
      constructor
      · exact fun h y hy => h (show some y ∈ K from hy)
      · intro h y hy
        cases y with
        | none => exact hn hy
        | some a => exact h (show a ∈ some ⁻¹' K from hy)
    rw [eq]
    exact @isOpen_generateFrom_of_mem _ (coBasis Y Prop) _
      ⟨_,U,some_closed.isCompact_preimage hK,hU,rfl⟩
  · have eq : extendOpen ⁻¹' box (K,U) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro f hf
      exact hn fun h => hf (show none ∈ K from h)
    rw [eq]
    exact @isOpen_empty _ (co Y Prop)

theorem consonance_from_plus (h : co (Option Y) Prop = ib (Option Y) Prop) :
    co Y Prop = ib Y Prop := by
  refine le_antisymm (le_generateFrom_iff_subset_isOpen.mpr ?_) ib_le_co
  rintro B ⟨H,U,hH,hU,rfl⟩
  let G := {V : Set (Option Y) | IsOpen V ∧ some ⁻¹' V ∈ H}
  have ho : @IsOpen _ (co (Option Y) Prop) {f : C(Option Y,Prop) | f ⁻¹' U ∈ G} := by
    rw [h]
    exact @isOpen_generateFrom_of_mem _ (ibBasis _ _) _
      ⟨G,U,hH.lift some_closed.continuous,hU,rfl⟩
  have eq : {f : C(Y, Prop) | f ⁻¹' U ∈ H} =
      extendOpen ⁻¹' {f : C(Option Y, Prop) | f ⁻¹' U ∈ G} := by
    ext f
    exact ⟨fun hf => ⟨hU.preimage (map_continuous (extendOpen f)), hf⟩, fun hf => hf.2⟩
  rw [eq]
  exact @Continuous.isOpen_preimage _ _ (co Y Prop) (co (Option Y) Prop) _
    extend_co _ ho

/-- A compact-open neighborhood of the constant true map contains all
indicators of open sets containing some fixed compact set. -/
private theorem compact_test {B : Set C(Y,Prop)} (op : @IsOpen _ (co Y Prop) B)
    (ht : (⟨fun _ => True, continuous_const⟩ : C(Y,Prop)) ∈ B) :
    ∃ K : Set Y, IsCompact K ∧ ∀ g : C(Y,Prop), (∀ y ∈ K, g y) → g ∈ B := by
  change GenerateOpen (coBasis Y Prop) B at op
  induction op with
  | basic _ hb =>
    obtain ⟨K,U,hK,_,rfl⟩ := hb
    refine ⟨K,hK,fun g hg y hy => ?_⟩
    change g y ∈ U
    rw [eq_true (hg y hy)]
    exact ht hy
  | univ => exact ⟨∅,isCompact_empty,fun _ _ => mem_univ _⟩
  | inter _ _ _ _ ih ih' =>
    obtain ⟨K,hK,k⟩ := ih ht.1
    obtain ⟨L,hL,l⟩ := ih' ht.2
    exact ⟨K ∪ L,hK.union hL,fun g h =>
      ⟨k g (fun y hy => h y (Or.inl hy)),l g (fun y hy => h y (Or.inr hy))⟩⟩
  | sUnion _ _ ih =>
    obtain ⟨A,hA,h⟩ := mem_sUnion.mp ht
    obtain ⟨K,hK,k⟩ := ih A hA h
    exact ⟨K,hK,fun g hg => mem_sUnion.mpr ⟨A,hA,k g hg⟩⟩

section Columns

variable {ι : Type u}

/-- Every nonempty open set is cofinite in all but finitely many columns. -/
def columnTopology (ι : Type u) : TopologicalSpace (ι × ι) where
  IsOpen U := U.Nonempty → {i : ι | {j : ι | (i,j) ∉ U}.Infinite}.Finite
  isOpen_univ _ := by simp
  isOpen_inter U V hu hv := by
    rintro ⟨x,hx,hx'⟩
    refine ((hu ⟨x,hx⟩).union (hv ⟨x,hx'⟩)).subset ?_
    intro i hi
    by_contra hn
    simp only [mem_union,mem_setOf_eq,not_or,not_infinite] at hn
    exact hi ((hn.1.union hn.2).subset (fun j hj => not_and_or.mp hj))
  isOpen_sUnion S h := by
    rintro ⟨x,hx⟩
    obtain ⟨U,hU,hxU⟩ := mem_sUnion.mp hx
    refine (h U hU ⟨x,hxU⟩).subset ?_
    exact fun i hi hfin => hi (hfin.subset fun j hj hjU =>
      hj (mem_sUnion.mpr ⟨U,hU,hjU⟩))

local instance instColumns : TopologicalSpace (ι × ι) := columnTopology ι

variable [Infinite ι]

/-- Meeting all columns is a Scott-open condition. A single nonempty
member of a cover already meets all but finitely many columns. -/
private theorem meet_columns : CompactFamily
    {U : Set (ι × ι) | IsOpen U ∧ ∀ i, ∃ j, (i,j) ∈ U} where
  opens _ h := h.1
  upper _ h _ op sub := ⟨op,fun i => (h.2 i).imp fun _ hj => sub hj⟩
  finite S op h := by
    classical
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    obtain ⟨j,hj⟩ := h.2 i
    obtain ⟨A,hA,ha⟩ := mem_sUnion.mp hj
    let E := {k : ι | {l : ι | (k,l) ∉ A}.Infinite}
    have fin : E.Finite := op A hA ⟨(i,j),ha⟩
    have witnesses (k : E) : ∃ U ∈ S, ∃ l, (k.val,l) ∈ U := by
      obtain ⟨l,hl⟩ := h.2 k.val
      obtain ⟨U,hU,hu⟩ := mem_sUnion.mp hl
      exact ⟨U,hU,l,hu⟩
    choose f hf hhit using witnesses
    letI : Finite E := fin
    have sub : insert A (range f) ⊆ S := insert_subset hA (range_subset_iff.mpr hf)
    refine ⟨_,(finite_range f).insert A,sub,isOpen_sUnion (fun U hu => op U (sub hu)),?_⟩
    intro k
    by_cases hk : k ∈ E
    · obtain ⟨l,hl⟩ := hhit ⟨k,hk⟩
      exact ⟨l,mem_sUnion.mpr ⟨_,Or.inr (mem_range_self _),hl⟩⟩
    · have hfin : {l : ι | (k,l) ∉ A}.Finite := not_infinite.mp hk
      obtain ⟨l,hl⟩ := hfin.exists_notMem
      exact ⟨l,mem_sUnion.mpr ⟨A,mem_insert _ _,not_not.mp hl⟩⟩

/-- A compact set misses some column. Otherwise omit a chosen point in
each column and restore one whole column per member of an open cover. -/
private theorem missing_column {K : Set (ι × ι)} (hK : IsCompact K) :
    ∃ i : ι, ∀ j, (i,j) ∉ K := by
  classical
  by_contra! h
  choose f hf using h
  let V (i : ι) := {x : ι × ι | x.1 = i ∨ x.2 ≠ f x.1}
  have vo (i : ι) : IsOpen (V i) := by
    intro _
    refine finite_empty.subset ?_
    intro k hk
    exact hk ((finite_singleton (f k)).subset fun l hl => by
      exact not_not.mp fun ne => hl (Or.inr ne))
  obtain ⟨F,cov⟩ := hK.elim_finite_subcover V vo
    (fun x _ => mem_iUnion.mpr ⟨x.1,Or.inl rfl⟩)
  obtain ⟨i,hi⟩ := F.finite_toSet.exists_notMem
  obtain ⟨k,hk,hik⟩ := mem_iUnion₂.mp (cov (hf i))
  exact hi ((show i = k from hik.resolve_right (fun ne => ne rfl)) ▸ hk)

/-- An explicit dissonant space in every universe. -/
theorem column_dissonant (ι : Type u) [Infinite ι] :
    @co (ι × ι) Prop (columnTopology ι) _ ≠ @ib (ι × ι) Prop (columnTopology ι) _ := by
  let H := {U : Set (ι × ι) | IsOpen U ∧ ∀ i, ∃ j, (i,j) ∈ U}
  let B := {g : C(ι × ι,Prop) | g ⁻¹' {True} ∈ H}
  intro h
  have op : @IsOpen _ (co (ι × ι) Prop) B := by
    rw [h]
    exact @isOpen_generateFrom_of_mem _ (ibBasis _ _) _
      ⟨H,{True},meet_columns,isOpen_singleton_true,rfl⟩
  obtain ⟨K,hK,k⟩ := compact_test op ⟨isOpen_singleton_true.preimage continuous_const,
    fun i => ⟨i,rfl⟩⟩
  obtain ⟨i,hi⟩ := missing_column hK
  have vo : IsOpen {x : ι × ι | x.1 ≠ i} := by
    intro _
    refine (finite_singleton i).subset ?_
    intro l hl
    by_contra ne
    exact hl (finite_empty.subset fun j hj => hj ne)
  let g : C(ι × ι,Prop) := ⟨fun x => x.1 ≠ i,continuous_Prop.mpr vo⟩
  have hg : g ∈ B := k g (by rintro ⟨l,j⟩ hj (rfl : l = i); exact hi j hj)
  obtain ⟨j,hj⟩ := hg.2 i
  exact (of_eq_true (show (i ≠ i) = True from hj)) rfl

end Columns

/-- Problem 14, uniform version. Classify the targets for which
Z-harmonicity implies consonance for every source. -/
theorem problem14_uniform_iff :
    (∀ (T : Type u) [TopologicalSpace T],
      (co T Z = ib T Z ∧ ib T Z = finest T Z) → co T Prop = ib T Prop) ↔
      HasSierpinski Z := by
  constructor
  · intro test
    by_contra hn
    let ι := ULift.{u} ℕ
    letI : TopologicalSpace (ι × ι) := columnTopology ι
    exact column_dissonant ι (consonance_from_plus
      (test (Option (ι × ι)) (harmonic_of_generic hn none (fun _ op => op.2))))
  · exact fun hs _ _ h => consonance_of_harmonic hs h

/-- Problem 8. The detecting targets are precisely those containing a
Sierpiński pair. The quantifier includes non-Hausdorff source spaces. -/
theorem problem8_iff :
    (∀ (T : Type u) [TopologicalSpace T], co T Z = ib T Z → co T Prop = ib T Prop) ↔
      HasSierpinski Z := by
  constructor
  · intro test
    exact problem14_uniform_iff.{u,v}.mp (fun T _ h => test T h.1)
  · exact fun hs _ _ h => consonance_transfer hs h

/-- In particular, even a one-point Alexandroff target does not detect
consonance. -/
theorem problem8_subsingleton [Subsingleton Z] :
    ¬ (∀ (T : Type u) [TopologicalSpace T], co T Z = ib T Z → co T Prop = ib T Prop) := by
  intro test
  obtain ⟨a,b,_,_,ha,hb,_⟩ := problem8_iff.mp test
  exact hb (Subsingleton.elim a b ▸ ha)

end Generic

section Relative

/-- A class of test spaces in a fixed universe. -/
abbrev TestClass := ∀ X : Type w, TopologicalSpace X → Prop

def Splits (A : TestClass.{w}) (t : TopologicalSpace C(Y,Z)) : Prop :=
  ∀ (X : Type w) (s : TopologicalSpace X), A X s → ∀ h : X → C(Y,Z),
    @Joint Y Z _ _ X s h → @Continuous _ _ s t h

def Admits (A : TestClass.{w}) (t : TopologicalSpace C(Y,Z)) : Prop :=
  ∀ (X : Type w) (s : TopologicalSpace X), A X s → ∀ h : X → C(Y,Z),
    @Continuous _ _ s t h → @Joint Y Z _ _ X s h

/-- Final topologies of all jointly continuous families from the test class. -/
def good (A : TestClass.{w}) (Y : Type u) (Z : Type v)
    [TopologicalSpace Y] [TopologicalSpace Z] : Set (TopologicalSpace C(Y,Z)) :=
  {t | ∃ (X : Type w) (s : TopologicalSpace X), A X s ∧ ∃ h : X → C(Y,Z),
    @Joint Y Z _ _ X s h ∧ t = coinduced h s}

/-- Final topologies of all families whose uncurried functions fail continuity. -/
def bad (A : TestClass.{w}) (Y : Type u) (Z : Type v)
    [TopologicalSpace Y] [TopologicalSpace Z] : Set (TopologicalSpace C(Y,Z)) :=
  {t | ∃ (X : Type w) (s : TopologicalSpace X), A X s ∧ ∃ h : X → C(Y,Z),
    ¬ @Joint Y Z _ _ X s h ∧ t = coinduced h s}

theorem splits_iff (A : TestClass.{w}) (t : TopologicalSpace C(Y,Z)) :
    Splits A t ↔ sSup (good A Y Z) ≤ t := by
  rw [sSup_le_iff]
  constructor
  · rintro ha _ ⟨X,s,hs,h,hj,rfl⟩
    exact (@continuous_iff_coinduced_le _ _ h s t).mp (ha X s hs h hj)
  · intro h X s hs k hj
    exact (@continuous_iff_coinduced_le _ _ k s t).mpr (h _ ⟨X,s,hs,k,hj,rfl⟩)

theorem admits_iff (A : TestClass.{w}) (t : TopologicalSpace C(Y,Z)) :
    Admits A t ↔ ∀ b ∈ bad A Y Z, ¬ b ≤ t := by
  constructor
  · rintro ha _ ⟨X,s,hs,h,hj,rfl⟩ hb
    exact hj (ha X s hs h ((@continuous_iff_coinduced_le _ _ h s t).mpr hb))
  · intro h X s hs k hc
    by_contra hn
    exact h _ ⟨X,s,hs,k,hn,rfl⟩ ((@continuous_iff_coinduced_le _ _ k s t).mp hc)

/-- Each failure in A is witnessed by a failure in B with at least as many
open preimages. -/
def Detects (A B : TestClass.{w}) (Y : Type u) (Z : Type v)
    [TopologicalSpace Y] [TopologicalSpace Z] : Prop :=
  ∀ t ∈ bad A Y Z, ∃ s ∈ bad B Y Z, s ≤ t

theorem detects_iff (A B : TestClass.{w}) :
    Detects A B Y Z ↔ ∀ t : TopologicalSpace C(Y,Z), Admits B t → Admits A t := by
  constructor
  · intro h t ht
    refine (admits_iff A t).mpr ?_
    intro b hb hbt
    obtain ⟨s,hs,hsb⟩ := h b hb
    exact (admits_iff B t).mp ht s hs (hsb.trans hbt)
  · intro h t ht
    by_contra hn
    have hB := (admits_iff B t).mpr fun b hb hbt => hn ⟨b,hb,hbt⟩
    exact (admits_iff A t).mp (h t hB) t ht le_rfl

/-- Problems 3 and 4. Set A to a singleton, and B to a given class or all
spaces. The right side needs no search over arbitrary function-space topologies. -/
theorem equivalent_iff (A B : TestClass.{w}) :
    (∀ t : TopologicalSpace C(Y,Z), (Splits A t ↔ Splits B t) ∧
      (Admits A t ↔ Admits B t)) ↔
    sSup (good A Y Z) = sSup (good B Y Z) ∧ Detects A B Y Z ∧ Detects B A Y Z := by
  constructor
  · intro h
    refine ⟨le_antisymm ?_ ?_, (detects_iff A B).mpr (fun t => (h t).2.mpr),
      (detects_iff B A).mpr (fun t => (h t).2.mp)⟩
    · exact (splits_iff A _).mp ((h _).1.mpr ((splits_iff B _).mpr le_rfl))
    · exact (splits_iff B _).mp ((h _).1.mp ((splits_iff A _).mpr le_rfl))
  · rintro ⟨e,ab,ba⟩ t
    refine ⟨?_, (detects_iff B A).mp ba t, (detects_iff A B).mp ab t⟩
    rw [splits_iff, splits_iff, e]

/-- Problem 5. Membership of the greatest splitting topology can be tested
using just the intersection of the final topologies of the good families. -/
theorem class_membership_iff (A : TestClass.{max u v}) :
    (∃ t : TopologicalSpace C(Y,Z), A _ t ∧ Splits A t ∧
      ∀ s, Splits A s → t ≤ s) ↔ A _ (sSup (good A Y Z)) := by
  constructor
  · rintro ⟨t,ht,sp,gr⟩
    have e : t = sSup (good A Y Z) :=
      le_antisymm (gr _ ((splits_iff A _).mpr le_rfl)) ((splits_iff A _).mp sp)
    rwa [← e]
  · exact fun h => ⟨_,h,(splits_iff A _).mpr le_rfl,fun _ => (splits_iff A _).mp⟩

/-- Problem 6. The additional test is that no bad final topology refines
the intersection of the good ones. -/
theorem admissible_membership_iff (A : TestClass.{max u v}) :
    (∃ t : TopologicalSpace C(Y,Z), A _ t ∧ Splits A t ∧
      (∀ s, Splits A s → t ≤ s) ∧ Admits A t) ↔
    A _ (sSup (good A Y Z)) ∧ ∀ b ∈ bad A Y Z, ¬ b ≤ sSup (good A Y Z) := by
  constructor
  · rintro ⟨t,ht,sp,gr,ad⟩
    have e : t = sSup (good A Y Z) :=
      le_antisymm (gr _ ((splits_iff A _).mpr le_rfl)) ((splits_iff A _).mp sp)
    rw [← e]
    exact ⟨ht,(admits_iff A _).mp ad⟩
  · exact fun h => ⟨_,h.1,(splits_iff A _).mpr le_rfl,fun _ => (splits_iff A _).mp,
      (admits_iff A _).mpr h.2⟩

end Relative

end TopologyII.FunctionSpaces

#print axioms TopologyII.FunctionSpaces.splitting_iff_transpose
#print axioms TopologyII.FunctionSpaces.directOpen_of_splitting
#print axioms TopologyII.FunctionSpaces.DirectOpen.preimage
#print axioms TopologyII.FunctionSpaces.finest_splitting
#print axioms TopologyII.FunctionSpaces.finest_is_greatest
#print axioms TopologyII.FunctionSpaces.compact_supersets
#print axioms TopologyII.FunctionSpaces.ib_le_co
#print axioms TopologyII.FunctionSpaces.finest_le_ib
#print axioms TopologyII.FunctionSpaces.compactOpen_joint
#print axioms TopologyII.FunctionSpaces.harmonic_of_compactBuffers
#print axioms TopologyII.FunctionSpaces.consonance_transfer
#print axioms TopologyII.FunctionSpaces.consonance_of_harmonic
#print axioms TopologyII.FunctionSpaces.harmonic_of_generic
#print axioms TopologyII.FunctionSpaces.co_eq_ib_of_generic
#print axioms TopologyII.FunctionSpaces.CompactFamily.lift
#print axioms TopologyII.FunctionSpaces.consonance_from_plus
#print axioms TopologyII.FunctionSpaces.column_dissonant
#print axioms TopologyII.FunctionSpaces.problem14_uniform_iff
#print axioms TopologyII.FunctionSpaces.problem8_iff
#print axioms TopologyII.FunctionSpaces.problem8_subsingleton
#print axioms TopologyII.FunctionSpaces.splits_iff
#print axioms TopologyII.FunctionSpaces.admits_iff
#print axioms TopologyII.FunctionSpaces.detects_iff
#print axioms TopologyII.FunctionSpaces.equivalent_iff
#print axioms TopologyII.FunctionSpaces.class_membership_iff
#print axioms TopologyII.FunctionSpaces.admissible_membership_iff
