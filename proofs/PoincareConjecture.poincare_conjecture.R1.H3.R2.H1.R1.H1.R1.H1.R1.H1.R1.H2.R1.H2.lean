import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
/-!
Proof of the step `H2` of the reduction above: a simplex is not PL homeomorphic to the boundary of the
next simplex. The development below is derived from `liao9yuan/differential-geometry-mathdb`
(`9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`, Apache-2.0, Copyright (c) 2026 DifferentialGeometry
contributors), cut to what this theorem needs, with Mathlib definitions backported where the site's
Mathlib differs (credits below). The bridge at the end restates the result in the form of `H2`.
-/
/- Compatibility shims backported from Mathlib (Apache 2.0). Topology part: Copyright (c) 2026 Joël Riou, Mathlib/Geometry/Convex/ConvexSpace/Topology.lean. -/
/- Singular simplicial set, geometric realization and singular homology built on Convexity.StdSimplex (primed names below): backported from Mathlib (Apache 2.0), Copyright (c) 2023-2026 Johan Commelin, Kim Morrison, Adam Topaz, Andrew Yang, Joël Riou, Fabian Odermatt. -/
section

theorem ite_eq_left {α} {p : Prop} {_ : Decidable p} {a b : α} (h : p) : (if p then a else b) = a := if_pos h
theorem ite_eq_right {α} {p : Prop} {_ : Decidable p} {a b : α} (h : ¬p) : (if p then a else b) = b := if_neg h
theorem dite_eq_left {α} {p : Prop} {_ : Decidable p} {a : p → α} {b : ¬p → α} (h : p) :
    dite p a b = a h := dif_pos h
theorem dite_eq_right {α} {p : Prop} {_ : Decidable p} {a : p → α} {b : ¬p → α} (h : ¬p) :
    dite p a b = b h := dif_neg h

theorem Finsupp.mapDomain_fintype {α β M : Type*} [AddCommMonoid M] [Fintype α] (f : α → β)
    (g : α →₀ M) : Finsupp.mapDomain f g = ∑ a, Finsupp.single (f a) (g a) :=
  Finsupp.sum_fintype _ _ (by simp)

lemma Finsupp.sum_finsetSum {ι α A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (f : ι → (α →₀ A)) (s : Finset ι) (g : α → A → B)
    (h₁ : ∀ a, g a 0 = 0)
    (h₂ : ∀ a m₁ m₂, g a (m₁ + m₂) = g a m₁ + g a m₂) :
    (∑ i ∈ s, f i).sum g = ∑ i ∈ s, (f i).sum g :=
  map_sum (Finsupp.liftAddHom (fun a ↦ { toFun := g a, map_zero' := h₁ a, map_add' := h₂ a })) f s

lemma Finset.sum_eq_of_subset {ι M : Type*} [AddCommMonoid M]
    {s₁ s₂ : Finset ι} (h : s₁ ⊆ s₂) (f : ι → M) (hf : ∀ (i : ι), i ∈ s₂ → i ∉ s₁ → f i = 0) :
    ∑ i ∈ s₁, f i = ∑ i ∈ s₂, f i := by
  classical
  exact Finset.sum_subset h (fun i h2 h1 ↦ hf i h2 h1)

namespace Convexity.StdSimplex
open Finsupp
variable {R : Type*} [PartialOrder R] [Semiring R] {X Y Z : Type*}

@[simp]
lemma total_of_fintype [Fintype X] (w : StdSimplex R X) :
    ∑ i, w.weights i = 1 := by
  have := w.total
  rwa [Finsupp.sum_fintype _ _ (by simp)] at this

lemma range_toFun_comp_weights [Fintype X] :
    Set.range (fun t ↦ t.weights : StdSimplex R X → (X → R)) =
    (⋂ (i : X), { s | 0 ≤ s i }) ∩ { s | ∑ i, s i = 1 } := by
  ext s
  simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.weights_nonneg, by simp⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨{
      weights := Finsupp.equivFunOnFinite.symm s
      nonneg := fun m ↦ by simpa using h₁ m
      total := by simpa [Finsupp.sum_fintype] }, by simp⟩

variable [IsStrictOrderedRing R]
lemma map_id' : map (R := R) (id : X → X) = id := by funext f; exact map_id f

lemma map_comp' (g₁ : X → Y) (g₂ : Y → Z) :
    map (R := R) (g₂ ∘ g₁) = map g₂ ∘ map g₁ := by
  funext f; exact map_comp f g₁ g₂
lemma mem_range_map_iff
    (f : X → Y) (s : StdSimplex R Y) :
    s ∈ Set.range (map f) ↔ ∀ (x : Y), x ∉ Set.range f → s.weights x = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨s, rfl⟩
    intro x hx
    simpa using Finsupp.mapDomain_of_notMem_range s.weights x hx
  · have (i : s.weights.support) : ∃ (m : X), f m = i := by grind
    choose m hm using this
    refine ⟨{
      weights := ∑ (y : s.weights.support), .single (m y) (s.weights y)
      nonneg x := by
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.coe_zero, Pi.zero_apply]
        refine Finset.sum_nonneg fun y ↦ ?_
        obtain rfl | hy := eq_or_ne (m y) x <;> simp [*]
      total := by
        rw [Finsupp.sum_finsetSum _ _ _ (by simp) (by simp), ← s.total]
        conv_rhs => dsimp [Finsupp.sum]; rw [← Finset.sum_attach]
        congr
        ext
        simp }, ?_⟩
    ext y
    by_cases hy : y ∈ s.weights.support
    · simp only [Finset.univ_eq_attach, weights_map, Finsupp.mapDomain, Finsupp.sum_apply]
      rw [Finsupp.sum_finsetSum _ _ _ (by simp) (by simp),
        Finset.sum_eq_single ⟨y, hy⟩ ?_ (by simp)]
      · simp [hm]
      · intro z hz hz'
        simp only [hm, Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply,
          Finsupp.sum_single_index]
        aesop
    · rw [Finsupp.notMem_support_iff] at hy
      rw [hy]
      refine Finsupp.mapDomain_of_not_mem_image_support ?_
      simp only [Finset.univ_eq_attach, Set.mem_image, SetLike.mem_coe, Finsupp.mem_support_iff,
        Finsupp.coe_finsetSum, Finset.sum_apply, ne_eq, not_exists, not_and]
      intro x hx rfl
      refine hx (Finset.sum_eq_zero (fun z hz ↦ Finsupp.single_eq_of_ne ?_))
      intro rfl
      simp only [hm, ← Finsupp.notMem_support_iff] at hy
      exact hy z.prop
end Convexity.StdSimplex

universe u v

open Topology

variable (R : Type u) [PartialOrder R] [Ring R] [TopologicalSpace R]

namespace Convexity.StdSimplex

/-- The topology on `StdSimplex R ι` that is induced by the embedding
`StdSimplex R ι → (ι → R)`. This is the correct topoplogy only when
`ι` is finite, see `StdSimplex.isEmbedding_toFun_comp_weights`. -/
abbrev topologicalSpaceInduced (ι : Type*) : TopologicalSpace (StdSimplex R ι) :=
  .induced (fun t ↦ t.weights : StdSimplex R ι → ι → R) inferInstance

namespace topologicalSpaceInduced

local instance instLocal (ι : Type*) : TopologicalSpace (StdSimplex R ι) :=
  topologicalSpaceInduced R ι

lemma continuous_iff {T ι : Type*} [TopologicalSpace T] (f : T → StdSimplex R ι) :
    Continuous f ↔ ∀ (i : ι), Continuous (fun t ↦ (f t).weights i) := by
  rw [continuous_induced_rng]
  exact continuous_pi_iff

lemma continuous_weights_apply {ι : Type*} (i : ι) :
    Continuous (fun (t : StdSimplex R ι) ↦ t.weights i) :=
  (continuous_apply i).comp continuous_induced_dom

open Classical in
lemma continuous_map_weights_apply
    [IsStrictOrderedRing R] [IsTopologicalRing R] {ι₁ ι₂ : Type*}
    [Finite ι₁] (f : ι₁ → ι₂) (i₂ : ι₂) :
    Continuous (fun t ↦ (map (R := R) f t).weights i₂) := by
  have := Fintype.ofFinite ι₁
  have (t : StdSimplex R ι₁) :
      (map (R := R) f t).weights i₂ =
        ∑ i₁ with f i₁ = i₂, t.weights i₁ := by
    rw [weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply,
      ← Finset.sum_eq_of_subset (s₁ := { i₁ | f i₁ = i₂}) (by simp)
        _ (fun i₁ _ hi₁ ↦ Finsupp.single_eq_of_ne' (by simpa using hi₁))]
    refine Finset.sum_congr rfl (fun i₁ hi₁ ↦ ?_)
    obtain rfl : f i₁ = i₂ := by simpa using hi₁
    simp
  simp only [this]
  exact continuous_finsetSum _ (fun i₁ _ ↦ continuous_weights_apply R i₁)

lemma continuous_map [IsStrictOrderedRing R] [IsTopologicalRing R]
    {ι₁ ι₂ : Type*} [Finite ι₁] (f : ι₁ → ι₂) :
    Continuous (map (R := R) f) := by
  rw [continuous_iff]
  exact fun i ↦ continuous_map_weights_apply R f i

end topologicalSpaceInduced

variable [IsStrictOrderedRing R] [IsTopologicalRing R]

/-- This is the topology on `StdSimplex R M` when `M` is a possibly
infinite type. The lemma `StdSimplex.continuous_iff` shows that
this topology is characterized by the fact that a map `f` from
`StdSimplex R M` is continuous iff for any map `g : ι → M`
with a finite `ι`, the composition `f ∘ map g : StdSimplex R ι → _`
is continuous, where `StdSimplex R ι` is equipped with the
topology that is induced by the embedding `StdSimplex R ι → (ι → R)`. -/
noncomputable instance topologicalSpace (M : Type v) :
    TopologicalSpace (StdSimplex R M) :=
  ⨆ (ι : Type v) (_ : Finite ι) (f : ι → M), .coinduced (map f) (topologicalSpaceInduced R ι)

lemma topologicalSpace_eq (M : Type v) [Finite M] :
    topologicalSpace R M = topologicalSpaceInduced _ _ := by
  refine le_antisymm ?_ ?_
  · exact iSup_le (fun ι ↦ iSup_le (fun _ ↦ iSup_le
      (fun f ↦ (topologicalSpaceInduced.continuous_map R f).coinduced_le)))
  · refine le_trans ?_ (le_iSup _ M)
    refine le_trans ?_ (le_iSup _ (by assumption))
    refine le_trans ?_ (le_iSup _ id)
    rw [map_id']
    rfl

variable {R} in
lemma continuous_iff
    {M : Type v} {T : Type*} [TopologicalSpace T] (f : StdSimplex R M → T) :
    Continuous f ↔
      ∀ (ι : Type v) [Finite ι] (g : ι → M), Continuous (f ∘ map g) := by
  rw [continuous_iSup_dom]
  refine forall_congr' (fun ι ↦ ?_)
  rw [continuous_iSup_dom]
  refine forall_congr' (fun _ ↦ ?_)
  rw [continuous_iSup_dom]
  refine forall_congr' (fun M ↦ ?_)
  rw [continuous_coinduced_dom, topologicalSpace_eq]

lemma continuous_map {M : Type*} {N : Type v} (f : M → N) :
    Continuous (map (R := R) f) := by
  wlog h : Finite M generalizing M
  · rw [continuous_iff]
    intro ι _ g
    rw [← map_comp']
    exact this (f ∘ g) inferInstance
  have H {ι : Type v} [Finite ι] (g : ι → N) : Continuous (map (R := R) g) := by
    rw [continuous_iff_coinduced_le]
    refine le_trans ?_ (le_iSup _ ι)
    refine le_trans ?_ (le_iSup _ (by assumption))
    refine le_trans ?_ (le_iSup _ g)
    rw [topologicalSpace_eq]
  obtain ⟨ι, _, ⟨e⟩⟩ : ∃ (ι : Type v) (_ : Finite ι), Nonempty (M ≃ ι) :=
    ⟨_, inferInstance, ⟨(Finite.equivFin M).trans Equiv.ulift.{v}.symm⟩⟩
  have : Continuous (map (R := R) e) := by
    rw [topologicalSpace_eq, topologicalSpace_eq]
    apply topologicalSpaceInduced.continuous_map
  convert (H (f ∘ e.symm)).comp this
  rw [← map_comp', Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

open Classical in
/-- Same as `StdSimplex.continuous_iff` but we only consider inclusions of
finite subsets of `M` instead of all maps `ι → M` for arbitrary finite types `ι`. -/
lemma continuous_iff'
    {M T : Type*} [TopologicalSpace T] (f : StdSimplex R M → T) :
    Continuous f ↔ ∀ (s : Finset M), Continuous (f ∘ map (Subtype.val : s → M)) := by
  rw [continuous_iff]
  refine ⟨fun h s ↦ h _ _, fun h ι _ g ↦ ?_⟩
  have := Fintype.ofFinite ι
  have := (h (Finset.image g .univ)).comp (continuous_map R (fun i ↦ ⟨g i, by grind⟩))
  rwa [Function.comp_assoc, ← map_comp'] at this

open topologicalSpaceInduced in
lemma continuous_weights_apply {M : Type*} (m : M) :
    Continuous (fun (t : StdSimplex R M) ↦ t.weights m) := by
  rw [continuous_iff]
  intro ι _ g
  rw [topologicalSpace_eq]
  exact continuous_map_weights_apply R g m

lemma isEmbedding_toFun_comp_weights (M : Type*) [Finite M] :
    IsEmbedding (fun t ↦ t.weights : StdSimplex R M → M → R) where
  eq_induced := by rw [topologicalSpace_eq]
  injective _ _ h := by ext; apply congr_fun h

lemma isClosedEmbedding_toFun_comp_weights
    [OrderClosedTopology R] (M : Type*) [Finite M] :
    IsClosedEmbedding (fun t ↦ t.weights : StdSimplex R M → M → R) where
  toIsEmbedding := isEmbedding_toFun_comp_weights R M
  isClosed_range := by
    have := Fintype.ofFinite M
    rw [range_toFun_comp_weights]
    refine IsClosed.inter (isClosed_iInter (fun _ ↦ isClosed_le ?_ ?_))
      (isClosed_eq ?_ ?_)
    all_goals fun_prop

end Convexity.StdSimplex

theorem Homeomorph.locallyPathConnectedSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyPathConnectedSpace X] (h : X ≃ₜ Y) : LocallyPathConnectedSpace Y :=
  h.symm.isOpenEmbedding.locallyPathConnectedSpace

theorem finiteDimensional_iff_finite (k : Type*) {V P ι : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] [AddTorsor V P] {p : ι → P} (hi : AffineIndependent k p) :
    FiniteDimensional k (vectorSpan k (Set.range p)) ↔ Finite ι := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ finiteDimensional_vectorSpan_range _ _⟩
  nontriviality ι; inhabit ι
  rw [affineIndependent_iff_linearIndependent_vsub k p default] at hi
  refine (Set.finite_singleton default).finite_of_compl (Set.finite_coe_iff.mp ?_)
  exact (LinearIndependent.of_comp (vectorSpan k (Set.range p)).subtype
    (v := fun i : {x : ι // x ≠ default} => (⟨p i -ᵥ p default,
      vsub_mem_vectorSpan k (Set.mem_range_self _) (Set.mem_range_self _)⟩ : vectorSpan k (Set.range p))) hi).finite

theorem finiteDimensional_iff_setFinite (k : Type*) {V P ι : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] [AddTorsor V P] {s : Set ι} {f : s → P}
    (hi : AffineIndependent k f) : FiniteDimensional k (vectorSpan k (Set.range f)) ↔ s.Finite := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · exact @s.toFinite _ (finiteDimensional_iff_finite k hi |>.mp inferInstance)
  · have := h.to_subtype
    exact finiteDimensional_vectorSpan_range k f

instance stdSimplex.contractibleSpace' {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ContractibleSpace (stdSimplex ℝ ι) :=
  (convex_stdSimplex ℝ ι).contractibleSpace ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩
end
namespace Convexity.StdSimplex
end Convexity.StdSimplex
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Topology Set
namespace DifferentialGeometry.TopCat
universe u
variable {X : Type u} [TopologicalSpace X]
def subspaceInclusion {A B : Set X} (h : A ⊆ B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_subtype_val.subtype_mk _⟩
end DifferentialGeometry.TopCat
end
end
section
/- The following definitions are backported from Mathlib (Apache 2.0 license), where they are built
on Convexity.StdSimplex: Mathlib/AlgebraicTopology/TopologicalSimplex.lean, SingularSet.lean,
SimplicialSet/TopAdj.lean, SingularHomology/Basic.lean, SingularHomology/HomotopyInvariance.lean,
Mathlib/Topology/Homotopy/TopCat/ToSSet.lean and
Mathlib/Geometry/Convex/ConvexSpace/PathConnectedSpaceStdSimplex.lean
(authors: Johan Commelin, Kim Morrison, Adam Topaz, Andrew Yang, Joël Riou, Fabian Odermatt). -/
universe u
open CategoryTheory Convexity
open scoped Simplicial

namespace Convexity.StdSimplex

lemma weights_apply_le_one' {R X : Type*} [PartialOrder R] [Semiring R] [IsOrderedRing R]
    (s : StdSimplex R X) (m : X) : s.weights m ≤ 1 := by
  by_cases hm : s.weights m = 0
  · simpa only [hm] using zero_le_one' R
  · rw [← s.total]
    exact Finset.single_le_sum (f := s.weights) (fun i _ ↦ s.weights_nonneg i) (by simpa)

lemma weights_fin_two_zero (s : StdSimplex ℝ (Fin 2)) : s.weights 0 = 1 - s.weights 1 := by
  have := s.total_of_fintype
  rw [Fin.sum_univ_two] at this
  linarith

/-- The standard one-dimensional simplex is homeomorphic to the unit interval. -/
noncomputable def homeomorphI' : StdSimplex ℝ (Fin 2) ≃ₜ unitInterval where
  toFun s := ⟨s.weights 1, s.weights_nonneg 1, s.weights_apply_le_one' 1⟩
  invFun t := duple (s := 1 - t.1) (t := t.1) 0 1 (by linarith [t.2.2]) t.2.1 (by ring)
  left_inv s := by
    ext i
    fin_cases i
    · simp [duple, weights_fin_two_zero s]
    · simp [duple]
  right_inv t := by
    ext
    simp [duple]
  continuous_toFun := (continuous_weights_apply ℝ 1).subtype_mk _
  continuous_invFun := by
    rw [(isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff]
    refine continuous_pi (fun i ↦ ?_)
    fin_cases i
    · simp only [duple, Function.comp_apply, Finsupp.coe_add, Pi.add_apply]
      simp only [Fin.zero_eta, Finsupp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
        Finsupp.single_eq_of_ne, add_zero]
      fun_prop
    · simp only [duple, Function.comp_apply, Finsupp.coe_add, Pi.add_apply]
      simp only [Fin.mk_one, Finsupp.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true,
        Finsupp.single_eq_of_ne, zero_add]
      fun_prop

@[simp]
lemma homeomorphI'_single_zero : homeomorphI' (.single 0) = 0 := by
  ext
  simp [homeomorphI']

@[simp]
lemma homeomorphI'_single_one : homeomorphI' (.single 1) = 1 := by
  ext
  simp [homeomorphI']

lemma weights_apply_eq_one' {R X : Type*} [PartialOrder R] [Semiring R] [Subsingleton X]
    (s : StdSimplex R X) (m : X) : s.weights m = 1 := by
  rw [← s.total, Finsupp.sum_eq_single m (fun _ _ h ↦ (h (by subsingleton)).elim) (by simp)]

instance instSubsingleton' {R X : Type*} [PartialOrder R] [Semiring R] [Subsingleton X] :
    Subsingleton (StdSimplex R X) where
  allEq s t := by
    ext m
    rw [weights_apply_eq_one', weights_apply_eq_one']

noncomputable instance instInhabited' {R X : Type*} [PartialOrder R] [Semiring R]
    [IsStrictOrderedRing R] [Inhabited X] : Inhabited (StdSimplex R X) where
  default := .single default

instance instNonempty' {R X : Type*} [PartialOrder R] [Semiring R]
    [IsStrictOrderedRing R] [Nonempty X] : Nonempty (StdSimplex R X) :=
  ⟨.single (Classical.arbitrary _)⟩

noncomputable instance instUnique' {R X : Type*} [PartialOrder R] [Semiring R]
    [IsStrictOrderedRing R] [Unique X] : Unique (StdSimplex R X) where
  uniq := by subsingleton

instance pathConnectedSpace' (M : Type*) [Fintype M] [Nonempty M] :
    PathConnectedSpace (StdSimplex ℝ M) := by
  classical
  have hr : Set.range (fun t ↦ t.weights : StdSimplex ℝ M → M → ℝ) = _root_.stdSimplex ℝ M := by
    rw [range_toFun_comp_weights]
    ext s
    simp [_root_.stdSimplex]
  have h : IsPathConnected (Set.range (fun t ↦ t.weights : StdSimplex ℝ M → M → ℝ)) := by
    rw [hr]
    exact (convex_stdSimplex ℝ M).isPathConnected
      ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary M)⟩
  have := isPathConnected_iff_pathConnectedSpace.mp h
  have e := (isEmbedding_toFun_comp_weights ℝ M).toHomeomorph
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

instance compactSpace' (M : Type*) [Fintype M] : CompactSpace (StdSimplex ℝ M) := by
  classical
  have hr : Set.range (fun t ↦ t.weights : StdSimplex ℝ M → M → ℝ) = _root_.stdSimplex ℝ M := by
    rw [range_toFun_comp_weights]
    ext s
    simp [_root_.stdSimplex]
  have h : IsCompact (Set.range (fun t ↦ t.weights : StdSimplex ℝ M → M → ℝ)) := by
    rw [hr]
    exact isCompact_stdSimplex ℝ M
  have := isCompact_iff_compactSpace.mp h
  have e := (isEmbedding_toFun_comp_weights ℝ M).toHomeomorph
  exact e.symm.compactSpace

end Convexity.StdSimplex

namespace SimplexCategory

/-- The functor `SimplexCategory ⥤ TopCat.{0}`
associating the topological `n`-simplex to `⦋n⦌ : SimplexCategory`. -/
noncomputable def toTop₀' : CosimplicialObject TopCat.{0} where
  obj n := TopCat.of (StdSimplex ℝ (Fin (n.len + 1)))
  map f := TopCat.ofHom ⟨_, StdSimplex.continuous_map ℝ f⟩
  map_id n := TopCat.ext (fun x ↦ StdSimplex.map_id x)
  map_comp f g := by
    apply TopCat.ext
    intro x
    change StdSimplex.map _ x = StdSimplex.map _ (StdSimplex.map _ x)
    rw [← StdSimplex.map_comp]
    rfl

@[simp]
lemma toTop₀'_obj (n : SimplexCategory) :
    toTop₀'.obj n = TopCat.of (StdSimplex ℝ (Fin (n.len + 1))) := rfl

@[simp]
lemma toTop₀'_map {n m : SimplexCategory} (f : n ⟶ m) :
    toTop₀'.map f = TopCat.ofHom ⟨_, StdSimplex.continuous_map ℝ f⟩ := rfl

/-- The functor `SimplexCategory ⥤ TopCat.{u}`
associating the topological `n`-simplex to `⦋n⦌ : SimplexCategory`. -/
noncomputable def toTop' : SimplexCategory ⥤ TopCat.{u} :=
  toTop₀' ⋙ TopCat.uliftFunctor

@[simp]
lemma toTop'_obj (n : SimplexCategory) :
    toTop'.{u}.obj n = TopCat.uliftFunctor.obj (TopCat.of (StdSimplex ℝ (Fin (n.len + 1)))) :=
  rfl

@[simp]
lemma toTop'_map {n m : SimplexCategory} (f : n ⟶ m) :
    toTop'.{u}.map f =
      TopCat.uliftFunctor.map (TopCat.ofHom ⟨_, StdSimplex.continuous_map ℝ f⟩) := rfl

instance (n : SimplexCategory) : Nonempty (toTop₀'.obj n) :=
  inferInstanceAs (Nonempty (StdSimplex ℝ (Fin (n.len + 1))))

instance (n : SimplexCategory) : Nonempty (toTop'.{u}.obj n) :=
  inferInstanceAs (Nonempty (ULift _))

noncomputable instance : Unique (toTop₀'.obj ⦋0⦌) :=
  inferInstanceAs (Unique (StdSimplex ℝ (Fin 1)))

noncomputable instance : Unique (toTop'.{u}.obj ⦋0⦌) := inferInstanceAs (Unique (ULift _))

instance (n : SimplexCategory) : PathConnectedSpace (toTop₀'.obj n) :=
  inferInstanceAs (PathConnectedSpace (StdSimplex ℝ (Fin (n.len + 1))))

instance (n : SimplexCategory) : PathConnectedSpace (toTop'.{u}.obj n) :=
  ULift.up_surjective.pathConnectedSpace continuous_uliftUp

end SimplexCategory

/-- The functor associating the singular simplicial set to a topological space. -/
noncomputable def TopCat.toSSet' : TopCat.{u} ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{0} SimplexCategory.toTop'.{u}

/-- `(toSSet'.obj X).obj n` identifies to the type of continuous
maps from the standard simplex `StdSimplex ℝ (Fin (n.unop.len + 1))` to `X`. -/
noncomputable def TopCat.toSSetObjEquiv' (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (toSSet'.obj X).obj n ≃ C(StdSimplex ℝ (Fin (n.unop.len + 1)), X) :=
  Equiv.ulift.{0}.trans (ConcreteCategory.homEquiv.trans
    (Homeomorph.ulift.continuousMapCongr (.refl _)))

/-- The geometric realization functor. -/
instance SSet.hasLeftKanExtension_toTop' :
    SSet.stdSimplex.{u}.HasLeftKanExtension SimplexCategory.toTop'.{u} := by
  delta SSet.stdSimplex
  infer_instance

noncomputable def SSet.toTop' : SSet.{u} ⥤ TopCat.{u} :=
  SSet.stdSimplex.{u}.leftKanExtension SimplexCategory.toTop'

instance SSet.isLeftKanExtension_toTop' :
    (SSet.stdSimplex.{u}.leftKanExtension SimplexCategory.toTop'.{u}).IsLeftKanExtension
      (L := uliftYoneda.{u, 0, 0})
      (SSet.stdSimplex.{u}.leftKanExtensionUnit SimplexCategory.toTop'.{u}) :=
  Functor.instIsLeftKanExtensionLeftKanExtensionLeftKanExtensionUnit _ _

/-- Geometric realization is left adjoint to the singular simplicial set construction. -/
noncomputable def sSetTopAdj' : SSet.toTop'.{u} ⊣ TopCat.toSSet'.{u} :=
  Presheaf.uliftYonedaAdjunction
    (SSet.stdSimplex.{u}.leftKanExtension SimplexCategory.toTop')
    (SSet.stdSimplex.{u}.leftKanExtensionUnit SimplexCategory.toTop')

instance : SSet.toTop'.{u}.IsLeftAdjoint := sSetTopAdj'.isLeftAdjoint
instance : TopCat.toSSet'.{u}.IsRightAdjoint := sSetTopAdj'.isRightAdjoint

/-- The geometric realization of the representable simplicial sets agree
  with the usual topological simplices. -/
noncomputable def SSet.toTopSimplex' :
    SSet.stdSimplex.{u} ⋙ SSet.toTop' ≅ SimplexCategory.toTop' :=
  Presheaf.isExtensionAlongULiftYoneda.{0} _

lemma sSetTopAdj_unit_app_app_down' (S : SSet) (m : SimplexCategoryᵒᵖ) (a : S.obj m) :
    ((sSetTopAdj'.unit.app S).app m a).down =
      CategoryTheory.CategoryStruct.comp (SSet.toTopSimplex'.inv.app _) (SSet.toTop'.map (SSet.yonedaEquiv.symm a)) := by
  cat_disch

/-- The singular simplicial set of a totally disconnected space is the constant simplicial set. -/
noncomputable def TopCat.toSSetIsoConst' (X : TopCat.{u}) [TotallyDisconnectedSpace X] :
    TopCat.toSSet'.obj X ≅ (Functor.const _).obj X :=
  (NatIso.ofComponents (fun n ↦ Equiv.toIso
    ((TotallyDisconnectedSpace.continuousMapEquivOfConnectedSpace _ X).symm.trans
      (X.toSSetObjEquiv' n).symm))).symm

/-- The canonical map `Δ[n] ⟶ Simp(Δₜ[n])`. -/
noncomputable def SSet.stdSimplexToTop' :
    SSet.stdSimplex.{u} ⟶ SimplexCategory.toTop' ⋙ TopCat.toSSet' :=
  CategoryTheory.CategoryStruct.comp (SSet.stdSimplex.whiskerLeft sSetTopAdj'.unit) (Functor.whiskerRight SSet.toTopSimplex'.hom TopCat.toSSet')

noncomputable instance : TopCat.toSSet'.{u}.Monoidal := .ofChosenFiniteProducts _

open MonoidalCategory Opposite

namespace SimplexCategory

open SSet

/-- The homeomorphism between the topological realization of a standard simplex
in `SSet` and the corresponding topological standard simplex. -/
noncomputable def toTopHomeo' (n : SimplexCategory) :
    SSet.toTop'.obj (stdSimplex.{u}.obj n) ≃ₜ StdSimplex ℝ (Fin (n.len + 1)) :=
  (TopCat.homeoOfIso (toTopSimplex'.{u}.app n)).trans Homeomorph.ulift

lemma toTopHomeo_naturality' {n m : SimplexCategory} (f : n ⟶ m) :
    toTopHomeo' m ∘ SSet.toTop'.{u}.map (SSet.stdSimplex.map f) =
    StdSimplex.map f ∘ n.toTopHomeo' := by
  ext x : 1
  exact ULift.up_injective (ConcreteCategory.congr_hom ((forget TopCat).congr_map
    (toTopSimplex'.hom.naturality f)) x)

lemma toTopHomeo_naturality_apply' {n m : SimplexCategory} (f : n ⟶ m)
    (x : SSet.toTop'.obj (stdSimplex.obj n)) :
    m.toTopHomeo' ((SSet.toTop'.{u}.map (SSet.stdSimplex.map f) x)) =
      (StdSimplex.map f) (n.toTopHomeo' x) :=
  congr_fun (toTopHomeo_naturality' f) x

lemma toTopHomeo_symm_naturality' {n m : SimplexCategory} (f : n ⟶ m) :
    m.toTopHomeo'.symm ∘ StdSimplex.map f =
      (SSet.toTop'.{u}.map (SSet.stdSimplex.map f)).hom ∘ n.toTopHomeo'.symm := by
  ext x : 1
  exact ConcreteCategory.congr_hom ((forget _).congr_map
    (toTopSimplex'.inv.naturality f)) _

lemma toTopHomeo_symm_naturality_apply' {n m : SimplexCategory} (f : n ⟶ m)
    (x : StdSimplex ℝ (Fin (n.len + 1))) :
    m.toTopHomeo'.symm (StdSimplex.map f x) =
      SSet.toTop'.{u}.map (SSet.stdSimplex.map f) (n.toTopHomeo'.symm x) :=
  congr_fun (toTopHomeo_symm_naturality' f) x

end SimplexCategory

noncomputable instance : Unique (StdSimplex ℝ (Fin (⦋0⦌.len + 1))) :=
  inferInstanceAs (Unique (StdSimplex ℝ (Fin 1)))

noncomputable instance : Unique (SSet.toTop'.obj (SSet.stdSimplex.{u}.obj ⦋0⦌)) :=
  ⦋0⦌.toTopHomeo'.unique

namespace TopCat

/-- Given `X : TopCat`, this is the bijection between `0`-simplices
of the singular simplicial set of `X` and `X`. -/
noncomputable def toSSetObj₀Equiv' {X : TopCat.{u}} :
    toSSet'.obj X _⦋0⦌ ≃ X :=
  (toSSetObjEquiv' X _).trans
    { toFun f := f.1 (default : _)
      invFun x := ⟨fun _ ↦ x, continuous_const⟩
      left_inv _ := by
        ext x
        obtain rfl := Subsingleton.elim x default
        rfl
      right_inv _ := rfl }

lemma toSSetObj₀Equiv'_symm_apply {X : TopCat.{u}} (x : X) :
    toSSetObj₀Equiv'.symm x = (toSSetObjEquiv' X _).symm ⟨fun _ ↦ x, continuous_const⟩ := rfl

@[simp]
lemma toSSet'_map_const (X : TopCat.{u}) {Y : TopCat.{u}} (y : Y) :
    toSSet'.map (TopCat.const (X := X) y) =
      SSet.const (toSSetObj₀Equiv'.symm y) :=
  rfl

lemma toSSetObjEquiv'_symm_naturality {X : TopCat.{u}} {n m : SimplexCategory} (f : n ⟶ m)
    (g : C((StdSimplex ℝ (Fin (m.len + 1))), X)) :
    (toSSet'.obj X).map f.op ((X.toSSetObjEquiv' _).symm g) =
      (X.toSSetObjEquiv' _).symm (g.comp ⟨StdSimplex.map f, StdSimplex.continuous_map ℝ f⟩) :=
  rfl

@[simp]
lemma toSSetObjEquiv'_naturality_apply {X : TopCat.{u}} {n m : SimplexCategory} (f : n ⟶ m)
    (x : (toSSet'.obj X).obj (op m)) (z : StdSimplex ℝ (Fin (n.len + 1))) :
    X.toSSetObjEquiv' (op n) ((toSSet'.obj X).map f.op x) z =
      X.toSSetObjEquiv' _ x (StdSimplex.map f z) :=
  rfl

@[simp]
lemma toSSetObjEquiv'_δ_apply {X : TopCat.{u}} {n : ℕ}
    (x : toSSet'.obj X _⦋n + 1⦌) (i : Fin (n + 2)) (z : StdSimplex ℝ (Fin (n + 1))) :
    X.toSSetObjEquiv' (op ⦋n⦌) ((toSSet'.obj X).δ i x) z =
      X.toSSetObjEquiv' _ x (StdSimplex.map i.succAbove z) :=
  rfl

@[simp]
lemma toSSetObjEquiv'_σ_apply {X : TopCat.{u}} {n : ℕ}
    (x : toSSet'.obj X _⦋n⦌) (i : Fin (n + 1)) (z : StdSimplex ℝ (Fin (n + 2))) :
    X.toSSetObjEquiv' (op ⦋n + 1⦌) ((toSSet'.obj X).σ i x) z =
      X.toSSetObjEquiv' _ x (StdSimplex.map i.predAbove z) :=
  rfl

end TopCat

lemma sSetTopAdj'_homEquiv_stdSimplex_zero {X : TopCat.{u}}
    (f : SSet.toTop'.obj Δ[0] ⟶ X) :
    sSetTopAdj'.homEquiv Δ[0] X f =
      SSet.const (TopCat.toSSetObj₀Equiv'.symm (f default)) := by
  have : sSetTopAdj'.unit.app Δ[0] =
      SSet.const (TopCat.toSSetObj₀Equiv'.symm default) :=
    SSet.yonedaEquiv.injective (TopCat.toSSetObj₀Equiv'.injective (by subsingleton))
  rw [Adjunction.homEquiv_unit, TopCat.toSSetObj₀Equiv'_symm_apply, this]
  rfl

/-- The standard topological simplex of dimension `1` is homeomorphic to `TopCat.I`. -/
noncomputable def TopCat.stdSimplexHomeomorphI' :
    StdSimplex ℝ (Fin 2) ≃ₜ TopCat.I.{u} :=
  StdSimplex.homeomorphI'.trans Homeomorph.ulift.symm

namespace SSet.stdSimplex

/-- The geometric realization of `Δ[1]` is isomorphic to `TopCat.I`. -/
noncomputable def toTopObjIsoI' :
    SSet.toTop'.obj (Δ[1] : SSet.{u}) ≅ TopCat.I.{u} :=
  TopCat.isoOfHomeo ((SimplexCategory.toTopHomeo' _).trans TopCat.stdSimplexHomeomorphI')

/-- The canonical morphism `Δ[1] ⟶ TopCat.toSSet'.obj TopCat.I`. -/
noncomputable def toSSetObjI' : Δ[1] ⟶ TopCat.toSSet'.obj TopCat.I.{u} :=
  sSetTopAdj'.homEquiv _ _ toTopObjIsoI'.hom

lemma δ_one_toSSetObjI' :
    CategoryTheory.CategoryStruct.comp (stdSimplex.δ 1) (toSSetObjI'.{u}) = SSet.const (TopCat.toSSetObj₀Equiv'.symm 0) := by
  dsimp only [toSSetObjI', toTopObjIsoI', TopCat.stdSimplexHomeomorphI']
  rw [← Adjunction.homEquiv_naturality_left, sSetTopAdj'_homEquiv_stdSimplex_zero]
  congr 2
  have : StdSimplex.homeomorphI' (⦋1⦌.toTopHomeo'
      (((SSet.toTop'.{u}.map (stdSimplex.δ 1)).hom) default)) = 0 := by
    rw [← StdSimplex.homeomorphI'_single_zero]
    congr 1
    refine (SimplexCategory.toTopHomeo_naturality_apply' _ _).trans ?_
    rw [Subsingleton.elim (⦋0⦌.toTopHomeo' default) (StdSimplex.single 0), StdSimplex.map_single]
    rfl
  exact congr_arg ULift.up.{u} this

lemma δ_zero_toSSetObjI' :
    CategoryTheory.CategoryStruct.comp (stdSimplex.δ 0) (toSSetObjI'.{u}) = SSet.const (TopCat.toSSetObj₀Equiv'.symm 1) := by
  dsimp only [toSSetObjI', toTopObjIsoI', TopCat.stdSimplexHomeomorphI']
  rw [← Adjunction.homEquiv_naturality_left, sSetTopAdj'_homEquiv_stdSimplex_zero]
  congr 2
  have : StdSimplex.homeomorphI' (⦋1⦌.toTopHomeo'
      (((SSet.toTop'.{u}.map (stdSimplex.δ 0)).hom) default)) = 1 := by
    rw [← StdSimplex.homeomorphI'_single_one]
    congr 1
    refine (SimplexCategory.toTopHomeo_naturality_apply' _ _).trans ?_
    rw [Subsingleton.elim (⦋0⦌.toTopHomeo' default) (StdSimplex.single 0), StdSimplex.map_single]
    rfl
  exact congr_arg ULift.up.{u} this

lemma toSSetObj_app_const_zero' :
    toSSetObjI'.app (op ⦋0⦌) (const _ 0 _) = TopCat.toSSetObj₀Equiv'.symm 0 := by
  apply yonedaEquiv.symm.injective
  trans CategoryTheory.CategoryStruct.comp (stdSimplex.δ 1) (toSSetObjI')
  · simp [← yonedaEquiv_symm_comp, stdSimplex.δ_one_eq_const]
  · simp [δ_one_toSSetObjI']

lemma toSSetObj_app_const_one' :
    toSSetObjI'.app (op ⦋0⦌) (const _ 1 _) = TopCat.toSSetObj₀Equiv'.symm 1 := by
  apply yonedaEquiv.symm.injective
  trans CategoryTheory.CategoryStruct.comp (stdSimplex.δ 0) (toSSetObjI')
  · simp [← yonedaEquiv_symm_comp, stdSimplex.δ_zero_eq_const]
  · simp [δ_zero_toSSetObjI']

open Functor.Monoidal in
lemma ι₀_whiskerLeft_toSSetObjI'_μ (X : TopCat.{u}) :
    CategoryTheory.CategoryStruct.comp (SSet.ι₀) (CategoryTheory.CategoryStruct.comp (TopCat.toSSet'.obj X ◁ SSet.stdSimplex.toSSetObjI') (Functor.LaxMonoidal.μ TopCat.toSSet' X TopCat.I)) = TopCat.toSSet'.map TopCat.ι₀ := by
  rw [← cancel_mono (μIso _ _ _).inv, Category.assoc, Category.assoc, μIso_inv,
    μ_δ, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [← Functor.map_comp, toSSetObj_app_const_zero']

open Functor.Monoidal in
lemma ι₁_whiskerLeft_toSSetObjI'_μ (X : TopCat.{u}) :
    CategoryTheory.CategoryStruct.comp (SSet.ι₁) (CategoryTheory.CategoryStruct.comp (TopCat.toSSet'.obj X ◁ SSet.stdSimplex.toSSetObjI') (Functor.LaxMonoidal.μ TopCat.toSSet' X TopCat.I)) = TopCat.toSSet'.map TopCat.ι₁ := by
  rw [← cancel_mono (μIso _ _ _).inv, Category.assoc, Category.assoc, μIso_inv,
    μ_δ, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [← Functor.map_comp, toSSetObj_app_const_one']

end SSet.stdSimplex

@[simp]
lemma TopCat.stdSimplexHomeomorphI'_vertex_zero :
    TopCat.stdSimplexHomeomorphI'.{u} (StdSimplex.single 0) = 0 := by
  exact congrArg ULift.up.{u} StdSimplex.homeomorphI'_single_zero

@[simp]
lemma TopCat.stdSimplexHomeomorphI'_vertex_one :
    TopCat.stdSimplexHomeomorphI'.{u} (StdSimplex.single 1) = 1 := by
  exact congrArg ULift.up.{u} StdSimplex.homeomorphI'_single_one

@[simp]
lemma TopCat.stdSimplexHomeomorphI'_symm_zero :
    TopCat.stdSimplexHomeomorphI'.{u}.symm 0 = StdSimplex.single 0 :=
  TopCat.stdSimplexHomeomorphI'.{u}.injective (by simp)

@[simp]
lemma TopCat.stdSimplexHomeomorphI'_symm_one :
    TopCat.stdSimplexHomeomorphI'.{u}.symm 1 = StdSimplex.single 1 :=
  TopCat.stdSimplexHomeomorphI'.{u}.injective (by simp)

namespace TopCat

variable {X : TopCat.{u}}

lemma toSSetObj₀Equiv'_apply (x : toSSet'.obj X _⦋0⦌) :
    toSSetObj₀Equiv' x = (toSSetObjEquiv' X _ x) default := rfl

/-- The bijection between `1`-simplices of the singular simplicial set of `X`
and the type of morphisms `I ⟶ X`. -/
noncomputable def toSSetObj₁Equiv' :
    toSSet'.obj X _⦋1⦌ ≃ (I ⟶ X) :=
  (toSSetObjEquiv' _ _).trans
    { toFun f := ofHom (f.comp (toContinuousMap TopCat.stdSimplexHomeomorphI'.symm))
      invFun f := f.hom.comp TopCat.stdSimplexHomeomorphI'
      left_inv f := by
        ext a
        change f (stdSimplexHomeomorphI'.{u}.symm (stdSimplexHomeomorphI'.{u} a)) = f a
        rw [Homeomorph.symm_apply_apply]
      right_inv f := by
        ext a
        exact congrArg (ConcreteCategory.hom f) (stdSimplexHomeomorphI'.apply_symm_apply a) }

@[simp]
lemma toSSetObj₁Equiv'_apply_zero (s : toSSet'.obj X _⦋1⦌) :
    X.toSSetObj₁Equiv' s 0 = toSSetObj₀Equiv' ((toSSet'.obj X).δ 1 s) := by
  change (X.toSSetObjEquiv' _ s) (stdSimplexHomeomorphI'.{u}.symm 0) = _
  rw [stdSimplexHomeomorphI'_symm_zero.{u}]
  simp [toSSetObj₀Equiv', -ContinuousMap.coe_mk,
    Subsingleton.elim (default : StdSimplex ℝ (Fin 1)) (.single 0)]

@[simp]
lemma toSSetObj₁Equiv'_apply_one (s : toSSet'.obj X _⦋1⦌) :
    X.toSSetObj₁Equiv' s 1 = toSSetObj₀Equiv' ((toSSet'.obj X).δ 0 s) := by
  change (X.toSSetObjEquiv' _ s) (stdSimplexHomeomorphI'.{u}.symm 1) = _
  rw [stdSimplexHomeomorphI'_symm_one.{u}]
  simp [toSSetObj₀Equiv', -ContinuousMap.coe_mk,
    Subsingleton.elim (default : StdSimplex ℝ (Fin 1)) (.single 0)]

@[simp]
lemma δ_one_toSSetObj₁Equiv'_symm (f : I ⟶ X) :
    (toSSet'.obj X).δ 1 (toSSetObj₁Equiv'.symm f) =
      toSSetObj₀Equiv'.symm (f 0) :=
  toSSetObj₀Equiv'.injective (by simp [← toSSetObj₁Equiv'_apply_zero])

@[simp]
lemma δ_zero_toSSetObj₁Equiv'_symm (f : I ⟶ X) :
    (toSSet'.obj X).δ 0 (toSSetObj₁Equiv'.symm f) =
      toSSetObj₀Equiv'.symm (f 1) :=
  toSSetObj₀Equiv'.injective (by simp [← toSSetObj₁Equiv'_apply_one])

/-- Edges in `toSSet'.obj X` between two vertices correspond to paths. -/
noncomputable def toSSetObjEdgeEquiv' {x y : X} :
    SSet.Edge (toSSetObj₀Equiv'.symm x) (toSSetObj₀Equiv'.symm y) ≃ X.Path x y where
  toFun e := { hom := toSSetObj₁Equiv' e.edge }
  invFun p := SSet.Edge.mk (toSSetObj₁Equiv'.symm p.hom)
  left_inv _ := by aesop
  right_inv _ := by aesop

/-- The bijection between `ZerothHomotopy X` and the
type of connected components of the simplicial set `toSSet'.obj X`. -/
noncomputable def zerothHomotopyEquiv' : ZerothHomotopy X ≃ (toSSet'.obj X).π₀ where
  toFun :=
    ZerothHomotopy.lift (SSet.π₀.mk ∘ toSSetObj₀Equiv'.symm)
      (fun _ _ p ↦ SSet.π₀.sound (toSSetObjEdgeEquiv'.symm (pathEquiv.symm p)))
  invFun := SSet.π₀.lift (ZerothHomotopy.mk ∘ toSSetObj₀Equiv') (fun x y e ↦ by
    obtain ⟨x, rfl⟩ := toSSetObj₀Equiv'.symm.surjective x
    obtain ⟨y, rfl⟩ := toSSetObj₀Equiv'.symm.surjective y
    exact ZerothHomotopy.sound (pathEquiv (toSSetObjEdgeEquiv' e)))
  left_inv x := by induction x; simp
  right_inv x := by induction x; simp

instance [PathConnectedSpace X] : (toSSet'.obj X).IsConnected := by
  let : Unique (ZerothHomotopy X) := Nonempty.some (by
    rw [unique_iff_subsingleton_and_nonempty]
    constructor <;> infer_instance)
  rw [SSet.isConnected_iff_nonempty_unique]
  exact ⟨zerothHomotopyEquiv'.symm.unique⟩

end TopCat

open Functor.LaxMonoidal in
/-- If two morphisms `f` and `g` in `TopCat` are homotopic, then so
are their images by the functor `TopCat.toSSet'`. -/
noncomputable def TopCat.Homotopy.toSSet' {X Y : TopCat.{u}} {f g : X ⟶ Y} (h : Homotopy f g) :
    SSet.Homotopy (toSSet'.map f) (toSSet'.map g) where
  h := CategoryTheory.CategoryStruct.comp (_ ◁ SSet.stdSimplex.toSSetObjI') (CategoryTheory.CategoryStruct.comp (μ TopCat.toSSet' _ _) (TopCat.toSSet'.map h.h))
  h₀ := by
    rw [← Category.assoc, ← Category.assoc, Category.assoc SSet.ι₀,
      SSet.stdSimplex.ι₀_whiskerLeft_toSSetObjI'_μ, ← Functor.map_comp]
    simp
  h₁ := by
    rw [← Category.assoc, ← Category.assoc, Category.assoc SSet.ι₁,
      SSet.stdSimplex.ι₁_whiskerLeft_toSSetObjI'_μ, ← Functor.map_comp]
    simp
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

end

section
noncomputable section
namespace AlgebraicTopology
open CategoryTheory Limits
universe w v u
variable (C : Type u) [Category.{v} C] [HasCoproducts.{w} C]
variable [Preadditive C] (n : ℕ)

/-- The singular chain complex functor with coefficients in `C`. -/
def singularChainComplexFunctor' :
    C ⥤ TopCat.{w} ⥤ ChainComplex C ℕ :=
  SSet.chainComplexFunctor.{w} C ⋙ (Functor.whiskeringLeft _ _ _).obj TopCat.toSSet'.{w}

instance : (singularChainComplexFunctor' C).Additive := by
  delta singularChainComplexFunctor'
  infer_instance

instance [Limits.HasPullbacks C] {X : C} :
    ((singularChainComplexFunctor' C).obj X).PreservesMonomorphisms where
  preserves f _ := by
    dsimp [singularChainComplexFunctor', SSet.chainComplexFunctor]
    apply +allowSynthFailures Functor.map_mono
    apply +allowSynthFailures Functor.map_mono
    dsimp [SSet, SimplicialObject.whiskering, SimplicialObject]
    infer_instance

/-- The `n`-th singular homology functor with coefficients in `C`. -/
def singularHomologyFunctor' [CategoryWithHomology C] : C ⥤ TopCat.{w} ⥤ C :=
  singularChainComplexFunctor' C ⋙
    (Functor.whiskeringRight _ _ _).obj (HomologicalComplex.homologyFunctor _ _ n)

section TotallyDisconnectedSpace

variable (R : C) (X : TopCat.{w}) [TotallyDisconnectedSpace X]

/-- The singular chain complex of a totally disconnected space. -/
def singularChainComplexFunctorIsoOfTotallyDisconnectedSpace' :
    ((singularChainComplexFunctor' C).obj R).obj X ≅
      (ChainComplex.alternatingConst.obj (∐ fun _ : X ↦ R)) :=
  (AlgebraicTopology.alternatingFaceMapComplex _).mapIso
    (((SimplicialObject.whiskering _ _).obj _).mapIso
    (TopCat.toSSetIsoConst' X) ≪≫ Functor.constComp _ _ _) ≪≫
    AlgebraicTopology.alternatingFaceMapComplexConst.app _

lemma singularChainComplexFunctor_exactAt_of_totallyDisconnectedSpace'
    (hn : n ≠ 0) :
    (((singularChainComplexFunctor' C).obj R).obj X).ExactAt n :=
  have := hasCoproducts_shrink.{0, w} (C := C)
  have : HasZeroObject C := ⟨_, initialIsInitial.isZero⟩
  .of_iso (ChainComplex.alternatingConst_exactAt _ _ hn)
    (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace' C R X).symm

lemma isZero_singularHomologyFunctor_of_totallyDisconnectedSpace'
    [CategoryWithHomology C] (hn : n ≠ 0) :
    IsZero (((singularHomologyFunctor' C n).obj R).obj X) :=
  have := hasCoproducts_shrink.{0, w} (C := C)
  have : HasZeroObject C := ⟨_, initialIsInitial.isZero⟩
  (singularChainComplexFunctor_exactAt_of_totallyDisconnectedSpace' C n R X hn).isZero_homology

/-- The zeroth singular homology of a totally disconnected space. -/
def singularHomologyFunctorZeroOfTotallyDisconnectedSpace' [CategoryWithHomology C] :
    ((singularHomologyFunctor' C 0).obj R).obj X ≅ ∐ fun _ : X ↦ R :=
  have : HasZeroObject C :=
    have := hasCoproducts_shrink.{0, w} (C := C)
    ⟨_, initialIsInitial.isZero⟩
  (HomologicalComplex.homologyFunctor _ _ 0).mapIso
      (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace' C R X) ≪≫
    ChainComplex.alternatingConstHomologyZero _

end TotallyDisconnectedSpace

end AlgebraicTopology

namespace TopCat.Homotopy
open AlgebraicTopology CategoryTheory Limits
universe w v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  {X Y : TopCat.{w}} {f g : X ⟶ Y}

/-- Two homotopic morphisms in `TopCat` induce homotopic morphisms on the
singular chain complexes. -/
def singularChainComplexFunctorObjMap' (H : TopCat.Homotopy f g) (R : C) :
    _root_.Homotopy (((singularChainComplexFunctor' C).obj R).map f)
      (((singularChainComplexFunctor' C).obj R).map g) :=
  H.toSSet'.chainComplexMap R

open HomologicalComplex in
lemma congr_homologyMap_singularChainComplexFunctor' [CategoryWithHomology C]
    (H : TopCat.Homotopy f g) (R : C) (n : ℕ) :
    homologyMap (((singularChainComplexFunctor' C).obj R).map f) n =
    homologyMap (((singularChainComplexFunctor' C).obj R).map g) n :=
  (H.singularChainComplexFunctorObjMap' R).homologyMap_eq n

end TopCat.Homotopy
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Topology
universe u
namespace DifferentialGeometry.TopCat.Pushout
variable {A D X P : TopCat.{u}} {f : A ⟶ D} {g : A ⟶ X}
  {r : D ⟶ P} {b : X ⟶ P} (h : IsPushout f g r b)
include h
theorem isOpen_iff_preimages (s : Set P) :
    IsOpen s ↔ IsOpen (r ⁻¹' s) ∧ IsOpen (b ⁻¹' s) := by
  refine (_root_.TopCat.isOpen_iff_of_isColimit h.cocone h.isColimit s).trans ?_
  constructor
  · intro hs
    exact ⟨hs WalkingSpan.left, hs WalkingSpan.right⟩
  · rintro ⟨hr, hb⟩ j
    rcases j with (_ | (_ | _))
    · exact hr.preimage f.hom.continuous
    · exact hr
    · exact hb
theorem isClosed_iff_preimages (s : Set P) :
    IsClosed s ↔ IsClosed (r ⁻¹' s) ∧ IsClosed (b ⁻¹' s) := by
  simpa only [← isOpen_compl_iff, Set.preimage_compl] using isOpen_iff_preimages h sᶜ
theorem jointly_surjective (p : P) : (∃ d, r d = p) ∨ ∃ x, b x = p :=
  Types.eq_or_eq_of_isPushout (h.map (forget TopCat)) p
theorem inl_eq_inr_iff (hf : Function.Injective f) (d : D) (x : X) :
    r d = b x ↔ ∃ a, f a = d ∧ g a = x :=
  Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
    (h.map (forget TopCat)).isColimit hf d x
theorem injective_inr (hf : Function.Injective f) : Function.Injective b :=
  Types.pushoutCocone_inr_injective_of_isColimit (h.map (forget TopCat)).isColimit hf
theorem preimage_inl_image_inr (hf : Function.Injective f) (s : Set X) :
    r ⁻¹' (b '' s) = f '' (g ⁻¹' s) := by
  ext d
  constructor
  · rintro ⟨x, hx, hxd⟩
    obtain ⟨a, ha, hax⟩ := (inl_eq_inr_iff h hf d x).mp hxd.symm
    exact ⟨a, show g a ∈ s from hax.symm ▸ hx, ha⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨g a, ha, (ConcreteCategory.congr_hom h.w a).symm⟩
theorem isClosedEmbedding_inr (hf : IsClosedEmbedding f) : IsClosedEmbedding b := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap b.hom.continuous
    (injective_inr h hf.injective)
  intro s hs
  rw [isClosed_iff_preimages h, preimage_inl_image_inr h hf.injective,
    Set.preimage_image_eq _ (injective_inr h hf.injective)]
  exact ⟨hf.isClosedMap _ (hs.preimage g.hom.continuous), hs⟩
theorem inl_eq_inl_iff (hf : Function.Injective f) (d e : D) :
    r d = r e ↔ d = e ∨ ∃ a a', g a = g a' ∧ d = f a ∧ e = f a' := by
  let ht := h.map (forget TopCat)
  let ft := (forget TopCat).map f
  let gt := (forget TopCat).map g
  let hc := IsPushout.of_isColimit (Types.Pushout.isColimitCocone ft gt)
  let i := ht.isoIsPushout _ _ hc
  have hi (d : D) : i.hom (r d) = Types.Pushout.inl ft gt d :=
    ConcreteCategory.congr_hom (ht.inl_isoIsPushout_hom _ _ hc) d
  have heq : r d = r e ↔ Types.Pushout.inl ft gt d = Types.Pushout.inl ft gt e := by
    constructor
    · intro he
      rw [← hi, ← hi, he]
    · intro he
      apply (CategoryTheory.isIso_iff_bijective i.hom).mp (inferInstance : IsIso i.hom) |>.1
      rwa [hi, hi]
  rw [heq]
  have : Mono ft := (CategoryTheory.mono_iff_injective ft).mpr hf
  simpa only [exists_prop] using!
    (Types.Pushout.quot_mk_eq_iff ft gt (Sum.inl d) (Sum.inl e)).trans
      (Types.Pushout.inl_rel'_inl_iff ft gt d e)
theorem injOn_inl_compl (hf : Function.Injective f) :
    Set.InjOn r (Set.range f)ᶜ := by
  intro d hd e _ he
  rcases (inl_eq_inl_iff h hf d e).mp he with he | ⟨a, _, _, ha, _⟩
  · exact he
  · exact (hd ⟨a, ha.symm⟩).elim
def inlComplement : C({d : D // d ∉ Set.range f}, P) :=
  ⟨fun d ↦ r d.val, r.hom.continuous.comp continuous_subtype_val⟩
theorem isOpenEmbedding_inlComplement (hf : IsClosedEmbedding f) :
    IsOpenEmbedding (inlComplement (f := f) (r := r)) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (inlComplement (f := f) (r := r)).continuous
    (fun d e he ↦ Subtype.ext (injOn_inl_compl h hf.injective d.property e.property he))
  intro s hs
  apply (isOpen_iff_preimages h _).mpr
  constructor
  · have heq : r ⁻¹' (inlComplement (f := f) (r := r) '' s) = Subtype.val '' s := by
      ext d
      constructor
      · rintro ⟨e, he, hed⟩
        rcases (inl_eq_inl_iff h hf.injective e.val d).mp hed with hd | ⟨a, _, _, ha, _⟩
        · exact ⟨e, he, hd⟩
        · exact (e.property ⟨a, ha.symm⟩).elim
      · rintro ⟨e, he, rfl⟩
        exact ⟨e, he, rfl⟩
    rw [heq]
    exact hf.isClosed_range.isOpen_compl.isOpenMap_subtype_val s hs
  · have heq : b ⁻¹' (inlComplement (f := f) (r := r) '' s) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨d, _, hdx⟩
      obtain ⟨a, ha, _⟩ := (inl_eq_inr_iff h hf.injective d.val x).mp hdx
      exact d.property ⟨a, ha⟩
    rw [heq]
    exact isOpen_empty
end DifferentialGeometry.TopCat.Pushout
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DifferentialGeometry.TopCat.Pushout
universe u
variable {A D X P Z : TopCat.{u}} {f : A ⟶ D} {g : A ⟶ X}
  {r : D ⟶ P} {b : X ⟶ P} (h : IsPushout f g r b) (F : P ⟶ Z)
include h
theorem injective_of_cell_overlap (hD : Function.Injective (F ∘ r))
    (hX : Function.Injective (F ∘ b))
    (hoverlap : ∀ d x, F (r d) = F (b x) → d ∈ Set.range f) : Function.Injective F := by
  have hcross (d : D) (x : X) (he : F (r d) = F (b x)) : r d = b x := by
    obtain ⟨a, ha⟩ := hoverlap d x he
    have hw := ConcreteCategory.congr_hom h.w a
    change r (f a) = b (g a) at hw
    rw [ha] at hw
    have hg : g a = x := hX (by change F (b (g a)) = F (b x); rw [← hw]; exact he)
    exact hw.trans (congrArg b hg)
  intro p q hpq
  rcases jointly_surjective h p with ⟨d, rfl⟩ | ⟨x, rfl⟩
  · rcases jointly_surjective h q with ⟨e, rfl⟩ | ⟨y, rfl⟩
    · exact congrArg r (hD hpq)
    · exact hcross d y hpq
  · rcases jointly_surjective h q with ⟨e, rfl⟩ | ⟨y, rfl⟩
    · exact (hcross e x hpq.symm).symm
    · exact congrArg b (hX hpq)
end DifferentialGeometry.TopCat.Pushout
end
end
section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace DifferentialGeometry.HomologicalComplex
variable {k : Type u} [Ring k]
  {A K : ChainComplex (ModuleCat.{v} k) ℕ} (i : A ⟶ K)
def cokernelDescAt (n : ℕ) {M : ModuleCat.{v} k} (φ : K.X n ⟶ M) (hφ : CategoryTheory.CategoryStruct.comp (i.f n) (φ) = 0) :
    (cokernel i).X n ⟶ M :=
  CategoryTheory.CategoryStruct.comp ((PreservesCokernel.iso (_root_.HomologicalComplex.eval _ _ n) i).hom) (cokernel.desc (i.f n) φ hφ)
@[simp]
theorem cokernel_π_descAt (n : ℕ) {M : ModuleCat.{v} k} (φ : K.X n ⟶ M) (hφ : CategoryTheory.CategoryStruct.comp (i.f n) (φ) = 0) :
    CategoryTheory.CategoryStruct.comp ((cokernel.π i).f n) (cokernelDescAt i n φ hφ) = φ := by
  exact (PreservesCokernel.π_iso_hom_assoc (_root_.HomologicalComplex.eval _ _ n) i
    (cokernel.desc ((_root_.HomologicalComplex.eval _ _ n).map i) φ hφ)).trans
      (cokernel.π_desc _ _ _)
variable (a : A ⟶ A) (b : K ⟶ K) (hab : CategoryTheory.CategoryStruct.comp (i) (b) = CategoryTheory.CategoryStruct.comp (a) (i))
def cokernelEndomorphism : cokernel i ⟶ cokernel i := cokernel.map i i a b hab
@[simp]
theorem cokernel_π_endomorphism :
    CategoryTheory.CategoryStruct.comp (cokernel.π i) (cokernelEndomorphism i a b hab) = CategoryTheory.CategoryStruct.comp (b) (cokernel.π i) :=
  cokernel.π_desc _ _ _
variable (H : Homotopy b (𝟙 K))
  (hA : ∀ n : ℕ, A.X n ⟶ A.X (n + 1))
  (hcompat : ∀ n, CategoryTheory.CategoryStruct.comp (i.f n) (H.hom n (n + 1)) = CategoryTheory.CategoryStruct.comp (hA n) (i.f (n + 1)))
include hcompat in
private theorem desc_condition (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (i.f n) ((CategoryTheory.CategoryStruct.comp (H.hom n (n + 1)) ((cokernel.π i).f (n + 1)))) = 0 := by
  rw [← Category.assoc, hcompat, Category.assoc]
  have h := _root_.HomologicalComplex.congr_hom (cokernel.condition i) (n + 1)
  simp only [_root_.HomologicalComplex.comp_f, _root_.HomologicalComplex.zero_f_apply] at h
  rw [h, comp_zero]
private def descHom (n : ℕ) : (cokernel i).X n ⟶ (cokernel i).X (n + 1) :=
  cokernelDescAt i n (CategoryTheory.CategoryStruct.comp (H.hom n (n + 1)) ((cokernel.π i).f (n + 1)))
    (desc_condition i b H hA hcompat n)
private theorem projection_descHom (n : ℕ) :
    CategoryTheory.CategoryStruct.comp ((cokernel.π i).f n) (descHom i b H hA hcompat n) =
      CategoryTheory.CategoryStruct.comp (H.hom n (n + 1)) ((cokernel.π i).f (n + 1)) :=
  cokernel_π_descAt _ _ _ _
def cokernelHomotopy : Homotopy (cokernelEndomorphism i a b hab) (𝟙 (cokernel i)) where
  hom n m := if h : n + 1 = m then
    CategoryTheory.CategoryStruct.comp (descHom i b H hA hcompat n) (eqToHom (congrArg (cokernel i).X h)) else 0
  zero n m hnm := by
    change ¬ n + 1 = m at hnm
    exact dite_eq_right hnm
  comm n := by
    have hπ : CategoryTheory.CategoryStruct.comp ((cokernel.π i).f n) ((cokernelEndomorphism i a b hab).f n) =
        CategoryTheory.CategoryStruct.comp (b.f n) ((cokernel.π i).f n) :=
      _root_.HomologicalComplex.congr_hom (cokernel_π_endomorphism i a b hab) n
    have hh := H.comm n
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at hh ⊢
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        _root_.HomologicalComplex.id_f, zero_add] at hh ⊢
      apply (cancel_epi ((cokernel.π i).f 0)).mp
      rw [hπ, Preadditive.comp_add, Category.comp_id, ← Category.assoc,
        projection_descHom, Category.assoc, (cokernel.π i).comm, ← Category.assoc]
      exact congrArg (fun f ↦ CategoryTheory.CategoryStruct.comp (f) ((cokernel.π i).f 0)) hh |>.trans (by simp)
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hh ⊢
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        _root_.HomologicalComplex.id_f] at hh ⊢
      apply (cancel_epi ((cokernel.π i).f (n + 1))).mp
      rw [hπ]
      simp only [Preadditive.comp_add, Category.comp_id]
      rw [← Category.assoc ((cokernel.π i).f (n + 1)), (cokernel.π i).comm]
      rw [Category.assoc, projection_descHom]
      rw [← Category.assoc ((cokernel.π i).f (n + 1)), projection_descHom,
        Category.assoc, (cokernel.π i).comm]
      simpa only [Preadditive.add_comp, Category.assoc, Category.id_comp] using
        congrArg (fun f ↦ CategoryTheory.CategoryStruct.comp (f) ((cokernel.π i).f (n + 1))) hh
end DifferentialGeometry.HomologicalComplex
end
end
section
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace DifferentialGeometry.HomologicalComplex
variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
  {A K B L : _root_.HomologicalComplex C c}
  (i : A ⟶ K) (j : B ⟶ L)
abbrev cokernelSequence : ShortComplex (_root_.HomologicalComplex C c) :=
  ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
theorem cokernelSequence_shortExact [Mono i] : (cokernelSequence i).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i)
  mono_f := inferInstance
  epi_g := inferInstance
theorem quasiIso_cokernel_map [Mono i] [Mono j]
    (a : A ⟶ B) (b : K ⟶ L) (hab : CategoryTheory.CategoryStruct.comp (i) (b) = CategoryTheory.CategoryStruct.comp (a) (j))
    (ha : QuasiIso a) (hb : QuasiIso b) : QuasiIso (cokernel.map i j a b hab) := by
  let φ : cokernelSequence i ⟶ cokernelSequence j := {
    τ₁ := a
    τ₂ := b
    τ₃ := cokernel.map i j a b hab
    comm₁₂ := hab.symm
    comm₂₃ := (cokernel.π_desc _ _ _).symm }
  exact _root_.HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    (cokernelSequence_shortExact i) (cokernelSequence_shortExact j) ha hb
end DifferentialGeometry.HomologicalComplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits
universe u v
namespace DifferentialGeometry.ShortComplex
variable {k : Type u} [Field k] (S : CategoryTheory.ShortComplex (ModuleCat.{v} k))
theorem finrank_eq_homology_add_range [FiniteDimensional k S.X₂] :
    Module.finrank k S.X₂ = Module.finrank k S.homology +
      Module.finrank k (LinearMap.range S.f.hom) + Module.finrank k (LinearMap.range S.g.hom) := by
  have hmap : (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype =
      LinearMap.range S.f.hom := by
    rw [← LinearMap.range_comp]
    rfl
  have hdim := Submodule.finrank_map_subtype_eq (LinearMap.ker S.g.hom)
    (LinearMap.range S.moduleCatToCycles)
  rw [hmap] at hdim
  have hquot := (LinearMap.range S.moduleCatToCycles).finrank_quotient_add_finrank
  have hhom := S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  change Module.finrank k S.homology =
    Module.finrank k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) at hhom
  have hrank := S.g.hom.finrank_range_add_finrank_ker
  omega
end DifferentialGeometry.ShortComplex
namespace DifferentialGeometry.HomologicalComplex
variable {k : Type u} [Field k]
private theorem finrank_range_eq_zero {A B : ModuleCat.{v} k} {f : A ⟶ B} (hf : f = 0) :
    Module.finrank k (LinearMap.range f.hom) = 0 := by
  subst f
  change Module.finrank k (LinearMap.range (0 : A →ₗ[k] B)) = 0
  have : Subsingleton (LinearMap.range (0 : A →ₗ[k] B)) := by
    rw [LinearMap.range_zero]
    infer_instance
  exact Module.finrank_zero_of_subsingleton
private theorem alternating_sum_telescope (a h r : ℕ → ℤ)
    (hzero : a 0 = h 0 + r 0)
    (hsucc : ∀ n, a (n + 1) = h (n + 1) + r (n + 1) + r n) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * a n =
      (∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * h n) + (-1 : ℤ) ^ N * r N := by
  induction N with
  | zero => simpa using hzero
  | succ N ih =>
    conv_lhs => rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [hsucc, pow_succ]
    ring
variable (K : ChainComplex (ModuleCat.{v} k) ℕ) [∀ n : ℕ, FiniteDimensional k (K.X n)]
private theorem finrank_zero :
    Module.finrank k (K.X 0) = Module.finrank k (K.homology 0) +
      Module.finrank k (LinearMap.range (K.d 1 0).hom) := by
  have : FiniteDimensional k (K.sc' 1 0 0).X₂ := by
    change FiniteDimensional k (K.X 0)
    infer_instance
  have h := DifferentialGeometry.ShortComplex.finrank_eq_homology_add_range (K.sc' 1 0 0)
  have hiso := (CategoryTheory.ShortComplex.homologyMapIso
    (K.isoSc' 1 0 0 (by simp) _root_.ChainComplex.next_nat_zero)).toLinearEquiv.finrank_eq
  change Module.finrank k (K.homology 0) = Module.finrank k (K.sc' 1 0 0).homology at hiso
  change Module.finrank k (K.X 0) = Module.finrank k (K.sc' 1 0 0).homology +
    Module.finrank k (LinearMap.range (K.d 1 0).hom) +
    Module.finrank k (LinearMap.range (K.d 0 0).hom) at h
  rw [← hiso] at h
  have hzero : K.d 0 0 = 0 := K.shape _ _ (by decide)
  have hzrank := finrank_range_eq_zero hzero
  omega
private theorem finrank_succ (n : ℕ) :
    Module.finrank k (K.X (n + 1)) = Module.finrank k (K.homology (n + 1)) +
      Module.finrank k (LinearMap.range (K.d (n + 2) (n + 1)).hom) +
      Module.finrank k (LinearMap.range (K.d (n + 1) n).hom) := by
  have : FiniteDimensional k (K.sc' (n + 2) (n + 1) n).X₂ := by
    change FiniteDimensional k (K.X (n + 1))
    infer_instance
  have h := DifferentialGeometry.ShortComplex.finrank_eq_homology_add_range (K.sc' (n + 2) (n + 1) n)
  have hiso := (CategoryTheory.ShortComplex.homologyMapIso
    (K.isoSc' (n + 2) (n + 1) n (by simp [Nat.add_assoc])
      (_root_.ChainComplex.next_nat_succ n))).toLinearEquiv.finrank_eq
  change Module.finrank k (K.homology (n + 1)) =
    Module.finrank k (K.sc' (n + 2) (n + 1) n).homology at hiso
  change Module.finrank k (K.X (n + 1)) = Module.finrank k (K.sc' (n + 2) (n + 1) n).homology +
    Module.finrank k (LinearMap.range (K.d (n + 2) (n + 1)).hom) +
    Module.finrank k (LinearMap.range (K.d (n + 1) n).hom) at h
  rwa [← hiso] at h
theorem sum_finrank_eq_sum_homology_add_range (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * Module.finrank k (K.X n) =
      (∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * Module.finrank k (K.homology n)) +
        (-1 : ℤ) ^ N * Module.finrank k (LinearMap.range (K.d (N + 1) N).hom) := by
  apply alternating_sum_telescope
  · exact_mod_cast finrank_zero K
  · intro n
    exact_mod_cast finrank_succ K n
theorem eulerChar_eq_homologyEulerChar
    (hbounded : ∃ N : ℕ, ∀ n : ℕ, N < n → IsZero (K.X n)) :
    K.eulerChar = K.homologyEulerChar := by
  obtain ⟨N, hN⟩ := hbounded
  have hchain : GradedObject.finrankSupport K.X ⊆ Finset.range (N + 1) := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro n hn
    have := ModuleCat.subsingleton_of_isZero (hN n (by simpa [Finset.mem_range] using hn))
    exact Module.finrank_zero_of_subsingleton
  have hhomology : GradedObject.finrankSupport (fun n ↦ K.homology n) ⊆
      Finset.range (N + 1) := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro n hn
    have hz := (_root_.HomologicalComplex.ExactAt.of_isZero
      (hN n (by simpa [Finset.mem_range] using hn))).isZero_homology
    have := ModuleCat.subsingleton_of_isZero hz
    exact Module.finrank_zero_of_subsingleton
  rw [_root_.HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset
      K (Finset.range (N + 1)) hchain,
    _root_.HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset
      K (Finset.range (N + 1)) hhomology]
  have hd : K.d (N + 1) N = 0 := (hN (N + 1) (Nat.lt_succ_self N)).eq_of_src _ _
  have hzrank := finrank_range_eq_zero hd
  simpa [ComplexShape.χ, hzrank] using sum_finrank_eq_sum_homology_add_range K N
end DifferentialGeometry.HomologicalComplex
end
end
section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace DifferentialGeometry.HomologicalComplex
variable {k : Type u} [Ring k] {ι : Type*} {c : ComplexShape ι}
  (K : _root_.HomologicalComplex (ModuleCat.{v} k) c) (B : End K)
theorem homologyMap_pow_eq_id (H : Homotopy B (𝟙 K)) (N : ℕ) (n : ι) :
    _root_.HomologicalComplex.homologyMap (B ^ N) n = 𝟙 _ := by
  have hB : _root_.HomologicalComplex.homologyMap B n = 𝟙 _ :=
    (H.homologyMap_eq n).trans (_root_.HomologicalComplex.homologyMap_id K n)
  induction N with
  | zero => exact _root_.HomologicalComplex.homologyMap_id K n
  | succ N hN =>
    rw [pow_succ, End.mul_def, _root_.HomologicalComplex.homologyMap_comp, hN, hB,
      Category.id_comp]
theorem isZero_homology_of_locallyNilpotent (H : Homotopy B (𝟙 K))
    (hnil : ∀ n : ι, ∀ x : K.X n, ∃ N : ℕ, ((B ^ N).f n) x = 0) (n : ι) :
    IsZero (K.homology n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro a
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance a
  obtain ⟨N, hN⟩ := hnil n ((K.iCycles n) z)
  have hz : (_root_.HomologicalComplex.cyclesMap (B ^ N) n) z = 0 := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    have hh := ConcreteCategory.congr_hom (_root_.HomologicalComplex.cyclesMap_i (B ^ N) n) z
    change (K.iCycles n) ((_root_.HomologicalComplex.cyclesMap (B ^ N) n) z) =
      ((B ^ N).f n) ((K.iCycles n) z) at hh
    simpa only [map_zero] using hh.trans hN
  have hh := ConcreteCategory.congr_hom
    (_root_.HomologicalComplex.homologyπ_naturality (B ^ N) n) z
  rw [homologyMap_pow_eq_id K B H N n] at hh
  change (K.homologyπ n) z =
    (K.homologyπ n) ((_root_.HomologicalComplex.cyclesMap (B ^ N) n) z) at hh
  rw [hz, map_zero] at hh
  exact hh
end DifferentialGeometry.HomologicalComplex
end
end
section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace DifferentialGeometry.HomologicalComplex
variable {k : Type u} [Ring k]
  {A K : ChainComplex (ModuleCat.{v} k) ℕ} (i : A ⟶ K)
theorem quasiIso_of_isZero_cokernel_homology [Mono i]
    (hQ : ∀ n, IsZero ((cokernel i).homology n)) :
    _root_.QuasiIso i := by
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := {
    exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i)
    mono_f := inferInstanceAs (Mono i)
    epi_g := inferInstanceAs (Epi (cokernel.π i)) }
  rw [_root_.quasiIso_iff]
  intro n
  rw [_root_.quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (_root_.HomologicalComplex.homologyMap i n) :=
    (hS.homology_exact₁ (n + 1) n rfl).mono_g ((hQ (n + 1)).eq_zero_of_src _)
  have : Epi (_root_.HomologicalComplex.homologyMap i n) :=
    (hS.homology_exact₂ n).epi_f ((hQ n).eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi _
variable (a : A ⟶ A) (b : End K) (hab : CategoryTheory.CategoryStruct.comp (i) (b) = CategoryTheory.CategoryStruct.comp (a) (i))
theorem cokernel_π_endomorphism_pow (N : ℕ) :
    CategoryTheory.CategoryStruct.comp (cokernel.π i) ((End.of (cokernelEndomorphism i a b hab) ^ N)) =
      CategoryTheory.CategoryStruct.comp ((b ^ N)) (cokernel.π i) := by
  induction N with
  | zero => simp
  | succ N hN =>
    rw [pow_succ, End.mul_def, ← Category.assoc, cokernel_π_endomorphism,
      Category.assoc, hN, ← Category.assoc, ← End.mul_def, ← pow_succ]
theorem cokernelEndomorphism_locallyNilpotent
    (henter : ∀ n, ∀ x : K.X n, ∃ N : ℕ,
      ((b ^ N).f n) x ∈ LinearMap.range (i.f n).hom) :
    ∀ n, ∀ x : (cokernel i).X n, ∃ N : ℕ,
      ((End.of (cokernelEndomorphism i a b hab) ^ N).f n) x = 0 := by
  intro n x
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective ((cokernel.π i).f n)).mp inferInstance x
  obtain ⟨N, z, hz⟩ := henter n y
  refine ⟨N, ?_⟩
  have hh := ConcreteCategory.congr_hom
    (_root_.HomologicalComplex.congr_hom (cokernel_π_endomorphism_pow i a b hab N) n) y
  change ((End.of (cokernelEndomorphism i a b hab) ^ N).f n) ((cokernel.π i).f n y) =
    (cokernel.π i).f n (((b ^ N).f n) y) at hh
  rw [← hz] at hh
  have hz0 := ConcreteCategory.congr_hom
    (_root_.HomologicalComplex.congr_hom (cokernel.condition i) n) z
  exact hh.trans hz0
include hab in
theorem quasiIso_of_eventually_in_image [Mono i]
    (H : Homotopy b (𝟙 K)) (hA : ∀ n : ℕ, A.X n ⟶ A.X (n + 1))
    (hcompat : ∀ n, CategoryTheory.CategoryStruct.comp (i.f n) (H.hom n (n + 1)) = CategoryTheory.CategoryStruct.comp (hA n) (i.f (n + 1)))
    (henter : ∀ n, ∀ x : K.X n, ∃ N : ℕ,
      ((b ^ N).f n) x ∈ LinearMap.range (i.f n).hom) :
    _root_.QuasiIso i := by
  apply quasiIso_of_isZero_cokernel_homology i
  exact isZero_homology_of_locallyNilpotent (cokernel i)
    (End.of (cokernelEndomorphism i a b hab)) (cokernelHomotopy i a b hab H hA hcompat)
    (cokernelEndomorphism_locallyNilpotent i a b hab henter)
end DifferentialGeometry.HomologicalComplex
end
end
section
open CategoryTheory ComposableArrows Abelian
open _root_.HomologicalComplex _root_.HomologicalComplex.HomologySequence
noncomputable section
namespace DifferentialGeometry.HomologicalComplex
variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
  {S₁ S₂ : ShortComplex (_root_.HomologicalComplex C c)}
  (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
include hS₁ hS₂
theorem mono_homologyMap_middle (i : ι)
    (h₁ : Mono (homologyMap φ.τ₁ i)) (h₃ : Mono (homologyMap φ.τ₃ i))
    (hprev : ∀ j, c.Rel j i → Epi (homologyMap φ.τ₃ j)) :
    Mono (homologyMap φ.τ₂ i) := by
  by_cases hi : ∃ j, c.Rel j i
  · obtain ⟨j, hji⟩ := hi
    apply mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS₁ hS₂ j i hji))
    · exact (composableArrows₅_exact hS₁ j i hji).δ₀.δ₀
    · exact (composableArrows₅_exact hS₂ j i hji).δ₀.δ₀
    · exact hprev j hji
    · exact h₁
    · exact h₃
  · apply mono_of_mono_of_mono_of_mono (mapComposableArrows₂ φ i)
      (composableArrows₂_exact hS₁ i) _ h₁ h₃
    have := hS₂.mono_f
    apply mono_homologyMap_of_mono_of_not_rel
    simpa using hi
theorem epi_homologyMap_middle (i : ι)
    (h₁ : Epi (homologyMap φ.τ₁ i)) (h₃ : Epi (homologyMap φ.τ₃ i))
    (hnext : ∀ j, c.Rel i j → Mono (homologyMap φ.τ₁ j)) :
    Epi (homologyMap φ.τ₂ i) := by
  by_cases hi : ∃ j, c.Rel i j
  · obtain ⟨j, hij⟩ := hi
    apply epi_of_epi_of_epi_of_mono
      ((δlastFunctor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS₁ hS₂ i j hij))
    · exact (composableArrows₅_exact hS₁ i j hij).δlast.δlast
    · exact (composableArrows₅_exact hS₂ i j hij).δlast.δlast
    · exact h₁
    · exact h₃
    · exact hnext j hij
  · apply epi_of_epi_of_epi_of_epi (mapComposableArrows₂ φ i)
      (composableArrows₂_exact hS₂ i) _ h₁ h₃
    have := hS₁.epi_g
    apply epi_homologyMap_of_epi_of_not_rel
    simpa using hi
theorem isIso_homologyMap_middle (i : ι)
    (h₁ : IsIso (homologyMap φ.τ₁ i)) (h₃ : IsIso (homologyMap φ.τ₃ i))
    (hprev : ∀ j, c.Rel j i → Epi (homologyMap φ.τ₃ j))
    (hnext : ∀ j, c.Rel i j → Mono (homologyMap φ.τ₁ j)) :
    IsIso (homologyMap φ.τ₂ i) := by
  have := mono_homologyMap_middle φ hS₁ hS₂ i inferInstance inferInstance hprev
  have := epi_homologyMap_middle φ hS₁ hS₂ i inferInstance inferInstance hnext
  exact isIso_of_mono_of_epi _
theorem quasiIso_middle (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₂ := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_homologyMap_middle φ hS₁ hS₂ i
  all_goals infer_instance
end DifferentialGeometry.HomologicalComplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped ContinuousMap
universe u
namespace DifferentialGeometry.Homology
variable (k : Type u) [Field k]
def eulerChar (X : TopCat.{u}) : ℤ :=
  GradedObject.eulerChar (ComplexShape.down ℕ)
    (fun n ↦ ((singularHomologyFunctor' (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X)
variable {X Y : TopCat.{u}}
def singularHomologyIso (e : X ≃ₕ Y) (n : ℕ) :
    ((singularHomologyFunctor' (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X ≅
      ((singularHomologyFunctor' (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj Y where
  hom := ((singularHomologyFunctor' (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
    (TopCat.ofHom e.toFun)
  inv := ((singularHomologyFunctor' (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
    (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp]
    have H : TopCat.Homotopy
        (CategoryTheory.CategoryStruct.comp (TopCat.ofHom e.toFun) (TopCat.ofHom e.invFun)) (𝟙 X) := e.left_inv.some
    have h := H.congr_homologyMap_singularChainComplexFunctor' (ModuleCat.of k k) n
    change ((singularHomologyFunctor' (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map _ =
      ((singularHomologyFunctor' (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map (𝟙 X) at h
    exact h.trans (CategoryTheory.Functor.map_id _ X)
  inv_hom_id := by
    rw [← Functor.map_comp]
    have H : TopCat.Homotopy
        (CategoryTheory.CategoryStruct.comp (TopCat.ofHom e.invFun) (TopCat.ofHom e.toFun)) (𝟙 Y) := e.right_inv.some
    have h := H.congr_homologyMap_singularChainComplexFunctor' (ModuleCat.of k k) n
    change ((singularHomologyFunctor' (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map _ =
      ((singularHomologyFunctor' (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map (𝟙 Y) at h
    exact h.trans (CategoryTheory.Functor.map_id _ Y)
theorem eulerChar_eq_of_homotopyEquiv (e : X ≃ₕ Y) :
    eulerChar k X = eulerChar k Y := by
  apply finsum_congr
  intro n
  rw [(singularHomologyIso k e n).toLinearEquiv.finrank_eq]
theorem eulerChar_eq_of_homeomorph (e : X ≃ₜ Y) :
    eulerChar k X = eulerChar k Y :=
  eulerChar_eq_of_homotopyEquiv k e.toHomotopyEquiv
theorem eulerChar_eq_sum (N : ℕ)
    (hN : ∀ n : ℕ, N < n →
      IsZero (((singularHomologyFunctor' (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X)) :
    eulerChar k X = ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * Module.finrank k
      (((singularHomologyFunctor' (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X) := by
  unfold eulerChar
  convert GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset
    (ComplexShape.down ℕ)
    (fun n ↦ ((singularHomologyFunctor' (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X)
    (Finset.range (N + 1)) ?_ using 1
  · simp [ComplexShape.χ]
  · rw [GradedObject.finrankSupport_subset_iff]
    intro n hn
    have hz := hN n (by simpa [Finset.mem_range] using hn)
    have := ModuleCat.subsingleton_of_isZero hz
    exact Module.finrank_zero_of_subsingleton
private def homologyZeroEquivPi [Fintype X] [TotallyDisconnectedSpace X] :
    ((singularHomologyFunctor' (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)).obj X ≃ₗ[k]
      (X → k) := by
  classical
  exact ((singularHomologyFunctorZeroOfTotallyDisconnectedSpace' (ModuleCat.{u} k)
    (ModuleCat.of k k) X).trans (ModuleCat.coprodIsoDirectSum
      (fun _ : X ↦ ModuleCat.of k k))).toLinearEquiv.trans
        (DirectSum.linearEquivFunOnFintype k X (fun _ ↦ k))
theorem eulerChar_of_finite_totallyDisconnected [Finite X] [TotallyDisconnectedSpace X] :
    eulerChar k X = Nat.card X := by
  let := Fintype.ofFinite X
  rw [eulerChar_eq_sum k 0 (fun n hn ↦
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace'
      (ModuleCat.{u} k) n (ModuleCat.of k k) X hn.ne')]
  simp [(homologyZeroEquivPi k (X := X)).finrank_eq, Nat.card_eq_fintype_card]
@[simp]
theorem eulerChar_of_unique [Unique X] : eulerChar k X = 1 := by
  rw [eulerChar_of_finite_totallyDisconnected k]
  simp
theorem eulerChar_of_contractible [ContractibleSpace X] : eulerChar k X = 1 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X PUnit.{u + 1}
  exact (eulerChar_eq_of_homotopyEquiv k
    (Y := TopCat.of PUnit.{u + 1}) e).trans (eulerChar_of_unique k)
end DifferentialGeometry.Homology
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
noncomputable section
universe u
namespace DifferentialGeometry.Homology
variable (X : TopCat.{u}) (s : Set X) {k : Type u} [Ring k] (R : ModuleCat.{u} k)
def relativeInclusion :
    ((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).obj (TopCat.of s) ⟶
      ((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).obj X :=
  ((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map
    (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))
instance : Mono (relativeInclusion X s R) := by
  have : Mono (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X))) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  unfold relativeInclusion
  infer_instance
def relativeChainComplex : ChainComplex (ModuleCat.{u} k) ℕ :=
  cokernel (relativeInclusion X s R)
def relativeProjection :
    ((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).obj X ⟶
      relativeChainComplex X s R :=
  cokernel.π (relativeInclusion X s R)
@[simp]
theorem relativeInclusion_projection :
    CategoryTheory.CategoryStruct.comp (relativeInclusion X s R) (relativeProjection X s R) = 0 :=
  cokernel.condition _
def relativeShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} k) ℕ) :=
  ShortComplex.mk (relativeInclusion X s R) (relativeProjection X s R)
    (relativeInclusion_projection X s R)
theorem relativeShortExact : (relativeShortComplex X s R).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := inferInstanceAs (Mono (relativeInclusion X s R))
  epi_g := inferInstanceAs (Epi (cokernel.π (relativeInclusion X s R)))
section CoefficientIso
variable {R' : ModuleCat.{u} k} (φ : R ≅ R')
end CoefficientIso
section Field
variable (k : Type u) [Field k]
end Field
end DifferentialGeometry.Homology
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
noncomputable section
universe u
namespace DifferentialGeometry.Homology
variable {X Y Z : TopCat.{u}} {s : Set X} {t : Set Y} {v : Set Z}
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)
def relativeSubspaceMap (f : X ⟶ Y) (hf : Set.MapsTo f s t) :
    TopCat.of s ⟶ TopCat.of t :=
  TopCat.ofHom ⟨fun x ↦ ⟨f x, hf x.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
theorem relativeInclusion_naturality (f : X ⟶ Y) (hf : Set.MapsTo f s t) :
    CategoryTheory.CategoryStruct.comp (relativeInclusion X s R) (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map f) =
      CategoryTheory.CategoryStruct.comp (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map (relativeSubspaceMap f hf)) (relativeInclusion Y t R) := by
  unfold relativeInclusion
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl
def relativeChainMap (f : X ⟶ Y) (hf : Set.MapsTo f s t) :
    relativeChainComplex X s R ⟶ relativeChainComplex Y t R :=
  cokernel.map (relativeInclusion X s R) (relativeInclusion Y t R)
    (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map (relativeSubspaceMap f hf))
    (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map f)
    (relativeInclusion_naturality R f hf)
@[simp]
theorem relativeProjection_chainMap (f : X ⟶ Y) (hf : Set.MapsTo f s t) :
    CategoryTheory.CategoryStruct.comp (relativeProjection X s R) (relativeChainMap R f hf) =
      CategoryTheory.CategoryStruct.comp (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map f) (relativeProjection Y t R) :=
  cokernel.π_desc _ _ _
@[simp]
theorem relativeChainMap_id :
    relativeChainMap R (𝟙 X) (show Set.MapsTo (𝟙 X) s s from fun _ hx ↦ hx) = 𝟙 _ := by
  have : Epi (relativeProjection X s R) := inferInstanceAs (Epi (cokernel.π _))
  apply (cancel_epi (relativeProjection X s R)).mp
  rw [relativeProjection_chainMap, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
theorem relativeChainMap_comp (f : X ⟶ Y) (hf : Set.MapsTo f s t)
    (g : Y ⟶ Z) (hg : Set.MapsTo g t v) :
    relativeChainMap R (CategoryTheory.CategoryStruct.comp (f) (g)) (hg.comp hf) =
      CategoryTheory.CategoryStruct.comp (relativeChainMap R f hf) (relativeChainMap R g hg) := by
  have : Epi (relativeProjection X s R) := inferInstanceAs (Epi (cokernel.π _))
  apply (cancel_epi (relativeProjection X s R)).mp
  rw [relativeProjection_chainMap, Functor.map_comp]
  rw [← Category.assoc (relativeProjection X s R), relativeProjection_chainMap]
  simp only [Category.assoc]
  rw [relativeProjection_chainMap]
theorem relativeChainMap_congr {f g : X ⟶ Y} (hf : Set.MapsTo f s t)
    (hg : Set.MapsTo g s t) (h : f = g) :
    relativeChainMap R f hf = relativeChainMap R g hg := by
  cases h
  rfl
def relativeChainIso (e : X ≃ₜ Y) (he : ∀ x, x ∈ s ↔ e x ∈ t) :
    relativeChainComplex X s R ≅ relativeChainComplex Y t R where
  hom := relativeChainMap R (TopCat.ofHom ⟨e, e.continuous⟩) (fun x hx ↦ (he x).mp hx)
  inv := relativeChainMap R (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩)
    (fun y hy ↦ (he (e.symm y)).mpr (by simpa using hy))
  hom_inv_id := by
    erw [← relativeChainMap_comp]
    have hh : CategoryTheory.CategoryStruct.comp (TopCat.ofHom (⟨e, e.continuous⟩ : C(X, Y))) (TopCat.ofHom (⟨e.symm, e.symm.continuous⟩ : C(Y, X))) = 𝟙 X := by
      ext x
      exact e.symm_apply_apply x
    exact (relativeChainMap_congr R _ (fun _ hx ↦ hx) hh).trans (relativeChainMap_id R)
  inv_hom_id := by
    erw [← relativeChainMap_comp]
    have hh : CategoryTheory.CategoryStruct.comp (TopCat.ofHom (⟨e.symm, e.symm.continuous⟩ : C(Y, X))) (TopCat.ofHom (⟨e, e.continuous⟩ : C(X, Y))) = 𝟙 Y := by
      ext y
      exact e.apply_symm_apply y
    exact (relativeChainMap_congr R _ (fun _ hx ↦ hx) hh).trans (relativeChainMap_id R)
section Field
variable (k : Type u) [Field k]
end Field
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory Opposite Simplicial
universe u
namespace DifferentialGeometry.Homology
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
def affineSimplex {n : ℕ} (v : Fin (n + 1) → E) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), E) where
  toFun x := ∑ i, x.weights i • v i
  continuous_toFun := continuous_finsetSum _ (fun i _ ↦
    (Convexity.StdSimplex.continuous_weights_apply ℝ i).smul continuous_const)
@[simp]
theorem affineSimplex_vertex {n : ℕ} (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    affineSimplex v (Convexity.StdSimplex.single i) = v i := by
  change ∑ j, (Finsupp.single i (1 : ℝ)) j • v j = v i
  rw [← Finsupp.sum_fintype (Finsupp.single i (1 : ℝ))
    (fun j a => a • v j) (fun _ => zero_smul _ _), Finsupp.sum_single_index]
  · exact one_smul ℝ _
  · exact zero_smul ℝ _
theorem affineSimplex_comp_map {n m : ℕ} (v : Fin (n + 1) → E)
    (f : Fin (m + 1) → Fin (n + 1)) :
    (affineSimplex v).comp ⟨Convexity.StdSimplex.map f, Convexity.StdSimplex.continuous_map ℝ f⟩ =
      affineSimplex (v ∘ f) := by
  ext x
  change ∑ j, (x.weights.mapDomain f) j • v j = ∑ i, x.weights i • v (f i)
  rw [← Finsupp.sum_fintype (x.weights.mapDomain f)
    (fun j a => a • v j) (fun _ => zero_smul _ _),
    ← Finsupp.sum_fintype x.weights (fun i a => a • v (f i)) (fun _ => zero_smul _ _)]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _)
    (fun _ _ _ => add_smul _ _ _)
theorem range_affineSimplex_subset {n : ℕ} (v : Fin (n + 1) → E) {s : Set E}
    (hs : Convex ℝ s) (hv : ∀ i, v i ∈ s) : Set.range (affineSimplex v) ⊆ s := by
  rintro _ ⟨x, rfl⟩
  exact hs.sum_mem (fun i _ ↦ x.weights_nonneg i) x.total_of_fintype (fun i _ ↦ hv i)
def affineSingularSimplex {n : ℕ} (v : Fin (n + 1) → E) :
    TopCat.toSSet'.obj (TopCat.of E) _⦋n⦌ :=
  ((TopCat.of E).toSSetObjEquiv' (op ⦋n⦌)).symm (affineSimplex v)
def singularSimplexVertices {n : ℕ} (σ : TopCat.toSSet'.obj (TopCat.of E) _⦋n⦌) :
    Fin (n + 1) → E :=
  fun i ↦ (TopCat.of E).toSSetObjEquiv' (op ⦋n⦌) σ (Convexity.StdSimplex.single i)
@[simp]
theorem singularSimplexVertices_affineSingularSimplex {n : ℕ} (v : Fin (n + 1) → E) :
    singularSimplexVertices (affineSingularSimplex v) = v := by
  funext i
  exact affineSimplex_vertex v i
omit [NormedSpace ℝ E] in
theorem singularSimplexVertices_map {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : TopCat.toSSet'.obj (TopCat.of E) _⦋n⦌) :
    singularSimplexVertices ((TopCat.toSSet'.obj (TopCat.of E)).map f.op σ) =
      singularSimplexVertices σ ∘ f := by
  funext i
  change (TopCat.of E).toSSetObjEquiv' (op ⦋n⦌) σ
      (Convexity.StdSimplex.map f (Convexity.StdSimplex.single i)) = _
  rw [Convexity.StdSimplex.map_single]
  rfl
omit [NormedSpace ℝ E] in
@[simp]
theorem singularSimplexVertices_δ {n : ℕ}
    (σ : TopCat.toSSet'.obj (TopCat.of E) _⦋n + 1⦌) (i : Fin (n + 2)) :
    singularSimplexVertices ((TopCat.toSSet'.obj (TopCat.of E)).δ i σ) =
      singularSimplexVertices σ ∘ i.succAbove :=
  singularSimplexVertices_map (SimplexCategory.δ i) σ
theorem map_affineSingularSimplex {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (v : Fin (n + 1) → E) :
    (TopCat.toSSet'.obj (TopCat.of E)).map f.op (affineSingularSimplex v) =
      affineSingularSimplex (v ∘ f) := by
  apply ((TopCat.of E).toSSetObjEquiv' (op ⦋m⦌)).injective
  change (affineSimplex v).comp
    ⟨Convexity.StdSimplex.map f, Convexity.StdSimplex.continuous_map ℝ f⟩ = affineSimplex (v ∘ f)
  exact affineSimplex_comp_map v f
def affineStraightening : TopCat.toSSet'.obj (TopCat.of E) ⟶ TopCat.toSSet'.obj (TopCat.of E) where
  app n := ↾fun σ ↦ affineSingularSimplex (n := n.unop.len) (singularSimplexVertices σ)
  naturality n m f := by
    ext σ
    change affineSingularSimplex (singularSimplexVertices
      ((TopCat.toSSet'.obj (TopCat.of E)).map f σ)) =
        (TopCat.toSSet'.obj (TopCat.of E)).map f
          (affineSingularSimplex (singularSimplexVertices σ))
    exact (congrArg affineSingularSimplex (singularSimplexVertices_map f.unop σ)).trans
      (map_affineSingularSimplex f.unop (singularSimplexVertices σ)).symm
@[simp]
theorem affineStraightening_affineSingularSimplex {n : ℕ} (v : Fin (n + 1) → E) :
    (affineStraightening (E := E)).app (op ⦋n⦌) (affineSingularSimplex v) =
      affineSingularSimplex v := by
  change affineSingularSimplex (singularSimplexVertices (affineSingularSimplex v)) = _
  rw [singularSimplexVertices_affineSingularSimplex]
theorem affineSingularSimplex_vertices_zero (σ : TopCat.toSSet'.obj (TopCat.of E) _⦋0⦌) :
    affineSingularSimplex (singularSimplexVertices σ) = σ := by
  apply ((TopCat.of E).toSSetObjEquiv' (op ⦋0⦌)).injective
  ext x
  obtain rfl := Subsingleton.elim x (Convexity.StdSimplex.single (0 : Fin 1))
  exact affineSimplex_vertex _ 0
@[simp]
theorem δ_affineSingularSimplex {n : ℕ} (v : Fin (n + 2) → E) (i : Fin (n + 2)) :
    (TopCat.toSSet'.obj (TopCat.of E)).δ i (affineSingularSimplex v) =
      affineSingularSimplex (v ∘ i.succAbove) := by
  apply ((TopCat.of E).toSSetObjEquiv' (op ⦋n⦌)).injective
  change (affineSimplex v).comp
    ⟨Convexity.StdSimplex.map i.succAbove, Convexity.StdSimplex.continuous_map ℝ i.succAbove⟩ =
      affineSimplex (v ∘ i.succAbove)
  exact affineSimplex_comp_map v i.succAbove
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace DifferentialGeometry.Homology
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)
theorem affineCone_boundary_generator {n : ℕ} (p : E) (v : Fin (n + 2) → E) :
    CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex (affineSingularSimplex (Fin.cons p v))) (((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).d (n + 2) (n + 1)) =
    (TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex (affineSingularSimplex v) -
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex
          (affineSingularSimplex (Fin.cons p (v ∘ i.succAbove))) := by
  rw [SSet.ιChainComplex_d, Fin.sum_univ_succ]
  simp only [δ_affineSingularSimplex, Fin.val_zero, pow_zero, one_zsmul,
    Fin.succAbove_zero, Fin.cons_comp_succ, Fin.cons_comp_succ_succAbove,
    Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]
  rfl
theorem affineCone_boundary_generator_zero (p q : E) :
    CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex (affineSingularSimplex (Fin.cons p (fun _ : Fin 1 ↦ q)))) (((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).d 1 0) =
    (TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex
        (affineSingularSimplex (fun _ : Fin 1 ↦ q)) -
      (TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex
        (affineSingularSimplex (fun _ : Fin 1 ↦ p)) := by
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
  simp only [δ_affineSingularSimplex]
  have h₀ : Fin.cons p (fun _ : Fin 1 ↦ q) ∘ (0 : Fin 2).succAbove =
      (fun _ : Fin 1 ↦ q) := rfl
  have h₁ : Fin.cons p (fun _ : Fin 1 ↦ q) ∘ (1 : Fin 2).succAbove =
      (fun _ : Fin 1 ↦ p) := by
    funext i
    fin_cases i
    rfl
  rw [h₀, h₁]
  simp [sub_eq_add_neg]
def affineCone (p : E) (n : ℕ) :
    ((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).X n ⟶
      ((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).X (n + 1) :=
  Sigma.desc (fun σ ↦ (TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex
    (affineSingularSimplex (Fin.cons p (singularSimplexVertices σ))))
@[simp]
theorem ι_affineCone (p : E) {n : ℕ}
    (σ : TopCat.toSSet'.obj (TopCat.of E) _⦋n⦌) :
    CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (affineCone R p n) =
      (TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex
        (affineSingularSimplex (Fin.cons p (singularSimplexVertices σ))) :=
  Sigma.ι_desc _ _
theorem affineCone_boundary (p : E) (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (affineCone R p (n + 1)) (((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).d (n + 2) (n + 1)) +
      CategoryTheory.CategoryStruct.comp (((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).d (n + 1) n) (affineCone R p n) =
        (SSet.chainComplexMap (affineStraightening (E := E)) R).f (n + 1) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [Preadditive.comp_add, ← Category.assoc, ι_affineCone,
    affineCone_boundary_generator, ← Category.assoc, SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, ι_affineCone,
    SSet.ι_chainComplexMap_f, singularSimplexVertices_δ]
  apply sub_add_cancel
def singularChainAugmentation :
    ((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).X 0 ⟶ R :=
  Sigma.desc (fun _ : TopCat.toSSet'.obj (TopCat.of E) _⦋0⦌ ↦ 𝟙 R)
omit [NormedSpace ℝ E] in
@[simp]
theorem ι_singularChainAugmentation (σ : TopCat.toSSet'.obj (TopCat.of E) _⦋0⦌) :
    CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (singularChainAugmentation (E := E) R) = 𝟙 R :=
  Sigma.ι_desc _ _
omit [NormedSpace ℝ E] in
theorem d_singularChainAugmentation :
    CategoryTheory.CategoryStruct.comp (((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).d 1 0) (singularChainAugmentation (E := E) R) = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ιChainComplex_d, Fin.sum_univ_two]
  simp only [Preadditive.add_comp, Preadditive.neg_comp,
    ι_singularChainAugmentation, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_zsmul, neg_one_zsmul, add_neg_cancel, comp_zero]
theorem affineCone_boundary_zero (p : E) :
    CategoryTheory.CategoryStruct.comp (affineCone R p 0) (((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).d 1 0) =
      𝟙 _ - CategoryTheory.CategoryStruct.comp (singularChainAugmentation (E := E) R) ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex (affineSingularSimplex (fun _ : Fin 1 ↦ p))) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_affineCone, Preadditive.comp_sub, Category.comp_id]
  have hσ : singularSimplexVertices σ = (fun _ : Fin 1 ↦ singularSimplexVertices σ 0) := by
    funext i
    fin_cases i
    rfl
  rw [hσ, affineCone_boundary_generator_zero]
  have hpoint : affineSingularSimplex (fun _ : Fin 1 ↦ singularSimplexVertices σ 0) = σ := by
    rw [← hσ]
    exact affineSingularSimplex_vertices_zero σ
  rw [hpoint]
  rw [← Category.assoc, ι_singularChainAugmentation, Category.id_comp]
theorem affineStraightening_f_zero :
    (SSet.chainComplexMap (affineStraightening (E := E)) R).f 0 = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [SSet.ι_chainComplexMap_f, Category.comp_id]
  change (TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex
      (affineSingularSimplex (singularSimplexVertices σ)) = _
  rw [affineSingularSimplex_vertices_zero]
theorem affineCone_straightening (p : E) (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (affineCone R p n) ((SSet.chainComplexMap (affineStraightening (E := E)) R).f (n + 1)) =
      affineCone R p n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_affineCone, SSet.ι_chainComplexMap_f,
    affineStraightening_affineSingularSimplex]
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace DifferentialGeometry.Homology
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
def singularSimplexBarycenter {n : ℕ}
    (σ : TopCat.toSSet'.obj (TopCat.of E) _⦋n⦌) : E :=
  Finset.univ.centerMass (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (singularSimplexVertices σ)
theorem singularSimplexBarycenter_mem {n : ℕ}
    (σ : TopCat.toSSet'.obj (TopCat.of E) _⦋n⦌) {s : Set E}
    (hs : Convex ℝ s) (hv : ∀ i, singularSimplexVertices σ i ∈ s) :
    singularSimplexBarycenter σ ∈ s :=
  hs.centerMass_mem (fun _ _ ↦ zero_le_one)
    (by simpa using (Nat.cast_pos.mpr (Nat.succ_pos n) : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)))
    (fun i _ ↦ hv i)
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
def affineSubdivisionMap (n : ℕ) :
    ((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).X n ⟶
      ((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).X n :=
  match n with
  | 0 => 𝟙 _
  | n + 1 => Sigma.desc (fun σ ↦
      CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (CategoryTheory.CategoryStruct.comp (((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).d (n + 1) n) (CategoryTheory.CategoryStruct.comp (affineSubdivisionMap n) (affineCone R (singularSimplexBarycenter σ) n))))
@[simp]
theorem affineSubdivisionMap_zero : affineSubdivisionMap (E := E) R 0 = 𝟙 _ := rfl
theorem ι_affineSubdivisionMap_succ (n : ℕ)
    (σ : TopCat.toSSet'.obj (TopCat.of E) _⦋n + 1⦌) :
    CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (affineSubdivisionMap R (n + 1)) =
      CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (CategoryTheory.CategoryStruct.comp (((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).d (n + 1) n) (CategoryTheory.CategoryStruct.comp (affineSubdivisionMap R n) (affineCone R (singularSimplexBarycenter σ) n))) :=
  Sigma.ι_desc _ _
theorem affineSubdivisionMap_straightening (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (affineSubdivisionMap (E := E) R n) ((SSet.chainComplexMap (affineStraightening (E := E)) R).f n) =
        affineSubdivisionMap R n := by
  cases n with
  | zero => rw [affineSubdivisionMap_zero, affineStraightening_f_zero, Category.id_comp]
  | succ n =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, ι_affineSubdivisionMap_succ]
    simp only [Category.assoc, affineCone_straightening]
theorem affineSubdivisionMap_comm (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (affineSubdivisionMap (E := E) R (n + 1)) (((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).d (n + 1) n) =
      CategoryTheory.CategoryStruct.comp (((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).d (n + 1) n) (affineSubdivisionMap R n) := by
  induction n with
  | zero =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, ι_affineSubdivisionMap_succ]
    simp only [affineSubdivisionMap_zero, Category.id_comp, Category.comp_id, Category.assoc]
    rw [affineCone_boundary_zero]
    simp only [Preadditive.comp_sub, Category.comp_id]
    rw [← Category.assoc _ (singularChainAugmentation (E := E) R),
      d_singularChainAugmentation, zero_comp, comp_zero, sub_zero]
  | succ n hn =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, ι_affineSubdivisionMap_succ]
    simp only [Category.assoc]
    rw [eq_sub_of_add_eq (affineCone_boundary R (singularSimplexBarycenter σ) n)]
    simp only [Preadditive.comp_sub, affineSubdivisionMap_straightening]
    rw [← Category.assoc (affineSubdivisionMap R (n + 1)), hn]
    simp only [Category.assoc]
    rw [← Category.assoc
      (((TopCat.toSSet'.obj (TopCat.of E)).chainComplex R).d (n + 2) (n + 1))]
    simp only [HomologicalComplex.d_comp_d, zero_comp, comp_zero, sub_zero]
def affineSubdivision :
    (TopCat.toSSet'.obj (TopCat.of E)).chainComplex R ⟶
      (TopCat.toSSet'.obj (TopCat.of E)).chainComplex R where
  f := affineSubdivisionMap R
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    exact affineSubdivisionMap_comm R j
@[simp]
theorem affineSubdivision_f (n : ℕ) :
    (affineSubdivision (E := E) R).f n = affineSubdivisionMap R n := rfl
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace DifferentialGeometry.Homology
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)
private theorem straightening_f_idempotent (n : ℕ) : CategoryTheory.CategoryStruct.comp (((SSet.chainComplexMap (affineStraightening (E := E)) R)).f n) (((SSet.chainComplexMap (affineStraightening (E := E)) R)).f n) = ((SSet.chainComplexMap (affineStraightening (E := E)) R)).f n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]
  change (TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex
      ((affineStraightening (E := E)).app (op ⦋n⦌)
        (affineSingularSimplex (singularSimplexVertices σ))) = _
  rw [affineStraightening_affineSingularSimplex]
  rfl
private theorem difference_f_straightening (n : ℕ) : CategoryTheory.CategoryStruct.comp (((((affineSubdivision (E := E) R) - (SSet.chainComplexMap (affineStraightening (E := E)) R)))).f n) (((SSet.chainComplexMap (affineStraightening (E := E)) R)).f n) = ((((affineSubdivision (E := E) R) - (SSet.chainComplexMap (affineStraightening (E := E)) R)))).f n := by
  rw [HomologicalComplex.sub_f_apply, Preadditive.sub_comp, affineSubdivision_f,
    affineSubdivisionMap_straightening, straightening_f_idempotent]
private theorem difference_f_zero : ((((affineSubdivision (E := E) R) - (SSet.chainComplexMap (affineStraightening (E := E)) R)))).f 0 = 0 := by
  rw [HomologicalComplex.sub_f_apply, affineSubdivision_f, affineSubdivisionMap_zero,
    affineStraightening_f_zero, sub_self]
theorem affineCone_fills_cycle (p : E) {n : ℕ} {T : ModuleCat.{u} k}
    (z : T ⟶ ((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).X (n + 1)) (hz : CategoryTheory.CategoryStruct.comp (z) (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n) = 0)
    (haff : CategoryTheory.CategoryStruct.comp (z) (((SSet.chainComplexMap (affineStraightening (E := E)) R)).f (n + 1)) = z) :
    CategoryTheory.CategoryStruct.comp (z) (CategoryTheory.CategoryStruct.comp (affineCone R p (n + 1)) (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 2) (n + 1))) = z := by
  rw [eq_sub_of_add_eq (affineCone_boundary R p n), Preadditive.comp_sub, haff,
    ← Category.assoc, hz, zero_comp, sub_zero]
def affineSubdivisionHomotopyMap (n : ℕ) : ((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).X n ⟶ ((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).X (n + 1) :=
  match n with
  | 0 => 0
  | n + 1 => Sigma.desc (fun σ ↦
      CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (((((affineSubdivision (E := E) R) - (SSet.chainComplexMap (affineStraightening (E := E)) R)))).f (n + 1)) - CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n) (affineSubdivisionHomotopyMap n)))) (affineCone R (singularSimplexBarycenter σ) (n + 1)))
@[simp]
theorem affineSubdivisionHomotopyMap_zero : affineSubdivisionHomotopyMap (E := E) R 0 = 0 := rfl
theorem ι_affineSubdivisionHomotopyMap_succ (n : ℕ)
    (σ : TopCat.toSSet'.obj (TopCat.of E) _⦋n + 1⦌) :
    CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (affineSubdivisionHomotopyMap R (n + 1)) =
      CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (((((affineSubdivision (E := E) R) - (SSet.chainComplexMap (affineStraightening (E := E)) R)))).f (n + 1)) - CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n) (affineSubdivisionHomotopyMap R n)))) (affineCone R (singularSimplexBarycenter σ) (n + 1)) :=
  Sigma.ι_desc _ _
theorem affineSubdivisionHomotopyMap_straightening (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (affineSubdivisionHomotopyMap (E := E) R n) (((SSet.chainComplexMap (affineStraightening (E := E)) R)).f (n + 1)) =
      affineSubdivisionHomotopyMap R n := by
  cases n with
  | zero => rw [affineSubdivisionHomotopyMap_zero, zero_comp]
  | succ n =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, ι_affineSubdivisionHomotopyMap_succ]
    simp only [Category.assoc, affineCone_straightening]
private def homotopyPrev (n : ℕ) : ((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).X n ⟶ ((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).X n :=
  match n with
  | 0 => 0
  | n + 1 => CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n) (affineSubdivisionHomotopyMap R n)
private theorem d_homotopyPrev (n : ℕ) : CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n) (homotopyPrev R n) = 0 := by
  cases n with
  | zero => exact comp_zero
  | succ n =>
    change CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 2) (n + 1)) ((CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n) (affineSubdivisionHomotopyMap R n))) = 0
    rw [← Category.assoc, ((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d_comp_d, zero_comp]
private theorem affineSubdivisionHomotopyMap_comm_aux (n : ℕ) :
    ((((affineSubdivision (E := E) R) - (SSet.chainComplexMap (affineStraightening (E := E)) R)))).f n = homotopyPrev R n +
      CategoryTheory.CategoryStruct.comp (affineSubdivisionHomotopyMap R n) (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n) := by
  induction n with
  | zero => simp only [homotopyPrev, affineSubdivisionHomotopyMap_zero,
      difference_f_zero, zero_comp, add_zero]
  | succ n hn =>
    change ((((affineSubdivision (E := E) R) - (SSet.chainComplexMap (affineStraightening (E := E)) R)))).f (n + 1) = CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n) (affineSubdivisionHomotopyMap R n) +
      CategoryTheory.CategoryStruct.comp (affineSubdivisionHomotopyMap R (n + 1)) (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 2) (n + 1))
    apply SSet.chainComplex_hom_ext
    intro σ
    simp only [Preadditive.comp_add]
    rw [← Category.assoc _ (affineSubdivisionHomotopyMap R (n + 1)),
      ι_affineSubdivisionHomotopyMap_succ, Category.assoc]
    let z : R ⟶ ((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).X (n + 1) :=
      CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (((((affineSubdivision (E := E) R) - (SSet.chainComplexMap (affineStraightening (E := E)) R)))).f (n + 1)) -
        CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n) (affineSubdivisionHomotopyMap R n))
    have hza : CategoryTheory.CategoryStruct.comp (z) (((SSet.chainComplexMap (affineStraightening (E := E)) R)).f (n + 1)) = z := by
      dsimp only [z]
      simp only [Preadditive.sub_comp, Category.assoc, difference_f_straightening,
        affineSubdivisionHomotopyMap_straightening]
    have hzc : CategoryTheory.CategoryStruct.comp (z) (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n) = 0 := by
      dsimp only [z]
      simp only [Preadditive.sub_comp, Category.assoc]
      rw [((((affineSubdivision (E := E) R) - (SSet.chainComplexMap (affineStraightening (E := E)) R)))).comm, hn]
      simp only [Preadditive.comp_add]
      rw [d_homotopyPrev]
      simp only [comp_zero, zero_add, sub_self]
    rw [affineCone_fills_cycle R (singularSimplexBarycenter σ) z hzc hza]
    dsimp only [z]
    abel
theorem affineSubdivisionHomotopyMap_comm (n : ℕ) :
    ((((affineSubdivision (E := E) R) - (SSet.chainComplexMap (affineStraightening (E := E)) R)))).f (n + 1) = CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n) (affineSubdivisionHomotopyMap R n) +
      CategoryTheory.CategoryStruct.comp (affineSubdivisionHomotopyMap R (n + 1)) (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 2) (n + 1)) :=
  affineSubdivisionHomotopyMap_comm_aux R (n + 1)
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology
universe u v w
namespace DifferentialGeometry.Homology
variable (X : TopCat.{u}) {ι : Type v} (U : ι → Set X)
def smallSingularSimplices : (TopCat.toSSet'.obj X).Subcomplex where
  obj n := {σ | ∃ i, Set.range (X.toSSetObjEquiv' n σ) ⊆ U i}
  map f σ h := by
    obtain ⟨i, hi⟩ := h
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨Convexity.StdSimplex.map f.unop z, rfl⟩
theorem smallSingularSimplices_le {κ : Type w} (V : κ → Set X)
    (hUV : ∀ i, ∃ j, U i ⊆ V j) :
    smallSingularSimplices X U ≤ smallSingularSimplices X V := by
  intro n σ hσ
  obtain ⟨i, hi⟩ := hσ
  obtain ⟨j, hj⟩ := hUV i
  exact ⟨j, hi.trans hj⟩
variable {X U} {Y : TopCat.{u}} {κ : Type w} {V : κ → Set Y}
def smallSingularSimplicesMap (f : X ⟶ Y)
    (hf : ∀ i, ∃ j, Set.MapsTo f (U i) (V j)) :
    (smallSingularSimplices X U : SSet) ⟶ smallSingularSimplices Y V where
  app n := ↾fun σ ↦ ⟨(TopCat.toSSet'.map f).app n σ.val, by
    obtain ⟨i, hi⟩ := σ.property
    obtain ⟨j, hj⟩ := hf i
    refine ⟨j, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hj (hi ⟨z, rfl⟩)⟩
  naturality _ _ _ := by
    ext σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((TopCat.toSSet'.map f).naturality _) σ.val
@[simp]
theorem smallSingularSimplicesMap_ι (f : X ⟶ Y)
    (hf : ∀ i, ∃ j, Set.MapsTo f (U i) (V j)) :
    CategoryTheory.CategoryStruct.comp (smallSingularSimplicesMap f hf) ((smallSingularSimplices Y V).ι) =
      CategoryTheory.CategoryStruct.comp ((smallSingularSimplices X U).ι) (TopCat.toSSet'.map f) := rfl
variable (X U) {k : Type u} [Ring k] (R : ModuleCat.{u} k)
def smallChainMap :
    (smallSingularSimplices X U : SSet).chainComplex R ⟶
      ((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).obj X :=
  SSet.chainComplexMap (smallSingularSimplices X U).ι R
@[simp]
theorem ι_smallChainMap_f {n : ℕ}
    (σ : (smallSingularSimplices X U : SSet) _⦋n⦌) :
    CategoryTheory.CategoryStruct.comp ((smallSingularSimplices X U : SSet).ιChainComplex σ) ((smallChainMap X U R).f n) =
      (TopCat.toSSet'.obj X).ιChainComplex σ.val :=
  SSet.ι_chainComplexMap_f _ _ _ R σ
private def smallChainProjection (n : ℕ) :
    (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).obj X).X n ⟶
      ((smallSingularSimplices X U : SSet).chainComplex R).X n := by
  classical
  exact Sigma.desc (fun σ ↦ if hσ : σ ∈ (smallSingularSimplices X U).obj (op ⦋n⦌)
    then (smallSingularSimplices X U : SSet).ιChainComplex ⟨σ, hσ⟩ else 0)
private theorem smallChainMap_projection (n : ℕ) :
    CategoryTheory.CategoryStruct.comp ((smallChainMap X U R).f n) (smallChainProjection X U R n) = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_smallChainMap_f]
  change CategoryTheory.CategoryStruct.comp (Sigma.ι _ σ.val) (Sigma.desc _) = _
  rw [Sigma.ι_desc]
  simp only [dite_eq_left σ.property, Category.comp_id]
  rfl
theorem mono_smallChainMap_f (n : ℕ) : Mono ((smallChainMap X U R).f n) := by
  have : IsSplitMono ((smallChainMap X U R).f n) :=
    IsSplitMono.mk' ⟨smallChainProjection X U R n, smallChainMap_projection X U R n⟩
  infer_instance
theorem mono_smallChainMap : Mono (smallChainMap X U R) :=
  HomologicalComplex.mono_of_mono_f _ (mono_smallChainMap_f X U R)
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace DifferentialGeometry.Homology
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} (hs : Convex ℝ s)
omit [NormedSpace ℝ E] in
private theorem small_vertices_mem {n : ℕ} (σ : ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) _⦋n⦌) (i : Fin (n + 1)) :
    singularSimplexVertices σ.val i ∈ s := by
  obtain ⟨_, hσ⟩ := σ.property
  exact hσ ⟨Convexity.StdSimplex.single i, rfl⟩
def smallBarycenter {n : ℕ} (σ : ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) _⦋n⦌) : s :=
  ⟨singularSimplexBarycenter σ.val,
    singularSimplexBarycenter_mem _ hs (small_vertices_mem σ)⟩
def smallAffineSimplex {n : ℕ} (σ : ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) _⦋n⦌) : ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) _⦋n⦌ :=
  ⟨affineSingularSimplex (singularSimplexVertices σ.val), by
    refine ⟨(), ?_⟩
    exact range_affineSimplex_subset _ hs (small_vertices_mem σ)⟩
def smallConeSimplex (p : s) {n : ℕ} (σ : ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) _⦋n⦌) :
    ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) _⦋n + 1⦌ :=
  ⟨affineSingularSimplex (Fin.cons (p : E) (singularSimplexVertices σ.val)), by
    refine ⟨(), ?_⟩
    exact range_affineSimplex_subset _ hs (Fin.cases p.property (small_vertices_mem σ))⟩
def smallAffineStraightening : ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) ⟶ ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) :=
  SSet.Subcomplex.lift (CategoryTheory.CategoryStruct.comp (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s))).ι) (affineStraightening)) (by
    intro n τ hτ
    obtain ⟨σ, rfl⟩ := hτ
    exact (smallAffineSimplex hs (n := n.unop.len) σ).property)
theorem smallAffineStraightening_ι :
    CategoryTheory.CategoryStruct.comp (smallAffineStraightening hs) (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s))).ι) = CategoryTheory.CategoryStruct.comp (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s))).ι) (affineStraightening) := rfl
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
theorem smallAffineStraightening_inclusion : CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (smallAffineStraightening hs) R))) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R))) = CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R))) (((_root_.SSet.chainComplexMap (affineStraightening (E := E)) R))) := by
  change CategoryTheory.CategoryStruct.comp (((SSet.chainComplexFunctor _).obj R).map _) (((SSet.chainComplexFunctor _).obj R).map _) =
    CategoryTheory.CategoryStruct.comp (((SSet.chainComplexFunctor _).obj R).map _) (((SSet.chainComplexFunctor _).obj R).map _)
  rw [← Functor.map_comp, ← Functor.map_comp, smallAffineStraightening_ι]
def smallAffineCone (p : s) (n : ℕ) : ((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).X n ⟶ ((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).X (n + 1) :=
  Sigma.desc (fun σ ↦ ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex (smallConeSimplex hs p σ))
theorem ι_smallAffineCone (p : s) {n : ℕ} (σ : ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) _⦋n⦌) :
    CategoryTheory.CategoryStruct.comp (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) (smallAffineCone hs R p n) =
      ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex (smallConeSimplex hs p σ) :=
  Sigma.ι_desc _ _
theorem smallAffineCone_inclusion (p : s) (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (smallAffineCone hs R p n) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f (n + 1)) = CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f n) (affineCone R (p : E) n) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_smallAffineCone, SSet.ι_chainComplexMap_f,
    ← Category.assoc, SSet.ι_chainComplexMap_f, ι_affineCone]
  rfl
def smallAffineSubdivisionMap (n : ℕ) : ((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).X n ⟶ ((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).X n :=
  match n with
  | 0 => 𝟙 _
  | n + 1 => Sigma.desc (fun σ ↦ CategoryTheory.CategoryStruct.comp (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) (CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).d (n + 1) n) (CategoryTheory.CategoryStruct.comp (smallAffineSubdivisionMap n) (smallAffineCone hs R (smallBarycenter hs σ) n))))
@[simp]
theorem smallAffineSubdivisionMap_zero : smallAffineSubdivisionMap hs R 0 = 𝟙 _ := rfl
theorem ι_smallAffineSubdivisionMap_succ (n : ℕ) (σ : ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) _⦋n + 1⦌) :
    CategoryTheory.CategoryStruct.comp (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) (smallAffineSubdivisionMap hs R (n + 1)) =
      CategoryTheory.CategoryStruct.comp (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) (CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).d (n + 1) n) (CategoryTheory.CategoryStruct.comp (smallAffineSubdivisionMap hs R n) (smallAffineCone hs R (smallBarycenter hs σ) n))) :=
  Sigma.ι_desc _ _
theorem smallAffineSubdivisionMap_inclusion (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (smallAffineSubdivisionMap hs R n) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f n) = CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f n) (affineSubdivisionMap R n) := by
  induction n with
  | zero => rw [smallAffineSubdivisionMap_zero, affineSubdivisionMap_zero,
      Category.id_comp, Category.comp_id]
  | succ n hn =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, ι_smallAffineSubdivisionMap_succ]
    simp only [Category.assoc]
    rw [smallAffineCone_inclusion]
    rw [← Category.assoc (smallAffineSubdivisionMap hs R n), hn]
    simp only [Category.assoc]
    rw [← Category.assoc (((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).d (n + 1) n), ← ((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).comm]
    simp only [Category.assoc]
    rw [← Category.assoc _ (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f (n + 1)), SSet.ι_chainComplexMap_f]
    rw [← Category.assoc (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f (n + 1)),
      SSet.ι_chainComplexMap_f, ι_affineSubdivisionMap_succ]
    rfl
private theorem smallDifference_inclusion (n : ℕ) :
    CategoryTheory.CategoryStruct.comp ((smallAffineSubdivisionMap hs R n - ((_root_.SSet.chainComplexMap (smallAffineStraightening hs) R)).f n)) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f n) =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f n) ((affineSubdivision R - (_root_.SSet.chainComplexMap (affineStraightening (E := E)) R)).f n) := by
  rw [Preadditive.sub_comp, smallAffineSubdivisionMap_inclusion]
  have h := HomologicalComplex.congr_hom (smallAffineStraightening_inclusion hs R) n
  simp only [HomologicalComplex.comp_f] at h
  rw [h, HomologicalComplex.sub_f_apply, Preadditive.comp_sub, affineSubdivision_f]
def smallAffineSubdivisionHomotopyMap (n : ℕ) : ((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).X n ⟶ ((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).X (n + 1) :=
  match n with
  | 0 => 0
  | n + 1 => Sigma.desc (fun σ ↦
      CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) ((smallAffineSubdivisionMap hs R (n + 1) - ((_root_.SSet.chainComplexMap (smallAffineStraightening hs) R)).f (n + 1))) - CategoryTheory.CategoryStruct.comp (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) (CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).d (n + 1) n) (smallAffineSubdivisionHomotopyMap n)))) (smallAffineCone hs R (smallBarycenter hs σ) (n + 1)))
@[simp]
theorem smallAffineSubdivisionHomotopyMap_zero :
    smallAffineSubdivisionHomotopyMap hs R 0 = 0 := rfl
theorem ι_smallAffineSubdivisionHomotopyMap_succ (n : ℕ) (σ : ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) _⦋n + 1⦌) :
    CategoryTheory.CategoryStruct.comp (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) (smallAffineSubdivisionHomotopyMap hs R (n + 1)) =
      CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) ((smallAffineSubdivisionMap hs R (n + 1) - ((_root_.SSet.chainComplexMap (smallAffineStraightening hs) R)).f (n + 1))) - CategoryTheory.CategoryStruct.comp (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) (CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).d (n + 1) n) (smallAffineSubdivisionHomotopyMap hs R n)))) (smallAffineCone hs R (smallBarycenter hs σ) (n + 1)) :=
  Sigma.ι_desc _ _
theorem smallAffineSubdivisionHomotopyMap_inclusion (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (smallAffineSubdivisionHomotopyMap hs R n) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f (n + 1)) =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f n) (affineSubdivisionHomotopyMap R n) := by
  induction n with
  | zero => rw [smallAffineSubdivisionHomotopyMap_zero, affineSubdivisionHomotopyMap_zero,
      zero_comp, comp_zero]
  | succ n hn =>
    apply SSet.chainComplex_hom_ext
    intro σ
    have hz :
        CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) ((smallAffineSubdivisionMap hs R (n + 1) - ((_root_.SSet.chainComplexMap (smallAffineStraightening hs) R)).f (n + 1))) - CategoryTheory.CategoryStruct.comp (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) (CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).d (n + 1) n) (smallAffineSubdivisionHomotopyMap hs R n)))) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f (n + 1)) =
        CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ.val) ((affineSubdivision R - (_root_.SSet.chainComplexMap (affineStraightening (E := E)) R)).f (n + 1)) -
          CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ.val) (CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n) (affineSubdivisionHomotopyMap R n)) := by
      rw [Preadditive.sub_comp]
      simp only [Category.assoc]
      rw [smallDifference_inclusion, hn]
      rw [← Category.assoc (((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).d (n + 1) n), ← ((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).comm]
      simp only [Category.assoc]
      rw [← Category.assoc (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f (n + 1)),
        SSet.ι_chainComplexMap_f]
      rw [← Category.assoc (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f (n + 1)),
        SSet.ι_chainComplexMap_f]
      rfl
    rw [← Category.assoc, ι_smallAffineSubdivisionHomotopyMap_succ, Category.assoc,
      smallAffineCone_inclusion, ← Category.assoc, hz]
    rw [← Category.assoc (((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet).ιChainComplex σ) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f (n + 1)),
      SSet.ι_chainComplexMap_f, ι_affineSubdivisionHomotopyMap_succ]
    rfl
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace DifferentialGeometry.Homology
variable {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] (f : E →L[ℝ] E')
theorem affineSimplex_map_linear {n : ℕ} (v : Fin (n + 1) → E) :
    (⟨f, f.continuous⟩ : C(E, E')).comp (affineSimplex v) = affineSimplex (f ∘ v) := by
  ext x
  change f (∑ i, x.weights i • v i) = ∑ i, x.weights i • f (v i)
  simp only [map_sum, map_smul]
theorem map_affineSingularSimplex_linear {n : ℕ} (v : Fin (n + 1) → E) :
    ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))).app (op ⦋n⦌) (affineSingularSimplex v) = affineSingularSimplex (f ∘ v) := by
  apply ((TopCat.of E').toSSetObjEquiv' (op ⦋n⦌)).injective
  exact affineSimplex_map_linear f v
theorem singularSimplexVertices_map_linear {n : ℕ}
    (σ : TopCat.toSSet'.obj (TopCat.of E) _⦋n⦌) :
    singularSimplexVertices (((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))).app (op ⦋n⦌) σ) = f ∘ singularSimplexVertices σ := rfl
theorem singularSimplexBarycenter_map_linear {n : ℕ}
    (σ : TopCat.toSSet'.obj (TopCat.of E) _⦋n⦌) :
    singularSimplexBarycenter (((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))).app (op ⦋n⦌) σ) = f (singularSimplexBarycenter σ) := by
  simp only [singularSimplexBarycenter, singularSimplexVertices_map_linear,
    Finset.centerMass, Function.comp_apply, map_smul, map_sum]
theorem affineStraightening_naturality_linear :
    CategoryTheory.CategoryStruct.comp (((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f)))))) (affineStraightening (E := E')) = CategoryTheory.CategoryStruct.comp (affineStraightening (E := E)) (((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f)))))) := by
  ext n σ
  exact (congrArg affineSingularSimplex (singularSimplexVertices_map_linear f σ)).trans
    (map_affineSingularSimplex_linear f (singularSimplexVertices σ)).symm
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
theorem affineStraightening_chain_naturality_linear : CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R))) (((_root_.SSet.chainComplexMap (affineStraightening (E := E')) R))) = CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (affineStraightening (E := E)) R))) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R))) := by
  change CategoryTheory.CategoryStruct.comp (((SSet.chainComplexFunctor _).obj R).map _) (((SSet.chainComplexFunctor _).obj R).map _) =
    CategoryTheory.CategoryStruct.comp (((SSet.chainComplexFunctor _).obj R).map _) (((SSet.chainComplexFunctor _).obj R).map _)
  rw [← Functor.map_comp, ← Functor.map_comp, affineStraightening_naturality_linear]
theorem affineCone_naturality_linear (p : E) (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (affineCone R p n) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f (n + 1)) = CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f n) (affineCone R (f p) n) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_affineCone, SSet.ι_chainComplexMap_f,
    map_affineSingularSimplex_linear]
  rw [← Category.assoc ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f n),
    SSet.ι_chainComplexMap_f, ι_affineCone, singularSimplexVertices_map_linear, Fin.comp_cons]
theorem affineSubdivisionMap_naturality_linear (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (affineSubdivisionMap (E := E) R n) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f n) =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f n) (affineSubdivisionMap (E := E') R n) := by
  induction n with
  | zero => rw [affineSubdivisionMap_zero, affineSubdivisionMap_zero,
      Category.id_comp, Category.comp_id]
  | succ n hn =>
    apply SSet.chainComplex_hom_ext
    intro σ
    rw [← Category.assoc, ι_affineSubdivisionMap_succ]
    simp only [Category.assoc]
    rw [affineCone_naturality_linear]
    rw [← Category.assoc (affineSubdivisionMap (E := E) R n), hn]
    simp only [Category.assoc]
    rw [← Category.assoc (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n), ← ((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).comm]
    simp only [Category.assoc]
    rw [← Category.assoc ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f (n + 1)),
      SSet.ι_chainComplexMap_f]
    rw [← Category.assoc ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f (n + 1)),
      SSet.ι_chainComplexMap_f, ι_affineSubdivisionMap_succ, singularSimplexBarycenter_map_linear]
private theorem difference_naturality_linear (n : ℕ) :
    CategoryTheory.CategoryStruct.comp ((affineSubdivision (E := E) R - (_root_.SSet.chainComplexMap (affineStraightening (E := E)) R)).f n) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f n) =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f n) ((affineSubdivision (E := E') R - (_root_.SSet.chainComplexMap (affineStraightening (E := E')) R)).f n) := by
  rw [HomologicalComplex.sub_f_apply, Preadditive.sub_comp, affineSubdivision_f,
    affineSubdivisionMap_naturality_linear]
  have h := HomologicalComplex.congr_hom (affineStraightening_chain_naturality_linear f R) n
  simp only [HomologicalComplex.comp_f] at h
  rw [← h, HomologicalComplex.sub_f_apply, Preadditive.comp_sub, affineSubdivision_f]
theorem affineSubdivisionHomotopyMap_naturality_linear (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (affineSubdivisionHomotopyMap (E := E) R n) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f (n + 1)) =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f n) (affineSubdivisionHomotopyMap (E := E') R n) := by
  induction n with
  | zero => rw [affineSubdivisionHomotopyMap_zero, affineSubdivisionHomotopyMap_zero,
      zero_comp, comp_zero]
  | succ n hn =>
    apply SSet.chainComplex_hom_ext
    intro σ
    have hz :
        CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) ((affineSubdivision (E := E) R - (_root_.SSet.chainComplexMap (affineStraightening (E := E)) R)).f (n + 1)) - CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n) (affineSubdivisionHomotopyMap R n)))) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f (n + 1)) =
        CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E')).ιChainComplex (((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))).app (op ⦋n + 1⦌) σ)) ((affineSubdivision (E := E') R - (_root_.SSet.chainComplexMap (affineStraightening (E := E')) R)).f (n + 1)) -
          CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E')).ιChainComplex (((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))).app (op ⦋n + 1⦌) σ)) (CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E')) R)).d (n + 1) n) (affineSubdivisionHomotopyMap R n)) := by
      rw [Preadditive.sub_comp]
      simp only [Category.assoc]
      rw [difference_naturality_linear, hn]
      rw [← Category.assoc (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).d (n + 1) n), ← ((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).comm]
      simp only [Category.assoc]
      rw [← Category.assoc ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f (n + 1)),
        SSet.ι_chainComplexMap_f]
      rw [← Category.assoc ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f (n + 1)),
        SSet.ι_chainComplexMap_f]
    rw [← Category.assoc, ι_affineSubdivisionHomotopyMap_succ, Category.assoc,
      affineCone_naturality_linear, ← Category.assoc, hz]
    rw [← Category.assoc ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex σ) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f (n + 1)),
      SSet.ι_chainComplexMap_f, ι_affineSubdivisionHomotopyMap_succ,
      singularSimplexBarycenter_map_linear]
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory Opposite Simplicial AlgebraicTopology
universe u
namespace DifferentialGeometry.Homology
variable (X : TopCat.{u}) (s : Set X)
def singularSubspaceEquiv (n : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet'.obj (TopCat.of s)).obj n ≃ ((smallSingularSimplices X (fun _ : Unit ↦ s)) : SSet).obj n where
  toFun σ := ⟨((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk Subtype.val (continuous_subtype_val : Continuous (Subtype.val : s → X)))))).app n σ, by
    refine ⟨(), ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (((TopCat.of s).toSSetObjEquiv' n) σ z).property⟩
  invFun σ := ((TopCat.of s).toSSetObjEquiv' n).symm
    ⟨fun z ↦ ⟨X.toSSetObjEquiv' n σ.val z, σ.property.choose_spec ⟨z, rfl⟩⟩,
      (X.toSSetObjEquiv' n σ.val).continuous.subtype_mk _⟩
  left_inv σ := by
    apply ((TopCat.of s).toSSetObjEquiv' n).injective
    ext z
    rfl
  right_inv σ := by
    apply Subtype.ext
    apply (X.toSSetObjEquiv' n).injective
    ext z
    rfl
def singularSubspaceIso : TopCat.toSSet'.obj (TopCat.of s) ≅ ((smallSingularSimplices X (fun _ : Unit ↦ s)) : SSet) :=
  NatIso.ofComponents (fun n ↦ (singularSubspaceEquiv X s n).toIso) (by
    intro n m f
    ext σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk Subtype.val (continuous_subtype_val : Continuous (Subtype.val : s → X)))))).naturality f) σ)
@[simp]
theorem singularSubspaceIso_hom_ι :
    CategoryTheory.CategoryStruct.comp ((singularSubspaceIso X s).hom) (((smallSingularSimplices X (fun _ : Unit ↦ s))).ι) = ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk Subtype.val (continuous_subtype_val : Continuous (Subtype.val : s → X)))))) := rfl
@[simp]
theorem singularSubspaceIso_inv_inclusion :
    CategoryTheory.CategoryStruct.comp ((singularSubspaceIso X s).inv) (((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk Subtype.val (continuous_subtype_val : Continuous (Subtype.val : s → X))))))) = ((smallSingularSimplices X (fun _ : Unit ↦ s))).ι := by
  rw [← singularSubspaceIso_hom_ι X s, Iso.inv_hom_id_assoc]
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace DifferentialGeometry.Homology
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} (hs : Convex ℝ s) {k : Type u} [Ring k] (R : ModuleCat.{u} k)
private theorem smallSubdivision_comm (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (smallAffineSubdivisionMap hs R (n + 1)) (((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).d (n + 1) n) =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).d (n + 1) n) (smallAffineSubdivisionMap hs R n) := by
  have : Mono (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f n) := mono_smallChainMap_f _ _ R n
  apply (cancel_mono (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f n)).mp
  simp only [Category.assoc]
  rw [← ((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).comm, ← Category.assoc, smallAffineSubdivisionMap_inclusion,
    Category.assoc, affineSubdivisionMap_comm, smallAffineSubdivisionMap_inclusion]
  rw [← Category.assoc (((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).d (n + 1) n), ← ((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).comm]
  simp only [Category.assoc]
def smallAffineSubdivision : ((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)) ⟶ ((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)) where
  f := smallAffineSubdivisionMap hs R
  comm' i j hij := by
    have h : j + 1 = i := hij
    subst i
    exact smallSubdivision_comm hs R j
@[simp]
theorem smallAffineSubdivision_f (n : ℕ) :
    (smallAffineSubdivision hs R).f n = smallAffineSubdivisionMap hs R n := rfl
theorem smallAffineSubdivision_inclusion :
    CategoryTheory.CategoryStruct.comp (smallAffineSubdivision hs R) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R))) = CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R))) (affineSubdivision R) := by
  apply HomologicalComplex.hom_f_injective
  funext n
  exact smallAffineSubdivisionMap_inclusion hs R n
private theorem smallHomotopy_comm (n : ℕ) :
    (smallAffineSubdivision hs R - (_root_.SSet.chainComplexMap (smallAffineStraightening hs) R)).f (n + 1) =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).d (n + 1) n) (smallAffineSubdivisionHomotopyMap hs R n) +
        CategoryTheory.CategoryStruct.comp (smallAffineSubdivisionHomotopyMap hs R (n + 1)) (((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).d (n + 2) (n + 1)) := by
  have : Mono (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f (n + 1)) := mono_smallChainMap_f _ _ R (n + 1)
  apply (cancel_mono (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f (n + 1))).mp
  rw [HomologicalComplex.sub_f_apply, Preadditive.sub_comp, smallAffineSubdivision_f,
    smallAffineSubdivisionMap_inclusion]
  have hS := HomologicalComplex.congr_hom (smallAffineStraightening_inclusion hs R) (n + 1)
  simp only [HomologicalComplex.comp_f] at hS
  rw [hS, ← Preadditive.comp_sub]
  change CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f (n + 1)) ((affineSubdivision R - (_root_.SSet.chainComplexMap (affineStraightening (E := E)) R)).f (n + 1)) = _
  rw [affineSubdivisionHomotopyMap_comm, Preadditive.comp_add, Preadditive.add_comp]
  simp only [Category.assoc]
  rw [smallAffineSubdivisionHomotopyMap_inclusion]
  rw [← ((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).comm, ← Category.assoc (smallAffineSubdivisionHomotopyMap hs R (n + 1)),
    smallAffineSubdivisionHomotopyMap_inclusion]
  rw [← Category.assoc (((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).d (n + 1) n), ← ((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).comm]
  simp only [Category.assoc]
private theorem smallStraightening_zero : ((_root_.SSet.chainComplexMap (smallAffineStraightening hs) R)).f 0 = 𝟙 _ := by
  have : Mono (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f 0) := mono_smallChainMap_f _ _ R 0
  apply (cancel_mono (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f 0)).mp
  have h := HomologicalComplex.congr_hom (smallAffineStraightening_inclusion hs R) 0
  simpa only [HomologicalComplex.comp_f, affineStraightening_f_zero,
    Category.id_comp, Category.comp_id] using h
def smallAffineSubdivisionHomotopy : Homotopy (smallAffineSubdivision hs R) ((_root_.SSet.chainComplexMap (smallAffineStraightening hs) R)) where
  hom i j := if h : i + 1 = j then
    CategoryTheory.CategoryStruct.comp (smallAffineSubdivisionHomotopyMap hs R i) (eqToHom (congrArg ((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).X h)) else 0
  zero i j hij := by
    change ¬ i + 1 = j at hij
    exact dite_eq_right hij
  comm n := by
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        smallAffineSubdivisionHomotopyMap_zero, zero_comp, zero_add,
        smallAffineSubdivision_f, smallAffineSubdivisionMap_zero, smallStraightening_zero]
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
      exact sub_eq_iff_eq_add.mp (smallHomotopy_comm hs R n)
@[simp]
theorem smallAffineSubdivisionHomotopy_hom (n : ℕ) :
    (smallAffineSubdivisionHomotopy hs R).hom n (n + 1) =
      smallAffineSubdivisionHomotopyMap hs R n := by
  change (if h : n + 1 = n + 1 then
    CategoryTheory.CategoryStruct.comp (smallAffineSubdivisionHomotopyMap hs R n) (eqToHom (congrArg ((_root_.SSet.chainComplex ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)) : SSet) R)).X h)) else 0) = _
  rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {t : Set E'} (ht : Convex ℝ t) (f : E →L[ℝ] E') (hf : Set.MapsTo f s t)
private theorem supported_linear_inclusion (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (smallSingularSimplicesMap (X := TopCat.of E) (Y := TopCat.of E') (U := fun _ : Unit ↦ s) (V := fun _ : Unit ↦ t) (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))) (fun _ ↦ Exists.intro Unit.unit hf)) R)).f n) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E') (fun _ : Unit ↦ t)))) R)).f n) = CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R)).f n) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R)).f n) := by
  have h : CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (smallSingularSimplicesMap (X := TopCat.of E) (Y := TopCat.of E') (U := fun _ : Unit ↦ s) (V := fun _ : Unit ↦ t) (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))) (fun _ ↦ Exists.intro Unit.unit hf)) R))) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E') (fun _ : Unit ↦ t)))) R))) = CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E) (fun _ : Unit ↦ s)))) R))) (((_root_.SSet.chainComplexMap ((TopCat.toSSet'.map (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))))) R))) := by
    change CategoryTheory.CategoryStruct.comp (((SSet.chainComplexFunctor _).obj R).map _) (((SSet.chainComplexFunctor _).obj R).map _) =
      CategoryTheory.CategoryStruct.comp (((SSet.chainComplexFunctor _).obj R).map _) (((SSet.chainComplexFunctor _).obj R).map _)
    rw [← Functor.map_comp, ← Functor.map_comp, smallSingularSimplicesMap_ι]
  exact HomologicalComplex.congr_hom h n
theorem smallAffineSubdivisionMap_naturality_linear (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (smallAffineSubdivisionMap hs R n) (((_root_.SSet.chainComplexMap (smallSingularSimplicesMap (X := TopCat.of E) (Y := TopCat.of E') (U := fun _ : Unit ↦ s) (V := fun _ : Unit ↦ t) (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))) (fun _ ↦ Exists.intro Unit.unit hf)) R)).f n) =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (smallSingularSimplicesMap (X := TopCat.of E) (Y := TopCat.of E') (U := fun _ : Unit ↦ s) (V := fun _ : Unit ↦ t) (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))) (fun _ ↦ Exists.intro Unit.unit hf)) R)).f n) (smallAffineSubdivisionMap ht R n) := by
  have : Mono (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E') (fun _ : Unit ↦ t)))) R)).f n) := mono_smallChainMap_f _ _ R n
  apply (cancel_mono (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E') (fun _ : Unit ↦ t)))) R)).f n)).mp
  simp only [Category.assoc]
  rw [supported_linear_inclusion R f hf, smallAffineSubdivisionMap_inclusion]
  rw [← Category.assoc, smallAffineSubdivisionMap_inclusion, Category.assoc,
    affineSubdivisionMap_naturality_linear]
  rw [← Category.assoc (((_root_.SSet.chainComplexMap (smallSingularSimplicesMap (X := TopCat.of E) (Y := TopCat.of E') (U := fun _ : Unit ↦ s) (V := fun _ : Unit ↦ t) (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))) (fun _ ↦ Exists.intro Unit.unit hf)) R)).f n), supported_linear_inclusion R f hf]
  simp only [Category.assoc]
theorem smallAffineSubdivisionHomotopyMap_naturality_linear (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (smallAffineSubdivisionHomotopyMap hs R n) (((_root_.SSet.chainComplexMap (smallSingularSimplicesMap (X := TopCat.of E) (Y := TopCat.of E') (U := fun _ : Unit ↦ s) (V := fun _ : Unit ↦ t) (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))) (fun _ ↦ Exists.intro Unit.unit hf)) R)).f (n + 1)) =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (smallSingularSimplicesMap (X := TopCat.of E) (Y := TopCat.of E') (U := fun _ : Unit ↦ s) (V := fun _ : Unit ↦ t) (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))) (fun _ ↦ Exists.intro Unit.unit hf)) R)).f n) (smallAffineSubdivisionHomotopyMap ht R n) := by
  have : Mono (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E') (fun _ : Unit ↦ t)))) R)).f (n + 1)) := mono_smallChainMap_f _ _ R (n + 1)
  apply (cancel_mono (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices (TopCat.of E') (fun _ : Unit ↦ t)))) R)).f (n + 1))).mp
  simp only [Category.assoc]
  rw [supported_linear_inclusion R f hf, smallAffineSubdivisionHomotopyMap_inclusion]
  rw [← Category.assoc, smallAffineSubdivisionHomotopyMap_inclusion, Category.assoc,
    affineSubdivisionHomotopyMap_naturality_linear]
  rw [← Category.assoc (((_root_.SSet.chainComplexMap (smallSingularSimplicesMap (X := TopCat.of E) (Y := TopCat.of E') (U := fun _ : Unit ↦ s) (V := fun _ : Unit ↦ t) (TopCat.ofHom (ContinuousMap.mk f (ContinuousLinearMap.continuous f))) (fun _ ↦ Exists.intro Unit.unit hf)) R)).f n), supported_linear_inclusion R f hf]
  simp only [Category.assoc]
end DifferentialGeometry.Homology
end
end
section
noncomputable section
namespace Convexity.StdSimplex
variable {R I : Type*}
def coordinateSet (R I : Type*) [Semiring R] [PartialOrder R] [Fintype I] : Set (I → R) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}
def coordinateEquiv (R I : Type*) [Semiring R] [PartialOrder R] [Fintype I] :
    StdSimplex R I ≃ coordinateSet R I where
  toFun x := ⟨x.weights, x.weights_nonneg, x.total_of_fintype⟩
  invFun x :=
    { weights := Finsupp.equivFunOnFinite.symm x.val
      nonneg i := by simpa using x.property.1 i
      total := by simpa [Finsupp.sum_fintype] using x.property.2 }
  left_inv x := by ext i; simp
  right_inv x := by apply Subtype.ext; simp
@[simp]
theorem coordinateEquiv_apply [Semiring R] [PartialOrder R] [Fintype I]
    (x : StdSimplex R I) : (coordinateEquiv R I x).val = x.weights := rfl
def coordinateHomeomorph (R I : Type*) [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [Fintype I] :
    StdSimplex R I ≃ₜ coordinateSet R I where
  toEquiv := coordinateEquiv R I
  continuous_toFun := Continuous.subtype_mk
    (isEmbedding_toFun_comp_weights R I).continuous _
  continuous_invFun := by
    rw [(isEmbedding_toFun_comp_weights R I).continuous_iff]
    simpa [Function.comp_def, coordinateEquiv] using
      (continuous_subtype_val : Continuous (Subtype.val : coordinateSet R I → I → R))
instance metricSpace [Fintype I] : MetricSpace (StdSimplex ℝ I) :=
  (isEmbedding_toFun_comp_weights ℝ I).comapMetricSpace
    (fun t : StdSimplex ℝ I => (t.weights : I → ℝ))
theorem convex_coordinateSet (R I : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] [Fintype I] : Convex R (coordinateSet R I) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
      smul_eq_mul, ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]
theorem single_mem_coordinateSet (R : Type*) [Semiring R] [PartialOrder R]
    [ZeroLEOneClass R] [Fintype I] [DecidableEq I] (i : I) :
    Pi.single i 1 ∈ coordinateSet R I := by
  refine ⟨?_, by simp⟩
  intro j
  by_cases h : j = i
  · subst j; simp
  · simp [Pi.single_eq_of_ne h]
theorem isCompact_coordinateSet (R I : Type*) [Semiring R] [PartialOrder R]
    [TopologicalSpace R] [ContinuousAdd R] [OrderClosedTopology R]
    [CompactIccSpace R] [IsOrderedAddMonoid R] [Fintype I] :
    IsCompact (coordinateSet R I) := by
  have hclosed : IsClosed (coordinateSet R I) := by
    have heq : coordinateSet R I =
        (⋂ i, {x : I → R | 0 ≤ x i}) ∩ {x | ∑ i, x i = 1} := by
      ext x
      simp only [coordinateSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq
        (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  apply IsCompact.of_isClosed_subset (s := Set.Icc (0 : I → R) 1) isCompact_Icc hclosed
  intro x hx
  change (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1
  refine ⟨hx.1, fun i => ?_⟩
  rw [← hx.2]
  exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
instance coordinateSetCompactSpace [Semiring R] [PartialOrder R] [TopologicalSpace R]
    [ContinuousAdd R] [OrderClosedTopology R] [CompactIccSpace R] [IsOrderedAddMonoid R]
    [Fintype I] : CompactSpace (coordinateSet R I) :=
  isCompact_iff_compactSpace.mp (isCompact_coordinateSet R I)
theorem convexHull_basis_eq_coordinateSet (R I : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype I] [DecidableEq I] :
    _root_.convexHull R (Set.range fun i j : I => if i = j then (1 : R) else 0) =
      coordinateSet R I := by
  refine Set.Subset.antisymm (_root_.convexHull_min ?_ (convex_coordinateSet R I)) ?_
  · rintro _ ⟨i, rfl⟩
    simpa only [@eq_comm _ i, ← Pi.single_apply] using single_mem_coordinateSet R i
  · rintro w ⟨hw, hsum⟩
    rw [pi_eq_sum_univ w, ← Finset.univ.centerMass_eq_of_sum_1 _ hsum]
    exact Finset.univ.centerMass_mem_convexHull (fun i _ => hw i)
      (hsum.symm ▸ zero_lt_one) fun i _ => Set.mem_range_self i
theorem convexHull_range_single_eq_coordinateSet (R I : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype I] [DecidableEq I] :
    _root_.convexHull R (Set.range fun i : I => Pi.single i 1) = coordinateSet R I := by
  convert! convexHull_basis_eq_coordinateSet R I
  aesop
def coordinateBarycenter {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Fintype I] [Nonempty I] : coordinateSet 𝕜 I :=
  ⟨fun _ => (Fintype.card I : 𝕜)⁻¹, by simp [coordinateSet]⟩
@[simp]
theorem coordinateBarycenter_apply {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Fintype I] [Nonempty I] (i : I) :
    (coordinateBarycenter : coordinateSet 𝕜 I).val i = (Fintype.card I : 𝕜)⁻¹ := rfl
section CoordinateMaps
variable {S X Y Z : Type*} [Semiring S] [PartialOrder S] [IsOrderedRing S]
  [Fintype X] [Fintype Y] [Fintype Z]
instance coordinateSetFunLike : FunLike (coordinateSet S X) X S where
  coe x := x.val
  coe_injective := Subtype.val_injective
def coordinateMap (f : X → Y) (x : coordinateSet S X) : coordinateSet S Y :=
  ⟨FunOnFinite.linearMap S S f x.val, by
    classical
    constructor
    · intro y
      rw [FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_nonneg fun i _ => x.property.1 i
    · rw [← x.property.2]
      simpa only [FunOnFinite.linearMap_apply_apply] using
        Finset.sum_fiberwise Finset.univ f x.val⟩
@[simp]
theorem coordinateMap_coe (f : X → Y) (x : coordinateSet S X) :
    (coordinateMap f x).val = FunOnFinite.linearMap S S f x.val := rfl
theorem coordinateMap_comp_apply (f : X → Y) (g : Y → Z) (x : coordinateSet S X) :
    coordinateMap g (coordinateMap f x) = coordinateMap (g.comp f) x := by
  apply Subtype.ext
  simp only [coordinateMap_coe, FunOnFinite.linearMap_comp, LinearMap.comp_apply]
theorem continuous_coordinateMap [TopologicalSpace S] [IsTopologicalSemiring S]
    (f : X → Y) : Continuous (coordinateMap (S := S) f) :=
  Continuous.subtype_mk
    ((FunOnFinite.continuous_linearMap S S f).comp continuous_subtype_val) _
end CoordinateMaps
theorem coordinateEquiv_map [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
    [Fintype I] {J : Type*} [Fintype J] (f : I → J) (x : StdSimplex R I) :
    coordinateEquiv R J (map f x) = coordinateMap f (coordinateEquiv R I x) := by
  classical
  apply Subtype.ext
  ext j
  simp [coordinateMap, weights_map, Finsupp.mapDomain_fintype,
    FunOnFinite.linearMap_apply_apply, Finsupp.single_apply, Finset.sum_filter]
instance contractibleSpace [Finite I] [Nonempty I] : ContractibleSpace (StdSimplex ℝ I) := by
  let := Fintype.ofFinite I
  have hne : (coordinateSet ℝ I).Nonempty :=
    ⟨(coordinateEquiv ℝ I (.single (Classical.arbitrary I))).val,
      (coordinateEquiv ℝ I (.single (Classical.arbitrary I))).property⟩
  exact (coordinateHomeomorph ℝ I).contractibleSpace_iff.mpr
    ((convex_coordinateSet ℝ I).contractibleSpace hne)
end Convexity.StdSimplex
end
end
section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
noncomputable section
namespace DifferentialGeometry.Homology
private abbrev simplexAmbient (n : ℕ) := ULift.{u} (Fin (n + 1) → ℝ)
private def simplexRegion (n : ℕ) : Set (simplexAmbient.{u} n) :=
  ULift.down ⁻¹' Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))
private theorem convex_simplexRegion (n : ℕ) : Convex ℝ (simplexRegion.{u} n) := by
  intro x hx y hy a b ha hb hab
  exact (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (n + 1))) hx hy ha hb hab
private def simplexRegionHomeo (n : ℕ) :
    SimplexCategory.toTop'.{u}.obj ⦋n⦌ ≃ₜ simplexRegion.{u} n where
  toFun x := ⟨⟨x.down.weights⟩, x.down.weights_nonneg, x.down.total_of_fintype⟩
  invFun x := ⟨(Convexity.StdSimplex.coordinateEquiv ℝ (Fin (n + 1))).symm
    ⟨x.val.down, x.property⟩⟩
  left_inv x := by
    apply ULift.ext
    exact (Convexity.StdSimplex.coordinateEquiv ℝ (Fin (n + 1))).left_inv x.down
  right_inv x := by
    apply Subtype.ext
    apply ULift.ext
    exact congrArg Subtype.val
      ((Convexity.StdSimplex.coordinateEquiv ℝ (Fin (n + 1))).right_inv
        ⟨x.val.down, x.property⟩)
  continuous_toFun :=
    (continuous_uliftUp.comp
      ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous.comp
        continuous_uliftDown)).subtype_mk _
  continuous_invFun :=
    continuous_uliftUp.comp
      ((Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin (n + 1))).symm.continuous.comp
        ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _))
private def simplexCoordinatesMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    simplexAmbient.{u} n →L[ℝ] simplexAmbient.{u} m where
  toFun x := ⟨FunOnFinite.linearMap ℝ ℝ f x.down⟩
  map_add' x y := by
    apply ULift.ext
    exact map_add (FunOnFinite.linearMap ℝ ℝ f) x.down y.down
  map_smul' a x := by
    apply ULift.ext
    exact map_smul (FunOnFinite.linearMap ℝ ℝ f) a x.down
  cont := continuous_uliftUp.comp ((FunOnFinite.continuous_linearMap ℝ ℝ f).comp
    continuous_uliftDown)
private theorem simplexCoordinatesMap_mem {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    Set.MapsTo (simplexCoordinatesMap.{u} f) (simplexRegion n) (simplexRegion m) := by
  intro x hx
  exact (Convexity.StdSimplex.coordinateMap f ⟨x.down, hx⟩).property
private def simplexEmbedding (n : ℕ) :
    SimplexCategory.toTop'.{u}.obj ⦋n⦌ ⟶ TopCat.of (simplexAmbient.{u} n) :=
  TopCat.ofHom ⟨fun x ↦ ⟨x.down.weights⟩,
    continuous_uliftUp.comp
      ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous.comp
        continuous_uliftDown)⟩
private theorem simplexEmbedding_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    CategoryTheory.CategoryStruct.comp (SimplexCategory.toTop'.map f) (simplexEmbedding m) =
      CategoryTheory.CategoryStruct.comp (simplexEmbedding n) (TopCat.ofHom (⟨simplexCoordinatesMap f, (simplexCoordinatesMap f).continuous⟩ : C(simplexAmbient n, simplexAmbient m))) := by
  ext x : 1
  apply ULift.ext
  exact congrArg Subtype.val (Convexity.StdSimplex.coordinateEquiv_map f x.down)
private def simplexSupportedIso (n : ℕ) :
    TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n⦌) ≅
      (smallSingularSimplices (TopCat.of (simplexAmbient.{u} n))
        (fun _ : Unit ↦ simplexRegion n) : SSet) :=
  TopCat.toSSet'.mapIso (TopCat.isoOfHomeo (simplexRegionHomeo n)) ≪≫
    singularSubspaceIso _ _
private theorem simplexSupportedIso_inclusion (n : ℕ) :
    CategoryTheory.CategoryStruct.comp ((simplexSupportedIso.{u} n).hom) ((smallSingularSimplices (TopCat.of (simplexAmbient.{u} n)) (fun _ : Unit ↦ simplexRegion n)).ι) =
      TopCat.toSSet'.map (simplexEmbedding n) := rfl
private def simplexSupportedMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    (smallSingularSimplices (TopCat.of (simplexAmbient.{u} n))
      (fun _ : Unit ↦ simplexRegion n) : SSet) ⟶
    (smallSingularSimplices (TopCat.of (simplexAmbient.{u} m))
      (fun _ : Unit ↦ simplexRegion m) : SSet) :=
  smallSingularSimplicesMap
    (TopCat.ofHom (⟨simplexCoordinatesMap f, (simplexCoordinatesMap f).continuous⟩ :
      C(simplexAmbient n, simplexAmbient m))) (fun _ ↦ ⟨(), simplexCoordinatesMap_mem f⟩)
private theorem simplexSupportedIso_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    CategoryTheory.CategoryStruct.comp (TopCat.toSSet'.map (SimplexCategory.toTop'.map f)) ((simplexSupportedIso.{u} m).hom) =
      CategoryTheory.CategoryStruct.comp ((simplexSupportedIso.{u} n).hom) (simplexSupportedMap f) := by
  apply (cancel_mono (smallSingularSimplices (TopCat.of (simplexAmbient.{u} m))
    (fun _ : Unit ↦ simplexRegion m)).ι).mp
  simp only [Category.assoc, simplexSupportedIso_inclusion, simplexSupportedMap,
    smallSingularSimplicesMap_ι]
  rw [← Category.assoc, simplexSupportedIso_inclusion, ← Functor.map_comp,
    ← Functor.map_comp, simplexEmbedding_naturality]
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
private def simplexSupportedChainIso (n : ℕ) :=
  ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).mapIso (simplexSupportedIso.{u} n)
private theorem simplexSupportedChainIso_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap (TopCat.toSSet'.map (SimplexCategory.toTop'.map f)) R) ((simplexSupportedChainIso R m).hom) =
      CategoryTheory.CategoryStruct.comp ((simplexSupportedChainIso R n).hom) (SSet.chainComplexMap (simplexSupportedMap f) R) := by
  change CategoryTheory.CategoryStruct.comp (((SSet.chainComplexFunctor _).obj R).map _) (((SSet.chainComplexFunctor _).obj R).map _) =
    CategoryTheory.CategoryStruct.comp (((SSet.chainComplexFunctor _).obj R).map _) (((SSet.chainComplexFunctor _).obj R).map _)
  rw [← Functor.map_comp, ← Functor.map_comp, simplexSupportedIso_naturality]
private theorem simplexSupportedChainIso_inv_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    CategoryTheory.CategoryStruct.comp ((simplexSupportedChainIso R n).inv) (SSet.chainComplexMap (TopCat.toSSet'.map (SimplexCategory.toTop'.map f)) R) =
      CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap (simplexSupportedMap f) R) ((simplexSupportedChainIso R m).inv) := by
  apply (Iso.inv_comp_eq _).mpr
  rw [← Category.assoc]
  exact (Iso.eq_comp_inv _).mpr (simplexSupportedChainIso_naturality R f)
def simplexSubdivision (n : ℕ) :
    (TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n⦌)).chainComplex R ⟶
      (TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n⦌)).chainComplex R :=
  CategoryTheory.CategoryStruct.comp ((simplexSupportedChainIso R n).hom) (CategoryTheory.CategoryStruct.comp (smallAffineSubdivision (convex_simplexRegion n) R) ((simplexSupportedChainIso R n).inv))
def simplexStraightening (n : ℕ) :
    (TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n⦌)).chainComplex R ⟶
      (TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n⦌)).chainComplex R :=
  CategoryTheory.CategoryStruct.comp ((simplexSupportedChainIso R n).hom) (CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap (smallAffineStraightening (convex_simplexRegion n)) R) ((simplexSupportedChainIso R n).inv))
def simplexSubdivisionHomotopy (n : ℕ) :
    Homotopy (simplexSubdivision R n) (simplexStraightening R n) :=
  ((smallAffineSubdivisionHomotopy (convex_simplexRegion n) R).compLeft
    (simplexSupportedChainIso R n).hom).compRight (simplexSupportedChainIso R n).inv
theorem simplexSubdivision_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    CategoryTheory.CategoryStruct.comp (simplexSubdivision R n) (SSet.chainComplexMap (TopCat.toSSet'.map (SimplexCategory.toTop'.map f)) R) =
      CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap (TopCat.toSSet'.map (SimplexCategory.toTop'.map f)) R) (simplexSubdivision R m) := by
  have hB : CategoryTheory.CategoryStruct.comp (smallAffineSubdivision (convex_simplexRegion n) R) (SSet.chainComplexMap (simplexSupportedMap f) R) =
      CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap (simplexSupportedMap f) R) (smallAffineSubdivision (convex_simplexRegion m) R) := by
    apply HomologicalComplex.hom_f_injective
    funext d
    exact smallAffineSubdivisionMap_naturality_linear _ R _ (simplexCoordinatesMap f)
      (simplexCoordinatesMap_mem f) d
  simp only [simplexSubdivision, Category.assoc]
  rw [simplexSupportedChainIso_inv_naturality]
  rw [← Category.assoc (smallAffineSubdivision (convex_simplexRegion n) R), hB]
  simp only [Category.assoc]
  rw [← Category.assoc ((simplexSupportedChainIso R n).hom),
    ← simplexSupportedChainIso_naturality]
  simp only [Category.assoc]
theorem simplexSubdivisionHomotopy_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (d : ℕ) :
    CategoryTheory.CategoryStruct.comp ((simplexSubdivisionHomotopy R n).hom d (d + 1)) ((SSet.chainComplexMap (TopCat.toSSet'.map (SimplexCategory.toTop'.map f)) R).f (d + 1)) =
      CategoryTheory.CategoryStruct.comp ((SSet.chainComplexMap (TopCat.toSSet'.map (SimplexCategory.toTop'.map f)) R).f d) ((simplexSubdivisionHomotopy R m).hom d (d + 1)) := by
  have h := HomologicalComplex.congr_hom (simplexSupportedChainIso_naturality R f) d
  have hi := HomologicalComplex.congr_hom (simplexSupportedChainIso_inv_naturality R f) (d + 1)
  simp only [HomologicalComplex.comp_f] at h hi
  simp only [simplexSubdivisionHomotopy, Homotopy.compRight_hom, Homotopy.compLeft_hom,
    smallAffineSubdivisionHomotopy_hom, Category.assoc]
  rw [hi]
  rw [← Category.assoc (smallAffineSubdivisionHomotopyMap (convex_simplexRegion n) R d)]
  have hH : CategoryTheory.CategoryStruct.comp (smallAffineSubdivisionHomotopyMap (convex_simplexRegion n) R d) ((SSet.chainComplexMap (simplexSupportedMap f) R).f (d + 1)) =
      CategoryTheory.CategoryStruct.comp ((SSet.chainComplexMap (simplexSupportedMap f) R).f d) (smallAffineSubdivisionHomotopyMap (convex_simplexRegion m) R d) :=
    smallAffineSubdivisionHomotopyMap_naturality_linear _ R _ (simplexCoordinatesMap f)
      (simplexCoordinatesMap_mem f) d
  rw [hH]
  simp only [Category.assoc]
  rw [← Category.assoc ((simplexSupportedChainIso R n).hom.f d), ← h]
  simp only [Category.assoc]
def fundamentalSingularSimplex (n : ℕ) :
    TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n⦌) _⦋n⦌ :=
  ULift.up (𝟙 _)
def fundamentalSimplexChain (n : ℕ) :
    R ⟶ ((TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n⦌)).chainComplex R).X n :=
  (TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n⦌)).ιChainComplex
    (fundamentalSingularSimplex n)
def barycentricSimplexChain (n : ℕ) :
    R ⟶ ((TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n⦌)).chainComplex R).X n :=
  CategoryTheory.CategoryStruct.comp (fundamentalSimplexChain R n) ((simplexSubdivision R n).f n)
def barycentricSimplexHomotopyChain (n : ℕ) :
    R ⟶ ((TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n⦌)).chainComplex R).X (n + 1) :=
  CategoryTheory.CategoryStruct.comp (fundamentalSimplexChain R n) ((simplexSubdivisionHomotopy R n).hom n (n + 1))
theorem fundamentalSimplexChain_boundary (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (fundamentalSimplexChain R (n + 1)) (((TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n + 1⦌)).chainComplex R).d (n + 1) n) =
      ∑ i : Fin (n + 2), (-1) ^ i.val •
        (CategoryTheory.CategoryStruct.comp (fundamentalSimplexChain R n) ((SSet.chainComplexMap (TopCat.toSSet'.map (SimplexCategory.toTop'.map (SimplexCategory.δ i))) R).f n)) := by
  rw [fundamentalSimplexChain, SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  rw [fundamentalSimplexChain, SSet.ι_chainComplexMap_f]
  rfl
theorem barycentricSimplexChain_boundary (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (barycentricSimplexChain R (n + 1)) (((TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n + 1⦌)).chainComplex R).d (n + 1) n) =
      ∑ i : Fin (n + 2), (-1) ^ i.val •
        (CategoryTheory.CategoryStruct.comp (barycentricSimplexChain R n) ((SSet.chainComplexMap (TopCat.toSSet'.map (SimplexCategory.toTop'.map (SimplexCategory.δ i))) R).f n)) := by
  rw [barycentricSimplexChain, Category.assoc, (simplexSubdivision R (n + 1)).comm,
    ← Category.assoc, fundamentalSimplexChain_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]
  apply Finset.sum_congr rfl
  intro i _
  have h := HomologicalComplex.congr_hom (simplexSubdivision_naturality R (SimplexCategory.δ i)) n
  simp only [HomologicalComplex.comp_f] at h
  rw [← h]
  rfl
private theorem simplexEmbedding_fundamental (n : ℕ) :
    (TopCat.toSSet'.map (simplexEmbedding.{u} n)).app (op ⦋n⦌) (fundamentalSingularSimplex n) =
      affineSingularSimplex (fun i ↦ ULift.up (Pi.single i (1 : ℝ))) := by
  apply ((TopCat.of (simplexAmbient.{u} n)).toSSetObjEquiv' (op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro x
  apply ULift.ext
  change (x.weights : Fin (n + 1) → ℝ) =
    (∑ i, x.weights i • ULift.up (Pi.single i (1 : ℝ))).down
  change (x.weights : Fin (n + 1) → ℝ) =
    (ULift.moduleEquiv : simplexAmbient.{u} n ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
      (∑ i, x.weights i • ULift.up (Pi.single i (1 : ℝ)))
  rw [map_sum]
  simp only [map_smul, ULift.moduleEquiv_apply]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]
theorem fundamentalSimplexChain_straightening (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (fundamentalSimplexChain R n) ((simplexStraightening R n).f n) =
      fundamentalSimplexChain R n := by
  have hσ : (smallAffineStraightening (convex_simplexRegion n)).app (op ⦋n⦌)
        ((simplexSupportedIso.{u} n).hom.app (op ⦋n⦌) (fundamentalSingularSimplex n)) =
      (simplexSupportedIso.{u} n).hom.app (op ⦋n⦌) (fundamentalSingularSimplex n) := by
    apply Subtype.ext
    change affineSingularSimplex (singularSimplexVertices
        ((TopCat.toSSet'.map (simplexEmbedding n)).app (op ⦋n⦌) (fundamentalSingularSimplex n))) =
      (TopCat.toSSet'.map (simplexEmbedding n)).app (op ⦋n⦌) (fundamentalSingularSimplex n)
    rw [simplexEmbedding_fundamental, singularSimplexVertices_affineSingularSimplex]
  have h : CategoryTheory.CategoryStruct.comp (fundamentalSimplexChain R n) (CategoryTheory.CategoryStruct.comp ((simplexSupportedChainIso R n).hom.f n) ((SSet.chainComplexMap (smallAffineStraightening (convex_simplexRegion n)) R).f n)) =
      CategoryTheory.CategoryStruct.comp (fundamentalSimplexChain R n) ((simplexSupportedChainIso R n).hom.f n) := by
    rw [fundamentalSimplexChain, ← Category.assoc]
    change CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (SimplexCategory.toTop'.obj ⦋n⦌)).ιChainComplex (fundamentalSingularSimplex n)) ((SSet.chainComplexMap (simplexSupportedIso n).hom R).f n))) (_) = _
    rw [SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f, hσ]
    exact (SSet.ι_chainComplexMap_f _ _ _ R (fundamentalSingularSimplex n)).symm
  have hid := HomologicalComplex.congr_hom (simplexSupportedChainIso R n).hom_inv_id n
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hid
  change CategoryTheory.CategoryStruct.comp (fundamentalSimplexChain R n) (CategoryTheory.CategoryStruct.comp ((simplexSupportedChainIso R n).hom.f n) (CategoryTheory.CategoryStruct.comp ((SSet.chainComplexMap (smallAffineStraightening (convex_simplexRegion n)) R).f n) ((simplexSupportedChainIso R n).inv.f n))) = _
  simpa only [Category.assoc, hid, Category.comp_id] using
    congrArg (fun q ↦ CategoryTheory.CategoryStruct.comp (q) ((simplexSupportedChainIso R n).inv.f n)) h
@[simp]
theorem barycentricSimplexChain_zero :
    barycentricSimplexChain R 0 = fundamentalSimplexChain R 0 := by
  have hid := HomologicalComplex.congr_hom (simplexSupportedChainIso R 0).hom_inv_id 0
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hid
  simp only [barycentricSimplexChain, simplexSubdivision, HomologicalComplex.comp_f,
    smallAffineSubdivision_f, smallAffineSubdivisionMap_zero, Category.id_comp,
    hid, Category.comp_id]
@[simp]
theorem barycentricSimplexHomotopyChain_zero : barycentricSimplexHomotopyChain R 0 = 0 := by
  simp only [barycentricSimplexHomotopyChain, simplexSubdivisionHomotopy,
    Homotopy.compRight_hom, Homotopy.compLeft_hom, smallAffineSubdivisionHomotopy_hom,
    smallAffineSubdivisionHomotopyMap_zero, comp_zero, zero_comp]
theorem barycentricSimplexHomotopyChain_boundary (n : ℕ) :
    barycentricSimplexChain R (n + 1) - fundamentalSimplexChain R (n + 1) =
      (∑ i : Fin (n + 2), (-1) ^ i.val •
        (CategoryTheory.CategoryStruct.comp (barycentricSimplexHomotopyChain R n) ((SSet.chainComplexMap (TopCat.toSSet'.map (SimplexCategory.toTop'.map (SimplexCategory.δ i))) R).f (n + 1)))) +
      CategoryTheory.CategoryStruct.comp (barycentricSimplexHomotopyChain R (n + 1)) (((TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n + 1⦌)).chainComplex R).d (n + 2) (n + 1)) := by
  have h := (simplexSubdivisionHomotopy R (n + 1)).comm (n + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
  have he := congrArg (fun q ↦ CategoryTheory.CategoryStruct.comp (fundamentalSimplexChain R (n + 1)) (q)) h
  simp only [Preadditive.comp_add] at he
  rw [fundamentalSimplexChain_straightening] at he
  apply (sub_eq_iff_eq_add).mpr
  change CategoryTheory.CategoryStruct.comp (fundamentalSimplexChain R (n + 1)) ((simplexSubdivision R (n + 1)).f (n + 1)) = _
  rw [he]
  congr 2
  rw [← Category.assoc, fundamentalSimplexChain_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [← simplexSubdivisionHomotopy_naturality R (SimplexCategory.δ i) n]
  rfl
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology
universe u
namespace DifferentialGeometry.Homology
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k) (X : TopCat.{u})
def singularSimplexMap {n : ℕ} (σ : TopCat.toSSet'.obj X _⦋n⦌) :
    SimplexCategory.toTop'.obj ⦋n⦌ ⟶ X := σ.down
theorem fundamentalSimplexChain_pushforward {n : ℕ} (σ : TopCat.toSSet'.obj X _⦋n⦌) :
    CategoryTheory.CategoryStruct.comp (fundamentalSimplexChain R n) ((SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ)) R).f n) =
      (TopCat.toSSet'.obj X).ιChainComplex σ := by
  rw [fundamentalSimplexChain, SSet.ι_chainComplexMap_f]
  rfl
private theorem pushforward_face {n : ℕ} (σ : TopCat.toSSet'.obj X _⦋n + 1⦌)
    (i : Fin (n + 2)) :
    CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap (TopCat.toSSet'.map (SimplexCategory.toTop'.map (SimplexCategory.δ i))) R) (SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ)) R) =
      SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X ((TopCat.toSSet'.obj X).δ i σ))) R := by
  change CategoryTheory.CategoryStruct.comp (((SSet.chainComplexFunctor _).obj R).map _) (((SSet.chainComplexFunctor _).obj R).map _) =
    ((SSet.chainComplexFunctor _).obj R).map _
  rw [← Functor.map_comp, ← TopCat.toSSet'.map_comp]
  rfl
def singularSubdivisionMap (n : ℕ) : ((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).X n ⟶ ((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).X n :=
  Sigma.desc (fun σ : TopCat.toSSet'.obj X _⦋n⦌ ↦ CategoryTheory.CategoryStruct.comp (barycentricSimplexChain R n) ((SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ)) R).f n))
theorem ι_singularSubdivisionMap {n : ℕ} (σ : TopCat.toSSet'.obj X _⦋n⦌) :
    CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj X).ιChainComplex σ) (singularSubdivisionMap R X n) =
      CategoryTheory.CategoryStruct.comp (barycentricSimplexChain R n) ((SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ)) R).f n) :=
  Sigma.ι_desc _ _
@[simp]
theorem singularSubdivisionMap_zero : singularSubdivisionMap R X 0 = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [ι_singularSubdivisionMap, barycentricSimplexChain_zero,
    fundamentalSimplexChain_pushforward, Category.comp_id]
theorem singularSubdivisionMap_comm (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (singularSubdivisionMap R X (n + 1)) (((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).d (n + 1) n) =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).d (n + 1) n) (singularSubdivisionMap R X n) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_singularSubdivisionMap, Category.assoc,
    (SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ)) R).comm, ← Category.assoc, barycentricSimplexChain_boundary]
  rw [← Category.assoc ((TopCat.toSSet'.obj X).ιChainComplex σ), SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc,
    ι_singularSubdivisionMap]
  apply Finset.sum_congr rfl
  intro i _
  have h := HomologicalComplex.congr_hom (pushforward_face R X σ i) n
  simp only [HomologicalComplex.comp_f] at h
  rw [h]
def singularSubdivision : ((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)) ⟶ ((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)) where
  f := singularSubdivisionMap R X
  comm' i j hij := by
    have h : j + 1 = i := hij
    subst i
    exact singularSubdivisionMap_comm R X j
@[simp]
theorem singularSubdivision_f (n : ℕ) :
    (singularSubdivision R X).f n = singularSubdivisionMap R X n := rfl
def singularSubdivisionHomotopyMap (n : ℕ) : ((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).X n ⟶ ((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).X (n + 1) :=
  Sigma.desc (fun σ : TopCat.toSSet'.obj X _⦋n⦌ ↦ CategoryTheory.CategoryStruct.comp (barycentricSimplexHomotopyChain R n) ((SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ)) R).f (n + 1)))
theorem ι_singularSubdivisionHomotopyMap {n : ℕ} (σ : TopCat.toSSet'.obj X _⦋n⦌) :
    CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj X).ιChainComplex σ) (singularSubdivisionHomotopyMap R X n) =
      CategoryTheory.CategoryStruct.comp (barycentricSimplexHomotopyChain R n) ((SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ)) R).f (n + 1)) :=
  Sigma.ι_desc _ _
@[simp]
theorem singularSubdivisionHomotopyMap_zero : singularSubdivisionHomotopyMap R X 0 = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [ι_singularSubdivisionHomotopyMap, barycentricSimplexHomotopyChain_zero,
    zero_comp, comp_zero]
theorem singularSubdivisionHomotopyMap_comm (n : ℕ) :
    singularSubdivisionMap R X (n + 1) - 𝟙 _ =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).d (n + 1) n) (singularSubdivisionHomotopyMap R X n) +
        CategoryTheory.CategoryStruct.comp (singularSubdivisionHomotopyMap R X (n + 1)) (((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).d (n + 2) (n + 1)) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [Preadditive.comp_sub, ι_singularSubdivisionMap, Category.comp_id,
    ← fundamentalSimplexChain_pushforward R X σ, ← Preadditive.sub_comp,
    barycentricSimplexHomotopyChain_boundary, Preadditive.add_comp, Preadditive.comp_add,
    fundamentalSimplexChain_pushforward]
  congr 1
  · rw [← Category.assoc, SSet.ιChainComplex_d]
    simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc,
      ι_singularSubdivisionHomotopyMap]
    apply Finset.sum_congr rfl
    intro i _
    have h := HomologicalComplex.congr_hom (pushforward_face R X σ i) (n + 1)
    simp only [HomologicalComplex.comp_f] at h
    rw [h]
  · rw [Category.assoc, ← (SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ)) R).comm]
    rw [← Category.assoc ((TopCat.toSSet'.obj X).ιChainComplex σ),
      ι_singularSubdivisionHomotopyMap, Category.assoc]
def singularSubdivisionHomotopy : Homotopy (singularSubdivision R X) (𝟙 ((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R))) where
  hom i j := if h : i + 1 = j then
    CategoryTheory.CategoryStruct.comp (singularSubdivisionHomotopyMap R X i) (eqToHom (congrArg ((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).X h)) else 0
  zero i j hij := by
    change ¬ i + 1 = j at hij
    exact dite_eq_right hij
  comm n := by
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        singularSubdivisionHomotopyMap_zero, zero_comp, zero_add,
        singularSubdivision_f, singularSubdivisionMap_zero, HomologicalComplex.id_f]
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id,
        singularSubdivision_f, HomologicalComplex.id_f]
      exact sub_eq_iff_eq_add.mp (singularSubdivisionHomotopyMap_comm R X n)
@[simp]
theorem singularSubdivisionHomotopy_hom (n : ℕ) :
    (singularSubdivisionHomotopy R X).hom n (n + 1) =
      singularSubdivisionHomotopyMap R X n := by
  change (if h : n + 1 = n + 1 then
    CategoryTheory.CategoryStruct.comp (singularSubdivisionHomotopyMap R X n) (eqToHom (congrArg ((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).X h)) else 0) = _
  rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
variable {Y : TopCat.{u}} (f : X ⟶ Y)
theorem singularSimplexMap_naturality {n : ℕ} (σ : TopCat.toSSet'.obj X _⦋n⦌) :
    singularSimplexMap Y ((TopCat.toSSet'.map f).app (op ⦋n⦌) σ) =
      CategoryTheory.CategoryStruct.comp (singularSimplexMap X σ) (f) := rfl
private theorem pushforward_postcomp {n : ℕ} (σ : TopCat.toSSet'.obj X _⦋n⦌) :
    CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ)) R) (SSet.chainComplexMap (TopCat.toSSet'.map f) R) =
      SSet.chainComplexMap (TopCat.toSSet'.map
        (singularSimplexMap Y ((TopCat.toSSet'.map f).app (op ⦋n⦌) σ))) R := by
  change CategoryTheory.CategoryStruct.comp (((SSet.chainComplexFunctor _).obj R).map _) (((SSet.chainComplexFunctor _).obj R).map _) =
    ((SSet.chainComplexFunctor _).obj R).map _
  rw [← Functor.map_comp, ← TopCat.toSSet'.map_comp, singularSimplexMap_naturality]
theorem singularSubdivisionMap_naturality (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (singularSubdivisionMap R X n) ((SSet.chainComplexMap (TopCat.toSSet'.map f) R).f n) =
      CategoryTheory.CategoryStruct.comp ((SSet.chainComplexMap (TopCat.toSSet'.map f) R).f n) (singularSubdivisionMap R Y n) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_singularSubdivisionMap, Category.assoc]
  rw [← Category.assoc ((TopCat.toSSet'.obj X).ιChainComplex σ),
    SSet.ι_chainComplexMap_f, ι_singularSubdivisionMap]
  have h := HomologicalComplex.congr_hom (pushforward_postcomp R X f σ) n
  simp only [HomologicalComplex.comp_f] at h
  rw [h]
theorem singularSubdivision_naturality :
    CategoryTheory.CategoryStruct.comp (singularSubdivision R X) (SSet.chainComplexMap (TopCat.toSSet'.map f) R) =
      CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap (TopCat.toSSet'.map f) R) (singularSubdivision R Y) := by
  apply HomologicalComplex.hom_f_injective
  funext n
  exact singularSubdivisionMap_naturality R X f n
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u v
namespace DifferentialGeometry.Homology
variable (X : TopCat.{u}) {ι : Type v} (U : ι → Set X)
def smallSingularSimplexPushforward {n : ℕ} (σ : ((smallSingularSimplices X U) : SSet) _⦋n⦌) :
    TopCat.toSSet'.obj (SimplexCategory.toTop'.obj ⦋n⦌) ⟶ ((smallSingularSimplices X U) : SSet) :=
  SSet.Subcomplex.lift (TopCat.toSSet'.map (singularSimplexMap X σ.val)) (by
    intro m τ hτ
    obtain ⟨ρ, rfl⟩ := hτ
    obtain ⟨i, hi⟩ := σ.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨((SimplexCategory.toTop'.obj ⦋n⦌).toSSetObjEquiv' m ρ z).down, rfl⟩)
@[simp]
theorem smallSingularSimplexPushforward_ι {n : ℕ} (σ : ((smallSingularSimplices X U) : SSet) _⦋n⦌) :
    CategoryTheory.CategoryStruct.comp (smallSingularSimplexPushforward X U σ) (((smallSingularSimplices X U)).ι) =
      TopCat.toSSet'.map (singularSimplexMap X σ.val) := rfl
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
private theorem smallPushforward_inclusion {n : ℕ} (σ : ((smallSingularSimplices X U) : SSet) _⦋n⦌) :
    CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap (smallSingularSimplexPushforward X U σ) R) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices X U))) R))) =
      SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ.val)) R := by
  change CategoryTheory.CategoryStruct.comp (((SSet.chainComplexFunctor _).obj R).map _) (((SSet.chainComplexFunctor _).obj R).map _) =
    ((SSet.chainComplexFunctor _).obj R).map _
  rw [← Functor.map_comp, smallSingularSimplexPushforward_ι]
def smallSingularSubdivisionMap (n : ℕ) : ((_root_.SSet.chainComplex ((smallSingularSimplices X U) : SSet) R)).X n ⟶ ((_root_.SSet.chainComplex ((smallSingularSimplices X U) : SSet) R)).X n :=
  Sigma.desc (fun σ : ((smallSingularSimplices X U) : SSet) _⦋n⦌ ↦ CategoryTheory.CategoryStruct.comp (barycentricSimplexChain R n) ((SSet.chainComplexMap (smallSingularSimplexPushforward X U σ) R).f n))
theorem ι_smallSingularSubdivisionMap {n : ℕ} (σ : ((smallSingularSimplices X U) : SSet) _⦋n⦌) :
    CategoryTheory.CategoryStruct.comp (((smallSingularSimplices X U) : SSet).ιChainComplex σ) (smallSingularSubdivisionMap X U R n) =
      CategoryTheory.CategoryStruct.comp (barycentricSimplexChain R n) ((SSet.chainComplexMap (smallSingularSimplexPushforward X U σ) R).f n) :=
  Sigma.ι_desc _ _
theorem smallSingularSubdivisionMap_inclusion (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (smallSingularSubdivisionMap X U R n) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices X U))) R)).f n) =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices X U))) R)).f n) (singularSubdivisionMap R X n) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_smallSingularSubdivisionMap, Category.assoc,
    ← Category.assoc (((smallSingularSimplices X U) : SSet).ιChainComplex σ), SSet.ι_chainComplexMap_f,
    ι_singularSubdivisionMap]
  have h := HomologicalComplex.congr_hom (smallPushforward_inclusion X U R σ) n
  simp only [HomologicalComplex.comp_f] at h
  rw [h]
  rfl
def smallSingularSubdivisionHomotopyMap (n : ℕ) : ((_root_.SSet.chainComplex ((smallSingularSimplices X U) : SSet) R)).X n ⟶ ((_root_.SSet.chainComplex ((smallSingularSimplices X U) : SSet) R)).X (n + 1) :=
  Sigma.desc (fun σ : ((smallSingularSimplices X U) : SSet) _⦋n⦌ ↦ CategoryTheory.CategoryStruct.comp (barycentricSimplexHomotopyChain R n) ((SSet.chainComplexMap (smallSingularSimplexPushforward X U σ) R).f (n + 1)))
theorem ι_smallSingularSubdivisionHomotopyMap {n : ℕ} (σ : ((smallSingularSimplices X U) : SSet) _⦋n⦌) :
    CategoryTheory.CategoryStruct.comp (((smallSingularSimplices X U) : SSet).ιChainComplex σ) (smallSingularSubdivisionHomotopyMap X U R n) =
      CategoryTheory.CategoryStruct.comp (barycentricSimplexHomotopyChain R n) ((SSet.chainComplexMap (smallSingularSimplexPushforward X U σ) R).f (n + 1)) :=
  Sigma.ι_desc _ _
theorem smallSingularSubdivisionHomotopyMap_inclusion (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (smallSingularSubdivisionHomotopyMap X U R n) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices X U))) R)).f (n + 1)) =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices X U))) R)).f n) (singularSubdivisionHomotopyMap R X n) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_smallSingularSubdivisionHomotopyMap, Category.assoc,
    ← Category.assoc (((smallSingularSimplices X U) : SSet).ιChainComplex σ), SSet.ι_chainComplexMap_f,
    ι_singularSubdivisionHomotopyMap]
  have h := HomologicalComplex.congr_hom (smallPushforward_inclusion X U R σ) (n + 1)
  simp only [HomologicalComplex.comp_f] at h
  rw [h]
  rfl
private theorem smallSingularSubdivision_comm (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (smallSingularSubdivisionMap X U R (n + 1)) (((_root_.SSet.chainComplex ((smallSingularSimplices X U) : SSet) R)).d (n + 1) n) =
      CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplex ((smallSingularSimplices X U) : SSet) R)).d (n + 1) n) (smallSingularSubdivisionMap X U R n) := by
  have : Mono (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices X U))) R)).f n) := mono_smallChainMap_f X U R n
  apply (cancel_mono (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices X U))) R)).f n)).mp
  simp only [Category.assoc]
  rw [← ((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices X U))) R)).comm, ← Category.assoc, smallSingularSubdivisionMap_inclusion,
    Category.assoc, singularSubdivisionMap_comm, smallSingularSubdivisionMap_inclusion]
  rw [← Category.assoc (((_root_.SSet.chainComplex ((smallSingularSimplices X U) : SSet) R)).d (n + 1) n), ← ((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices X U))) R)).comm]
  simp only [Category.assoc]
def smallSingularSubdivision : ((_root_.SSet.chainComplex ((smallSingularSimplices X U) : SSet) R)) ⟶ ((_root_.SSet.chainComplex ((smallSingularSimplices X U) : SSet) R)) where
  f := smallSingularSubdivisionMap X U R
  comm' i j hij := by
    have h : j + 1 = i := hij
    subst i
    exact smallSingularSubdivision_comm X U R j
theorem smallSingularSubdivision_inclusion :
    CategoryTheory.CategoryStruct.comp (smallSingularSubdivision X U R) (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices X U))) R))) = CategoryTheory.CategoryStruct.comp (((_root_.SSet.chainComplexMap (SSet.Subcomplex.ι ((smallSingularSimplices X U))) R))) (singularSubdivision R X) := by
  apply HomologicalComplex.hom_f_injective
  funext n
  exact smallSingularSubdivisionMap_inclusion X U R n
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace DifferentialGeometry.Homology
def simplexCoordinateEmbedding (n : ℕ) :
    SimplexCategory.toTop'.{u}.obj ⦋n⦌ ⟶ TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)) :=
  TopCat.ofHom ⟨fun x ↦ ⟨x.down.weights⟩,
    continuous_uliftUp.comp
      ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous.comp
        continuous_uliftDown)⟩
private def coordinateRegion (n : ℕ) : Set (ULift.{u} (Fin (n + 1) → ℝ)) :=
  ULift.down ⁻¹' Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))
private theorem convex_coordinateRegion (n : ℕ) : Convex ℝ (coordinateRegion.{u} n) := by
  intro x hx y hy a b ha hb hab
  exact (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (n + 1))) hx hy ha hb hab
private def coordinateRegionHomeo (n : ℕ) :
    SimplexCategory.toTop'.{u}.obj ⦋n⦌ ≃ₜ coordinateRegion.{u} n where
  toFun x := ⟨⟨x.down.weights⟩, x.down.weights_nonneg, x.down.total_of_fintype⟩
  invFun x := ⟨(Convexity.StdSimplex.coordinateEquiv ℝ (Fin (n + 1))).symm
    ⟨x.val.down, x.property⟩⟩
  left_inv x := by
    apply ULift.ext
    exact (Convexity.StdSimplex.coordinateEquiv ℝ (Fin (n + 1))).left_inv x.down
  right_inv x := by
    apply Subtype.ext
    apply ULift.ext
    exact congrArg Subtype.val
      ((Convexity.StdSimplex.coordinateEquiv ℝ (Fin (n + 1))).right_inv
        ⟨x.val.down, x.property⟩)
  continuous_toFun :=
    (continuous_uliftUp.comp
      ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous.comp
        continuous_uliftDown)).subtype_mk _
  continuous_invFun :=
    continuous_uliftUp.comp
      ((Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin (n + 1))).symm.continuous.comp
        ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _))
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
private def coordinateChainIso (n : ℕ) :=
  ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).mapIso
    (TopCat.toSSet'.mapIso (TopCat.isoOfHomeo (coordinateRegionHomeo n)) ≪≫
      singularSubspaceIso (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ))) (coordinateRegion n))
private theorem coordinateChainIso_inclusion (n : ℕ) :
    CategoryTheory.CategoryStruct.comp ((coordinateChainIso R n).hom) (SSet.chainComplexMap (smallSingularSimplices (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ))) (fun _ : Unit ↦ coordinateRegion n)).ι R) =
      SSet.chainComplexMap (TopCat.toSSet'.map (simplexCoordinateEmbedding n)) R := by
  change CategoryTheory.CategoryStruct.comp (((SSet.chainComplexFunctor _).obj R).map _) (((SSet.chainComplexFunctor _).obj R).map _) =
    ((SSet.chainComplexFunctor _).obj R).map _
  rw [← Functor.map_comp]
  rfl
private theorem coordinateChainIso_inv_inclusion (n : ℕ) :
    CategoryTheory.CategoryStruct.comp ((coordinateChainIso R n).inv) (SSet.chainComplexMap (TopCat.toSSet'.map (simplexCoordinateEmbedding n)) R) =
      SSet.chainComplexMap
        (smallSingularSimplices (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))
          (fun _ : Unit ↦ coordinateRegion n)).ι R := by
  rw [← coordinateChainIso_inclusion R n, Iso.inv_hom_id_assoc]
theorem mono_simplexCoordinateEmbedding_chainMap_f (n d : ℕ) :
    Mono ((SSet.chainComplexMap (TopCat.toSSet'.map (simplexCoordinateEmbedding n)) R).f d) := by
  have h := HomologicalComplex.congr_hom (coordinateChainIso_inclusion R n) d
  simp only [HomologicalComplex.comp_f] at h
  rw [← h]
  have : Mono ((SSet.chainComplexMap
      (smallSingularSimplices (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))
        (fun _ : Unit ↦ coordinateRegion n)).ι R).f d) :=
    mono_smallChainMap_f _ _ R d
  infer_instance
theorem simplexSubdivision_coordinateEmbedding (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (simplexSubdivision R n) (SSet.chainComplexMap (TopCat.toSSet'.map (simplexCoordinateEmbedding n)) R) =
      CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap (TopCat.toSSet'.map (simplexCoordinateEmbedding n)) R) (affineSubdivision R) := by
  change CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp ((coordinateChainIso R n).hom) (CategoryTheory.CategoryStruct.comp (smallAffineSubdivision (convex_coordinateRegion n) R) ((coordinateChainIso R n).inv)))) (SSet.chainComplexMap (TopCat.toSSet'.map (simplexCoordinateEmbedding n)) R) = _
  simp only [Category.assoc]
  rw [coordinateChainIso_inv_inclusion]
  rw [smallAffineSubdivision_inclusion]
  rw [← Category.assoc ((coordinateChainIso R n).hom), coordinateChainIso_inclusion]
theorem affineSimplex_coordinateVertices (n : ℕ) (x : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    affineSimplex (fun i ↦ (ULift.up (Pi.single i (1 : ℝ)) :
      ULift.{u} (Fin (n + 1) → ℝ))) x = ULift.up (x.weights : Fin (n + 1) → ℝ) := by
  apply ULift.ext
  change (ULift.moduleEquiv : ULift.{u} (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
      (∑ i, x.weights i • ULift.up (Pi.single i (1 : ℝ))) = (x.weights : Fin (n + 1) → ℝ)
  rw [map_sum]
  simp only [map_smul, ULift.moduleEquiv_apply]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]
theorem singularSimplexMap_coordinateVertices (n : ℕ) :
    singularSimplexMap (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))
        (affineSingularSimplex (fun i ↦ ULift.up (Pi.single i (1 : ℝ)))) =
      simplexCoordinateEmbedding n := by
  apply TopCat.ext
  intro x
  exact affineSimplex_coordinateVertices n x.down
theorem barycentricSimplexChain_coordinateEmbedding (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (barycentricSimplexChain R n) ((SSet.chainComplexMap (TopCat.toSSet'.map (simplexCoordinateEmbedding n)) R).f n) =
      CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))).ιChainComplex (affineSingularSimplex (fun i ↦ ULift.up (Pi.single i (1 : ℝ))))) (affineSubdivisionMap R n) := by
  have h := HomologicalComplex.congr_hom (simplexSubdivision_coordinateEmbedding R n) n
  simp only [HomologicalComplex.comp_f, affineSubdivision_f] at h
  rw [barycentricSimplexChain, Category.assoc, h, ← Category.assoc]
  rw [← singularSimplexMap_coordinateVertices, fundamentalSimplexChain_pushforward]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
def vertexCoordinateMap {n : ℕ} (v : Fin (n + 1) → E) :
    ULift.{u} (Fin (n + 1) → ℝ) →L[ℝ] E where
  toFun x := ∑ i, x.down i • v i
  map_add' x y := by
    change (∑ i, (x.down i + y.down i) • v i) = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ i, (a * x.down i) • v i) = a • ∑ i, x.down i • v i
    simp only [Finset.smul_sum, mul_smul]
  cont := continuous_finsetSum _ (fun i _ ↦
    ((continuous_apply i).comp continuous_uliftDown).smul continuous_const)
@[simp]
theorem vertexCoordinateMap_vertex {n : ℕ} (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    vertexCoordinateMap v (ULift.up (Pi.single i (1 : ℝ))) = v i := by
  simp [vertexCoordinateMap, Pi.single_apply]
theorem simplexCoordinateEmbedding_vertexCoordinateMap {n : ℕ} (v : Fin (n + 1) → E) :
    CategoryTheory.CategoryStruct.comp (simplexCoordinateEmbedding n) (TopCat.ofHom (⟨vertexCoordinateMap v, (vertexCoordinateMap v).continuous⟩ : C(ULift.{u} (Fin (n + 1) → ℝ), E))) =
      singularSimplexMap (TopCat.of E) (affineSingularSimplex v) := rfl
theorem singularSubdivisionMap_affine {n : ℕ} (v : Fin (n + 1) → E) :
    CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex (affineSingularSimplex v)) (singularSubdivisionMap R (TopCat.of E) n) =
      CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex (affineSingularSimplex v)) (affineSubdivisionMap R n) := by
  let F := SSet.chainComplexMap (TopCat.toSSet'.map
    (TopCat.ofHom (⟨vertexCoordinateMap v, (vertexCoordinateMap v).continuous⟩ :
      C(ULift.{u} (Fin (n + 1) → ℝ), E)))) R
  have hF : CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap (TopCat.toSSet'.map (simplexCoordinateEmbedding n)) R) (F) =
      SSet.chainComplexMap (TopCat.toSSet'.map
        (singularSimplexMap (TopCat.of E) (affineSingularSimplex v))) R := by
    change CategoryTheory.CategoryStruct.comp (((SSet.chainComplexFunctor _).obj R).map _) (((SSet.chainComplexFunctor _).obj R).map _) =
      ((SSet.chainComplexFunctor _).obj R).map _
    rw [← Functor.map_comp, ← TopCat.toSSet'.map_comp,
      simplexCoordinateEmbedding_vertexCoordinateMap]
  have hf := HomologicalComplex.congr_hom hF n
  simp only [HomologicalComplex.comp_f] at hf
  rw [ι_singularSubdivisionMap, ← hf, ← Category.assoc,
    barycentricSimplexChain_coordinateEmbedding, Category.assoc]
  have hn : CategoryTheory.CategoryStruct.comp (affineSubdivisionMap R n) (F.f n) = CategoryTheory.CategoryStruct.comp (F.f n) (affineSubdivisionMap R n) :=
    affineSubdivisionMap_naturality_linear (vertexCoordinateMap v) R n
  rw [hn, ← Category.assoc]
  change CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (_) ((SSet.chainComplexMap _ R).f n))) (_) = _
  rw [SSet.ι_chainComplexMap_f, map_affineSingularSimplex_linear]
  have hv : vertexCoordinateMap v ∘
      (fun i ↦ ULift.up (Pi.single i (1 : ℝ))) = v := by
    funext i
    exact vertexCoordinateMap_vertex v i
  rw [hv]
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace DifferentialGeometry.Homology
def BarycentricFlag (n : ℕ) : Type :=
  match n with
  | 0 => Unit
  | n + 1 => Fin (n + 2) × BarycentricFlag n
instance (n : ℕ) : Fintype (BarycentricFlag n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n hn => exact inferInstanceAs (Fintype (Fin (n + 2) × BarycentricFlag n))
def barycentricFlagSign (n : ℕ) : BarycentricFlag n → ℤ :=
  match n with
  | 0 => fun _ ↦ 1
  | n + 1 => fun p ↦ (-1) ^ p.1.val * barycentricFlagSign n p.2
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
def barycentricPieceVertices (n : ℕ) :
    (Fin (n + 1) → E) → BarycentricFlag n → Fin (n + 1) → E :=
  match n with
  | 0 => fun v _ ↦ v
  | n + 1 => fun v p ↦ Fin.cons (Finset.univ.centerMass (fun _ ↦ (1 : ℝ)) v)
      (barycentricPieceVertices n (v ∘ p.1.succAbove) p.2)
theorem barycentricPieceVertices_mem (n : ℕ) (v : Fin (n + 1) → E)
    (p : BarycentricFlag n) {s : Set E} (hs : Convex ℝ s) (hv : ∀ i, v i ∈ s)
    (i : Fin (n + 1)) : barycentricPieceVertices n v p i ∈ s := by
  induction n with
  | zero => exact hv i
  | succ n hn =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hs.centerMass_mem (fun _ _ ↦ zero_le_one)
        (by simpa using (Nat.cast_pos.mpr (Nat.succ_pos (n + 1)) :
          (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ))) (fun j _ ↦ hv j)
    · exact hn (v ∘ p.1.succAbove) p.2 (fun j ↦ hv (p.1.succAbove j)) j
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
theorem affineSubdivisionMap_pieces (n : ℕ) (v : Fin (n + 1) → E) :
    CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex (affineSingularSimplex v)) (affineSubdivisionMap R n) =
      ∑ p : BarycentricFlag n, barycentricFlagSign n p •
        (TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex
          (affineSingularSimplex (barycentricPieceVertices n v p)) := by
  induction n with
  | zero =>
    rw [affineSubdivisionMap_zero, Category.comp_id]
    change _ = ∑ _ : Unit, (1 : ℤ) • _
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul]
    rfl
  | succ n hn =>
    rw [ι_affineSubdivisionMap_succ]
    rw [← Category.assoc, SSet.ιChainComplex_d]
    simp only [Preadditive.sum_comp, Preadditive.zsmul_comp,
      singularSimplexBarycenter, singularSimplexVertices_affineSingularSimplex,
      δ_affineSingularSimplex]
    simp only [← Category.assoc, hn, Preadditive.sum_comp, Preadditive.zsmul_comp,
      ι_affineCone]
    change _ = ∑ p : Fin (n + 2) × BarycentricFlag n, _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← mul_smul, singularSimplexVertices_affineSingularSimplex]
    rfl
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open Finset
universe u
namespace DifferentialGeometry.Homology
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem dist_vertexBarycenter_le (n : ℕ) (v : Fin (n + 1) → E) (j : Fin (n + 1)) {D : ℝ}
    (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (Finset.univ.centerMass (fun _ ↦ (1 : ℝ)) v) (v j) ≤
      (n : ℝ) / (n + 1) * D := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have he : Finset.univ.centerMass (fun _ ↦ (1 : ℝ)) v - v j =
      ((n : ℝ) + 1)⁻¹ • ∑ i, (v i - v j) := by
    simp only [Finset.centerMass, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, one_smul, Nat.cast_add, Nat.cast_one, nsmul_eq_mul, mul_one,
      Finset.sum_sub_distrib]
    rw [smul_sub]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp [hn]
  have hs : (∑ i, ‖v i - v j‖) ≤ (n : ℝ) * D := by
    calc
      _ = ∑ i ∈ Finset.univ.erase j, ‖v i - v j‖ := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]
        simp
      _ ≤ ∑ _i ∈ Finset.univ.erase j, D := by
        apply Finset.sum_le_sum
        intro i _
        exact (dist_eq_norm (v i) (v j)) ▸ hv i j
      _ = _ := by simp
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((n : ℝ) + 1)⁻¹ * (∑ i, ‖v i - v j‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) * D) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring
theorem dist_affineSimplex_le {n : ℕ} (v : Fin (n + 1) → E) {D : ℝ}
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    dist (affineSimplex v x) (affineSimplex v y) ≤ D := by
  have hy : ∀ i, affineSimplex v y ∈ Metric.closedBall (v i) D := fun i ↦
    range_affineSimplex_subset v (convex_closedBall (v i) D)
      (fun j ↦ hv j i) ⟨y, rfl⟩
  exact range_affineSimplex_subset v (convex_closedBall (affineSimplex v y) D)
    (fun i ↦ by simpa only [Metric.mem_closedBall, dist_comm] using hy i) ⟨x, rfl⟩
theorem dist_barycentricPieceVertices_le (n : ℕ) (v : Fin (n + 1) → E)
    (p : BarycentricFlag n) {D : ℝ} (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (i j : Fin (n + 1)) :
    dist (barycentricPieceVertices n v p i) (barycentricPieceVertices n v p j) ≤
      (n : ℝ) / (n + 1) * D := by
  induction n with
  | zero =>
    have hij : i = j := @Subsingleton.elim (Fin 1) inferInstance i j
    rw [hij, dist_self]
    simp
  | succ n hn =>
    have hD : 0 ≤ D := le_trans dist_nonneg (hv 0 0)
    have hface : ∀ a b, dist ((v ∘ p.1.succAbove) a) ((v ∘ p.1.succAbove) b) ≤ D :=
      fun a b ↦ hv _ _
    have hapex (a : Fin (n + 1)) :
        dist (barycentricPieceVertices n (v ∘ p.1.succAbove) p.2 a)
            (Finset.univ.centerMass (fun _ ↦ (1 : ℝ)) v) ≤
          ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * D := by
      apply barycentricPieceVertices_mem n (v ∘ p.1.succAbove) p.2
        (convex_closedBall _ _) _ a
      intro b
      exact (dist_comm _ _).le.trans (dist_vertexBarycenter_le (n + 1) v _ hv)
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · refine Fin.cases ?_ (fun b ↦ ?_) j
      · change dist _ _ ≤ _
        rw [dist_self]
        positivity
      · change dist (Finset.univ.centerMass (fun _ ↦ (1 : ℝ)) v)
          (barycentricPieceVertices n (v ∘ p.1.succAbove) p.2 b) ≤ _
        rw [dist_comm]
        exact hapex b
    · refine Fin.cases ?_ (fun b ↦ ?_) j
      · exact hapex a
      · change dist (barycentricPieceVertices n (v ∘ p.1.succAbove) p.2 a)
          (barycentricPieceVertices n (v ∘ p.1.succAbove) p.2 b) ≤ _
        refine (hn (v ∘ p.1.succAbove) p.2 hface a b).trans ?_
        apply mul_le_mul_of_nonneg_right _ hD
        push_cast
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u
namespace DifferentialGeometry.Homology
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)
def affineMeshSubmodule (s : Set E) (n : ℕ) (D : ℝ) : Submodule k (((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).X n) :=
  Submodule.span k {c | ∃ v : Fin (n + 1) → E, (∀ i, v i ∈ s) ∧
    (∀ i j, dist (v i) (v j) ≤ D) ∧ ∃ r : R,
      c = (TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex (R := R) (affineSingularSimplex v) r}
theorem affineGenerator_mem_affineMeshSubmodule {s : Set E} {n : ℕ} {D : ℝ}
    (v : Fin (n + 1) → E) (hvs : ∀ i, v i ∈ s)
    (hvD : ∀ i j, dist (v i) (v j) ≤ D) (r : R) :
    (TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex (R := R) (affineSingularSimplex v) r ∈
      affineMeshSubmodule R s n D :=
  Submodule.subset_span ⟨v, hvs, hvD, r, rfl⟩
theorem affineMeshSubmodule_le_comap_subdivision {s : Set E} (hs : Convex ℝ s)
    (n : ℕ) (D : ℝ) :
    affineMeshSubmodule R s n D ≤
      (affineMeshSubmodule R s n ((n : ℝ) / (n + 1) * D)).comap
        (singularSubdivisionMap R (TopCat.of E) n).hom := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hvs, hvD, r, rfl⟩
  change (singularSubdivisionMap R (TopCat.of E) n)
    ((TopCat.toSSet'.obj (TopCat.of E)).ιChainComplex (R := R) (affineSingularSimplex v) r) ∈
      affineMeshSubmodule R s n ((n : ℝ) / (n + 1) * D)
  have he := congrArg (fun f ↦ ModuleCat.Hom.hom f r)
    ((singularSubdivisionMap_affine R v).trans (affineSubdivisionMap_pieces R n v))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
    LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply] at he
  rw [he]
  apply Submodule.sum_mem
  intro p _
  apply (affineMeshSubmodule R s n ((n : ℝ) / (n + 1) * D)).toAddSubgroup.zsmul_mem
  exact affineGenerator_mem_affineMeshSubmodule R (barycentricPieceVertices n v p)
    (barycentricPieceVertices_mem n v p hs hvs)
    (dist_barycentricPieceVertices_le n v p hvD) r
theorem singularSubdivision_pow_mem_affineMeshSubmodule {s : Set E} (hs : Convex ℝ s)
    (n m : ℕ) {D : ℝ} {c : ((_root_.SSet.chainComplex (TopCat.toSSet'.obj (TopCat.of E)) R)).X n} (hc : c ∈ affineMeshSubmodule R s n D) :
    (End.of (singularSubdivision R (TopCat.of E)) ^ m).f n c ∈
      affineMeshSubmodule R s n (((n : ℝ) / (n + 1)) ^ m * D) := by
  induction m with
  | zero => simpa only [pow_zero, End.one_def, HomologicalComplex.id_f,
      ModuleCat.id_apply, one_mul] using hc
  | succ m hm =>
    rw [pow_succ' (End.of (singularSubdivision R (TopCat.of E))) m, End.mul_def, HomologicalComplex.comp_f, ModuleCat.comp_apply]
    have h := affineMeshSubmodule_le_comap_subdivision R hs n
      (((n : ℝ) / (n + 1)) ^ m * D) hm
    simpa only [Submodule.mem_comap, pow_succ', mul_assoc, singularSubdivision_f] using h
theorem exists_uniform_subdivision_mesh_threshold {s : Set E} (hs : Convex ℝ s)
    (n : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N,
      ((n : ℝ) / (n + 1)) ^ m * D < ε ∧
      ∀ c ∈ affineMeshSubmodule R s n D,
        (End.of (singularSubdivision R (TopCat.of E)) ^ m).f n c ∈
          affineMeshSubmodule R s n (((n : ℝ) / (n + 1)) ^ m * D) := by
  have hr0 : (0 : ℝ) ≤ (n : ℝ) / (n + 1) := by positivity
  have hr1 : (n : ℝ) / (n + 1) < 1 :=
    (div_lt_one (by positivity)).mpr (lt_add_one (n : ℝ))
  have ht : Filter.Tendsto (fun m : ℕ ↦ ((n : ℝ) / (n + 1)) ^ m * D)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const D
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht).2 ε hε)
  exact ⟨N, fun m hm ↦ ⟨hN m hm,
    fun _ hc ↦ singularSubdivision_pow_mem_affineMeshSubmodule R hs n m hc⟩⟩
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory Opposite Simplicial
universe u v
namespace DifferentialGeometry.Homology
variable (X : TopCat.{u}) {ι : Type v} (U : ι → Set X)
  (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i)
include hopen hcover
theorem exists_small_precomp_radius {n : ℕ} (σ : TopCat.toSSet'.obj X _⦋n⦌) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ)
      (τ : C(Convexity.StdSimplex ℝ (Fin (m + 1)), Convexity.StdSimplex ℝ (Fin (n + 1)))),
      (∀ a b, dist (τ a) (τ b) < δ) →
        ((X.toSSetObjEquiv' (op ⦋m⦌)).symm
          ((X.toSSetObjEquiv' (op ⦋n⦌) σ).comp τ)) ∈
            (smallSingularSimplices X U).obj (op ⦋m⦌) := by
  let f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) := X.toSSetObjEquiv' (op ⦋n⦌) σ
  have hUopen : ∀ i, IsOpen (f ⁻¹' U i) := fun i ↦ (hopen i).preimage f.continuous
  have hUcover : Set.univ ⊆ ⋃ i, f ⁻¹' U i := by
    intro x _
    exact Set.mem_iUnion.mpr (hcover (f x))
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (isCompact_univ : IsCompact (Set.univ : Set (Convexity.StdSimplex ℝ (Fin (n + 1)))))
    hUopen hUcover
  refine ⟨δ, hδ, ?_⟩
  intro m τ hτ
  let a : Convexity.StdSimplex ℝ (Fin (m + 1)) :=
    Convexity.StdSimplex.single 0
  obtain ⟨i, hi⟩ := hball (τ a) (Set.mem_univ _)
  refine ⟨i, ?_⟩
  rintro _ ⟨b, rfl⟩
  exact hi (hτ b a)
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u v
namespace DifferentialGeometry.Homology
private theorem convex_coordinateSimplex (n : ℕ) :
    Convex ℝ (ULift.down ⁻¹' Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) :
      Set (ULift.{u} (Fin (n + 1) → ℝ))) := by
  intro x hx y hy a b ha hb hab
  exact (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (n + 1))) hx hy ha hb hab
def affineSimplexCoordinateLift {n : ℕ} (v : Fin (n + 1) → ULift.{u} (Fin (n + 1) → ℝ))
    (hv : ∀ i, (v i).down ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), Convexity.StdSimplex ℝ (Fin (n + 1))) :=
  ⟨fun x ↦ (Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin (n + 1))).symm
      ⟨(affineSimplex v x).down,
        range_affineSimplex_subset v (convex_coordinateSimplex n) hv ⟨x, rfl⟩⟩,
    (Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin (n + 1))).symm.continuous.comp
      ((continuous_uliftDown.comp (affineSimplex v).continuous).subtype_mk _)⟩
theorem dist_affineSimplexCoordinateLift_le {n : ℕ}
    (v : Fin (n + 1) → ULift.{u} (Fin (n + 1) → ℝ))
    (hv : ∀ i, (v i).down ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) {D : ℝ}
    (hD : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    dist (affineSimplexCoordinateLift v hv x) (affineSimplexCoordinateLift v hv y) ≤ D := by
  change dist (affineSimplex v x) (affineSimplex v y) ≤ D
  exact dist_affineSimplex_le v hD x y
def affineSingularSimplexCoordinateLift {n : ℕ}
    (v : Fin (n + 1) → ULift.{u} (Fin (n + 1) → ℝ))
    (hv : ∀ i, (v i).down ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) :
    TopCat.toSSet'.obj (SimplexCategory.toTop'.{u}.obj ⦋n⦌) _⦋n⦌ :=
  ((SimplexCategory.toTop'.obj ⦋n⦌).toSSetObjEquiv' (op ⦋n⦌)).symm
    ⟨fun x ↦ ULift.up (affineSimplexCoordinateLift v hv x),
      continuous_uliftUp.comp (affineSimplexCoordinateLift v hv).continuous⟩
theorem affineSingularSimplexCoordinateLift_embedding {n : ℕ}
    (v : Fin (n + 1) → ULift.{u} (Fin (n + 1) → ℝ))
    (hv : ∀ i, (v i).down ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) :
    (TopCat.toSSet'.map (simplexCoordinateEmbedding n)).app (op ⦋n⦌)
        (affineSingularSimplexCoordinateLift v hv) = affineSingularSimplex v := by
  apply ((TopCat.of (ULift.{u} (Fin (n + 1) → ℝ))).toSSetObjEquiv' (op ⦋n⦌)).injective
  apply ContinuousMap.ext
  intro x
  rfl
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
theorem singularSubdivision_pow_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (m : ℕ) :
    CategoryTheory.CategoryStruct.comp ((End.of (singularSubdivision R X) ^ m)) (SSet.chainComplexMap (TopCat.toSSet'.map f) R) =
      CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap (TopCat.toSSet'.map f) R) ((End.of (singularSubdivision R Y) ^ m)) := by
  induction m with
  | zero => simp only [pow_zero, End.one_def, Category.id_comp, Category.comp_id]
  | succ m hm =>
    rw [pow_succ' (End.of (singularSubdivision R X)) m,
      pow_succ' (End.of (singularSubdivision R Y)) m, End.mul_def, End.mul_def]
    simp only [Category.assoc]
    rw [singularSubdivision_naturality]
    rw [← Category.assoc (End.of (singularSubdivision R X) ^ m), hm]
    simp only [Category.assoc]
variable (X : TopCat.{u}) {ι : Type v} (U : ι → Set X)
private theorem affineMeshSubmodule_le_coordinate_map {n : ℕ}
    (σ : TopCat.toSSet'.obj X _⦋n⦌) {δ : ℝ}
    (hsmall : ∀ τ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), Convexity.StdSimplex ℝ (Fin (n + 1))),
      (∀ a b, dist (τ a) (τ b) < δ) →
        ((X.toSSetObjEquiv' (op ⦋n⦌)).symm ((X.toSSetObjEquiv' (op ⦋n⦌) σ).comp τ)) ∈
          (smallSingularSimplices X U).obj (op ⦋n⦌)) {D : ℝ} (hDδ : D < δ) :
    affineMeshSubmodule R
      (ULift.down ⁻¹' Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) : Set (ULift.{u} (Fin (n + 1) → ℝ))) n D ≤
    ((LinearMap.range ((smallChainMap X U R).f n).hom).comap
      ((SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ)) R).f n).hom).map
      ((SSet.chainComplexMap (TopCat.toSSet'.map (simplexCoordinateEmbedding n)) R).f n).hom := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hvs, hvD, r, rfl⟩
  let τ := affineSingularSimplexCoordinateLift v hvs
  have hτ : (TopCat.toSSet'.map (singularSimplexMap X σ)).app (op ⦋n⦌) τ ∈
      (smallSingularSimplices X U).obj (op ⦋n⦌) := by
    change ((X.toSSetObjEquiv' (op ⦋n⦌)).symm
      ((X.toSSetObjEquiv' (op ⦋n⦌) σ).comp (affineSimplexCoordinateLift v hvs))) ∈ _
    exact hsmall _ (fun a b ↦ (dist_affineSimplexCoordinateLift_le v hvs hvD a b).trans_lt hDδ)
  let τsmall : (smallSingularSimplices X U : SSet) _⦋n⦌ :=
    ⟨(TopCat.toSSet'.map (singularSimplexMap X σ)).app (op ⦋n⦌) τ, hτ⟩
  refine Submodule.mem_map.mpr ⟨(TopCat.toSSet'.obj (SimplexCategory.toTop'.obj ⦋n⦌)).ιChainComplex
    (R := R) τ r, ?_, ?_⟩
  · change (SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ)) R).f n
      ((TopCat.toSSet'.obj (SimplexCategory.toTop'.obj ⦋n⦌)).ιChainComplex (R := R) τ r) ∈
        LinearMap.range ((smallChainMap X U R).f n).hom
    refine ⟨(smallSingularSimplices X U : SSet).ιChainComplex (R := R) τsmall r, ?_⟩
    have he : CategoryTheory.CategoryStruct.comp ((smallSingularSimplices X U : SSet).ιChainComplex τsmall) ((smallChainMap X U R).f n) =
        CategoryTheory.CategoryStruct.comp ((TopCat.toSSet'.obj (SimplexCategory.toTop'.obj ⦋n⦌)).ιChainComplex τ) ((SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ)) R).f n) := by
      rw [ι_smallChainMap_f, SSet.ι_chainComplexMap_f]
    exact congrArg (fun q ↦ ModuleCat.Hom.hom q r) he
  · have he := SSet.ι_chainComplexMap_f _ _
      (TopCat.toSSet'.map (simplexCoordinateEmbedding n)) R τ
    change _ = (TopCat.toSSet'.obj (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))).ιChainComplex
      (R := R) (affineSingularSimplex v) r
    rw [show τ = affineSingularSimplexCoordinateLift v hvs from rfl,
      affineSingularSimplexCoordinateLift_embedding] at he
    exact congrArg (fun q ↦ ModuleCat.Hom.hom q r) he
theorem exists_small_subdivision_power_generator
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i)
    {n : ℕ} (σ : TopCat.toSSet'.obj X _⦋n⦌) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ r : R,
      (End.of (singularSubdivision R X) ^ m).f n
          ((TopCat.toSSet'.obj X).ιChainComplex (R := R) σ r) ∈
        LinearMap.range ((smallChainMap X U R).f n).hom := by
  let v₀ : Fin (n + 1) → ULift.{u} (Fin (n + 1) → ℝ) :=
    fun i ↦ ULift.up (Pi.single i (1 : ℝ))
  let D₀ : ℝ := Metric.diam (Set.range v₀)
  have hv₀ : ∀ i, (v₀ i).down ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) :=
    fun i ↦ Convexity.StdSimplex.single_mem_coordinateSet ℝ i
  have hD₀ : ∀ i j, dist (v₀ i) (v₀ j) ≤ D₀ := fun i j ↦
    Metric.dist_le_diam_of_mem (Set.finite_range v₀).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_precomp_radius X U hopen hcover σ
  obtain ⟨N, hN⟩ := exists_uniform_subdivision_mesh_threshold R
    (convex_coordinateSimplex n) n D₀ hδ
  refine ⟨N, ?_⟩
  intro m hm r
  let J := SSet.chainComplexMap (TopCat.toSSet'.map (simplexCoordinateEmbedding n)) R
  let F := SSet.chainComplexMap (TopCat.toSSet'.map (singularSimplexMap X σ)) R
  let c := (End.of (singularSubdivision R (SimplexCategory.toTop'.obj ⦋n⦌)) ^ m).f n
    (fundamentalSimplexChain R n r)
  have hJfund : CategoryTheory.CategoryStruct.comp (fundamentalSimplexChain R n) (J.f n) =
      (TopCat.toSSet'.obj (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))).ιChainComplex
        (R := R) (affineSingularSimplex v₀) := by
    change CategoryTheory.CategoryStruct.comp (fundamentalSimplexChain R n) ((SSet.chainComplexMap (TopCat.toSSet'.map (simplexCoordinateEmbedding n)) R).f n) = _
    rw [← singularSimplexMap_coordinateVertices, fundamentalSimplexChain_pushforward]
  have hJc : J.f n c =
      (End.of (singularSubdivision R (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))) ^ m).f n
        ((TopCat.toSSet'.obj (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))).ιChainComplex
          (R := R) (affineSingularSimplex v₀) r) := by
    have hn := HomologicalComplex.congr_hom
      (singularSubdivision_pow_naturality R (simplexCoordinateEmbedding n) m) n
    have he := congrArg (fun q ↦ ModuleCat.Hom.hom q (fundamentalSimplexChain R n r)) hn
    change J.f n c =
      (End.of (singularSubdivision R (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))) ^ m).f n
        (J.f n (fundamentalSimplexChain R n r)) at he
    rw [show J.f n (fundamentalSimplexChain R n r) =
      (TopCat.toSSet'.obj (TopCat.of (ULift.{u} (Fin (n + 1) → ℝ)))).ιChainComplex
        (R := R) (affineSingularSimplex v₀) r from
      congrArg (fun q ↦ ModuleCat.Hom.hom q r) hJfund] at he
    exact he
  have hmesh : J.f n c ∈ affineMeshSubmodule R
      (ULift.down ⁻¹' Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) : Set (ULift.{u} (Fin (n + 1) → ℝ)))
      n (((n : ℝ) / (n + 1)) ^ m * D₀) := by
    rw [hJc]
    exact (hN m hm).2 _ (affineGenerator_mem_affineMeshSubmodule R v₀ hv₀ hD₀ r)
  have himage := affineMeshSubmodule_le_coordinate_map R X U σ (hsmall n)
    (hN m hm).1 hmesh
  obtain ⟨a, ha, hac⟩ := Submodule.mem_map.mp himage
  have hJmono : Mono (J.f n) := mono_simplexCoordinateEmbedding_chainMap_f R n n
  have hac' : a = c := (ModuleCat.mono_iff_injective (J.f n)).mp hJmono hac
  subst a
  have hFfund := fundamentalSimplexChain_pushforward R X σ
  have hn := HomologicalComplex.congr_hom
    (singularSubdivision_pow_naturality R (singularSimplexMap X σ) m) n
  have he := congrArg (fun q ↦ ModuleCat.Hom.hom q (fundamentalSimplexChain R n r)) hn
  change F.f n c = (End.of (singularSubdivision R X) ^ m).f n
    (F.f n (fundamentalSimplexChain R n r)) at he
  rw [show F.f n (fundamentalSimplexChain R n r) =
    (TopCat.toSSet'.obj X).ιChainComplex (R := R) σ r from
      congrArg (fun q ↦ ModuleCat.Hom.hom q r) hFfund] at he
  rw [← he]
  exact ha
end DifferentialGeometry.Homology
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
universe u v
namespace DifferentialGeometry.Homology
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
  (X : TopCat.{u}) {ι : Type v} (U : ι → Set X)
private def eventuallySmallChainSubmodule (n : ℕ) : Submodule k (((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).X n) where
  carrier := {c | ∃ N : ℕ, ∀ m ≥ N,
    (End.of (singularSubdivision R X) ^ m).f n c ∈
      LinearMap.range ((smallChainMap X U R).f n).hom}
  zero_mem' := ⟨0, fun _ _ ↦ by rw [map_zero]; exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro c d ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun m hm ↦ ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (hN m ((le_max_left _ _).trans hm))
      (hM m ((le_max_right _ _).trans hm))
  smul_mem' := by
    rintro a c ⟨N, hN⟩
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [map_smul]
    exact Submodule.smul_mem _ a (hN m hm)
private theorem singularChain_submodule_eq_top {n : ℕ} (P : Submodule k (((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).X n))
    (hP : ∀ (σ : TopCat.toSSet'.obj X _⦋n⦌) (r : R),
      (TopCat.toSSet'.obj X).ιChainComplex (R := R) σ r ∈ P) : P = ⊤ := by
  let q : ((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).X n ⟶ ModuleCat.of k ((((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).X n) ⧸ P) := ModuleCat.ofHom P.mkQ
  have hq : q = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change P.mkQ ((TopCat.toSSet'.obj X).ιChainComplex (R := R) σ r) = 0
    exact (Submodule.Quotient.mk_eq_zero P).mpr (hP σ r)
  apply top_unique
  intro c _
  have hc := congrArg (fun f ↦ ModuleCat.Hom.hom f c) hq
  exact (Submodule.Quotient.mk_eq_zero P).mp hc
theorem exists_eventually_small_subdivision_power
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i)
    (n : ℕ) (c : ((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).X n) :
    ∃ N : ℕ, ∀ m ≥ N,
      (End.of (singularSubdivision R X) ^ m).f n c ∈
        LinearMap.range ((smallChainMap X U R).f n).hom := by
  have htop : eventuallySmallChainSubmodule R X U n = ⊤ := by
    apply singularChain_submodule_eq_top
    intro σ r
    obtain ⟨N, hN⟩ := exists_small_subdivision_power_generator R X U hopen hcover σ
    exact ⟨N, fun m hm ↦ hN m hm r⟩
  have hc : c ∈ eventuallySmallChainSubmodule R X U n := by rw [htop]; trivial
  exact hc
theorem exists_small_subdivision_power
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i)
    (n : ℕ) (c : ((_root_.SSet.chainComplex (TopCat.toSSet'.obj X) R)).X n) :
    ∃ N : ℕ, (End.of (singularSubdivision R X) ^ N).f n c ∈
      LinearMap.range ((smallChainMap X U R).f n).hom := by
  obtain ⟨N, hN⟩ := exists_eventually_small_subdivision_power R X U hopen hcover n c
  exact ⟨N, hN N le_rfl⟩
end DifferentialGeometry.Homology
end
end
section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace DifferentialGeometry.Homology
variable (X : TopCat.{u}) {ι : Type v} (U : ι → Set X)
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)
theorem quasiIso_smallChainMap
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i) :
    QuasiIso (smallChainMap X U R) := by
  let := mono_smallChainMap X U R
  apply DifferentialGeometry.HomologicalComplex.quasiIso_of_eventually_in_image (smallChainMap X U R)
    (smallSingularSubdivision X U R) (End.of (singularSubdivision R X))
    (smallSingularSubdivision_inclusion X U R).symm
    (singularSubdivisionHomotopy R X) (smallSingularSubdivisionHomotopyMap X U R)
  · intro n
    rw [singularSubdivisionHomotopy_hom]
    exact (smallSingularSubdivisionHomotopyMap_inclusion X U R n).symm
  · exact exists_small_subdivision_power R X U hopen hcover
end DifferentialGeometry.Homology
end
end
section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial
noncomputable section
universe u
namespace DifferentialGeometry.SSet
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
instance chainComplexFunctor_preservesColimits :
    PreservesColimitsOfSize.{u, u} ((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R) where
  preservesColimitsOfShape {J _} := by
    apply HomologicalComplex.preservesColimitsOfShape_of_eval
    intro n
    change PreservesColimitsOfShape J
      ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n⦌) ⋙ sigmaConst.obj R)
    infer_instance
instance chainComplexFunctor_preservesMonomorphisms :
    ((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).PreservesMonomorphisms where
  preserves f _ := by
    dsimp [_root_.SSet.chainComplexFunctor]
    apply +allowSynthFailures Functor.map_mono
    apply +allowSynthFailures Functor.map_mono
    dsimp [_root_.SSet, SimplicialObject.whiskering, SimplicialObject]
    infer_instance
end DifferentialGeometry.SSet
end
end
section
open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology
noncomputable section
universe u
namespace DifferentialGeometry.Homology
variable (X : TopCat.{u}) (s t : Set X)
def twoSetFamily : Bool → Set X := fun b => if b then s else t
theorem smallSingularSimplices_inter :
    smallSingularSimplices X (fun _ : Unit => s ∩ t) =
      smallSingularSimplices X (fun _ : Unit => s) ⊓
        smallSingularSimplices X (fun _ : Unit => t) := by
  ext n σ
  change (∃ _ : Unit, Set.range (X.toSSetObjEquiv' n σ) ⊆ s ∩ t) ↔
    ((∃ _ : Unit, Set.range (X.toSSetObjEquiv' n σ) ⊆ s) ∧
      (∃ _ : Unit, Set.range (X.toSSetObjEquiv' n σ) ⊆ t))
  simp only [exists_const, Set.subset_inter_iff]
theorem smallSingularSimplices_twoSet :
    smallSingularSimplices X (twoSetFamily X s t) =
      smallSingularSimplices X (fun _ : Unit => s) ⊔
        smallSingularSimplices X (fun _ : Unit => t) := by
  ext n σ
  change (∃ b : Bool, Set.range (X.toSSetObjEquiv' n σ) ⊆ twoSetFamily X s t b) ↔
    ((∃ _ : Unit, Set.range (X.toSSetObjEquiv' n σ) ⊆ s) ∨
      (∃ _ : Unit, Set.range (X.toSSetObjEquiv' n σ) ⊆ t))
  simp only [exists_const, Bool.exists_bool, twoSetFamily, Bool.false_eq_true,
    ite_false, ite_true, or_comm]
def subspaceInclusion {s t : Set X} (h : s ⊆ t) : TopCat.of s ⟶ TopCat.of t :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩
def firstSubspaceToSmall : TopCat.toSSet'.obj (TopCat.of s) ⟶
    (smallSingularSimplices X (twoSetFamily X s t) : SSet) :=
  CategoryTheory.CategoryStruct.comp ((singularSubspaceIso X s).hom) (SSet.Subcomplex.homOfLE (smallSingularSimplices_le X (fun _ : Unit => s) (twoSetFamily X s t) (fun _ => ⟨true, Set.Subset.rfl⟩)))
def secondSubspaceToSmall : TopCat.toSSet'.obj (TopCat.of t) ⟶
    (smallSingularSimplices X (twoSetFamily X s t) : SSet) :=
  CategoryTheory.CategoryStruct.comp ((singularSubspaceIso X t).hom) (SSet.Subcomplex.homOfLE (smallSingularSimplices_le X (fun _ : Unit => t) (twoSetFamily X s t) (fun _ => ⟨false, Set.Subset.rfl⟩)))
theorem subspaceSmallSquare :
    IsPushout (TopCat.toSSet'.map (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left)))
      (TopCat.toSSet'.map (subspaceInclusion X (show s ∩ t ⊆ t from Set.inter_subset_right)))
      (firstSubspaceToSmall X s t) (secondSubspaceToSmall X s t) := by
  let A := smallSingularSimplices X (fun _ : Unit => s)
  let B := smallSingularSimplices X (fun _ : Unit => t)
  have sq : SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  apply sq.isPushout.of_iso'
    (singularSubspaceIso X (s ∩ t) ≪≫ SSet.Subcomplex.eqToIso (smallSingularSimplices_inter X s t))
    (singularSubspaceIso X s) (singularSubspaceIso X t)
    (SSet.Subcomplex.eqToIso (smallSingularSimplices_twoSet X s t))
  all_goals
    ext n σ
    apply Subtype.ext
    rfl
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
theorem subspaceSmallChainSquare :
    IsPushout
      (SSet.chainComplexMap (TopCat.toSSet'.map
        (subspaceInclusion X (show s ∩ t ⊆ s from Set.inter_subset_left))) R)
      (SSet.chainComplexMap (TopCat.toSSet'.map
        (subspaceInclusion X (show s ∩ t ⊆ t from Set.inter_subset_right))) R)
      (SSet.chainComplexMap (firstSubspaceToSmall X s t) R)
      (SSet.chainComplexMap (secondSubspaceToSmall X s t) R) :=
  ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map_isPushout (subspaceSmallSquare X s t)
end DifferentialGeometry.Homology
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
noncomputable section
universe u
namespace DifferentialGeometry.Homology
variable (X : TopCat.{u}) (s t : Set X) {k : Type u} [Ring k] (R : ModuleCat.{u} k)
private def nestedIntersectionHomeomorph : {x : s // (x : X) ∈ t} ≃ₜ (s ∩ t : Set X) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
private theorem relativeSmallSquare :
    IsPushout (relativeInclusion (TopCat.of s) {x : s | (x : X) ∈ t} R)
      (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map
        (relativeSubspaceMap
          (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))
          (show Set.MapsTo Subtype.val {x : s | (x : X) ∈ t} t from fun _ hx => hx)))
      (SSet.chainComplexMap (firstSubspaceToSmall X s t) R)
      (SSet.chainComplexMap (secondSubspaceToSmall X s t) R) := by
  apply (subspaceSmallChainSquare X s t R).of_iso'
    (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).mapIso
      (TopCat.isoOfHomeo (nestedIntersectionHomeomorph X s t)))
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · change CategoryTheory.CategoryStruct.comp (_) (_) = CategoryTheory.CategoryStruct.comp (_) (𝟙 _)
    erw [Category.comp_id]
    change CategoryTheory.CategoryStruct.comp (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map _) (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map _) = _
    erw [← Functor.map_comp]
    rfl
  · change CategoryTheory.CategoryStruct.comp (_) (_) = CategoryTheory.CategoryStruct.comp (_) (𝟙 _)
    erw [Category.comp_id]
    change CategoryTheory.CategoryStruct.comp (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map _) (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map _) = _
    erw [← Functor.map_comp]
    rfl
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
theorem quasiIso_relativeChainMap_of_openCover (hs : IsOpen s) (ht : IsOpen t)
    (hcover : s ∪ t = Set.univ) :
    QuasiIso (relativeChainMap R
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))
      (show Set.MapsTo Subtype.val {x : s | (x : X) ∈ t} t from fun _ hx => hx)) := by
  let i := relativeInclusion (TopCat.of s) {x : s | (x : X) ∈ t} R
  let j := SSet.chainComplexMap (secondSubspaceToSmall X s t) R
  let a := ((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map
    (relativeSubspaceMap
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))
      (show Set.MapsTo Subtype.val {x : s | (x : X) ∈ t} t from fun _ hx => hx))
  let b := SSet.chainComplexMap (firstSubspaceToSmall X s t) R
  have sq : IsPushout i a b j := relativeSmallSquare X s t R
  let q := cokernel.map i j a b sq.w
  have : IsIso q := isIso_cokernel_map_of_isPushout sq
  let I := smallChainMap X (twoSetFamily X s t) R
  have hjI : CategoryTheory.CategoryStruct.comp (j) (I) = relativeInclusion X t R := by
    change CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap _ R) (SSet.chainComplexMap _ R) = _
    erw [← Functor.map_comp]
    rfl
  have hmono : Mono (relativeInclusion X t R) := inferInstance
  have : Mono (CategoryTheory.CategoryStruct.comp (j) (I)) := by
    rw [hjI]
    exact hmono
  have : Mono j := mono_of_mono j I
  have hcov : ∀ x, ∃ b, x ∈ twoSetFamily X s t b := by
    intro x
    have hx : x ∈ s ∪ t := by rw [hcover]; trivial
    rcases hx with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  have hopen : ∀ b, IsOpen (twoSetFamily X s t b) := by
    intro b
    cases b
    · exact ht
    · exact hs
  have hI : QuasiIso I := quasiIso_smallChainMap X (twoSetFamily X s t) R hopen hcov
  have hab : CategoryTheory.CategoryStruct.comp (j) (I) = CategoryTheory.CategoryStruct.comp (𝟙 _) (relativeInclusion X t R) := by simpa using hjI
  let q' := cokernel.map j (relativeInclusion X t R) (𝟙 _) I hab
  have : QuasiIso q' := DifferentialGeometry.HomologicalComplex.quasiIso_cokernel_map
    j (relativeInclusion X t R) (𝟙 _) I hab (quasiIso_of_isIso (𝟙 _)) hI
  have heq : relativeChainMap R
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))
      (show Set.MapsTo Subtype.val {x : s | (x : X) ∈ t} t from fun _ hx => hx) = CategoryTheory.CategoryStruct.comp (q) (q') := by
    apply (cancel_epi (cokernel.π i)).mp
    change CategoryTheory.CategoryStruct.comp (relativeProjection (TopCat.of s) {x : s | (x : X) ∈ t} R) (_) = _
    rw [relativeProjection_chainMap]
    change _ = CategoryTheory.CategoryStruct.comp (cokernel.π i) (CategoryTheory.CategoryStruct.comp (cokernel.map i j a b sq.w) (cokernel.map j (relativeInclusion X t R) (𝟙 _) I hab))
    erw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc]
    change _ = CategoryTheory.CategoryStruct.comp (b) (CategoryTheory.CategoryStruct.comp (I) (_))
    have hbI : CategoryTheory.CategoryStruct.comp (b) (I) = relativeInclusion X s R := by
      change CategoryTheory.CategoryStruct.comp (SSet.chainComplexMap _ R) (SSet.chainComplexMap _ R) = _
      rw [← Functor.map_comp]
      rfl
    erw [← Category.assoc, hbI]
    rfl
  rw [heq]
  exact quasiIso_comp q q'
end DifferentialGeometry.Homology
end
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def IsHPolytope (C : Set E) : Prop :=
  IsCompact C ∧ ∃ (ι : Type) (_ : Finite ι) (l : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ),
    C = {x | ∀ i, l i x ≤ c i}
namespace IsHPolytope
variable {C D : Set E}
theorem isClosed (hC : IsHPolytope C) : IsClosed C := hC.1.isClosed
theorem inter_preimage [FiniteDimensional ℝ E] (hC : IsHPolytope C) {D : Set F}
    (hD : IsHPolytope D) (A : E →ᵃ[ℝ] F) : IsHPolytope (C ∩ A ⁻¹' D) := by
  obtain ⟨hCc, ι, hι, l, c, rfl⟩ := hC
  obtain ⟨hDc, κ, hκ, m, d, rfl⟩ := hD
  have := hι
  have := hκ
  have hA : ∀ y, A y = A.linear y + A 0 := fun y => by simpa using A.map_vadd 0 y
  refine ⟨hCc.inter_right (hDc.isClosed.preimage A.continuous_of_finiteDimensional),
    ι ⊕ κ, inferInstance, Sum.elim l fun j => (m j).comp A.linear,
    Sum.elim c fun j => d j - m j (A 0), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    LinearMap.comp_apply]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  rw [hA x, map_add]
  constructor <;> intro h <;> linarith
end IsHPolytope
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace IsPolyhedron
variable {P Q : Set E}
end IsPolyhedron
theorem mem_convexHull_image_affineBasis_iff {ι : Type*} [Finite ι] (b : AffineBasis ι ℝ E)
    (S : Finset ι) {x : E} :
    x ∈ convexHull ℝ (b '' (S : Set ι)) ↔
      (∀ i, 0 ≤ b.coord i x) ∧ ∀ i, i ∉ S → b.coord i x = 0 := by
  classical
  cases nonempty_fintype ι
  constructor
  · intro hx
    rw [← Finset.coe_image, Finset.mem_convexHull] at hx
    obtain ⟨w, hw₀, hw₁, rfl⟩ := hx
    have hinj : Function.Injective b := b.ind.injective
    have hsum : ∑ i ∈ S, (w ∘ b) i = 1 := by
      rw [← hw₁, Finset.sum_image fun x _ y _ h => hinj h]
      rfl
    have hcm : (S.image b).centerMass w id = S.affineCombination ℝ b (w ∘ b) := by
      rw [Finset.centerMass_eq_of_sum_1 (S.image b) id hw₁,
        Finset.affineCombination_eq_linear_combination _ _ _ hsum,
        Finset.sum_image fun x _ y _ h => hinj h]
      rfl
    rw [hcm]
    refine ⟨fun i => ?_, fun i hi => b.coord_apply_combination_of_notMem hi hsum⟩
    by_cases hi : i ∈ S
    · rw [b.coord_apply_combination_of_mem hi hsum]
      exact hw₀ _ (Finset.mem_image_of_mem b hi)
    · rw [b.coord_apply_combination_of_notMem hi hsum]
  · rintro ⟨h0, hS⟩
    have hsum : ∑ i ∈ S, b.coord i x = 1 := by
      rw [← b.sum_coord_apply_eq_one x]
      exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hS i hi
    have hind : (S : Set ι).indicator (fun i => b.coord i x) = fun i => b.coord i x := by
      funext i
      by_cases hi : i ∈ S
      · rw [indicator_of_mem (Finset.mem_coe.mpr hi)]
      · rw [indicator_of_notMem (fun h => hi (Finset.mem_coe.mp h)), hS i hi]
    have hx : S.affineCombination ℝ b (fun i => b.coord i x) = x := by
      rw [Finset.affineCombination_indicator_subset _ _ (Finset.subset_univ S), hind,
        b.affineCombination_coord_eq_self]
    have hmem : S.centerMass (fun i => b.coord i x) b ∈ convexHull ℝ (b '' (S : Set ι)) :=
      Finset.centerMass_mem_convexHull S (fun i _ => h0 i) (by rw [hsum]; exact one_pos)
        fun i hi => mem_image_of_mem b (Finset.mem_coe.mpr hi)
    rw [Finset.centerMass_eq_of_sum_1 S b hsum] at hmem
    rw [← hx, Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    exact hmem
theorem isHPolytope_convexHull_of_affineIndependent [FiniteDimensional ℝ E] (s : Finset E)
    (hs : AffineIndependent ℝ ((↑) : s → E)) : IsHPolytope (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨t, hst, hti, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  have htf : t.Finite := (finiteDimensional_iff_setFinite ℝ hti).mp inferInstance
  have : Finite t := htf.to_subtype
  let : Fintype t := Fintype.ofFinite t
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  let b : AffineBasis t ℝ E := ⟨((↑) : t → E), hti, by rw [Subtype.range_coe]; exact htop⟩
  let S : Finset t := Finset.univ.filter fun i : t => (i : E) ∈ s
  have hmemS : ∀ i : t, i ∈ S ↔ (i : E) ∈ s := fun i => by simp [S]
  have himage : b '' (S : Set t) = (s : Set E) := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hmemS i).mp (Finset.mem_coe.mp hi)
    · intro hy
      exact ⟨⟨y, hst hy⟩, Finset.mem_coe.mpr ((hmemS _).mpr hy), rfl⟩
  have hcoord : ∀ (i : t) (y : E), b.coord i y = (b.coord i).linear y + b.coord i 0 :=
    fun i y => by simpa using (b.coord i).map_vadd 0 y
  refine ⟨s.finite_toSet.isCompact_convexHull ℝ, Fin m ⊕ Fin m, inferInstance,
    Sum.elim (fun j => -(b.coord (e.symm j)).linear)
      (fun j => if ((e.symm j : t) : E) ∈ s then 0 else (b.coord (e.symm j)).linear),
    Sum.elim (fun j => b.coord (e.symm j) 0)
      (fun j => if ((e.symm j : t) : E) ∈ s then 0 else -(b.coord (e.symm j) 0)), ?_⟩
  ext x
  rw [← himage, mem_convexHull_image_affineBasis_iff]
  simp only [mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply]
  constructor
  · rintro ⟨h0, hS⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have := h0 (e.symm j)
      rw [hcoord] at this
      linarith
    · by_cases hj : ((e.symm j : t) : E) ∈ s
      · rw [ite_eq_left hj, ite_eq_left hj]
        simp
      · have := hS (e.symm j) (fun h => hj ((hmemS _).mp h))
        rw [hcoord] at this
        rw [ite_eq_right hj, ite_eq_right hj]
        linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · have := h1 (e i)
      rw [Equiv.symm_apply_apply] at this
      rw [hcoord]
      linarith
    · have hi' : (i : E) ∉ s := fun h => hi ((hmemS i).mpr h)
      have h2i := h2 (e i)
      rw [Equiv.symm_apply_apply, ite_eq_right hi', ite_eq_right hi'] at h2i
      have h1i := h1 (e i)
      rw [Equiv.symm_apply_apply] at h1i
      rw [hcoord]
      linarith
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Cells
variable {ι : Type*} (l : ι → E →ᵃ[ℝ] ℝ)
noncomputable def signVec (x : E) : ι → SignType := fun k => SignType.sign (l k x)
def openCell (σ : ι → SignType) : Set E := {y | signVec l y = σ}
variable [FiniteDimensional ℝ E]
end Cells
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem mem_convexHull_iff_exists_weights {s : Finset E} {x : E} :
    x ∈ convexHull ℝ (s : Set E) ↔
      ∃ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x := by
  rw [Finset.mem_convexHull]
  refine exists_congr fun w => and_congr_right fun _ => and_congr_right fun hw => ?_
  rw [Finset.centerMass_eq_of_sum_1 s id hw]
  exact Iff.rfl
theorem eq_on_of_sum_smul_eq {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    {w w' : E → ℝ} (hw : ∑ v ∈ s, w v = 1) (hw' : ∑ v ∈ s, w' v = 1)
    (h : ∑ v ∈ s, w v • v = ∑ v ∈ s, w' v • v) : ∀ v ∈ s, w v = w' v := by
  have hw₁ : ∑ i : s, w i = 1 := by
    rw [Finset.sum_coe_sort s w]
    exact hw
  have hw₂ : ∑ i : s, w' i = 1 := by
    rw [Finset.sum_coe_sort s w']
    exact hw'
  have key := (hs.affineCombination_eq_iff_eq (s := Finset.univ) hw₁ hw₂).mp ?_
  · intro v hv
    exact key ⟨v, hv⟩ (Finset.mem_univ _)
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
      Finset.affineCombination_eq_linear_combination _ _ _ hw₂]
    change ∑ i : s, w i • (i : E) = ∑ i : s, w' i • (i : E)
    rw [Finset.sum_coe_sort s (fun v => w v • v), Finset.sum_coe_sort s (fun v => w' v • v)]
    exact h
def openSimplex (s : Finset E) : Set E :=
  {x | ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x}
theorem exists_openSimplex_of_mem_convexHull {s : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) : ∃ t ⊆ s, t.Nonempty ∧ x ∈ openSimplex t := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := mem_convexHull_iff_exists_weights.mp hx
  refine ⟨s.filter fun v => 0 < w v, Finset.filter_subset _ _, ?_, w,
    fun v hv => (Finset.mem_filter.mp hv).2, ?_, ?_⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have h0 : ∑ v ∈ s, w v = 0 :=
      Finset.sum_eq_zero fun v hv => le_antisymm (not_lt.mp (hne hv)) (hw₀ v hv)
    linarith
  · rw [← hw₁]
    exact Finset.sum_filter_of_ne fun v hv hne => lt_of_le_of_ne (hw₀ v hv) (Ne.symm hne)
  · rw [← hwx]
    refine Finset.sum_filter_of_ne fun v hv hne => lt_of_le_of_ne (hw₀ v hv) fun h => hne ?_
    rw [← h, zero_smul]
theorem exists_face_mem_openSimplex (K : Geometry.SimplicialComplex ℝ E) {x : E}
    (hx : x ∈ K.space) : ∃ t ∈ K.faces, x ∈ openSimplex t := by
  obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp hx
  obtain ⟨t, hts, htne, hxt⟩ := exists_openSimplex_of_mem_convexHull hxs
  exact ⟨t, K.down_closed hs hts htne, hxt⟩
open Classical in
noncomputable def weights (s : Finset E) (x : E) : E → ℝ :=
  if h : x ∈ convexHull ℝ (s : Set E) then
    Classical.choose (mem_convexHull_iff_exists_weights.mp h)
  else 0
theorem weights_spec {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    (∀ v ∈ s, 0 ≤ weights s x v) ∧ ∑ v ∈ s, weights s x v = 1 ∧
      ∑ v ∈ s, weights s x v • v = x := by
  rw [weights, dite_eq_left hx]
  exact Classical.choose_spec (mem_convexHull_iff_exists_weights.mp hx)
theorem weights_nonneg {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) {v : E}
    (hv : v ∈ s) : 0 ≤ weights s x v :=
  (weights_spec hx).1 v hv
theorem sum_weights {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∑ v ∈ s, weights s x v = 1 :=
  (weights_spec hx).2.1
theorem sum_weights_smul {s : Finset E} {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∑ v ∈ s, weights s x v • v = x :=
  (weights_spec hx).2.2
theorem weights_eq {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) {w : E → ℝ} (hw : ∑ v ∈ s, w v = 1)
    (hwx : ∑ v ∈ s, w v • v = x) : ∀ v ∈ s, weights s x v = w v :=
  eq_on_of_sum_smul_eq hs (sum_weights hx) hw ((sum_weights_smul hx).trans hwx.symm)
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Finset
namespace DifferentialGeometry.Topology.SimplicialComplex
variable {ι : Type*}
noncomputable section
variable (K : PreAbstractSimplicialComplex ι) [Finite K.faces]
def facesOfCard (n : ℕ) : Finset (Finset ι) :=
  (Set.toFinite K.faces).toFinset.filter (fun s => s.card = n)
@[simp]
theorem mem_facesOfCard {n : ℕ} {s : Finset ι} :
    s ∈ facesOfCard K n ↔ s ∈ K ∧ s.card = n := by
  classical
  change s ∈ (Set.toFinite K.faces).toFinset.filter (fun s => s.card = n) ↔
    s ∈ K.faces ∧ s.card = n
  simp
@[simp]
theorem facesOfCard_zero : facesOfCard K 0 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hs, hcard⟩ := (mem_facesOfCard K).mp hs
  exact (K.isRelLowerSet_faces hs).1.ne_empty (card_eq_zero.mp hcard)
end
end DifferentialGeometry.Topology.SimplicialComplex
end
section
noncomputable section
namespace DifferentialGeometry.Topology.SimplicialComplex
variable {ι : Type*} (K : PreAbstractSimplicialComplex ι) (s : Finset ι)
def faceCostar : PreAbstractSimplicialComplex ι where
  faces := {t | t ∈ K ∧ ¬s ⊆ t}
  isRelLowerSet_faces := by
    intro t ht
    exact ⟨(K.isRelLowerSet_faces ht.1).1, fun u hut hu ↦
      ⟨(K.isRelLowerSet_faces ht.1).2 hut hu, fun hsu ↦ ht.2 (hsu.trans hut)⟩⟩
theorem faceCostar_le : faceCostar K s ≤ K := fun _ h ↦ h.1
instance finite_faceCostar_faces [Finite K.faces] : Finite (faceCostar K s).faces :=
  Finite.of_injective (fun t : (faceCostar K s).faces ↦ (⟨t.val, t.prop.1⟩ : K.faces))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun t : K.faces ↦ t.val) h))
theorem card_faceCostar_lt [Finite K.faces] (hs : s ∈ K) :
    Nat.card (faceCostar K s).faces < Nat.card K.faces := by
  let := Fintype.ofFinite K.faces
  let := Fintype.ofFinite (faceCostar K s).faces
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective
    (fun t : (faceCostar K s).faces ↦ (⟨t.val, t.prop.1⟩ : K.faces))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun t : K.faces ↦ t.val) h))
  intro h
  obtain ⟨t, ht⟩ := h ⟨s, hs⟩
  have he : t.val = s := congrArg Subtype.val ht
  apply t.prop.2
  rw [he]
section Geometry
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  (K : Geometry.SimplicialComplex 𝕜 E) (s : Finset E)
def geometricFaceCostar : Geometry.SimplicialComplex 𝕜 E where
  toPreAbstractSimplicialComplex := faceCostar K.toPreAbstractSimplicialComplex s
  indep ht := K.indep ht.1
  inter_subset_convexHull ht hu := K.inter_subset_convexHull ht.1 hu.1
theorem geometricFaceCostar_le : geometricFaceCostar K s ≤ K := fun _ h ↦ h.1
instance finite_geometricFaceCostar_faces [Finite K.faces] : Finite (geometricFaceCostar K s).faces :=
  finite_faceCostar_faces K.toPreAbstractSimplicialComplex s
end Geometry
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
noncomputable section
namespace DifferentialGeometry.Topology.SimplicialComplex
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [DecidableEq E] (K : Geometry.SimplicialComplex 𝕜 E) (s : Finset E)
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : Geometry.SimplicialComplex ℝ E)
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
namespace IsSubdivision
variable {K K' K'' : Geometry.SimplicialComplex ℝ E}
end IsSubdivision
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

section Derived
variable (K : Geometry.SimplicialComplex ℝ E) {c : Finset E → E}
  (hc : ∀ s ∈ K.faces, c s ∈ openSimplex s)
include hc
end Derived
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
section SignSupport
variable {ι : Type*} [Fintype ι]
end SignSupport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} (l : ι → E →ᵃ[ℝ] ℝ) (P : Set E)
def cellsOf : Set (ι → SignType) := {σ | ∃ x ∈ P, signVec l x = σ}
namespace IsCellFlag
variable {l P} {d : Finset (ι → SignType)}
end IsCellFlag
section
variable [FiniteDimensional ℝ E]
end
structure CellCenters where
  point : (ι → SignType) → E
  point_mem : ∀ σ ∈ cellsOf l P, point σ ∈ P ∧ point σ ∈ openCell l σ
namespace CellCenters
variable {l P} (c : CellCenters l P)
variable (l P)
section FiniteIota
variable [Finite ι]
variable [DecidableEq E]
variable [FiniteDimensional ℝ E]
section FintypeIota
variable [Fintype ι]
end FintypeIota
end FiniteIota
end CellCenters
section FiniteIota
variable [Finite ι]
variable [DecidableEq E]
variable [FiniteDimensional ℝ E]
section FintypeIota
variable [Fintype ι]
end FintypeIota
end FiniteIota
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology Filter
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
def IsPiecewiseAffineWithinAt (f : E → F) (s : Set E) (x : E) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (C : ι → Set E) (A : ι → E →ᵃ[ℝ] F),
    (∀ i, IsHPolytope (C i) ∧ C i ⊆ s ∧ EqOn f (A i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x
def IsPiecewiseAffineOn (f : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, IsPiecewiseAffineWithinAt f s x
namespace IsPiecewiseAffineWithinAt
variable {f : E → F} {s t : Set E} {x : E}
theorem congr (hf : IsPiecewiseAffineWithinAt f s x) {g : E → F} (hfg : EqOn g f s) :
    IsPiecewiseAffineWithinAt g s x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  exact ⟨ι, hι, C, A, fun i => ⟨(hC i).1, (hC i).2.1,
    fun y hy => (hfg ((hC i).2.1 hy)).trans ((hC i).2.2 hy)⟩, hCx⟩
theorem continuousWithinAt [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineWithinAt f s x) :
    ContinuousWithinAt f s x := by
  obtain ⟨ι, hι, C, A, hC, hCx⟩ := hf
  have := hι
  have hsub : (⋃ i, C i) ⊆ s := iUnion_subset fun i => (hC i).2.1
  have heq : 𝓝[s] x = 𝓝[⋃ i, C i] x := by
    rw [← nhdsWithin_inter_of_mem' hCx, inter_eq_right.mpr hsub]
  have hi : ∀ i, ContinuousWithinAt f (C i) x := by
    intro i
    by_cases hxi : x ∈ C i
    · exact ((A i).continuous_of_finiteDimensional.continuousWithinAt).congr
        (fun y hy => (hC i).2.2 hy) ((hC i).2.2 hxi)
    · exact continuousWithinAt_of_notMem_closure (by rwa [(hC i).1.isClosed.closure_eq])
  change Tendsto f (𝓝[s] x) (𝓝 (f x))
  rw [heq, nhdsWithin_iUnion, tendsto_iSup]
  exact hi
end IsPiecewiseAffineWithinAt
namespace IsPiecewiseAffineOn
variable {f : E → F} {u : Set E}
theorem congr {g : E → F} (hf : IsPiecewiseAffineOn f u) (hfg : EqOn g f u) :
    IsPiecewiseAffineOn g u :=
  fun x hx => (hf x hx).congr hfg
theorem continuousOn [FiniteDimensional ℝ E] (hf : IsPiecewiseAffineOn f u) :
    ContinuousOn f u :=
  fun x hx => (hf x hx).continuousWithinAt
end IsPiecewiseAffineOn
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_affineMap_eqOn [FiniteDimensional ℝ E] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (q : E → F) :
    ∃ A : E →ᵃ[ℝ] F, ∀ v ∈ s, A v = q v := by
  classical
  obtain ⟨t, hst, hti, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  have htf : t.Finite := (finiteDimensional_iff_setFinite ℝ hti).mp inferInstance
  have : Finite t := htf.to_subtype
  let : Fintype t := Fintype.ofFinite t
  let b : AffineBasis t ℝ E := ⟨((↑) : t → E), hti, by rw [Subtype.range_coe]; exact htop⟩
  refine ⟨(Finset.univ.affineCombination ℝ fun i : t => q i).comp b.coords, fun v hv => ?_⟩
  have hvb : v = b ⟨v, hst hv⟩ := rfl
  rw [AffineMap.comp_apply]
  conv_lhs => rw [hvb]
  refine Finset.affineCombination_of_eq_one_of_eq_zero _ _ _
    (Finset.mem_univ (⟨v, hst hv⟩ : t)) ?_ ?_
  · rw [b.coords_apply, b.coord_apply_eq]
  · intro j _ hj
    rw [b.coords_apply, b.coord_apply_ne hj]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable (n : ℕ)
variable {n}
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
open scoped Manifold
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def IsPLHomeomorphOn (f : E → F) (P : Set E) (Q : Set F) : Prop :=
  BijOn f P Q ∧ IsPiecewiseAffineOn f P ∧ IsPiecewiseAffineOn (Function.invFunOn f P) Q
theorem isHPolytope_stdSimplex (ι : Type) [Fintype ι] : IsHPolytope (Convexity.StdSimplex.coordinateSet ℝ ι) := by
  refine ⟨Convexity.StdSimplex.isCompact_coordinateSet ℝ ι, ι ⊕ Bool, inferInstance,
    Sum.elim (fun i => -(LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ))
      (fun b => if b then ∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)
        else -∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)),
    Sum.elim (fun _ => 0) (fun b => if b then 1 else -1), ?_⟩
  ext x
  simp only [Convexity.StdSimplex.coordinateSet, mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    LinearMap.neg_apply, LinearMap.proj_apply, Bool.forall_bool, Bool.false_eq_true, ite_false,
    ite_true, LinearMap.sum_apply, neg_le_neg_iff]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨fun i => by linarith [h0 i], h1.ge, h1.le⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨fun i => by linarith [h0 i], le_antisymm h2 h1⟩
def stdSimplexBoundary (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)) ∧ ∃ i, x i = 0}
def IsPLSphere (n : ℕ) (P : Set E) : Prop :=
  ∃ f : (Fin (n + 2) → ℝ) → E, IsPLHomeomorphOn f (stdSimplexBoundary (n + 1)) P
universe u
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
open Classical in
noncomputable def carrierFace (K : Geometry.SimplicialComplex ℝ E) (x : E) : Finset E :=
  if h : x ∈ K.space then Classical.choose (exists_face_mem_openSimplex K h) else ∅
theorem weights_eq_of_subset [DecidableEq E] {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hts : t ⊆ s) {x : E}
    (hxt : x ∈ convexHull ℝ (t : Set E)) :
    ∀ v ∈ s, weights s x v = if v ∈ t then weights t x v else 0 := by
  have hxs : x ∈ convexHull ℝ (s : Set E) := convexHull_mono (Finset.coe_subset.mpr hts) hxt
  refine weights_eq hs hxs ?_ ?_
  · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]
    exact sum_weights hxt
  · simp_rw [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]
    exact sum_weights_smul hxt
theorem weights_eq_zero_of_subset_of_notMem {s t : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hts : t ⊆ s) {x : E}
    (hxt : x ∈ convexHull ℝ (t : Set E)) {v : E} (hvs : v ∈ s) (hvt : v ∉ t) :
    weights s x v = 0 := by
  classical
  rw [weights_eq_of_subset hs hts hxt v hvs, ite_eq_right hvt]
noncomputable def simplicialMap (K : Geometry.SimplicialComplex ℝ E) (φ : E → F) (x : E) : F :=
  ∑ v ∈ carrierFace K x, weights (carrierFace K x) x v • φ v
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
section Image
variable [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E) (φ : E → F)
variable (hind : ∀ σ ∈ K.faces, AffineIndependent ℝ ((↑) : {u // u ∈ σ.image φ} → F))
  (hinj : InjOn (simplicialMap K φ) K.space)
end Image
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Link
variable [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) {p : E}
end Link
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem isPiecewiseAffineOn_of_forall_isHPolytope {ι : Type*} [Finite ι] (C : ι → Set E)
    (hC : ∀ i, IsHPolytope (C i)) {f : E → F}
    (hf : ∀ i, ∃ A : E →ᵃ[ℝ] F, EqOn f A (C i)) : IsPiecewiseAffineOn f (⋃ i, C i) := by
  intro x _
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  choose A hA using hf
  refine ⟨Fin n, inferInstance, fun j => C (e.symm j), fun j => A (e.symm j),
    fun j => ⟨hC _, subset_iUnion C _, hA _⟩, ?_⟩
  rw [e.symm.surjective.iUnion_comp C]
  exact self_mem_nhdsWithin
namespace IsPLHomeomorphOn
variable {f : E → F} {g : F → G} {P : Set E} {Q : Set F} {R : Set G}
theorem bijOn (h : IsPLHomeomorphOn f P Q) : BijOn f P Q := h.1
theorem isPiecewiseAffineOn (h : IsPLHomeomorphOn f P Q) : IsPiecewiseAffineOn f P := h.2.1
theorem isPiecewiseAffineOn_invFunOn (h : IsPLHomeomorphOn f P Q) :
    IsPiecewiseAffineOn (Function.invFunOn f P) Q := h.2.2
end IsPLHomeomorphOn
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
universe u
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Combo
variable [DecidableEq E]
end Combo
section ConeComplex
variable [DecidableEq E] (p : E) (L : Geometry.SimplicialComplex ℝ E)
variable {p L}
end ConeComplex
section Star
variable [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) {p : E}
end Star
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
theorem sum_reindex_of_equiv {α M : Type*} [AddCommMonoid M] {s : Finset α} {n : ℕ}
    (e : Fin n ≃ s) (F : α → M) : ∑ v ∈ s, F v = ∑ i, F (e i) := by
  rw [← Finset.sum_coe_sort s F]
  exact (Fintype.sum_equiv e (fun i => F (e i)) (fun v => F v) fun _ => rfl).symm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem convexHull_inter_subset_of_affineIndependent {T τ₁ τ₂ : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) (h₁ : τ₁ ⊆ T) (h₂ : τ₂ ⊆ T) :
    convexHull ℝ (τ₁ : Set E) ∩ convexHull ℝ (τ₂ : Set E) ⊆
      convexHull ℝ ((τ₁ : Set E) ∩ (τ₂ : Set E)) := by
  classical
  rintro x ⟨hx₁, hx₂⟩
  have hxT : x ∈ convexHull ℝ (T : Set E) := convexHull_mono (Finset.coe_subset.mpr h₁) hx₁
  have hzero : ∀ v ∈ T, v ∉ τ₁ ∩ τ₂ → weights T x v = 0 := by
    intro v hv hvν
    rw [Finset.mem_inter, not_and_or] at hvν
    rcases hvν with h | h
    · exact weights_eq_zero_of_subset_of_notMem hT h₁ hx₁ hv h
    · exact weights_eq_zero_of_subset_of_notMem hT h₂ hx₂ hv h
  rw [← Finset.coe_inter]
  refine mem_convexHull_iff_exists_weights.mpr ⟨weights T x,
    fun v hv => weights_nonneg hxT (h₁ (Finset.mem_of_mem_inter_left hv)), ?_, ?_⟩
  · exact (Finset.sum_subset (Finset.inter_subset_left.trans h₁) hzero).trans (sum_weights hxT)
  · refine (Finset.sum_subset (Finset.inter_subset_left.trans h₁) fun v hv hvν => ?_).trans
      (sum_weights_smul hxT)
    rw [hzero v hv hvν, zero_smul]
theorem affineIndependent_of_subset {T τ : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    (hτ : τ ⊆ T) : AffineIndependent ℝ ((↑) : τ → E) :=
  AffineIndependent.mono (t := (T : Set E)) hT (Finset.coe_subset.mpr hτ)
def simplexBoundaryFaces (T : Finset E) : Set (Finset E) := {τ | τ ⊆ T ∧ τ.Nonempty ∧ τ ≠ T}
def simplexBoundary (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) :
    Geometry.SimplicialComplex ℝ E where
  faces := simplexBoundaryFaces T
  isRelLowerSet_faces := by
    rintro τ ⟨hτT, hne, hτ⟩
    exact ⟨hne, fun u huτ hu =>
      ⟨huτ.trans hτT, hu, fun h => hτ (Finset.Subset.antisymm hτT (h ▸ huτ))⟩⟩
  indep := by
    rintro τ ⟨hτT, -, -⟩
    exact affineIndependent_of_subset hT hτT
  inter_subset_convexHull := by
    rintro τ₁ τ₂ ⟨h₁, -, -⟩ ⟨h₂, -, -⟩
    exact convexHull_inter_subset_of_affineIndependent hT h₁ h₂
theorem simplexBoundary_faces_finite (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) :
    (simplexBoundary T hT).faces.Finite :=
  (Set.toFinite (T.powerset : Set (Finset E))).subset fun _ hτ =>
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr hτ.1)
section Boundary
variable [DecidableEq E]
theorem simplexBoundary_space (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : 2 ≤ T.card) :
    (simplexBoundary T hT).space = ⋃ v ∈ T, convexHull ℝ ((T.erase v : Finset E) : Set E) := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff, mem_iUnion₂]
  constructor
  · rintro ⟨τ, ⟨hτT, -, hτ⟩, hx⟩
    obtain ⟨v, hvT, hvτ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hτT, hτ⟩)
    refine ⟨v, hvT, convexHull_mono (Finset.coe_subset.mpr fun u hu => ?_) hx⟩
    exact Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hu hvτ, hτT hu⟩
  · rintro ⟨v, hv, hx⟩
    refine ⟨T.erase v, ⟨Finset.erase_subset v T, ?_, ?_⟩, hx⟩
    · rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
      omega
    · intro h
      have := Finset.notMem_erase v T
      rw [h] at this
      exact this hv
theorem isPLSphere_biUnion_erase [FiniteDimensional ℝ E] {n : ℕ} (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = n + 2) :
    IsPLSphere n (⋃ v ∈ T, convexHull ℝ ((T.erase v : Finset E) : Set E)) := by
  classical
  let e : Fin (n + 2) ≃ T := (Finset.equivFinOfCardEq hcard).symm
  let q : Fin (n + 2) → E := fun i => (e i : E)
  have hq : ∀ i, q i ∈ T := fun i => (e i).2
  have hqe : ∀ i, e.symm ⟨q i, hq i⟩ = i := fun i => by simp [q]
  have hqinj : Function.Injective q := fun i j h => e.injective (Subtype.ext h)
  let A : (Fin (n + 2) → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ q
  have hA : ∀ x, A x = ∑ i, x i • q i := fun x => by simp [A, Fintype.linearCombination_apply]
  let wx : (Fin (n + 2) → ℝ) → E → ℝ := fun x v => if h : v ∈ T then x (e.symm ⟨v, h⟩) else 0
  have hwx : ∀ x i, wx x (q i) = x i := fun x i => by simp only [wx, dite_eq_left (hq i), hqe]
  have hwx_sum : ∀ x, ∑ v ∈ T, wx x v = ∑ i, x i := fun x => by
    rw [sum_reindex_of_equiv e]
    exact Finset.sum_congr rfl fun i _ => hwx x i
  have hwx_smul : ∀ x, ∑ v ∈ T, wx x v • v = A x := fun x => by
    rw [sum_reindex_of_equiv e, hA]
    exact Finset.sum_congr rfl fun i _ => by rw [hwx x i]
  let g : E → Fin (n + 2) → ℝ := fun y i => weights T y (q i)
  have hg_mem : ∀ y ∈ convexHull ℝ (T : Set E), g y ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) := fun y hy =>
    ⟨fun i => weights_nonneg hy (hq i),
      (sum_reindex_of_equiv e (weights T y)).symm.trans (sum_weights hy)⟩
  have hAg : ∀ y ∈ convexHull ℝ (T : Set E), A (g y) = y := fun y hy => by
    rw [hA]
    exact (sum_reindex_of_equiv e fun v => weights T y v • v).symm.trans (sum_weights_smul hy)
  have hinj : InjOn A (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) := fun x hx x' hx' hxx' => by
    have h := eq_on_of_sum_smul_eq hT ((hwx_sum x).trans hx.2) ((hwx_sum x').trans hx'.2)
      (by rw [hwx_smul x, hwx_smul x', hxx'])
    funext i
    rw [← hwx x i, ← hwx x' i]
    exact h (q i) (hq i)
  set Q := ⋃ v ∈ T, convexHull ℝ ((T.erase v : Finset E) : Set E) with hQ
  have hmaps : MapsTo A (stdSimplexBoundary (n + 1)) Q := by
    rintro x ⟨hx, i, hxi⟩
    refine mem_iUnion₂.mpr ⟨q i, hq i, ?_⟩
    rw [hA, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hxi, zero_smul, zero_add]
    have hsum : ∑ j ∈ Finset.univ.erase i, x j = 1 := by
      rw [← hx.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hxi, zero_add]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ => hx.1 j) hsum fun j hj =>
      subset_convexHull ℝ _ ?_
    exact Finset.mem_coe.mpr
      (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (hqinj h), hq j⟩)
  have hsurj : SurjOn A (stdSimplexBoundary (n + 1)) Q := by
    intro y hy
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp hy
    have hyT : y ∈ convexHull ℝ (T : Set E) :=
      convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v T)) hyv
    refine ⟨g y, ⟨hg_mem y hyT, e.symm ⟨v, hv⟩, ?_⟩, hAg y hyT⟩
    have hqv : q (e.symm ⟨v, hv⟩) = v := by simp [q]
    simp only [g, hqv]
    exact weights_eq_zero_of_subset_of_notMem hT (Finset.erase_subset v T) hyv hv
      (Finset.notMem_erase v T)
  have hbij : BijOn A (stdSimplexBoundary (n + 1)) Q := ⟨hmaps, hinj.mono fun x hx => hx.1, hsurj⟩
  refine ⟨A, hbij, ?_, ?_⟩
  · have hSU : stdSimplexBoundary (n + 1) = ⋃ i : Fin (n + 2), (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)) ∩
        (LinearMap.proj i : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ).toAffineMap ⁻¹'
          convexHull ℝ (({0} : Finset ℝ) : Set ℝ)) := by
      ext x
      simp only [stdSimplexBoundary, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage,
        Finset.coe_singleton, convexHull_singleton, mem_singleton_iff, LinearMap.coe_toAffineMap,
        LinearMap.proj_apply]
      exact ⟨fun ⟨hx, i, hi⟩ => ⟨i, hx, hi⟩, fun ⟨i, hx, hi⟩ => ⟨hx, i, hi⟩⟩
    have hsub : Subsingleton {x // x ∈ ({0} : Finset ℝ)} :=
      ⟨fun a b => Subtype.ext ((Finset.mem_singleton.mp a.2).trans
        (Finset.mem_singleton.mp b.2).symm)⟩
    rw [hSU]
    refine isPiecewiseAffineOn_of_forall_isHPolytope _ (fun i => ?_)
      fun i => ⟨A.toAffineMap, fun _ _ => rfl⟩
    exact (isHPolytope_stdSimplex _).inter_preimage
      (isHPolytope_convexHull_of_affineIndependent _ (affineIndependent_of_subsingleton ℝ _)) _
  · let qv : E → Fin (n + 2) → ℝ := fun v =>
      if h : v ∈ T then Pi.single (e.symm ⟨v, h⟩) (1 : ℝ) else 0
    have hqv : ∀ i, qv (e i) = Pi.single i 1 := fun i => by
      simp only [qv, dite_eq_left (e i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    obtain ⟨B, hB⟩ := exists_affineMap_eqOn hT qv
    have hgB : EqOn g B (convexHull ℝ (T : Set E)) := by
      intro y hy
      have hw := sum_weights hy
      have h1 : ∑ v ∈ T, weights T y v • v = T.affineCombination ℝ id (weights T y) :=
        (Finset.affineCombination_eq_linear_combination T id (weights T y) hw).symm
      have h2 : ∑ v ∈ T, weights T y v • B v = T.affineCombination ℝ (B ∘ id) (weights T y) :=
        (Finset.affineCombination_eq_linear_combination T (B ∘ id) (weights T y) hw).symm
      have hBy : B y = ∑ v ∈ T, weights T y v • B v := by
        conv_lhs => rw [← sum_weights_smul hy]
        rw [h1, h2, Finset.map_affineCombination T id (weights T y) hw B]
      rw [hBy, Finset.sum_congr rfl fun v hv => by rw [hB v hv],
        sum_reindex_of_equiv e fun v => weights T y v • qv v]
      funext j
      simp only [g, q, Finset.sum_apply, Pi.smul_apply, hqv, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hQU : Q = ⋃ v : T, convexHull ℝ ((T.erase v : Finset E) : Set E) := by
      ext y
      rw [hQ, mem_iUnion₂, mem_iUnion]
      exact ⟨fun ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, h⟩, fun ⟨v, h⟩ => ⟨v, v.2, h⟩⟩
    have hpl : IsPiecewiseAffineOn B (⋃ v : T, convexHull ℝ ((T.erase v : Finset E) : Set E)) :=
      isPiecewiseAffineOn_of_forall_isHPolytope _
        (fun v => isHPolytope_convexHull_of_affineIndependent _
          (affineIndependent_of_subset hT (Finset.erase_subset _ T)))
        fun v => ⟨B, fun _ _ => rfl⟩
    rw [← hQU] at hpl
    refine hpl.congr fun y hy => ?_
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp hy
    have hyT : y ∈ convexHull ℝ (T : Set E) :=
      convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v T)) hyv
    rw [← hgB hyT]
    exact hinj (hbij.surjOn.mapsTo_invFunOn hy).1 (hg_mem y hyT)
      ((hbij.invOn_invFunOn.2 hy).trans (hAg y hyT).symm)
end Boundary
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Insert
variable [DecidableEq E]
end Insert
section ConeSubdivision
variable [DecidableEq E]
end ConeSubdivision
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
section Embedding
variable (K : Geometry.SimplicialComplex ℝ E) (Θ : E → G) (π : G →ᵃ[ℝ] E)
  (hπΘ : ∀ s ∈ K.faces, ∀ v ∈ s, π (Θ v) = v)
include hπΘ
variable [DecidableEq G]
end Embedding
section GlueData
variable (K₁ : Geometry.SimplicialComplex ℝ E) (K₂ : Geometry.SimplicialComplex ℝ F)
  (A₁ : Geometry.SimplicialComplex ℝ E) (A₂ : Geometry.SimplicialComplex ℝ F)
  (ψ : E → F) (ψ' : F → E)



variable [DecidableEq E] [DecidableEq F]
variable {A₁ A₂ ψ ψ'}
end GlueData
section GlueMap
universe u
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [DecidableEq E] [DecidableEq F]
variable (K₁ : Geometry.SimplicialComplex ℝ E) (A₁ : Geometry.SimplicialComplex ℝ E) (ψ : E → F)
  (g₁ : E → X) (g₂ : F → X)
variable {K₁ A₁ ψ g₁ g₂}
end GlueMap
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
noncomputable section
namespace DifferentialGeometry.Topology.SimplicialComplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
section Inverse
variable [DecidableEq E] [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E) (φ : E → F)
  (hind : ∀ σ ∈ K.faces, AffineIndependent ℝ ((↑) : {u // u ∈ σ.image φ} → F))
  (hinj : InjOn (simplicialMap K φ) K.space)
end Inverse
section Transport
variable [DecidableEq E] [DecidableEq F] {A : Geometry.SimplicialComplex ℝ E}
  {B : Geometry.SimplicialComplex ℝ F} {φ : E → F} {φ' : F → E}
end Transport
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
section ConeMap
variable [DecidableEq E]
end ConeMap
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Facets
variable [DecidableEq E]
end Facets
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Std
variable (n : ℕ)
noncomputable def stdVertices : Finset (Fin (n + 2) → ℝ) :=
  Finset.univ.image fun i : Fin (n + 2) => (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ)
theorem stdVertex_injective :
    Function.Injective fun i : Fin (n + 2) => (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ) := by
  intro i j h
  by_contra hij
  have h1 : (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ) i = (Pi.single j (1 : ℝ) : Fin (n + 2) → ℝ) i :=
    congrFun h i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
  exact one_ne_zero h1
theorem coe_stdVertices :
    ((stdVertices n : Finset (Fin (n + 2) → ℝ)) : Set (Fin (n + 2) → ℝ)) =
      Set.range fun i : Fin (n + 2) => (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ) := by
  rw [stdVertices, Finset.coe_image, Finset.coe_univ, Set.image_univ]
theorem stdVertices_affineIndependent :
    AffineIndependent ℝ ((↑) : stdVertices n → (Fin (n + 2) → ℝ)) := by
  have hlin : LinearIndependent ℝ fun i : Fin (n + 2) => (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ) :=
      by
    have h := (Pi.basisFun ℝ (Fin (n + 2))).linearIndependent
    have heq : (⇑(Pi.basisFun ℝ (Fin (n + 2))) : Fin (n + 2) → Fin (n + 2) → ℝ) =
        fun i => Pi.single i 1 := funext fun i => by simp
    rwa [heq] at h
  have h := hlin.affineIndependent.range
  rwa [← coe_stdVertices] at h
theorem card_stdVertices : (stdVertices n).card = n + 2 := by
  rw [stdVertices, Finset.card_image_of_injective _ (stdVertex_injective n), Finset.card_univ,
    Fintype.card_fin]
theorem two_le_card_stdVertices : 2 ≤ (stdVertices n).card := by
  rw [card_stdVertices]
  omega
theorem isPLSphere_simplexBoundary_std :
    IsPLSphere n (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).space := by
  rw [simplexBoundary_space _ _ (two_le_card_stdVertices n)]
  exact isPLSphere_biUnion_erase _ (stdVertices_affineIndependent n) (card_stdVertices n)
end Std
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
noncomputable section
open CategoryTheory Simplicial Opposite
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {ι : Type u} [LinearOrder ι] (K : PreAbstractSimplicialComplex ι)
def orderedNerveSubcomplex : (nerve ι).Subcomplex where
  obj n := {x | Finset.univ.image x.obj ∈ K}
  map {m n} f x hx := by
    apply (K.isRelLowerSet_faces hx).2
    · intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨f.unop.toOrderHom i, Finset.mem_univ _, rfl⟩
    · exact Finset.image_nonempty.mpr Finset.univ_nonempty
def orderedSimplicialSet : SSet.{u} := orderedNerveSubcomplex K
theorem orderedSimplicialSet_mem_nonDegenerate_iff {n : ℕ}
    (x : (orderedSimplicialSet K) _⦋n⦌) :
    x ∈ (orderedSimplicialSet K).nonDegenerate n ↔ StrictMono x.val.obj := by
  exact ((orderedNerveSubcomplex K).mem_nonDegenerate_iff x).trans
    (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono x.val)
theorem card_vertices_nondegenerate {n : ℕ}
    (x : (orderedSimplicialSet K).nonDegenerate n) :
    (Finset.univ.image x.val.val.obj).card = n + 1 := by
  rw [Finset.card_image_of_injective _
    ((orderedSimplicialSet_mem_nonDegenerate_iff K x.val).mp x.prop).injective]
  exact Fintype.card_fin _
def orderedSimplexOfFace {n : ℕ} (s : Finset ι) (hs : s ∈ K) (hn : s.card = n + 1) :
    (orderedSimplicialSet K).nonDegenerate n := by
  let x : ComposableArrows ι n := (s.orderEmbOfFin hn).monotone.functor
  have hx : Finset.univ.image x.obj ∈ K := by
    change Finset.univ.image (s.orderEmbOfFin hn) ∈ K
    rw [Finset.image_orderEmbOfFin_univ]
    exact hs
  refine ⟨⟨x, hx⟩, (orderedSimplicialSet_mem_nonDegenerate_iff K _).mpr ?_⟩
  exact (s.orderEmbOfFin hn).strictMono
@[simp]
theorem vertices_orderedSimplexOfFace {n : ℕ} (s : Finset ι) (hs : s ∈ K)
    (hn : s.card = n + 1) :
    Finset.univ.image (orderedSimplexOfFace K s hs hn).val.val.obj = s :=
  Finset.image_orderEmbOfFin_univ s hn
def orderedNondegenerateFaceEquiv (n : ℕ) :
    (orderedSimplicialSet K).nonDegenerate n ≃ {s : Finset ι // s ∈ K ∧ s.card = n + 1} where
  toFun x := ⟨Finset.univ.image x.val.val.obj, x.val.prop, card_vertices_nondegenerate K x⟩
  invFun s := orderedSimplexOfFace K s.val s.prop.1 s.prop.2
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply nerve.ext_of_isThin
    exact (Finset.orderEmbOfFin_unique (card_vertices_nondegenerate K x)
      (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      ((orderedSimplicialSet_mem_nonDegenerate_iff K x.val).mp x.prop)).symm
  right_inv s := Subtype.ext (vertices_orderedSimplexOfFace K s.val s.prop.1 s.prop.2)
theorem orderedSimplicialSet_hasDimensionLT (d : ℕ) (hd : ∀ s ∈ K, s.card ≤ d) :
    (orderedSimplicialSet K).HasDimensionLT d where
  degenerate_eq_top n hn := by
    ext x
    simp only [SSet.mem_degenerate_iff_notMem_nonDegenerate, Set.top_eq_univ,
      Set.mem_univ, iff_true]
    intro hx
    have hc := card_vertices_nondegenerate K ⟨x, hx⟩
    change (Finset.univ.image x.val.obj).card = n + 1 at hc
    have hbound := hd _ x.prop
    omega
instance finite_orderedSimplicialSet [Finite K.faces] : (orderedSimplicialSet K).Finite := by
  classical
  let S := (Set.toFinite K.faces).toFinset
  let d := S.sup Finset.card
  have hd : ∀ s ∈ K, s.card ≤ d := by
    intro s hs
    exact Finset.le_sup (f := Finset.card) ((Set.toFinite K.faces).mem_toFinset.mpr hs)
  have : (orderedSimplicialSet K).HasDimensionLT d := orderedSimplicialSet_hasDimensionLT K d hd
  apply SSet.finite_of_hasDimensionLT _ d
  intro n _
  have : Finite {s : Finset ι // s ∈ K ∧ s.card = n + 1} :=
    Finite.of_injective (fun s => (⟨s.val, s.prop.1⟩ : K.faces))
      (fun _ _ h => Subtype.ext (congrArg (fun t : K.faces => t.val) h))
  exact Finite.of_equiv _ (orderedNondegenerateFaceEquiv K n).symm
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
noncomputable section
open CategoryTheory Simplicial
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {ι : Type u} [LinearOrder ι] {K L Q : PreAbstractSimplicialComplex ι}
theorem orderedNerveSubcomplex_mono (h : K ≤ L) : orderedNerveSubcomplex K ≤ orderedNerveSubcomplex L :=
  fun _ _ hx => h hx
def orderedInclusion (h : K ≤ L) : orderedSimplicialSet K ⟶ orderedSimplicialSet L :=
  SSet.Subcomplex.homOfLE (orderedNerveSubcomplex_mono h)
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
universe u
namespace DifferentialGeometry.SSet
variable {X : _root_.SSet.{u}} (s : X.N)
def costar : X.Subcomplex where
  obj m := {x | ¬s.subcomplex ≤ Subfunctor.ofSection x}
  map {m l} f x hx h := hx (h.trans (by
    rw [Subfunctor.ofSection_le_iff]
    exact ⟨f, rfl⟩))
def nondegenerateCellMap : (Δ[s.dim] : _root_.SSet.{u}) ⟶ X :=
  _root_.SSet.yonedaEquiv.symm s.simplex
theorem costar_preimage_cellMap :
    (costar s).preimage (nondegenerateCellMap s) = _root_.SSet.boundary s.dim := by
  ext ⟨⟨m⟩⟩ x
  obtain ⟨f, rfl⟩ := _root_.SSet.stdSimplex.objEquiv.symm.surjective x
  change (¬s.subcomplex ≤ _root_.SSet.Subcomplex.ofSimplex
    (X.map f.op s.simplex)) ↔ ¬Function.Surjective f.toOrderHom
  rw [← SimplexCategory.epi_iff_surjective]
  apply not_congr
  constructor
  · intro h
    rw [_root_.SSet.Subcomplex.ofSimplex_le_iff,
      _root_.SSet.Subcomplex.mem_ofSimplex_obj_iff] at h
    obtain ⟨g, hg⟩ := h
    have hcomp : X.map (CategoryTheory.CategoryStruct.comp (g) (f)).op s.simplex = s.simplex := by
      simpa only [op_comp, CategoryTheory.Functor.map_comp, types_comp_apply] using hg
    have : Mono (CategoryTheory.CategoryStruct.comp (g) (f)) := X.mono_of_nonDegenerate ⟨_, s.nonDegenerate⟩ _ _ hcomp
    have heq := SimplexCategory.eq_id_of_mono (CategoryTheory.CategoryStruct.comp (g) (f))
    have : Epi (CategoryTheory.CategoryStruct.comp (g) (f)) := by rw [heq]; infer_instance
    exact epi_of_epi g f
  · intro hf
    rw [_root_.SSet.Subcomplex.ofSimplex_map_of_epi]
theorem costar_sup_cell_eq_top (hs : IsMax s) :
    costar s ⊔ s.subcomplex = ⊤ := by
  apply top_unique
  rw [← _root_.SSet.N.iSup_subcomplex_eq_top X]
  apply iSup_le
  intro t
  by_cases h : s ≤ t
  · have ht : t = s := le_antisymm (hs h) h
    rw [ht]
    exact le_sup_right
  · exact (show t.subcomplex ≤ costar s from
      (Subfunctor.ofSection_le_iff _ _).mpr h).trans le_sup_left
theorem nondegenerateCellMap_injOn_compl_boundary (m : ℕ) :
    Set.InjOn ((nondegenerateCellMap s).app (op ⦋m⦌))
      ((_root_.SSet.boundary s.dim).obj (op ⦋m⦌))ᶜ := by
  intro x hx y hy h
  obtain ⟨f, rfl⟩ := _root_.SSet.stdSimplex.objEquiv.symm.surjective x
  obtain ⟨g, rfl⟩ := _root_.SSet.stdSimplex.objEquiv.symm.surjective y
  have : Epi f := by
    simpa [_root_.SSet.boundary, SimplexCategory.epi_iff_surjective] using! hx
  have h' : X.map f.op s.simplex = X.map g.op s.simplex := h
  have heq := X.unique_nonDegenerate_map _ f ⟨_, s.nonDegenerate⟩ rfl
    g ⟨_, s.nonDegenerate⟩ h'
  rw [heq]
def costarAttachingMap : (_root_.SSet.boundary s.dim : _root_.SSet.{u}) ⟶ costar s :=
  _root_.SSet.Subcomplex.lift (CategoryTheory.CategoryStruct.comp ((_root_.SSet.boundary s.dim).ι) (nondegenerateCellMap s)) (by
    rw [_root_.SSet.Subcomplex.range_comp, _root_.SSet.Subcomplex.image_le_iff,
      costar_preimage_cellMap]
    simp)
@[simp]
theorem costarAttachingMap_inclusion :
    CategoryTheory.CategoryStruct.comp (costarAttachingMap s) ((costar s).ι) =
      CategoryTheory.CategoryStruct.comp ((_root_.SSet.boundary s.dim).ι) (nondegenerateCellMap s) := rfl
theorem costar_cell_isPullback :
    IsPullback (costarAttachingMap s) (_root_.SSet.boundary s.dim).ι
      (costar s).ι (nondegenerateCellMap s) where
  w := costarAttachingMap_inclusion s
  isLimit' := ⟨evaluationJointlyReflectsLimits _ (fun ⟨⟨m⟩⟩ ↦ by
    apply (isLimitMapConePullbackConeEquiv _ _).2
    apply IsPullback.isLimit
    rw [Types.isPullback_iff]
    refine ⟨rfl, ?_, ?_⟩
    · intro x y h
      exact Subtype.ext h.2
    · intro x y h
      change x.val = (nondegenerateCellMap s).app _ y at h
      have hy : y ∈ (_root_.SSet.boundary s.dim).obj (op ⦋m⦌) := by
        rw [← costar_preimage_cellMap s]
        change (nondegenerateCellMap s).app _ y ∈ (costar s).obj _
        rw [← h]
        exact x.prop
      exact ⟨⟨y, hy⟩, Subtype.ext h.symm, rfl⟩)⟩
theorem costar_cell_isPushout (hs : IsMax s) :
    IsPushout (_root_.SSet.boundary s.dim).ι (costarAttachingMap s)
      (nondegenerateCellMap s) (costar s).ι := by
  apply IsPushout.flip
  refine { w := costarAttachingMap_inclusion s, isColimit' := ⟨?_⟩ }
  apply evaluationJointlyReflectsColimits _
  intro ⟨⟨m⟩⟩
  apply (isColimitMapCoconePushoutCoconeEquiv _ _).2
  apply IsPushout.isColimit
  apply Types.isPushout_of_isPullback_of_mono'
  · exact (costar_cell_isPullback s).map ((evaluation _ _).obj _)
  · have hsup := congrArg (fun A : X.Subcomplex ↦ A.obj (op ⦋m⦌))
      (costar_sup_cell_eq_top s hs)
    have hr : _root_.SSet.Subcomplex.range (nondegenerateCellMap s) = s.subcomplex :=
      by simpa [nondegenerateCellMap] using
        _root_.SSet.Subcomplex.range_eq_ofSimplex (nondegenerateCellMap s)
    have hr' := congrArg (fun A : X.Subcomplex ↦ A.obj (op ⦋m⦌)) hr
    change Set.range (fun x : (costar s).obj (op ⦋m⦌) ↦ x.val) ∪
      Set.range ((nondegenerateCellMap s).app (op ⦋m⦌)) = Set.univ
    rw [Subtype.range_coe_subtype]
    change Set.range ((nondegenerateCellMap s).app (op ⦋m⦌)) = _ at hr'
    rw [hr']
    exact hsup
  · intro x y hx hy h
    apply nondegenerateCellMap_injOn_compl_boundary s m
    · exact fun hx' ↦ hx ⟨⟨x, hx'⟩, rfl⟩
    · exact fun hy' ↦ hy ⟨⟨y, hy'⟩, rfl⟩
    · exact h
def costarNondegenerateEquiv :
    (costar s : _root_.SSet).N ≃ {t : X.N // ¬s ≤ t} where
  toFun t := ⟨_root_.SSet.N.mk t.simplex.val
    (((costar s).mem_nonDegenerate_iff t.simplex).mp t.nonDegenerate), t.simplex.prop⟩
  invFun t := _root_.SSet.N.mk ⟨t.val.simplex, t.prop⟩
    (((costar s).mem_nonDegenerate_iff ⟨t.val.simplex, t.prop⟩).mpr t.val.nonDegenerate)
  left_inv t := by cases t; rfl
  right_inv t := by rcases t with ⟨t, ht⟩; cases t; rfl
theorem card_costar_nondegenerate_lt [X.Finite] :
    Nat.card (costar s : _root_.SSet).N < Nat.card X.N := by
  classical
  let := Fintype.ofFinite X.N
  let := Fintype.ofFinite (costar s : _root_.SSet).N
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective
    (fun t ↦ (costarNondegenerateEquiv s t).val)
    (Subtype.val_injective.comp (costarNondegenerateEquiv s).injective)
  intro h
  obtain ⟨t, ht⟩ := h s
  exact (costarNondegenerateEquiv s t).prop (le_of_eq ht.symm)
end DifferentialGeometry.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {ι : Type u} [LinearOrder ι]
variable (K : PreAbstractSimplicialComplex ι) (s : Finset ι) (hs : s ∈ K)
  {n : ℕ} (hn : s.card = n + 1)
theorem orderedFace_subcomplex_le_iff {m : SimplexCategoryᵒᵖ}
    (x : (orderedSimplicialSet K).obj m) :
    Subfunctor.ofSection (orderedSimplexOfFace K s hs hn).val ≤ Subfunctor.ofSection x ↔
      s ⊆ Finset.univ.image x.val.obj := by
  rw [Subfunctor.ofSection_le_iff, Subfunctor.ofSection_obj]
  constructor
  · rintro ⟨f, hf⟩ a ha
    have ha' : a ∈ Finset.univ.image (orderedSimplexOfFace K s hs hn).val.val.obj := by
      simpa only [vertices_orderedSimplexOfFace] using ha
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha'
    refine Finset.mem_image.mpr ⟨f.unop.toOrderHom i, Finset.mem_univ _, ?_⟩
    have hv := congrArg (fun y ↦ y.val.obj i) hf
    exact hv.trans hi
  · intro hsub
    have hpre (i : Fin (n + 1)) : ∃ j : Fin (m.unop.len + 1),
        x.val.obj j = (s.orderEmbOfFin hn) i := by
      have hi : (s.orderEmbOfFin hn) i ∈ s := by
        have hi' : (s.orderEmbOfFin hn) i ∈ Finset.univ.image (s.orderEmbOfFin hn) :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        simpa only [Finset.image_orderEmbOfFin_univ] using hi'
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub hi)
      exact ⟨j, hj⟩
    let f : Fin (n + 1) → Fin (m.unop.len + 1) := fun i ↦ (hpre i).choose
    have hf (i : Fin (n + 1)) : x.val.obj (f i) = (s.orderEmbOfFin hn) i :=
      (hpre i).choose_spec
    have hfmono : StrictMono f := by
      intro i j hij
      by_contra h
      have hji := x.val.monotone (le_of_not_gt h)
      rw [hf, hf] at hji
      exact ((s.orderEmbOfFin hn).strictMono hij).not_ge hji
    let φ : ⦋n⦌ ⟶ m.unop := SimplexCategory.Hom.mk ⟨f, hfmono.monotone⟩
    refine ⟨φ.op, ?_⟩
    apply Subtype.ext
    apply nerve.ext_of_isThin
    funext i
    exact hf i
def orderedFaceN : (orderedSimplicialSet K).N :=
  _root_.SSet.N.mk (orderedSimplexOfFace K s hs hn).val (orderedSimplexOfFace K s hs hn).prop
theorem orderedFaceN_le_iff (t : (orderedSimplicialSet K).N) :
    orderedFaceN K s hs hn ≤ t ↔ s ⊆ Finset.univ.image t.simplex.val.obj :=
  orderedFace_subcomplex_le_iff K s hs hn t.simplex
theorem isMax_orderedFaceN (hmax : IsMax (⟨s, hs⟩ : K.faces)) :
    IsMax (orderedFaceN K s hs hn) := by
  intro t hst
  have hst' := (orderedFaceN_le_iff K s hs hn t).mp hst
  have hts' : Finset.univ.image t.simplex.val.obj ⊆ s :=
    hmax (show (⟨s, hs⟩ : K.faces) ≤ ⟨_, t.simplex.prop⟩ from hst')
  let a : (orderedSimplicialSet K).nonDegenerate t.dim := ⟨t.simplex, t.nonDegenerate⟩
  have he := congrArg Subtype.val ((orderedNondegenerateFaceEquiv K t.dim).left_inv a)
  change (orderedSimplexOfFace K (Finset.univ.image t.simplex.val.obj) t.simplex.prop
    (card_vertices_nondegenerate K a)).val = t.simplex at he
  change Subfunctor.ofSection t.simplex ≤
    Subfunctor.ofSection (orderedSimplexOfFace K s hs hn).val
  rw [← he]
  apply (orderedFace_subcomplex_le_iff K _ t.simplex.prop
    (card_vertices_nondegenerate K a) (orderedSimplexOfFace K s hs hn).val).mpr
  simpa only [vertices_orderedSimplexOfFace] using hts'
theorem mem_orderedFaceN_costar_iff {m : SimplexCategoryᵒᵖ}
    (x : (orderedSimplicialSet K).obj m) :
    x ∈ (DifferentialGeometry.SSet.costar (orderedFaceN K s hs hn)).obj m ↔
      ¬s ⊆ Finset.univ.image x.val.obj :=
  not_congr (orderedFace_subcomplex_le_iff K s hs hn x)
def orderedFaceCostarIso :
    orderedSimplicialSet (faceCostar K s) ≅ DifferentialGeometry.SSet.costar (orderedFaceN K s hs hn) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso {
    toFun := fun x ↦ ⟨⟨x.val, x.prop.1⟩,
      (mem_orderedFaceN_costar_iff K s hs hn _).mpr x.prop.2⟩
    invFun := fun x ↦ ⟨x.val.val, x.val.prop,
      (mem_orderedFaceN_costar_iff K s hs hn x.val).mp x.prop⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)
@[simp]
theorem orderedFaceCostarIso_hom_inclusion :
    CategoryTheory.CategoryStruct.comp ((orderedFaceCostarIso K s hs hn).hom) ((DifferentialGeometry.SSet.costar (orderedFaceN K s hs hn)).ι) =
      orderedInclusion (faceCostar_le K s) := rfl
def orderedFaceCellMap : (Δ[n] : _root_.SSet.{u}) ⟶ orderedSimplicialSet K :=
  DifferentialGeometry.SSet.nondegenerateCellMap (orderedFaceN K s hs hn)
def orderedFaceAttachingMap : (_root_.SSet.boundary n : _root_.SSet.{u}) ⟶
    orderedSimplicialSet (faceCostar K s) :=
  CategoryTheory.CategoryStruct.comp (DifferentialGeometry.SSet.costarAttachingMap (orderedFaceN K s hs hn)) ((orderedFaceCostarIso K s hs hn).inv)
theorem orderedFaceAttachment_isPushout (hmax : IsMax (⟨s, hs⟩ : K.faces)) :
    IsPushout (_root_.SSet.boundary n).ι (orderedFaceAttachingMap K s hs hn)
      (orderedFaceCellMap K s hs hn) (orderedInclusion (faceCostar_le K s)) := by
  apply (DifferentialGeometry.SSet.costar_cell_isPushout (orderedFaceN K s hs hn)
    (isMax_orderedFaceN K s hs hn hmax)).of_iso'
    (Iso.refl _) (Iso.refl _) (orderedFaceCostarIso K s hs hn) (Iso.refl _)
  · change CategoryTheory.CategoryStruct.comp ((𝟙 (_root_.SSet.boundary n : _root_.SSet))) ((_root_.SSet.boundary n).ι) =
      CategoryTheory.CategoryStruct.comp ((_root_.SSet.boundary n).ι) ((𝟙 (Δ[n] : _root_.SSet)))
    simp
  · ext x
    rfl
  · ext x
    rfl
  · simp
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
noncomputable section
open Finset
open Convexity.StdSimplex
namespace DifferentialGeometry.Simplex
variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
def vertexMap (v : ι → E) : C(coordinateSet ℝ ι, E) where
  toFun x := ∑ i, x.val i • v i
  continuous_toFun := continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)
theorem vertexMap_mem_convexHull (v : ι → E) (x : coordinateSet ℝ ι) :
    vertexMap v x ∈ convexHull ℝ (Set.range v) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ => x.prop.1 i) x.prop.2
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
theorem vertexMap_map (v : κ → E) (f : ι → κ) (x : coordinateSet ℝ ι) :
    vertexMap v (coordinateMap f x) = vertexMap (v ∘ f) x := by
  classical
  change (∑ j, FunOnFinite.linearMap ℝ ℝ f x.val j • v j) =
    ∑ i, x.val i • (v ∘ f) i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  have h : (∑ j, ∑ i ∈ univ with f i = j, x.val i • v j) =
      ∑ j, ∑ i ∈ univ with f i = j, x.val i • v (f i) := by
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [h]
  exact Finset.sum_fiberwise Finset.univ f (fun i => x.val i • v (f i))
theorem range_vertexMap (v : ι → E) :
    Set.range (vertexMap v) = convexHull ℝ (Set.range v) := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] E := ∑ i, (LinearMap.proj i).smulRight (v i)
  have hL : ∀ x : ι → ℝ, L x = ∑ i, x i • v i := by
    intro x
    simp [L, LinearMap.sum_apply]
  have hr : Set.range (vertexMap v) = L '' coordinateSet ℝ ι := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.prop, hL x.val⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hL x).symm⟩
  rw [hr, ← convexHull_range_single_eq_coordinateSet, LinearMap.image_convexHull, ← Set.range_comp]
  congr 2
  funext i
  simp [hL, Pi.single_apply, eq_comm]
theorem vertexMap_injective {v : ι → E} (hv : AffineIndependent ℝ v) :
    Function.Injective (vertexMap v) := by
  intro x y h
  apply Subtype.ext
  apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).mp hv
    x.val y.val x.prop.2 y.prop.2
  rw [Finset.affineCombination_eq_linear_combination _ _ _ x.prop.2,
    Finset.affineCombination_eq_linear_combination _ _ _ y.prop.2]
  exact h
end DifferentialGeometry.Simplex
end
end
section
noncomputable section
open CategoryTheory Simplicial Opposite
open Convexity.StdSimplex
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  (K : Geometry.SimplicialComplex ℝ E)
theorem geometricVertexSum_mem_space {n : SimplexCategoryᵒᵖ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj n)
    (x : coordinateSet ℝ (Fin (n.unop.len + 1))) :
    DifferentialGeometry.Simplex.vertexMap s.val.obj x ∈ K.space := by
  have hs : Finset.univ.image s.val.obj ∈ K.faces := s.prop
  have hh : DifferentialGeometry.Simplex.vertexMap s.val.obj x ∈
      convexHull ℝ (↑(Finset.univ.image s.val.obj) : Set E) := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      DifferentialGeometry.Simplex.vertexMap_mem_convexHull s.val.obj x
  exact Geometry.SimplicialComplex.convexHull_subset_space (K := K) hs hh
def geometricSimplexMap {n : SimplexCategoryᵒᵖ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj n) :
    C(coordinateSet ℝ (Fin (n.unop.len + 1)), K.space) where
  toFun x := ⟨DifferentialGeometry.Simplex.vertexMap s.val.obj x, geometricVertexSum_mem_space K s x⟩
  continuous_toFun := (DifferentialGeometry.Simplex.vertexMap s.val.obj).continuous.subtype_mk _
theorem geometricSimplexMap_naturality {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj m)
    (x : coordinateSet ℝ (Fin (n.unop.len + 1))) :
    geometricSimplexMap K ((orderedSimplicialSet K.toPreAbstractSimplicialComplex).map f s) x =
      geometricSimplexMap K s (coordinateMap f.unop.toOrderHom x) := by
  apply Subtype.ext
  exact (DifferentialGeometry.Simplex.vertexMap_map s.val.obj f.unop.toOrderHom x).symm
def geometricSingularMap : orderedSimplicialSet K.toPreAbstractSimplicialComplex ⟶
    TopCat.toSSet'.obj (TopCat.of K.space) where
  app n := ↾fun s => (TopCat.toSSetObjEquiv' (TopCat.of K.space) n).symm
    ((geometricSimplexMap K s).comp
      (toContinuousMap (coordinateHomeomorph ℝ (Fin (n.unop.len + 1)))))
  naturality {m n} f := by
    ext s
    apply (TopCat.toSSetObjEquiv' (TopCat.of K.space) n).injective
    apply ContinuousMap.ext
    intro x
    change geometricSimplexMap K
      ((orderedSimplicialSet K.toPreAbstractSimplicialComplex).map f s)
        (coordinateEquiv ℝ _ x) =
      geometricSimplexMap K s (coordinateEquiv ℝ _ (map f.unop.toOrderHom x))
    rw [coordinateEquiv_map]
    exact geometricSimplexMap_naturality K f s (coordinateEquiv ℝ _ x)
def geometricRealizationMap :
    SSet.toTop'.obj (orderedSimplicialSet K.toPreAbstractSimplicialComplex) ⟶ TopCat.of K.space :=
  (sSetTopAdj'.homEquiv _ _).symm (geometricSingularMap K)
theorem geometricRealizationMap_unit :
    CategoryTheory.CategoryStruct.comp (sSetTopAdj'.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)) (TopCat.toSSet'.map (geometricRealizationMap K)) = geometricSingularMap K :=
  (sSetTopAdj'.homEquiv _ _).apply_symm_apply (geometricSingularMap K)
theorem geometricRealizationMap_unit_apply {n : SimplexCategoryᵒᵖ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj n)
    (t : coordinateSet ℝ (Fin (n.unop.len + 1))) :
    geometricRealizationMap K
      ((TopCat.toSSetObjEquiv' _ n)
        ((sSetTopAdj'.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app n s)
          ((coordinateHomeomorph ℝ _).symm t)) =
      geometricSimplexMap K s t := by
  have hh := congrArg (fun f : orderedSimplicialSet K.toPreAbstractSimplicialComplex ⟶
      TopCat.toSSet'.obj (TopCat.of K.space) => f.app n s) (geometricRealizationMap_unit K)
  have h := congrArg (fun f => TopCat.toSSetObjEquiv' (TopCat.of K.space) n f
    ((coordinateHomeomorph ℝ _).symm t)) hh
  change geometricRealizationMap K
    ((TopCat.toSSetObjEquiv' _ n)
      ((sSetTopAdj'.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app n s)
        ((coordinateHomeomorph ℝ _).symm t)) = geometricSimplexMap K s
    ((coordinateHomeomorph ℝ _) ((coordinateHomeomorph ℝ _).symm t)) at h
  simpa only [Homeomorph.apply_symm_apply] using h
theorem geometricRealizationMap_surjective : Function.Surjective (geometricRealizationMap K) := by
  intro x
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.prop
  let n := s.card - 1
  have hn : s.card = n + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr (K.nonempty_of_mem_faces hs))).symm
  let a := orderedSimplexOfFace K.toPreAbstractSimplicialComplex s hs hn
  have hrange : Set.range a.val.val.obj = (s : Set E) := by
    rw [← vertices_orderedSimplexOfFace K.toPreAbstractSimplicialComplex s hs hn]
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl
  have hx' : x.val ∈ Set.range (DifferentialGeometry.Simplex.vertexMap a.val.val.obj) := by
    rw [DifferentialGeometry.Simplex.range_vertexMap, hrange]
    exact hx
  obtain ⟨t, ht⟩ := hx'
  refine ⟨(TopCat.toSSetObjEquiv' _ (op ⦋n⦌))
    ((sSetTopAdj'.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app _ a.val)
      ((coordinateHomeomorph ℝ _).symm t), ?_⟩
  exact (geometricRealizationMap_unit_apply K a.val t).trans (Subtype.ext ht)
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
noncomputable section
open Convexity.StdSimplex
namespace DifferentialGeometry.Simplex
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
def vertexMapToHull (v : ι → E) : C(coordinateSet ℝ ι, convexHull ℝ (Set.range v)) where
  toFun x := ⟨vertexMap v x, vertexMap_mem_convexHull v x⟩
  continuous_toFun := (vertexMap v).continuous.subtype_mk _
theorem vertexMapToHull_surjective (v : ι → E) : Function.Surjective (vertexMapToHull v) := by
  intro x
  have hx : x.val ∈ Set.range (vertexMap v) := (range_vertexMap v).symm ▸ x.prop
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, Subtype.ext hy⟩
def vertexHomeomorphism {v : ι → E} (hv : AffineIndependent ℝ v) :
    coordinateSet ℝ ι ≃ₜ convexHull ℝ (Set.range v) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (vertexMapToHull v)
    ⟨fun _ _ h => vertexMap_injective hv (congrArg Subtype.val h), vertexMapToHull_surjective v⟩)
    (vertexMapToHull v).continuous
end DifferentialGeometry.Simplex
end
end
section
noncomputable section
open scoped BigOperators
open Convexity.StdSimplex
namespace DifferentialGeometry.Simplex
variable {I : Type*} [Fintype I] [Nonempty I]
def minimumCoordinate (x : coordinateSet ℝ I) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x.val
theorem continuous_minimumCoordinate : Continuous (minimumCoordinate (I := I)) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty (fun i _ ↦
    (continuous_apply i).comp continuous_subtype_val)
theorem minimumCoordinate_le (x : coordinateSet ℝ I) (i : I) : minimumCoordinate x ≤ x.val i :=
  Finset.inf'_le _ (Finset.mem_univ i)
theorem minimumCoordinate_nonneg (x : coordinateSet ℝ I) : 0 ≤ minimumCoordinate x :=
  Finset.le_inf' Finset.univ_nonempty _ (fun i _ ↦ x.property.1 i)
theorem exists_minimumCoordinate (x : coordinateSet ℝ I) :
    ∃ i : I, minimumCoordinate x = x.val i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x.val
  exact ⟨i, hi⟩
private theorem card_mul_minimumCoordinate_le (x : coordinateSet ℝ I) :
    (Fintype.card I : ℝ) * minimumCoordinate x ≤ 1 := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) ↦
    minimumCoordinate_le x i)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    x.property.2] using h
theorem normalizationDenominator_pos (x : coordinateSet ℝ I) (hx : x ≠ coordinateBarycenter) :
    0 < 1 - (Fintype.card I : ℝ) * minimumCoordinate x := by
  have hle := card_mul_minimumCoordinate_le x
  have hcard : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  by_contra h
  have he : (Fintype.card I : ℝ) * minimumCoordinate x = 1 := by linarith
  have hm : minimumCoordinate x = (Fintype.card I : ℝ)⁻¹ := by
    apply (mul_left_cancel₀ (ne_of_gt hcard))
    rw [he, mul_inv_cancel₀ (ne_of_gt hcard)]
  have hsum : ∑ _ : I, minimumCoordinate x = ∑ i : I, x.val i := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      x.property.2] using he
  have heq := (Finset.sum_eq_sum_iff_of_le
    (fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ minimumCoordinate_le x i)).mp hsum
  apply hx
  apply Subtype.ext
  funext i
  exact (heq i (Finset.mem_univ i)).symm.trans hm
theorem minimumCoordinate_lt_barycenter (x : coordinateSet ℝ I) (hx : x ≠ coordinateBarycenter) :
    minimumCoordinate x < (Fintype.card I : ℝ)⁻¹ := by
  have hd := normalizationDenominator_pos x hx
  have hcard : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  by_contra h
  have hm := mul_le_mul_of_nonneg_left (le_of_not_gt h) hcard.le
  rw [mul_inv_cancel₀ (ne_of_gt hcard)] at hm
  linarith
def boundary (I : Type*) [Fintype I] : Set (coordinateSet ℝ I) :=
  {x | ∃ i : I, x.val i = 0}
def punctured (I : Type*) [Fintype I] [Nonempty I] : Set (coordinateSet ℝ I) :=
  {x | x ≠ coordinateBarycenter}
theorem isOpen_punctured : IsOpen (punctured I) :=
  isOpen_compl_singleton
omit [Nonempty I] in
theorem isClosed_boundary : IsClosed (boundary I) := by
  change IsClosed (Set.ofPred (fun x : coordinateSet ℝ I ↦ ∃ i : I, x.val i = 0))
  rw [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite (fun i ↦
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const)
theorem minimumCoordinate_eq_zero {x : coordinateSet ℝ I} (hx : x ∈ boundary I) :
    minimumCoordinate x = 0 := by
  obtain ⟨i, hi⟩ := hx
  exact le_antisymm (hi ▸ minimumCoordinate_le x i) (minimumCoordinate_nonneg x)
theorem boundary_ne_barycenter {x : coordinateSet ℝ I} (hx : x ∈ boundary I) :
    x ≠ coordinateBarycenter := by
  obtain ⟨i, hi⟩ := hx
  intro he
  rw [he, coordinateBarycenter_apply] at hi
  have hp : (0 : ℝ) < (Fintype.card I : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact (ne_of_gt hp) hi
theorem boundary_subset_punctured : boundary I ⊆ punctured I :=
  fun _ hx ↦ boundary_ne_barycenter hx
def boundaryInclusion : C(boundary I, punctured I) :=
  ⟨fun x ↦ ⟨x.val, boundary_ne_barycenter x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
private def radialRetractionPoint (x : punctured I) : boundary I :=
  ⟨⟨fun i ↦ (x.val.val i - minimumCoordinate x.val) /
      (1 - (Fintype.card I : ℝ) * minimumCoordinate x.val),
    ⟨fun i ↦ div_nonneg (sub_nonneg.mpr (minimumCoordinate_le x.val i))
      (normalizationDenominator_pos x.val x.property).le, by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_sub_distrib, x.val.property.2,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (ne_of_gt (normalizationDenominator_pos x.val x.property))⟩⟩, by
    obtain ⟨i, hi⟩ := exists_minimumCoordinate x.val
    exact ⟨i, by change (x.val.val i - minimumCoordinate x.val) / _ = 0
                 rw [← hi, sub_self, zero_div]⟩⟩
def radialRetraction : C(punctured I, boundary I) :=
  ⟨radialRetractionPoint, by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_subtype_val)).sub
        (continuous_minimumCoordinate.comp continuous_subtype_val)).div
      (continuous_const.sub (continuous_const.mul
        (continuous_minimumCoordinate.comp continuous_subtype_val)))
      (fun x ↦ ne_of_gt (normalizationDenominator_pos x.val x.property))⟩
@[simp]
theorem radialRetraction_boundary (x : boundary I) :
    radialRetraction (boundaryInclusion x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change (x.val.val i - minimumCoordinate x.val) /
    (1 - (Fintype.card I : ℝ) * minimumCoordinate x.val) = x.val.val i
  rw [minimumCoordinate_eq_zero x.property, sub_zero, mul_zero, sub_zero, div_one]
private def radialHomotopyPoint (t : unitInterval) (x : punctured I) : punctured I :=
  ⟨⟨(1 - (t : ℝ)) • x.val.val + (t : ℝ) • (radialRetraction x).val.val,
    convex_coordinateSet ℝ I x.val.property (radialRetraction x).val.property
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩, by
    obtain ⟨i, hi⟩ := exists_minimumCoordinate x.val
    have hq : (radialRetraction x).val.val i = 0 := by
      change (x.val.val i - minimumCoordinate x.val) / _ = 0
      rw [← hi, sub_self, zero_div]
    have hm := minimumCoordinate_lt_barycenter x.val x.property
    have htm : (1 - (t : ℝ)) * minimumCoordinate x.val ≤ minimumCoordinate x.val := by
      nlinarith [t.property.1, minimumCoordinate_nonneg x.val]
    intro he
    have hei := congrArg (fun y : coordinateSet ℝ I ↦ y.val i) he
    change (1 - (t : ℝ)) * x.val.val i + (t : ℝ) * (radialRetraction x).val.val i =
      (Fintype.card I : ℝ)⁻¹ at hei
    rw [← hi, hq, mul_zero, add_zero] at hei
    linarith⟩
def radialDeformation : ContinuousMap.HomotopyRel (ContinuousMap.id (punctured I))
    (boundaryInclusion.comp radialRetraction) {x | x.val ∈ boundary I} where
  toFun tx := radialHomotopyPoint tx.1 tx.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp
          (radialRetraction.continuous.comp continuous_snd))))
  map_zero_left x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (1 - (0 : ℝ)) * x.val.val i + 0 * (radialRetraction x).val.val i = x.val.val i
    ring
  map_one_left x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (1 - (1 : ℝ)) * x.val.val i + 1 * (radialRetraction x).val.val i =
      (radialRetraction x).val.val i
    ring
  prop' t := by
    intro x hx
    have hr : (radialRetraction x).val = x.val :=
      congrArg Subtype.val (radialRetraction_boundary (⟨x.val, hx⟩ : boundary I))
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change (1 - (t : ℝ)) * x.val.val i + (t : ℝ) * (radialRetraction x).val.val i = x.val.val i
    rw [hr]
    ring
def radialHomotopyEquiv : ContinuousMap.HomotopyEquiv (punctured I) (boundary I) where
  toFun := radialRetraction
  invFun := boundaryInclusion
  left_inv := ⟨radialDeformation.toHomotopy.symm⟩
  right_inv := by
    have he : (radialRetraction (I := I)).comp boundaryInclusion = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro x
      exact radialRetraction_boundary x
    rw [he]
end DifferentialGeometry.Simplex
end
end
section
noncomputable section
open Set Finset
open Convexity.StdSimplex
namespace DifferentialGeometry.Simplex
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem vertexMap_mem_convexHull_image_iff {v : ι → E} (hv : AffineIndependent ℝ v)
    (s : Set ι) (x : coordinateSet ℝ ι) :
    vertexMap v x ∈ convexHull ℝ (v '' s) ↔ ∀ i ∉ s, x.val i = 0 := by
  classical
  constructor
  · intro hx i hi
    apply hv.eq_zero_of_affineCombination_mem_affineSpan x.prop.2 (s := s)
      (i := i) _ (mem_univ i) hi
    rw [Finset.affineCombination_eq_linear_combination _ _ _ x.prop.2]
    exact convexHull_subset_affineSpan (v '' s) hx
  · intro hx
    have hs : ∑ i ∈ univ.filter (· ∈ s), x.val i = 1 := by
      rw [sum_subset (filter_subset _ _) (fun i _ hi => hx i (by simpa using hi))]
      exact x.prop.2
    have he : ∑ i ∈ univ.filter (· ∈ s), x.val i • v i = vertexMap v x := by
      apply sum_subset (filter_subset _ _)
      intro i _ hi
      rw [hx i (by simpa using hi), zero_smul]
    rw [← he]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => x.prop.1 i) hs
      (fun i hi => subset_convexHull ℝ _ ⟨i, (mem_filter.mp hi).2, rfl⟩)
end DifferentialGeometry.Simplex
end
end
section
noncomputable section
open Set Finset
open Convexity.StdSimplex
namespace DifferentialGeometry.Topology.SimplicialComplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) {s : Finset E}
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem image_face_inter (t : Finset E) :
    (fun i : s => (i : E)) '' {i | (i : E) ∈ t} = (s : Set E) ∩ t := by
  ext a
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.prop, hi⟩
  · rintro ⟨has, hat⟩
    exact ⟨⟨a, has⟩, hat, rfl⟩
theorem vertexMap_mem_geometricFaceCostar_iff (hs : s ∈ K.faces) (x : coordinateSet ℝ s) :
    DifferentialGeometry.Simplex.vertexMap (fun i : s => (i : E)) x ∈ (geometricFaceCostar K s).space ↔
      x ∈ DifferentialGeometry.Simplex.boundary s := by
  classical
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    have hxs : DifferentialGeometry.Simplex.vertexMap (fun i : s => (i : E)) x ∈ convexHull ℝ (s : Set E) := by
      have hr : Set.range (fun i : s => (i : E)) = (s : Set E) := by
        ext a
        simp
      rw [← hr]
      exact DifferentialGeometry.Simplex.vertexMap_mem_convexHull (fun i : s => (i : E)) x
    have hinter := K.inter_subset_convexHull hs ht.1 ⟨hxs, hxt⟩
    rw [← image_face_inter (s := s) t] at hinter
    have hw := (DifferentialGeometry.Simplex.vertexMap_mem_convexHull_image_iff (K.indep hs) _ x).mp hinter
    have hnt : ∃ a ∈ s, a ∉ t := Finset.not_subset.mp ht.2
    obtain ⟨a, has, hat⟩ := hnt
    exact ⟨⟨a, has⟩, hw ⟨a, has⟩ hat⟩
  · rintro ⟨i, hi⟩
    have hw : ∀ j : s, (j : E) ∉ s.erase i.val → x.val j = 0 := by
      intro j hj
      have hji : j = i := by
        apply Subtype.ext
        simpa only [mem_erase, j.prop, and_true, not_not] using hj
      simpa only [hji] using hi
    have hh := (DifferentialGeometry.Simplex.vertexMap_mem_convexHull_image_iff (K.indep hs)
      {j : s | (j : E) ∈ s.erase i.val} x).mpr hw
    rw [image_face_inter] at hh
    rw [Set.inter_eq_right.mpr (show (s.erase i.val : Set E) ⊆ s from erase_subset _ _)] at hh
    have hne : (s.erase i.val).Nonempty := by
      exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_, hh⟩)
    apply Geometry.SimplicialComplex.mem_space_iff.mpr
    refine ⟨s.erase i.val, ⟨K.down_closed hs (erase_subset _ _) hne, ?_⟩, hh⟩
    intro hsub
    exact notMem_erase i.val s (hsub i.prop)
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
noncomputable section
open Set Finset
open Convexity.StdSimplex
namespace DifferentialGeometry.Topology.SimplicialComplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) {s : Finset E}
def geometricFaceHomeomorphism (hs : s ∈ K.faces) :
    coordinateSet ℝ s ≃ₜ convexHull ℝ (s : Set E) :=
  (DifferentialGeometry.Simplex.vertexHomeomorphism (K.indep hs)).trans
    (Homeomorph.setCongr (by congr 1; ext a; simp))
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
noncomputable section
open Convexity.StdSimplex
namespace DifferentialGeometry.Simplex
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
def reindexHomeomorph (e : ι ≃ κ) : coordinateSet ℝ ι ≃ₜ coordinateSet ℝ κ where
  toFun x := ⟨fun j ↦ x.val (e.symm j), ⟨fun j ↦ x.prop.1 (e.symm j),
    (e.symm.sum_comp x.val).trans x.prop.2⟩⟩
  invFun y := ⟨fun i ↦ y.val (e i), ⟨fun i ↦ y.prop.1 (e i),
    (e.sum_comp y.val).trans y.prop.2⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact congrArg x.val (e.symm_apply_apply i)
  right_inv y := by
    apply Subtype.ext
    funext j
    exact congrArg y.val (e.apply_symm_apply j)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi (fun j ↦ (continuous_apply (e.symm j)).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi (fun i ↦ (continuous_apply (e i)).comp continuous_subtype_val)
@[simp]
theorem reindexHomeomorph_apply (e : ι ≃ κ) (x : coordinateSet ℝ ι) (j : κ) :
    (reindexHomeomorph e x).val j = x.val (e.symm j) := rfl
theorem reindexHomeomorph_mem_boundary (e : ι ≃ κ) (x : coordinateSet ℝ ι) :
    reindexHomeomorph e x ∈ boundary κ ↔ x ∈ boundary ι := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨e.symm j, hj⟩
  · rintro ⟨i, hi⟩
    exact ⟨e i, by simpa only [reindexHomeomorph_apply, e.symm_apply_apply] using hi⟩
theorem vertexMap_reindex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ι ≃ κ) (v : κ → E) (x : coordinateSet ℝ ι) :
    vertexMap v (reindexHomeomorph e x) = vertexMap (v ∘ e) x := by
  change (∑ j, x.val (e.symm j) • v j) = ∑ i, x.val i • v (e i)
  simpa only [e.symm_apply_apply] using
    (e.sum_comp (fun j ↦ x.val (e.symm j) • v j)).symm
end DifferentialGeometry.Simplex
end
end
section
noncomputable section
open CategoryTheory Opposite Simplicial
universe u
namespace DifferentialGeometry.SSet
def simplexBoundarySet (n : ℕ) : Set (SimplexCategory.toTop'.{u}.obj ⦋n⦌) :=
  {p | ∃ i : Fin (n + 1), (p.down : Convexity.StdSimplex ℝ (Fin (n + 1))).weights i = 0}
def boundaryRealizationMap (n : ℕ) :
    _root_.SSet.toTop'.obj (_root_.SSet.boundary n : _root_.SSet.{u}) ⟶
      SimplexCategory.toTop'.obj ⦋n⦌ :=
  CategoryTheory.CategoryStruct.comp (_root_.SSet.toTop'.map (_root_.SSet.boundary n).ι) (_root_.SSet.toTopSimplex'.hom.app ⦋n⦌)
theorem stdSimplexToTop_app_down {n m : ℕ}
    (σ : (Δ[n] : _root_.SSet.{u}) _⦋m⦌) :
    ((_root_.SSet.stdSimplexToTop'.app ⦋n⦌).app (op ⦋m⦌) σ).down =
      SimplexCategory.toTop'.map (_root_.SSet.stdSimplex.objEquiv σ) := by
  change CategoryTheory.CategoryStruct.comp (((sSetTopAdj'.unit.app (Δ[n] : _root_.SSet.{u})).app (op ⦋m⦌) σ).down) (_root_.SSet.toTopSimplex'.hom.app ⦋n⦌) = _
  rw [sSetTopAdj_unit_app_app_down']
  have hσ : _root_.SSet.yonedaEquiv.symm σ =
      _root_.SSet.stdSimplex.map (_root_.SSet.stdSimplex.objEquiv σ) := by
    apply _root_.SSet.yonedaEquiv.injective
    simp only [Equiv.apply_symm_apply, _root_.SSet.yonedaEquiv_map]
    exact (Equiv.symm_apply_apply _ σ).symm
  have hn := _root_.SSet.toTopSimplex'.hom.naturality (_root_.SSet.stdSimplex.objEquiv σ)
  change CategoryTheory.CategoryStruct.comp (_root_.SSet.toTop'.map (_root_.SSet.stdSimplex.map (_root_.SSet.stdSimplex.objEquiv σ))) (_root_.SSet.toTopSimplex'.hom.app ⦋n⦌) =
      CategoryTheory.CategoryStruct.comp (_root_.SSet.toTopSimplex'.hom.app ⦋m⦌) (SimplexCategory.toTop'.map (_root_.SSet.stdSimplex.objEquiv σ)) at hn
  rw [hσ, Category.assoc, hn]
  rw [← Category.assoc]
  exact (congrArg (fun f ↦ CategoryTheory.CategoryStruct.comp (f) (SimplexCategory.toTop'.map (_root_.SSet.stdSimplex.objEquiv σ)))
    (_root_.SSet.toTopSimplex'.app ⦋m⦌).inv_hom_id).trans (Category.id_comp _)
private theorem coordinateMap_zero_of_not_mem_range {n m : ℕ}
    (σ : (Δ[n] : _root_.SSet.{u}) _⦋m⦌) (i : Fin (n + 1))
    (hi : i ∉ Set.range σ) (p : Convexity.StdSimplex ℝ (Fin (m + 1))) :
    (Convexity.StdSimplex.map (_root_.SSet.stdSimplex.objEquiv σ) p).weights i = 0 := by
  exact Finsupp.mapDomain_of_notMem_range p.weights i hi
private theorem boundaryCanonicalSimplex_mem (n : ℕ) (m : SimplexCategoryᵒᵖ)
    (σ : (_root_.SSet.boundary n : _root_.SSet.{u}).obj m) :
    (_root_.SSet.stdSimplexToTop'.app ⦋n⦌).app m σ.val ∈
      (DifferentialGeometry.Homology.smallSingularSimplices (SimplexCategory.toTop'.obj ⦋n⦌)
        (fun _ : Unit ↦ simplexBoundarySet n)).obj m := by
  refine ⟨(), ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨i, hi⟩ := (_root_.SSet.mem_boundary_iff_notMem_range σ.val).mp σ.property
  refine ⟨i, ?_⟩
  change (((((_root_.SSet.stdSimplexToTop'.app ⦋n⦌).app m σ.val).down :
    SimplexCategory.toTop'.obj m.unop ⟶ SimplexCategory.toTop'.obj ⦋n⦌).hom
      (ULift.up z)).down : Convexity.StdSimplex ℝ (Fin (n + 1))).weights i = 0
  rw [stdSimplexToTop_app_down]
  exact coordinateMap_zero_of_not_mem_range σ.val i hi z
private def boundaryToSmallSingular (n : ℕ) :
    (_root_.SSet.boundary n : _root_.SSet.{u}) ⟶
      DifferentialGeometry.Homology.smallSingularSimplices (SimplexCategory.toTop'.obj ⦋n⦌)
        (fun _ : Unit ↦ simplexBoundarySet n) :=
  _root_.SSet.Subcomplex.lift
    (CategoryTheory.CategoryStruct.comp ((_root_.SSet.boundary n).ι) (_root_.SSet.stdSimplexToTop'.app ⦋n⦌)) (by
      intro m ρ hρ
      obtain ⟨σ, rfl⟩ := hρ
      exact boundaryCanonicalSimplex_mem n m σ)
def boundarySingularMap (n : ℕ) :
    (_root_.SSet.boundary n : _root_.SSet.{u}) ⟶
      TopCat.toSSet'.obj (TopCat.of (simplexBoundarySet n)) :=
  CategoryTheory.CategoryStruct.comp (boundaryToSmallSingular n) ((DifferentialGeometry.Homology.singularSubspaceIso (SimplexCategory.toTop'.obj ⦋n⦌) (simplexBoundarySet n)).inv)
theorem boundarySingularMap_inclusion (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (boundarySingularMap n) (TopCat.toSSet'.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(simplexBoundarySet n, SimplexCategory.toTop'.{u}.obj ⦋n⦌)))) =
      CategoryTheory.CategoryStruct.comp ((_root_.SSet.boundary n).ι) (_root_.SSet.stdSimplexToTop'.app ⦋n⦌) := by
  rw [boundarySingularMap, Category.assoc,
    DifferentialGeometry.Homology.singularSubspaceIso_inv_inclusion]
  rfl
def boundaryRealizationLift (n : ℕ) :
    _root_.SSet.toTop'.obj (_root_.SSet.boundary n : _root_.SSet.{u}) ⟶
      TopCat.of (simplexBoundarySet n) :=
  (sSetTopAdj'.homEquiv _ _).symm (boundarySingularMap n)
theorem boundaryRealizationLift_inclusion (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (boundaryRealizationLift n) (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(simplexBoundarySet n, SimplexCategory.toTop'.{u}.obj ⦋n⦌))) =
      boundaryRealizationMap n := by
  apply (sSetTopAdj'.homEquiv _ _).injective
  rw [sSetTopAdj'.homEquiv_naturality_right, boundaryRealizationLift,
    Equiv.apply_symm_apply, boundarySingularMap_inclusion,
    boundaryRealizationMap, sSetTopAdj'.homEquiv_naturality_left]
  rfl
theorem range_boundaryRealizationMap_subset (n : ℕ) :
    Set.range (boundaryRealizationMap.{u} n) ⊆ simplexBoundarySet n := by
  rintro _ ⟨x, rfl⟩
  have he := ConcreteCategory.congr_hom (boundaryRealizationLift_inclusion.{u} n) x
  rw [← he]
  exact (boundaryRealizationLift n x).property
private theorem exists_coordinateFace_preimage {n : ℕ}
    (p : Convexity.StdSimplex ℝ (Fin (n + 2))) (i : Fin (n + 2)) (hi : p.weights i = 0) :
    ∃ q : Convexity.StdSimplex ℝ (Fin (n + 1)), Convexity.StdSimplex.map i.succAbove q = p := by
  apply (Convexity.StdSimplex.mem_range_map_iff i.succAbove p).mpr
  intro j hj
  have hji : j = i := by simpa only [Fin.range_succAbove, Set.mem_compl_iff,
    Set.mem_singleton_iff, not_not] using hj
  simpa only [hji] using hi
theorem boundaryRealizationMap_face {n : ℕ} (i : Fin (n + 2)) :
    CategoryTheory.CategoryStruct.comp (_root_.SSet.toTop'.map (_root_.SSet.boundary.ι.{u} i)) (boundaryRealizationMap (n + 1)) =
      CategoryTheory.CategoryStruct.comp (_root_.SSet.toTopSimplex'.hom.app ⦋n⦌) (SimplexCategory.toTop'.map (SimplexCategory.δ i)) := by
  rw [boundaryRealizationMap, ← Category.assoc, ← Functor.map_comp, _root_.SSet.boundary.ι_ι]
  exact _root_.SSet.toTopSimplex'.hom.naturality (SimplexCategory.δ i)
theorem simplexBoundarySet_subset_range (n : ℕ) :
    simplexBoundarySet n ⊆ Set.range (boundaryRealizationMap.{u} n) := by
  intro p hp
  obtain ⟨i, hi⟩ := hp
  cases n with
  | zero =>
    have hs := (p.down : Convexity.StdSimplex ℝ (Fin 1)).total_of_fintype
    have he : (p.down : Convexity.StdSimplex ℝ (Fin 1)).weights i = 1 := by
      change (∑ j : Fin 1, (p.down : Convexity.StdSimplex ℝ (Fin 1)).weights j) = 1 at hs
      simpa only [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) i] using hs
    exact False.elim (zero_ne_one (hi.symm.trans he))
  | succ n =>
    obtain ⟨q, hq⟩ := exists_coordinateFace_preimage
      (p.down : Convexity.StdSimplex ℝ (Fin (n + 2))) i hi
    let x := (_root_.SSet.toTopSimplex'.inv.app ⦋n⦌).hom (ULift.up q)
    refine ⟨(_root_.SSet.toTop'.map (_root_.SSet.boundary.ι i)).hom x, ?_⟩
    have hf : CategoryTheory.CategoryStruct.comp (_root_.SSet.toTopSimplex'.inv.app ⦋n⦌) (CategoryTheory.CategoryStruct.comp (_root_.SSet.toTop'.map (_root_.SSet.boundary.ι i)) (boundaryRealizationMap (n + 1))) =
        SimplexCategory.toTop'.map (SimplexCategory.δ i) := by
      rw [boundaryRealizationMap_face]
      exact _root_.SSet.toTopSimplex'.inv_hom_id_app_assoc _ _
    have he := ConcreteCategory.congr_hom hf (ULift.up q)
    change boundaryRealizationMap (n + 1)
      ((_root_.SSet.toTop'.map (_root_.SSet.boundary.ι i)).hom x) = _ at he
    refine he.trans ?_
    apply ULift.ext
    exact hq
theorem range_toTopHomeo_boundary (n : ℕ) :
    Set.range (fun x : _root_.SSet.toTop'.obj (_root_.SSet.boundary n : _root_.SSet.{u}) ↦
      SimplexCategory.toTopHomeo' ⦋n⦌ ((_root_.SSet.toTop'.map (_root_.SSet.boundary n).ι).hom x)) =
        Set.ofPred (fun p : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦
          ∃ i : Fin (n + 1), p.weights i = 0) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact range_boundaryRealizationMap_subset n ⟨x, rfl⟩
  · intro p hp
    obtain ⟨x, hx⟩ := simplexBoundarySet_subset_range n
      (show (ULift.up p : SimplexCategory.toTop'.{u}.obj ⦋n⦌) ∈ simplexBoundarySet n from hp)
    refine ⟨x, ?_⟩
    exact congrArg ULift.down hx
end DifferentialGeometry.SSet
end
end
section
noncomputable section
open CategoryTheory Simplicial Opposite
open Convexity.StdSimplex (coordinateHomeomorph)
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  (K : Geometry.SimplicialComplex ℝ E) (s : Finset E) (hs : s ∈ K.faces)
  {n : ℕ} (hn : s.card = n + 1)
def orderedFaceRealizationHomeomorph :
    SSet.toTop'.obj (Δ[n] : SSet.{u}) ≃ₜ convexHull ℝ (s : Set E) :=
  (SimplexCategory.toTopHomeo' ⦋n⦌).trans
    ((coordinateHomeomorph ℝ (Fin (n + 1))).trans
      ((DifferentialGeometry.Simplex.reindexHomeomorph (s.orderIsoOfFin hn).toEquiv).trans
        (geometricFaceHomeomorphism K hs)))
@[simp]
theorem orderedFaceRealizationHomeomorph_apply (x : SSet.toTop'.obj (Δ[n] : SSet.{u})) :
    (orderedFaceRealizationHomeomorph K s hs hn x : E) =
      ∑ i, (SimplexCategory.toTopHomeo' ⦋n⦌ x).weights i • (s.orderEmbOfFin hn) i := by
  exact DifferentialGeometry.Simplex.vertexMap_reindex (s.orderIsoOfFin hn).toEquiv
    (fun i : s ↦ (i : E))
    (coordinateHomeomorph ℝ (Fin (n + 1)) (SimplexCategory.toTopHomeo' ⦋n⦌ x))
theorem orderedFaceCellMap_geometricRealizationMap_apply
    (x : SSet.toTop'.obj (Δ[n] : SSet.{u})) :
    geometricRealizationMap K
        (SSet.toTop'.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn) x) =
      geometricSimplexMap K
        (orderedSimplexOfFace K.toPreAbstractSimplicialComplex s hs hn).val
        (coordinateHomeomorph ℝ (Fin (n + 1)) (SimplexCategory.toTopHomeo' ⦋n⦌ x)) := by
  let a := (orderedSimplexOfFace K.toPreAbstractSimplicialComplex s hs hn).val
  have hu : (TopCat.toSSetObjEquiv' _ (op ⦋n⦌))
      ((sSetTopAdj'.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app _ a)
        (SimplexCategory.toTopHomeo' ⦋n⦌ x) =
      SSet.toTop'.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn) x := by
    change (((sSetTopAdj'.unit.app
      (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app (op ⦋n⦌) a).down).hom
        (ULift.up (SimplexCategory.toTopHomeo' ⦋n⦌ x)) = _
    rw [sSetTopAdj_unit_app_app_down']
    change SSet.toTop'.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn)
      ((SimplexCategory.toTopHomeo' ⦋n⦌).symm (SimplexCategory.toTopHomeo' ⦋n⦌ x)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [← hu]
  simpa only [Homeomorph.symm_apply_apply] using
    geometricRealizationMap_unit_apply K a
      (coordinateHomeomorph ℝ (Fin (n + 1)) (SimplexCategory.toTopHomeo' ⦋n⦌ x))
theorem orderedFaceCellMap_geometricRealizationMap :
    CategoryTheory.CategoryStruct.comp (SSet.toTop'.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn)) (geometricRealizationMap K) =
      CategoryTheory.CategoryStruct.comp ((TopCat.isoOfHomeo (orderedFaceRealizationHomeomorph K s hs hn)).hom) (DifferentialGeometry.TopCat.subspaceInclusion (Geometry.SimplicialComplex.convexHull_subset_space hs)) := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  change (geometricRealizationMap K
    (SSet.toTop'.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn) x) : E) =
      (orderedFaceRealizationHomeomorph K s hs hn x : E)
  rw [orderedFaceCellMap_geometricRealizationMap_apply,
    orderedFaceRealizationHomeomorph_apply]
  rfl
theorem orderedFaceRealizationHomeomorph_mem_costar_iff
    (x : SSet.toTop'.obj (Δ[n] : SSet.{u})) :
    (orderedFaceRealizationHomeomorph K s hs hn x : E) ∈ (geometricFaceCostar K s).space ↔
      coordinateHomeomorph ℝ (Fin (n + 1)) (SimplexCategory.toTopHomeo' ⦋n⦌ x) ∈
        DifferentialGeometry.Simplex.boundary (Fin (n + 1)) := by
  change DifferentialGeometry.Simplex.vertexMap (fun i : s ↦ (i : E))
    (DifferentialGeometry.Simplex.reindexHomeomorph (s.orderIsoOfFin hn).toEquiv
      (coordinateHomeomorph ℝ (Fin (n + 1)) (SimplexCategory.toTopHomeo' ⦋n⦌ x))) ∈
        (geometricFaceCostar K s).space ↔ _
  rw [vertexMap_mem_geometricFaceCostar_iff K hs,
    DifferentialGeometry.Simplex.reindexHomeomorph_mem_boundary]
theorem orderedFaceRealizationHomeomorph_mem_costar_iff_mem_boundary_range
    (x : SSet.toTop'.obj (Δ[n] : SSet.{u})) :
    (orderedFaceRealizationHomeomorph K s hs hn x : E) ∈ (geometricFaceCostar K s).space ↔
      x ∈ Set.range (SSet.toTop'.map (SSet.boundary n).ι) := by
  rw [orderedFaceRealizationHomeomorph_mem_costar_iff]
  have hr := DifferentialGeometry.SSet.range_toTopHomeo_boundary.{u} n
  constructor
  · intro hx
    have hx' : SimplexCategory.toTopHomeo' ⦋n⦌ x ∈ Set.range
        (fun y : SSet.toTop'.obj (SSet.boundary n : SSet.{u}) ↦
          SimplexCategory.toTopHomeo' ⦋n⦌ (SSet.toTop'.map (SSet.boundary n).ι y)) := by
      rw [hr]
      exact hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨y, (SimplexCategory.toTopHomeo' ⦋n⦌).injective hy⟩
  · rintro ⟨y, rfl⟩
    have hx : SimplexCategory.toTopHomeo' ⦋n⦌ (SSet.toTop'.map (SSet.boundary n).ι y) ∈
        Set.range (fun y : SSet.toTop'.obj (SSet.boundary n : SSet.{u}) ↦
          SimplexCategory.toTopHomeo' ⦋n⦌ (SSet.toTop'.map (SSet.boundary n).ι y)) := ⟨y, rfl⟩
    rwa [hr] at hx
theorem orderedFaceCellMap_geometricRealizationMap_mem_costar_iff
    (x : SSet.toTop'.obj (Δ[n] : SSet.{u})) :
    (geometricRealizationMap K
      (SSet.toTop'.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn) x) : E) ∈
        (geometricFaceCostar K s).space ↔
      x ∈ Set.range (SSet.toTop'.map (SSet.boundary n).ι) := by
  have he := congrArg Subtype.val
    (ConcreteCategory.congr_hom (orderedFaceCellMap_geometricRealizationMap K s hs hn) x)
  change (geometricRealizationMap K
    (SSet.toTop'.map (orderedFaceCellMap K.toPreAbstractSimplicialComplex s hs hn) x) : E) =
      (orderedFaceRealizationHomeomorph K s hs hn x : E) at he
  rw [he]
  exact orderedFaceRealizationHomeomorph_mem_costar_iff_mem_boundary_range K s hs hn x
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
noncomputable section
open CategoryTheory Simplicial
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {K L : Geometry.SimplicialComplex ℝ E}
omit [LinearOrder E] in
theorem geometricSpace_mono (h : K ≤ L) : K.space ⊆ L.space := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, h hs, hx⟩
def geometricInclusion (h : K ≤ L) : TopCat.of K.space ⟶ TopCat.of L.space :=
  TopCat.ofHom ⟨Set.inclusion (geometricSpace_mono h), continuous_subtype_val.subtype_mk _⟩
theorem geometricSingularMap_inclusion (h : K ≤ L) :
    CategoryTheory.CategoryStruct.comp (orderedInclusion h) (geometricSingularMap L) =
      CategoryTheory.CategoryStruct.comp (geometricSingularMap K) (TopCat.toSSet'.map (geometricInclusion h)) := by
  ext n s
  apply (TopCat.toSSetObjEquiv' (TopCat.of L.space) n).injective
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl
theorem geometricRealizationMap_inclusion (h : K ≤ L) :
    CategoryTheory.CategoryStruct.comp (SSet.toTop'.map (orderedInclusion h)) (geometricRealizationMap L) =
      CategoryTheory.CategoryStruct.comp (geometricRealizationMap K) (geometricInclusion h) := by
  apply (sSetTopAdj'.homEquiv _ _).injective
  rw [sSetTopAdj'.homEquiv_naturality_left, sSetTopAdj'.homEquiv_naturality_right]
  simp only [geometricRealizationMap, Equiv.apply_symm_apply]
  exact geometricSingularMap_inclusion h
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
noncomputable section
namespace DifferentialGeometry.Topology.SimplicialComplex
variable {ι : Type*}
section Geometry
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
theorem finite_geometricFace_induction (P : Geometry.SimplicialComplex 𝕜 E → Prop)
    (hEmpty : ∀ K, K.faces = ∅ → P K)
    (hFace : ∀ (K : Geometry.SimplicialComplex 𝕜 E) [Finite K.faces]
      (s : Finset E), s ∈ K.facets → P (geometricFaceCostar K s) → P K)
    (K : Geometry.SimplicialComplex 𝕜 E) [Finite K.faces] : P K := by
  generalize hn : Nat.card K.faces = n
  induction n using Nat.strong_induction_on generalizing K with
  | h n ih =>
    by_cases he : K.faces = ∅
    · exact hEmpty K he
    · obtain ⟨s, hs⟩ := (Set.toFinite K.faces).exists_maximal (Set.nonempty_iff_ne_empty.mpr he)
      have hfacet : s ∈ K.facets :=
        ⟨hs.1, fun _ ht hst ↦ Finset.Subset.antisymm hst (hs.2 ht hst)⟩
      apply hFace K s hfacet
      exact ih (Nat.card (geometricFaceCostar K s).faces)
        (by rw [← hn]; exact card_faceCostar_lt K.toPreAbstractSimplicialComplex s hs.1)
        (geometricFaceCostar K s) rfl
end Geometry
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial
universe u
namespace DifferentialGeometry.SSet
def isInitialOfIsEmptyNondegenerate (X : _root_.SSet.{u}) [IsEmpty X.N] : IsInitial X := by
  have hbot : (⊥ : X.Subcomplex) = ⊤ := by
    apply le_antisymm bot_le
    rw [_root_.SSet.N.subcomplex_le_iff]
    intro s
    exact isEmptyElim s
  have ht : IsInitial ((⊤ : X.Subcomplex) : _root_.SSet.{u}) := by
    rw [← hbot]
    exact _root_.SSet.Subcomplex.isInitialBot
  exact ht.ofIso (_root_.SSet.Subcomplex.topIso X)
theorem finite_cell_induction (P : _root_.SSet.{u} → Prop)
    (hInitial : ∀ X, IsInitial X → P X)
    (hCell : ∀ (n : ℕ) (X Y : _root_.SSet.{u})
      (g : (_root_.SSet.boundary n : _root_.SSet) ⟶ X)
      (r : (Δ[n] : _root_.SSet) ⟶ Y) (b : X ⟶ Y),
      IsPushout (_root_.SSet.boundary n).ι g r b →
      P (_root_.SSet.boundary n) → P X → P Y)
    (X : _root_.SSet.{u}) [X.Finite] : P X := by
  suffices ∀ d : ℕ, ∀ Y : _root_.SSet.{u}, Y.Finite → Y.HasDimensionLT d → P Y by
    obtain ⟨d, hd⟩ := X.hasDimensionLT_of_finite
    exact this d X inferInstance hd
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro Y hY hd
    generalize hn : Nat.card Y.N = n
    induction n using Nat.strong_induction_on generalizing Y with
    | h n ihn =>
      cases isEmpty_or_nonempty Y.N with
      | inl he =>
        have : IsEmpty Y.N := he
        exact hInitial Y (isInitialOfIsEmptyNondegenerate Y)
      | inr he =>
        have : Nonempty Y.N := he
        obtain ⟨s, hs⟩ := (Set.finite_univ : (Set.univ : Set Y.N).Finite).exists_maximal
          (Set.univ_nonempty)
        have hmax : IsMax s := fun t ht ↦ hs.2 (Set.mem_univ t) ht
        apply hCell s.dim (costar s) Y (costarAttachingMap s) (nondegenerateCellMap s)
          (costar s).ι (costar_cell_isPushout s hmax)
        · exact ih s.dim (Y.dim_lt_of_nonDegenerate ⟨_, s.nonDegenerate⟩ d)
            (_root_.SSet.boundary s.dim) inferInstance inferInstance
        · apply ihn (Nat.card (costar s : _root_.SSet).N)
            (by rw [← hn]; exact card_costar_nondegenerate_lt s) (costar s)
            inferInstance inferInstance rfl
end DifferentialGeometry.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {ι : Type u} [LinearOrder ι]
theorem isEmpty_orderedRealization (K : PreAbstractSimplicialComplex ι) (hK : K.faces = ∅) :
    IsEmpty (SSet.toTop'.obj (orderedSimplicialSet K)) := by
  let : IsEmpty (orderedSimplicialSet K).N := ⟨fun a => by
    have ha := a.simplex.prop
    change Finset.univ.image a.simplex.val.obj ∈ K.faces at ha
    rw [hK] at ha
    exact ha⟩
  have hI := (DifferentialGeometry.SSet.isInitialOfIsEmptyNondegenerate (orderedSimplicialSet K)).isInitialObj
    SSet.toTop'
  exact ⟨fun x => PEmpty.elim (hI.to (TopCat.of PEmpty.{u + 1}) x)⟩
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial
universe u
namespace DifferentialGeometry.SSet
private theorem compactSpace_pushout {A D X P : TopCat.{u}} {f : A ⟶ D} {g : A ⟶ X}
    {r : D ⟶ P} {b : X ⟶ P} (h : IsPushout f g r b)
    [CompactSpace D] [CompactSpace X] : CompactSpace P := by
  have hc : Continuous (Sum.elim r b) :=
    continuous_sum_dom.mpr ⟨r.hom.continuous, b.hom.continuous⟩
  apply Function.Surjective.compactSpace hc
  intro p
  rcases DifferentialGeometry.TopCat.Pushout.jointly_surjective h p with ⟨d, hd⟩ | ⟨x, hx⟩
  · exact ⟨Sum.inl d, hd⟩
  · exact ⟨Sum.inr x, hx⟩
instance compactSpace_realization (X : _root_.SSet.{u}) [X.Finite] :
    CompactSpace (_root_.SSet.toTop'.obj X) := by
  apply finite_cell_induction (fun Y ↦ CompactSpace (_root_.SSet.toTop'.obj Y)) ?_ ?_ X
  · intro Y hY
    let h : IsInitial (_root_.SSet.toTop'.obj Y) := hY.isInitialObj _root_.SSet.toTop'
    let : IsEmpty (_root_.SSet.toTop'.obj Y) :=
      ⟨fun y ↦ PEmpty.elim (h.to (TopCat.of PEmpty.{u + 1}) y)⟩
    infer_instance
  · intro n Y Z g r b h _ hY
    let : CompactSpace (_root_.SSet.toTop'.obj Y) := hY
    let : CompactSpace (_root_.SSet.toTop'.obj (Δ[n] : _root_.SSet.{u})) :=
      (SimplexCategory.toTopHomeo' ⦋n⦌).symm.compactSpace
    exact compactSpace_pushout (h.map _root_.SSet.toTop')
end DifferentialGeometry.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
theorem geometricRealizationMap_injective (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Function.Injective (geometricRealizationMap K) := by
  apply finite_geometricFace_induction
    (fun L : Geometry.SimplicialComplex ℝ E => Function.Injective (geometricRealizationMap L)) ?_ ?_ K
  · intro L hL
    let : IsEmpty (SSet.toTop'.obj (orderedSimplicialSet L.toPreAbstractSimplicialComplex)) :=
      isEmpty_orderedRealization _ hL
    exact Function.injective_of_subsingleton _
  · intro L _ s hs hOld
    let n := s.card - 1
    have hn : s.card = n + 1 :=
      (Nat.sub_add_cancel (Finset.card_pos.mpr (L.nonempty_of_mem_faces hs.1))).symm
    have hmax : IsMax (⟨s, hs.1⟩ : L.faces) := by
      intro t ht
      exact (hs.2 t.prop ht).symm.le
    have hP := (orderedFaceAttachment_isPushout L.toPreAbstractSimplicialComplex s hs.1 hn hmax).map
      SSet.toTop'
    apply DifferentialGeometry.TopCat.Pushout.injective_of_cell_overlap hP (geometricRealizationMap L)
    · intro x y hxy
      apply (orderedFaceRealizationHomeomorph L s hs.1 hn).injective
      apply Subtype.ext
      have he (z : SSet.toTop'.obj (Δ[n] : SSet.{u})) :=
        congrArg Subtype.val (ConcreteCategory.congr_hom
          (orderedFaceCellMap_geometricRealizationMap L s hs.1 hn) z)
      exact (he x).symm.trans ((congrArg Subtype.val hxy).trans (he y))
    · intro x y hxy
      apply hOld
      apply Subtype.ext
      have he (z : SSet.toTop'.obj
          (orderedSimplicialSet (geometricFaceCostar L s).toPreAbstractSimplicialComplex)) :=
        congrArg Subtype.val (ConcreteCategory.congr_hom
          (geometricRealizationMap_inclusion (geometricFaceCostar_le L s)) z)
      exact (he x).symm.trans ((congrArg Subtype.val hxy).trans (he y))
    · intro x y hxy
      apply (orderedFaceCellMap_geometricRealizationMap_mem_costar_iff L s hs.1 hn x).mp
      have he := congrArg Subtype.val (ConcreteCategory.congr_hom
        (geometricRealizationMap_inclusion (geometricFaceCostar_le L s)) y)
      have hval := (congrArg Subtype.val hxy).trans he
      exact hval.symm ▸ (geometricRealizationMap (geometricFaceCostar L s) y).prop
def geometricRealizationHomeomorphism (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    SSet.toTop'.obj (orderedSimplicialSet K.toPreAbstractSimplicialComplex) ≃ₜ K.space :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (geometricRealizationMap K)
      ⟨geometricRealizationMap_injective K, geometricRealizationMap_surjective K⟩)
    (geometricRealizationMap K).hom.continuous
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
open Finset
namespace DifferentialGeometry.Topology.SimplicialComplex
noncomputable section
variable {ι : Type*} (K : PreAbstractSimplicialComplex ι) [Finite K.faces]
def faceEulerChar : ℤ := ∑ s ∈ (Set.toFinite K.faces).toFinset, -(-1 : ℤ) ^ s.card
theorem faceEulerChar_eq_sum (d : ℕ) (hd : ∀ s ∈ K, s.card ≤ d) :
    faceEulerChar K = ∑ n ∈ range (d + 1), -(-1 : ℤ) ^ n * (facesOfCard K n).card := by
  classical
  have hmap : ∀ s ∈ (Set.toFinite K.faces).toFinset, s.card ∈ range (d + 1) := by
    intro s hs
    exact mem_range.mpr (Nat.lt_succ_of_le (hd s ((Set.toFinite K.faces).mem_toFinset.mp hs)))
  unfold faceEulerChar
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro n hn
  change (∑ s ∈ facesOfCard K n, -(-1 : ℤ) ^ s.card) = _
  calc
    _ = ∑ _s ∈ facesOfCard K n, -(-1 : ℤ) ^ n := by
      apply sum_congr rfl
      intro s hs
      rw [((mem_facesOfCard K).mp hs).2]
    _ = _ := by simp [mul_comm]
end
end DifferentialGeometry.Topology.SimplicialComplex
end
section
noncomputable section
open Convexity.StdSimplex
namespace DifferentialGeometry.Simplex
def face {n : ℕ} (i : Fin (n + 2)) : Set (coordinateSet ℝ (Fin (n + 2))) :=
  {p | p.val i = 0}
theorem map_succAbove_apply_pivot {n : ℕ} (i : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) :
    (coordinateMap i.succAbove p).val i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove p i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  simp [Fin.succAbove_ne]
theorem map_succAbove_apply_image {n : ℕ} (i : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) (j : Fin (n + 1)) :
    (coordinateMap i.succAbove p).val (i.succAbove j) = p.val j := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove p (i.succAbove j) = p.val j
  rw [FunOnFinite.linearMap_apply_apply]
  simp only [Fin.succAbove_right_inj, Finset.filter_eq', Finset.mem_univ,
    ite_true, Finset.sum_singleton]
  rfl
def faceInsert {n : ℕ} (i : Fin (n + 2)) :
    C(coordinateSet ℝ (Fin (n + 1)), face i) :=
  ⟨fun p ↦ ⟨coordinateMap i.succAbove p, map_succAbove_apply_pivot i p⟩,
    (continuous_coordinateMap i.succAbove).subtype_mk _⟩
def faceDelete {n : ℕ} (i : Fin (n + 2)) :
    C(face i, coordinateSet ℝ (Fin (n + 1))) :=
  ⟨fun p ↦ ⟨fun j ↦ p.val.val (i.succAbove j),
    ⟨fun j ↦ p.val.property.1 _, by
      have hp := p.val.property.2
      rw [Fin.sum_univ_succAbove _ i, p.property, zero_add] at hp
      exact hp⟩⟩, by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact (continuous_apply (i.succAbove j)).comp
      (continuous_subtype_val.comp continuous_subtype_val)⟩
@[simp]
theorem faceDelete_faceInsert {n : ℕ} (i : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) : faceDelete i (faceInsert i p) = p := by
  apply Subtype.ext
  funext j
  exact map_succAbove_apply_image i p j
@[simp]
theorem faceInsert_faceDelete {n : ℕ} (i : Fin (n + 2)) (p : face i) :
    faceInsert i (faceDelete i p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases hji : j = i
  · subst j
    exact (map_succAbove_apply_pivot i _).trans p.property.symm
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hji
    exact map_succAbove_apply_image i _ j
def faceHomeomorph {n : ℕ} (i : Fin (n + 2)) :
    coordinateSet ℝ (Fin (n + 1)) ≃ₜ face i where
  toFun := faceInsert i
  invFun := faceDelete i
  left_inv := faceDelete_faceInsert i
  right_inv := faceInsert_faceDelete i
  continuous_toFun := (faceInsert i).continuous
  continuous_invFun := (faceDelete i).continuous
end DifferentialGeometry.Simplex
end
end
section
noncomputable section
open CategoryTheory Opposite Simplicial
open Convexity.StdSimplex
universe u
namespace DifferentialGeometry.SSet
private def coordinateRealizationHomeomorph (n : SimplexCategory) :
    _root_.SSet.toTop'.obj (_root_.SSet.stdSimplex.obj n : _root_.SSet.{u}) ≃ₜ
      coordinateSet ℝ (Fin (n.len + 1)) :=
  (SimplexCategory.toTopHomeo' n).trans (coordinateHomeomorph ℝ _)
private theorem coordinateHomeomorph_symm_map {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J) (p : coordinateSet ℝ I) :
    (coordinateHomeomorph ℝ J).symm (coordinateMap f p) =
      Convexity.StdSimplex.map f ((coordinateHomeomorph ℝ I).symm p) := by
  change (coordinateEquiv ℝ J).symm (coordinateMap f p) =
    Convexity.StdSimplex.map f ((coordinateEquiv ℝ I).symm p)
  apply (coordinateEquiv ℝ J).injective
  rw [Equiv.apply_symm_apply, coordinateEquiv_map, Equiv.apply_symm_apply]
private theorem coordinateRealizationHomeomorph_symm_naturality_apply
    {n m : SimplexCategory} (f : n ⟶ m) (p : coordinateSet ℝ (Fin (n.len + 1))) :
    (coordinateRealizationHomeomorph m).symm (coordinateMap f p) =
      _root_.SSet.toTop'.{u}.map (_root_.SSet.stdSimplex.map f)
        ((coordinateRealizationHomeomorph n).symm p) := by
  change (SimplexCategory.toTopHomeo' m).symm
    ((coordinateHomeomorph ℝ _).symm (coordinateMap f p)) = _
  rw [coordinateHomeomorph_symm_map]
  exact SimplexCategory.toTopHomeo_symm_naturality_apply' f _
def boundaryFaceMap {n : ℕ} (i : Fin (n + 2)) :
    C(coordinateSet ℝ (Fin (n + 1)),
      _root_.SSet.toTop'.obj (_root_.SSet.boundary (n + 1) : _root_.SSet.{u})) :=
  (_root_.SSet.toTop'.map (_root_.SSet.boundary.ι i)).hom.comp
    ⟨(coordinateRealizationHomeomorph ⦋n⦌).symm,
      (coordinateRealizationHomeomorph ⦋n⦌).symm.continuous⟩
theorem boundaryFaceMap_ambient {n : ℕ} (i : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) :
    boundaryRealizationMap (n + 1) (boundaryFaceMap.{u} i p) =
      ULift.up ((coordinateHomeomorph ℝ _).symm (coordinateMap i.succAbove p)) := by
  have h := ConcreteCategory.congr_hom (boundaryRealizationMap_face.{u} i)
    ((coordinateRealizationHomeomorph ⦋n⦌).symm p)
  change boundaryRealizationMap (n + 1) (boundaryFaceMap i p) =
    (SimplexCategory.toTop'.map (SimplexCategory.δ i)).hom
      ((_root_.SSet.toTopSimplex'.hom.app ⦋n⦌).hom
        ((coordinateRealizationHomeomorph ⦋n⦌).symm p)) at h
  have hp : (_root_.SSet.toTopSimplex'.hom.app ⦋n⦌).hom
      ((coordinateRealizationHomeomorph ⦋n⦌).symm p) =
        ULift.up ((coordinateHomeomorph ℝ _).symm p) := by
    apply ULift.ext
    exact (SimplexCategory.toTopHomeo' ⦋n⦌).apply_symm_apply _
  rw [hp] at h
  exact h.trans (congrArg ULift.up (coordinateHomeomorph_symm_map i.succAbove p).symm)
private theorem boundary_face_overlap_morphism {n : ℕ}
    (i : Fin (n + 3)) (j : Fin (n + 2)) :
    CategoryTheory.CategoryStruct.comp (_root_.SSet.stdSimplex.map (SimplexCategory.δ j)) (_root_.SSet.boundary.ι.{u} i) =
      CategoryTheory.CategoryStruct.comp (_root_.SSet.stdSimplex.map (SimplexCategory.δ (j.predAbove i))) (_root_.SSet.boundary.ι (i.succAbove j)) := by
  apply (cancel_mono (_root_.SSet.boundary (n + 2)).ι).mp
  rw [Category.assoc, Category.assoc, _root_.SSet.boundary.ι_ι, _root_.SSet.boundary.ι_ι]
  change CategoryTheory.CategoryStruct.comp (_root_.SSet.stdSimplex.map (SimplexCategory.δ j)) (_root_.SSet.stdSimplex.map (SimplexCategory.δ i)) =
    CategoryTheory.CategoryStruct.comp (_root_.SSet.stdSimplex.map (SimplexCategory.δ (j.predAbove i))) (_root_.SSet.stdSimplex.map (SimplexCategory.δ (i.succAbove j)))
  have hc : CategoryTheory.CategoryStruct.comp (SimplexCategory.δ j) (SimplexCategory.δ i) =
      CategoryTheory.CategoryStruct.comp (SimplexCategory.δ (j.predAbove i)) (SimplexCategory.δ (i.succAbove j)) := by
    ext k
    exact congrArg Fin.val (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
  exact (_root_.SSet.stdSimplex.map_comp _ _).symm.trans
    ((congrArg (fun f ↦ _root_.SSet.stdSimplex.map f) hc).trans
      (_root_.SSet.stdSimplex.map_comp _ _))
theorem boundaryFaceMap_overlap {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 1))) :
    boundaryFaceMap.{u} i (coordinateMap j.succAbove p) =
      boundaryFaceMap (i.succAbove j) (coordinateMap (j.predAbove i).succAbove p) := by
  change (_root_.SSet.toTop'.map (_root_.SSet.boundary.ι i)).hom
      ((coordinateRealizationHomeomorph ⦋n + 1⦌).symm (coordinateMap j.succAbove p)) =
    (_root_.SSet.toTop'.map (_root_.SSet.boundary.ι (i.succAbove j))).hom
      ((coordinateRealizationHomeomorph ⦋n + 1⦌).symm
        (coordinateMap (j.predAbove i).succAbove p))
  have hl := coordinateRealizationHomeomorph_symm_naturality_apply.{u} (SimplexCategory.δ j) p
  have hr := coordinateRealizationHomeomorph_symm_naturality_apply.{u}
    (SimplexCategory.δ (j.predAbove i)) p
  change (coordinateRealizationHomeomorph ⦋n + 1⦌).symm (coordinateMap j.succAbove p) = _ at hl
  change (coordinateRealizationHomeomorph ⦋n + 1⦌).symm
    (coordinateMap (j.predAbove i).succAbove p) = _ at hr
  rw [hl, hr]
  have h := congrArg (fun f ↦ _root_.SSet.toTop'.map f) (boundary_face_overlap_morphism.{u} i j)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h ((coordinateRealizationHomeomorph ⦋n⦌).symm p)
private theorem coordinate_faceDelete_map {n : ℕ} (i : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 2))) (hi : p.val i = 0) :
    coordinateMap i.succAbove (DifferentialGeometry.Simplex.faceDelete i ⟨p, hi⟩) = p :=
  congrArg Subtype.val (DifferentialGeometry.Simplex.faceInsert_faceDelete i ⟨p, hi⟩)
theorem boundaryFaceMap_delete_eq {n : ℕ} (i j : Fin (n + 2))
    (p : coordinateSet ℝ (Fin (n + 2))) (hi : p.val i = 0) (hj : p.val j = 0) :
    boundaryFaceMap.{u} i (DifferentialGeometry.Simplex.faceDelete i ⟨p, hi⟩) =
      boundaryFaceMap j (DifferentialGeometry.Simplex.faceDelete j ⟨p, hj⟩) := by
  by_cases hji : j = i
  · subst j
    rfl
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hji
  let q := DifferentialGeometry.Simplex.faceDelete i ⟨p, hi⟩
  have hq : q.val j = 0 := hj
  cases n with
  | zero =>
    have he : q.val j = 1 := by
      have hs := q.property.2
      change (∑ k : Fin 1, q.val k) = 1 at hs
      simpa only [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) j] using hs
    exact False.elim (zero_ne_one (hq.symm.trans he))
  | succ n =>
    let z := DifferentialGeometry.Simplex.faceDelete j ⟨q, hq⟩
    have hz : coordinateMap j.succAbove z = q := coordinate_faceDelete_map j q hq
    have hother : DifferentialGeometry.Simplex.faceDelete (i.succAbove j) ⟨p, hj⟩ =
        coordinateMap (j.predAbove i).succAbove z := by
      apply (DifferentialGeometry.Simplex.faceHomeomorph (i.succAbove j)).injective
      apply Subtype.ext
      change coordinateMap (i.succAbove j).succAbove
        (DifferentialGeometry.Simplex.faceDelete (i.succAbove j) ⟨p, hj⟩) =
          coordinateMap (i.succAbove j).succAbove (coordinateMap (j.predAbove i).succAbove z)
      rw [coordinate_faceDelete_map]
      calc
        p = coordinateMap i.succAbove q := (coordinate_faceDelete_map i p hi).symm
        _ = coordinateMap i.succAbove (coordinateMap j.succAbove z) := congrArg _ hz.symm
        _ = _ := by
          rw [coordinateMap_comp_apply, coordinateMap_comp_apply]
          congr 1
          funext k
          exact (Fin.succAbove_succAbove_succAbove_predAbove i j k).symm
    rw [hother]
    change boundaryFaceMap i q = _
    rw [← hz]
    exact boundaryFaceMap_overlap i j z
instance isEmpty_simplexBoundarySet_zero : IsEmpty (simplexBoundarySet.{u} 0) :=
  ⟨fun p ↦ by
    obtain ⟨i, hi⟩ := p.property
    have hs := p.val.down.total_of_fintype
    change (∑ j : Fin 1, p.val.down.weights j) = 1 at hs
    have he : p.val.down.weights i = 1 := by
      simpa only [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) i] using hs
    exact zero_ne_one (hi.symm.trans he)⟩
instance isEmpty_realization_boundary_zero :
    IsEmpty (_root_.SSet.toTop'.obj (_root_.SSet.boundary 0 : _root_.SSet.{u})) :=
  ⟨fun x ↦ isEmptyElim (boundaryRealizationLift 0 x)⟩
private def boundaryInverseSuccPoint (n : ℕ) (p : simplexBoundarySet.{u} (n + 1)) :
    _root_.SSet.toTop'.obj (_root_.SSet.boundary (n + 1) : _root_.SSet.{u}) :=
  boundaryFaceMap p.property.choose
    (DifferentialGeometry.Simplex.faceDelete p.property.choose
      ⟨coordinateHomeomorph ℝ _ p.val.down, p.property.choose_spec⟩)
private theorem boundaryInverseSuccPoint_face (n : ℕ) (p : simplexBoundarySet.{u} (n + 1))
    (i : Fin (n + 2)) (hi : p.val.down.weights i = 0) :
    boundaryInverseSuccPoint n p = boundaryFaceMap i
      (DifferentialGeometry.Simplex.faceDelete i ⟨coordinateHomeomorph ℝ _ p.val.down, hi⟩) :=
  boundaryFaceMap_delete_eq _ _ _ _ _
private theorem continuous_boundaryInverseSuccPoint (n : ℕ) :
    Continuous (boundaryInverseSuccPoint.{u} n) := by
  let F (i : Fin (n + 2)) : Set (simplexBoundarySet.{u} (n + 1)) :=
    {p | p.val.down.weights i = 0}
  have hcover : ⋃ i, F i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    exact Set.mem_iUnion.mpr p.property
  have hclosed (i : Fin (n + 2)) : IsClosed (F i) := by
    have hc : Continuous (fun p : simplexBoundarySet.{u} (n + 1) ↦ p.val.down.weights i) := by
      have hv : Continuous (fun p : simplexBoundarySet.{u} (n + 1) ↦
          (p.val.down : Convexity.StdSimplex ℝ (Fin (n + 2)))) := by fun_prop
      exact (continuous_weights_apply ℝ i).comp hv
    exact isClosed_eq hc continuous_const
  apply (locallyFinite_of_finite F).continuous hcover hclosed
  intro i
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (fun p : F i ↦ boundaryInverseSuccPoint n p.val) =
      fun p : F i ↦ boundaryFaceMap i
        (DifferentialGeometry.Simplex.faceDelete i
          ⟨coordinateHomeomorph ℝ _ p.val.val.down, p.property⟩) := by
    funext p
    exact boundaryInverseSuccPoint_face n p.val i p.property
  change Continuous (fun p : F i ↦ boundaryInverseSuccPoint n p.val)
  rw [he]
  apply (boundaryFaceMap i).continuous.comp
  apply (DifferentialGeometry.Simplex.faceDelete i).continuous.comp
  have hv : Continuous (fun p : F i ↦
      (coordinateHomeomorph ℝ _ p.val.val.down : coordinateSet ℝ (Fin (n + 2)))) :=
    (coordinateHomeomorph ℝ _).continuous.comp (by fun_prop)
  exact hv.subtype_mk _
def boundaryRealizationInverse (n : ℕ) :
    C(simplexBoundarySet.{u} n,
      _root_.SSet.toTop'.obj (_root_.SSet.boundary n : _root_.SSet.{u})) :=
  match n with
  | 0 => ⟨fun p ↦ isEmptyElim p,
      continuous_iff_continuousAt.mpr (fun p ↦ isEmptyElim p)⟩
  | n + 1 => ⟨boundaryInverseSuccPoint n, continuous_boundaryInverseSuccPoint n⟩
theorem boundaryRealizationInverse_face {n : ℕ} (p : simplexBoundarySet.{u} (n + 1))
    (i : Fin (n + 2)) (hi : p.val.down.weights i = 0) :
    boundaryRealizationInverse (n + 1) p =
      boundaryFaceMap i
        (DifferentialGeometry.Simplex.faceDelete i ⟨coordinateHomeomorph ℝ _ p.val.down, hi⟩) :=
  boundaryInverseSuccPoint_face n p i hi
@[simp]
theorem boundaryRealizationLift_inverse (n : ℕ) (p : simplexBoundarySet.{u} n) :
    boundaryRealizationLift n (boundaryRealizationInverse n p) = p := by
  cases n with
  | zero => exact isEmptyElim p
  | succ n =>
    obtain ⟨i, hi⟩ := p.property
    rw [boundaryRealizationInverse_face p i hi]
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (boundaryRealizationLift_inclusion (n + 1))
      (boundaryFaceMap i
        (DifferentialGeometry.Simplex.faceDelete i ⟨coordinateHomeomorph ℝ _ p.val.down, hi⟩))
    refine h.trans ((boundaryFaceMap_ambient i _).trans ?_)
    apply ULift.ext
    exact (congrArg (coordinateHomeomorph ℝ _).symm
      (coordinate_faceDelete_map i (coordinateHomeomorph ℝ _ p.val.down) hi)).trans
        ((coordinateHomeomorph ℝ _).symm_apply_apply p.val.down)
theorem boundaryRealizationInverse_boundaryFaceMap {n : ℕ} (i : Fin (n + 2))
    (q : coordinateSet ℝ (Fin (n + 1))) :
    boundaryRealizationInverse (n + 1)
        (boundaryRealizationLift (n + 1) (boundaryFaceMap.{u} i q)) = boundaryFaceMap i q := by
  let p := boundaryRealizationLift (n + 1) (boundaryFaceMap.{u} i q)
  have hp : coordinateHomeomorph ℝ _ p.val.down = coordinateMap i.succAbove q := by
    have h := congrArg ULift.down ((ConcreteCategory.congr_hom
      (boundaryRealizationLift_inclusion (n + 1)) (boundaryFaceMap i q)).trans
        (boundaryFaceMap_ambient i q))
    exact (congrArg (coordinateHomeomorph ℝ _) h).trans
      ((coordinateHomeomorph ℝ _).apply_symm_apply _)
  have hpi : p.val.down.weights i = 0 := by
    change (coordinateHomeomorph ℝ _ p.val.down).val i = 0
    rw [hp]
    exact DifferentialGeometry.Simplex.map_succAbove_apply_pivot i q
  rw [boundaryRealizationInverse_face p i hpi]
  have hface :
      (⟨coordinateHomeomorph ℝ _ p.val.down, hpi⟩ : DifferentialGeometry.Simplex.face i) =
        DifferentialGeometry.Simplex.faceInsert i q :=
    Subtype.ext hp
  rw [hface, DifferentialGeometry.Simplex.faceDelete_faceInsert]
theorem boundaryRealization_hom_ext {n : ℕ} {X : TopCat.{u}}
    {f g : _root_.SSet.toTop'.obj (_root_.SSet.boundary (n + 1) : _root_.SSet.{u}) ⟶ X}
    (h : ∀ i : Fin (n + 2), CategoryTheory.CategoryStruct.comp (_root_.SSet.toTop'.map (_root_.SSet.boundary.ι i)) (f) =
      CategoryTheory.CategoryStruct.comp (_root_.SSet.toTop'.map (_root_.SSet.boundary.ι i)) (g)) : f = g := by
  apply (sSetTopAdj'.homEquiv _ _).injective
  apply _root_.SSet.boundary.hom_ext
  intro i
  have he := congrArg (sSetTopAdj'.homEquiv Δ[n] X) (h i)
  simpa only [sSetTopAdj'.homEquiv_naturality_left] using he
@[simp]
theorem boundaryRealizationInverse_lift (n : ℕ)
    (x : _root_.SSet.toTop'.obj (_root_.SSet.boundary n : _root_.SSet.{u})) :
    boundaryRealizationInverse n (boundaryRealizationLift n x) = x := by
  cases n with
  | zero => exact isEmptyElim x
  | succ n =>
    have he : CategoryTheory.CategoryStruct.comp (boundaryRealizationLift (n + 1)) (TopCat.ofHom (boundaryRealizationInverse (n + 1))) = 𝟙 _ := by
      apply boundaryRealization_hom_ext
      intro i
      apply TopCat.ext
      intro y
      have h := boundaryRealizationInverse_boundaryFaceMap i
        ((coordinateRealizationHomeomorph ⦋n⦌) y)
      change boundaryRealizationInverse (n + 1)
          (boundaryRealizationLift (n + 1)
            ((_root_.SSet.toTop'.map (_root_.SSet.boundary.ι i)).hom
              ((coordinateRealizationHomeomorph ⦋n⦌).symm
                ((coordinateRealizationHomeomorph ⦋n⦌) y)))) =
        (_root_.SSet.toTop'.map (_root_.SSet.boundary.ι i)).hom
          ((coordinateRealizationHomeomorph ⦋n⦌).symm
            ((coordinateRealizationHomeomorph ⦋n⦌) y)) at h
      rw [Homeomorph.symm_apply_apply] at h
      exact h
    exact ConcreteCategory.congr_hom he x
def boundaryRealizationHomeomorph (n : ℕ) :
    _root_.SSet.toTop'.obj (_root_.SSet.boundary n : _root_.SSet.{u}) ≃ₜ simplexBoundarySet n where
  toFun := boundaryRealizationLift n
  invFun := boundaryRealizationInverse n
  left_inv := boundaryRealizationInverse_lift n
  right_inv := boundaryRealizationLift_inverse n
  continuous_toFun := (boundaryRealizationLift n).hom.continuous
  continuous_invFun := (boundaryRealizationInverse n).continuous
theorem boundaryRealizationHomeomorph_ambient (n : ℕ)
    (x : _root_.SSet.toTop'.obj (_root_.SSet.boundary n : _root_.SSet.{u})) :
    (boundaryRealizationHomeomorph n x).val = boundaryRealizationMap n x :=
  ConcreteCategory.congr_hom (boundaryRealizationLift_inclusion n) x
end DifferentialGeometry.SSet
end
end
section
noncomputable section
universe u v
open Convexity.StdSimplex
namespace DifferentialGeometry.Simplex
variable (I : Type v) [Fintype I]
def uliftHomeomorph : ULift.{u} (coordinateSet ℝ I) ≃ₜ coordinateSet ℝ (ULift.{u} I) where
  toFun p := ⟨fun i ↦ p.down.val i.down, ⟨fun i ↦ p.down.property.1 i.down, by
    exact (Equiv.ulift.sum_comp p.down.val).trans p.down.property.2⟩⟩
  invFun q := ULift.up ⟨fun i ↦ q.val (ULift.up i), ⟨fun i ↦ q.property.1 (ULift.up i), by
    exact (Equiv.ulift.symm.sum_comp q.val).trans q.property.2⟩⟩
  left_inv p := rfl
  right_inv q := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply i.down).comp (continuous_subtype_val.comp continuous_uliftDown)
  continuous_invFun := by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (ULift.up i)).comp continuous_subtype_val
theorem uliftHomeomorph_mem_boundary (p : ULift.{u} (coordinateSet ℝ I)) :
    p.down ∈ boundary I ↔ uliftHomeomorph I p ∈ boundary (ULift.{u} I) := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨ULift.up i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.down, hi⟩
def boundaryUliftHomeomorph :
    {p : ULift.{u} (coordinateSet ℝ I) // p.down ∈ boundary I} ≃ₜ boundary (ULift.{u} I) :=
  (uliftHomeomorph I).subtype (uliftHomeomorph_mem_boundary I)
end DifferentialGeometry.Simplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Topology
universe u
open Convexity.StdSimplex
namespace DifferentialGeometry.Simplex.Attachment
variable {I : Type u} [Fintype I] [Nonempty I]
def boundaryι : TopCat.of (boundary I) ⟶ TopCat.of (coordinateSet ℝ I) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
omit [Nonempty I] in
theorem isClosedEmbedding_boundaryι : IsClosedEmbedding (boundaryι (I := I)) :=
  isClosed_boundary.isClosedEmbedding_subtypeVal
variable {X P : TopCat.{u}} {g : TopCat.of (boundary I) ⟶ X}
  {r : TopCat.of (coordinateSet ℝ I) ⟶ P} {b : X ⟶ P}
  (h : IsPushout boundaryι g r b)
def puncturedNeighborhood : Set P := {p | p ≠ r coordinateBarycenter}
include h
theorem inl_eq_barycenter_iff (d : coordinateSet ℝ I) :
    r d = r coordinateBarycenter ↔ d = coordinateBarycenter := by
  constructor
  · intro hd
    rcases (DifferentialGeometry.TopCat.Pushout.inl_eq_inl_iff h Subtype.val_injective
      d coordinateBarycenter).mp hd with hd | ⟨_, a, _, _, ha⟩
    · exact hd
    · exact (boundary_ne_barycenter a.property ha.symm).elim
  · rintro rfl
    rfl
theorem inr_ne_barycenter (x : X) : b x ≠ r coordinateBarycenter := by
  intro hx
  obtain ⟨a, ha, _⟩ := (DifferentialGeometry.TopCat.Pushout.inl_eq_inr_iff h Subtype.val_injective
    coordinateBarycenter x).mp hx.symm
  exact boundary_ne_barycenter a.property ha
theorem preimage_inl_puncturedNeighborhood :
    r ⁻¹' puncturedNeighborhood (r := r) = punctured I := by
  ext d
  exact not_congr (inl_eq_barycenter_iff h d)
theorem preimage_inr_puncturedNeighborhood :
    b ⁻¹' puncturedNeighborhood (r := r) = Set.univ :=
  Set.eq_univ_of_forall (inr_ne_barycenter h)
theorem isOpen_puncturedNeighborhood : IsOpen (puncturedNeighborhood (r := r)) := by
  rw [DifferentialGeometry.TopCat.Pushout.isOpen_iff_preimages h,
    preimage_inl_puncturedNeighborhood h, preimage_inr_puncturedNeighborhood h]
  exact ⟨isOpen_punctured, isOpen_univ⟩
def cellToNeighborhood : C(punctured I, puncturedNeighborhood (r := r)) :=
  ⟨fun d ↦ ⟨r d.val, fun hd ↦ d.property ((inl_eq_barycenter_iff h d.val).mp hd)⟩,
    (r.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
def oldToNeighborhood : C(X, puncturedNeighborhood (r := r)) :=
  ⟨fun x ↦ ⟨b x, inr_ne_barycenter h x⟩, b.hom.continuous.subtype_mk _⟩
def neighborhoodQuotient : C(punctured I ⊕ X, puncturedNeighborhood (r := r)) :=
  ⟨Sum.elim (cellToNeighborhood h) (oldToNeighborhood h),
    (cellToNeighborhood h).continuous.sumElim (oldToNeighborhood h).continuous⟩
theorem cellToNeighborhood_boundary (a : boundary I) :
    cellToNeighborhood h (boundaryInclusion a) = oldToNeighborhood h (g a) := by
  apply Subtype.ext
  change r a.val = b (g a)
  exact ConcreteCategory.congr_hom h.w a
theorem isQuotientMap_neighborhoodQuotient : IsQuotientMap (neighborhoodQuotient h) := by
  refine ⟨?_, ?_⟩
  · apply IsCoinducing.of_isOpen_preimage_iff_isOpen
    intro s
    constructor
    · intro hs
      have hparts := isOpen_sum_iff.mp hs
      apply (isOpen_puncturedNeighborhood h).isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr
      apply (DifferentialGeometry.TopCat.Pushout.isOpen_iff_preimages h _).mpr
      constructor
      · have heq : r ⁻¹' (Subtype.val '' s) =
            Subtype.val '' ((cellToNeighborhood h) ⁻¹' s) := by
          ext d
          constructor
          · rintro ⟨p, hp, hpd⟩
            have hd : d ∈ punctured I := by
              intro he
              exact p.property (hpd.trans (congrArg r he))
            refine ⟨⟨d, hd⟩, ?_, rfl⟩
            have he : cellToNeighborhood h ⟨d, hd⟩ = p := Subtype.ext hpd.symm
            exact show cellToNeighborhood h ⟨d, hd⟩ ∈ s from he.symm ▸ hp
          · rintro ⟨d, hd, rfl⟩
            exact ⟨cellToNeighborhood h d, hd, rfl⟩
        rw [heq]
        exact isOpen_punctured.isOpenMap_subtype_val _ hparts.1
      · have heq : b ⁻¹' (Subtype.val '' s) = (oldToNeighborhood h) ⁻¹' s := by
          ext x
          constructor
          · rintro ⟨p, hp, hpx⟩
            have he : oldToNeighborhood h x = p := Subtype.ext hpx.symm
            exact show oldToNeighborhood h x ∈ s from he.symm ▸ hp
          · intro hx
            exact ⟨oldToNeighborhood h x, hx, rfl⟩
        rw [heq]
        exact hparts.2
    · exact fun hs ↦ hs.preimage (neighborhoodQuotient h).continuous
  · intro p
    rcases DifferentialGeometry.TopCat.Pushout.jointly_surjective h p.val with ⟨d, hd⟩ | ⟨x, hx⟩
    · have hdc : d ∈ punctured I := by
        intro he
        exact p.property (hd.symm.trans (congrArg r he))
      exact ⟨Sum.inl ⟨d, hdc⟩, Subtype.ext hd⟩
    · exact ⟨Sum.inr x, Subtype.ext hx⟩
private def retractionOnSum : C(punctured I ⊕ X, X) :=
  ⟨Sum.elim (fun d ↦ g (radialRetraction d)) id,
    (g.hom.continuous.comp radialRetraction.continuous).sumElim continuous_id⟩
omit h in
private theorem retractionOnSum_boundary (a : boundary I) :
    retractionOnSum (g := g) (Sum.inl (boundaryInclusion a)) = g a := by
  change g (radialRetraction (boundaryInclusion a)) = g a
  rw [radialRetraction_boundary]
private theorem retractionOnSum_fiber (z z' : punctured I ⊕ X)
    (hz : neighborhoodQuotient h z = neighborhoodQuotient h z') :
    retractionOnSum (g := g) z = retractionOnSum (g := g) z' := by
  have he := congrArg Subtype.val hz
  rcases z with d | x <;> rcases z' with e | y
  · rcases (DifferentialGeometry.TopCat.Pushout.inl_eq_inl_iff h Subtype.val_injective d.val e.val).mp he
      with hde | ⟨a, a', haa', ha, ha'⟩
    · exact congrArg (fun d ↦ retractionOnSum (g := g) (Sum.inl d)) (Subtype.ext hde)
    · have hd : d = boundaryInclusion a := Subtype.ext ha
      have he : e = boundaryInclusion a' := Subtype.ext ha'
      rw [hd, he, retractionOnSum_boundary, retractionOnSum_boundary]
      exact haa'
  · obtain ⟨a, ha, hax⟩ :=
      (DifferentialGeometry.TopCat.Pushout.inl_eq_inr_iff h Subtype.val_injective d.val y).mp he
    have hd : d = boundaryInclusion a := Subtype.ext ha.symm
    rw [hd, retractionOnSum_boundary]
    exact hax
  · obtain ⟨a, ha, hax⟩ :=
      (DifferentialGeometry.TopCat.Pushout.inl_eq_inr_iff h Subtype.val_injective e.val x).mp he.symm
    have he : e = boundaryInclusion a := Subtype.ext ha.symm
    rw [he, retractionOnSum_boundary]
    exact hax.symm
  · exact DifferentialGeometry.TopCat.Pushout.injective_inr h Subtype.val_injective he
private def neighborhoodRetractionPoint (p : puncturedNeighborhood (r := r)) : X :=
  retractionOnSum (g := g)
    (Function.surjInv (isQuotientMap_neighborhoodQuotient h).surjective p)
private theorem neighborhoodRetractionPoint_quotient (z : punctured I ⊕ X) :
    neighborhoodRetractionPoint h (neighborhoodQuotient h z) = retractionOnSum (g := g) z :=
  retractionOnSum_fiber h _ _ (Function.surjInv_eq _ _)
def neighborhoodRetraction : C(puncturedNeighborhood (r := r), X) :=
  ⟨neighborhoodRetractionPoint h, by
    apply (isQuotientMap_neighborhoodQuotient h).continuous_iff.mpr
    have he : neighborhoodRetractionPoint h ∘ neighborhoodQuotient h =
        retractionOnSum (g := g) := funext (neighborhoodRetractionPoint_quotient h)
    rw [he]
    exact (retractionOnSum (g := g)).continuous⟩
theorem neighborhoodRetraction_cell (d : punctured I) :
    neighborhoodRetraction h (cellToNeighborhood h d) = g (radialRetraction d) :=
  neighborhoodRetractionPoint_quotient h (Sum.inl d)
@[simp]
theorem neighborhoodRetraction_old (x : X) :
    neighborhoodRetraction h (oldToNeighborhood h x) = x :=
  neighborhoodRetractionPoint_quotient h (Sum.inr x)
private def deformationOnSum :
    C(unitInterval × (punctured I ⊕ X), puncturedNeighborhood (r := r)) :=
  ⟨fun tz ↦ Sum.elim
    (fun d ↦ cellToNeighborhood h (radialDeformation (tz.1, d)))
    (oldToNeighborhood h) tz.2, by
    have hc := ((cellToNeighborhood h).continuous.comp
      (radialDeformation (I := I)).continuous).sumElim ((oldToNeighborhood h).continuous.comp
        (continuous_snd : Continuous (Prod.snd : unitInterval × X → X)))
    convert hc.comp (Homeomorph.prodSumDistrib
      (X := unitInterval) (Y := punctured I) (Z := X)).continuous using 1
    funext tz
    rcases tz with ⟨t, d | x⟩ <;> rfl⟩
private theorem deformationOnSum_boundary (t : unitInterval) (a : boundary I) :
    deformationOnSum h (t, Sum.inl (boundaryInclusion a)) = oldToNeighborhood h (g a) := by
  change cellToNeighborhood h (radialDeformation (t, boundaryInclusion a)) = _
  have ha : radialDeformation (t, boundaryInclusion a) = boundaryInclusion a :=
    (radialDeformation (I := I)).prop' t (boundaryInclusion a) a.property
  rw [ha]
  exact cellToNeighborhood_boundary h a
private theorem deformationOnSum_fiber (t : unitInterval) (z z' : punctured I ⊕ X)
    (hz : neighborhoodQuotient h z = neighborhoodQuotient h z') :
    deformationOnSum h (t, z) = deformationOnSum h (t, z') := by
  have he := congrArg Subtype.val hz
  rcases z with d | x <;> rcases z' with e | y
  · rcases (DifferentialGeometry.TopCat.Pushout.inl_eq_inl_iff h Subtype.val_injective d.val e.val).mp he
      with hde | ⟨a, a', haa', ha, ha'⟩
    · exact congrArg (fun d ↦ deformationOnSum h (t, Sum.inl d)) (Subtype.ext hde)
    · have hd : d = boundaryInclusion a := Subtype.ext ha
      have he : e = boundaryInclusion a' := Subtype.ext ha'
      rw [hd, he, deformationOnSum_boundary, deformationOnSum_boundary, haa']
  · obtain ⟨a, ha, hax⟩ :=
      (DifferentialGeometry.TopCat.Pushout.inl_eq_inr_iff h Subtype.val_injective d.val y).mp he
    have hd : d = boundaryInclusion a := Subtype.ext ha.symm
    rw [hd, deformationOnSum_boundary, hax]
    rfl
  · obtain ⟨a, ha, hax⟩ :=
      (DifferentialGeometry.TopCat.Pushout.inl_eq_inr_iff h Subtype.val_injective e.val x).mp he.symm
    have he : e = boundaryInclusion a := Subtype.ext ha.symm
    rw [he, deformationOnSum_boundary, hax]
    rfl
  · exact hz
private def neighborhoodDeformationPoint
    (tp : unitInterval × puncturedNeighborhood (r := r)) : puncturedNeighborhood (r := r) :=
  deformationOnSum h (tp.1,
    Function.surjInv (isQuotientMap_neighborhoodQuotient h).surjective tp.2)
private theorem neighborhoodDeformationPoint_quotient (t : unitInterval) (z : punctured I ⊕ X) :
    neighborhoodDeformationPoint h (t, neighborhoodQuotient h z) = deformationOnSum h (t, z) :=
  deformationOnSum_fiber h t _ _ (Function.surjInv_eq _ _)
def neighborhoodDeformation : ContinuousMap.HomotopyRel
    (ContinuousMap.id (puncturedNeighborhood (r := r)))
    ((oldToNeighborhood h).comp (neighborhoodRetraction h)) (Set.range (oldToNeighborhood h)) where
  toFun := neighborhoodDeformationPoint h
  continuous_toFun := by
    apply (isQuotientMap_neighborhoodQuotient h).continuous_lift_prod_right
    have he : (fun tz : unitInterval × (punctured I ⊕ X) ↦
        neighborhoodDeformationPoint h (tz.1, neighborhoodQuotient h tz.2)) =
          deformationOnSum h :=
      funext (fun tz ↦ neighborhoodDeformationPoint_quotient h tz.1 tz.2)
    rw [he]
    exact (deformationOnSum h).continuous
  map_zero_left p := by
    obtain ⟨z, rfl⟩ := (isQuotientMap_neighborhoodQuotient h).surjective p
    rw [neighborhoodDeformationPoint_quotient]
    rcases z with d | x
    · exact congrArg (cellToNeighborhood h) ((radialDeformation (I := I)).map_zero_left d)
    · rfl
  map_one_left p := by
    obtain ⟨z, rfl⟩ := (isQuotientMap_neighborhoodQuotient h).surjective p
    rw [neighborhoodDeformationPoint_quotient]
    rcases z with d | x
    · change cellToNeighborhood h (radialDeformation (1, d)) =
        oldToNeighborhood h (neighborhoodRetraction h (cellToNeighborhood h d))
      rw [neighborhoodRetraction_cell]
      exact (congrArg (cellToNeighborhood h) ((radialDeformation (I := I)).map_one_left d)).trans
        (cellToNeighborhood_boundary h (radialRetraction d))
    · change oldToNeighborhood h x =
        oldToNeighborhood h (neighborhoodRetraction h (oldToNeighborhood h x))
      rw [neighborhoodRetraction_old]
  prop' t := by
    rintro p ⟨x, rfl⟩
    exact neighborhoodDeformationPoint_quotient h t (Sum.inr x)
def neighborhoodHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (puncturedNeighborhood (r := r)) X where
  toFun := neighborhoodRetraction h
  invFun := oldToNeighborhood h
  left_inv := ⟨(neighborhoodDeformation h).toHomotopy.symm⟩
  right_inv := by
    have he : (neighborhoodRetraction h).comp (oldToNeighborhood h) = ContinuousMap.id X := by
      apply ContinuousMap.ext
      intro x
      exact neighborhoodRetraction_old h x
    rw [he]
end DifferentialGeometry.Simplex.Attachment
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
universe u
open Convexity.StdSimplex
namespace DifferentialGeometry.Simplex
variable {I : Type u} [Fintype I] [Nonempty I]
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)
def boundaryInclusionChainHomotopyEquiv :
    HomotopyEquiv
      (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).obj
        (TopCat.of (boundary I)))
      (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).obj
        (TopCat.of (punctured I))) := by
  let F := (singularChainComplexFunctor' (ModuleCat.{u} k)).obj R
  let e := (radialHomotopyEquiv (I := I)).symm
  refine {
    hom := F.map (TopCat.ofHom boundaryInclusion)
    inv := F.map (TopCat.ofHom radialRetraction)
    homotopyHomInvId := ?_
    homotopyInvHomId := ?_ }
  · have H : TopCat.Homotopy
        (CategoryTheory.CategoryStruct.comp (TopCat.ofHom e.toFun) (TopCat.ofHom e.invFun)) (𝟙 (TopCat.of (boundary I))) :=
      e.left_inv.some
    have h := H.singularChainComplexFunctorObjMap' R
    rwa [F.map_comp, F.map_id] at h
  · have H : TopCat.Homotopy
        (CategoryTheory.CategoryStruct.comp (TopCat.ofHom e.invFun) (TopCat.ofHom e.toFun)) (𝟙 (TopCat.of (punctured I))) :=
      e.right_inv.some
    have h := H.singularChainComplexFunctorObjMap' R
    rwa [F.map_comp, F.map_id] at h
def boundaryToPuncturedChainMap :
    DifferentialGeometry.Homology.relativeChainComplex (TopCat.of (coordinateSet ℝ I)) (boundary I) R ⟶
      DifferentialGeometry.Homology.relativeChainComplex (TopCat.of (coordinateSet ℝ I)) (punctured I) R :=
  DifferentialGeometry.Homology.relativeChainMap R (𝟙 (TopCat.of (coordinateSet ℝ I)))
    (fun _ hx ↦ boundary_subset_punctured hx)
theorem quasiIso_boundaryToPuncturedChainMap :
    QuasiIso (boundaryToPuncturedChainMap (I := I) R) := by
  unfold boundaryToPuncturedChainMap DifferentialGeometry.Homology.relativeChainMap
  exact DifferentialGeometry.HomologicalComplex.quasiIso_cokernel_map _ _ _ _ _
    (boundaryInclusionChainHomotopyEquiv (I := I) R).quasiIso_hom
    (quasiIso_of_isIso _)
def openCell (I : Type*) [Fintype I] : Set (coordinateSet ℝ I) :=
  {x | ∀ i, 0 < x.val i}
omit [Nonempty I] in
theorem isOpen_openCell : IsOpen (openCell I) := by
  change IsOpen (Set.ofPred (fun x : coordinateSet ℝ I ↦ ∀ i, 0 < x.val i))
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite (fun i ↦
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val))
omit [Nonempty I] in
theorem openCell_eq_compl_boundary : openCell I = (boundary I)ᶜ := by
  ext x
  change (∀ i, 0 < x.val i) ↔ ¬ ∃ i, x.val i = 0
  constructor
  · rintro hx ⟨i, hi⟩
    exact (ne_of_gt (hx i)) hi
  · intro hx i
    exact lt_of_le_of_ne (x.property.1 i) (Ne.symm (fun hi ↦ hx ⟨i, hi⟩))
theorem barycenter_mem_openCell : coordinateBarycenter ∈ openCell I := by
  intro i
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
theorem openCell_union_punctured : openCell I ∪ punctured I = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases h : x = coordinateBarycenter
  · exact Or.inl (h ▸ barycenter_mem_openCell)
  · exact Or.inr h
def openCellExcisionChainMap :
    DifferentialGeometry.Homology.relativeChainComplex (TopCat.of (openCell I))
      {x : openCell I | x.val ∈ punctured I} R ⟶
      DifferentialGeometry.Homology.relativeChainComplex (TopCat.of (coordinateSet ℝ I)) (punctured I) R :=
  DifferentialGeometry.Homology.relativeChainMap R
    (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(openCell I, coordinateSet ℝ I)))
    (fun _ hx ↦ hx)
theorem quasiIso_openCellExcisionChainMap :
    QuasiIso (openCellExcisionChainMap (I := I) R) :=
  DifferentialGeometry.Homology.quasiIso_relativeChainMap_of_openCover
    (TopCat.of (coordinateSet ℝ I)) (openCell I) (punctured I) R
    isOpen_openCell isOpen_punctured openCell_union_punctured
end DifferentialGeometry.Simplex
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Topology AlgebraicTopology
universe u
open Convexity.StdSimplex
namespace DifferentialGeometry.Simplex.Attachment
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
private def singularChainHomotopyEquiv {Y Z : TopCat.{u}}
    (e : ContinuousMap.HomotopyEquiv Y Z) :
    HomotopyEquiv
      (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).obj Y)
      (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).obj Z) := by
  let F := (singularChainComplexFunctor' (ModuleCat.{u} k)).obj R
  refine {
    hom := F.map (TopCat.ofHom e.toFun)
    inv := F.map (TopCat.ofHom e.invFun)
    homotopyHomInvId := ?_
    homotopyInvHomId := ?_ }
  · have H : TopCat.Homotopy (CategoryTheory.CategoryStruct.comp (TopCat.ofHom e.toFun) (TopCat.ofHom e.invFun)) (𝟙 Y) :=
      e.left_inv.some
    have hh := H.singularChainComplexFunctorObjMap' R
    rwa [F.map_comp, F.map_id] at hh
  · have H : TopCat.Homotopy (CategoryTheory.CategoryStruct.comp (TopCat.ofHom e.invFun) (TopCat.ofHom e.toFun)) (𝟙 Z) :=
      e.right_inv.some
    have hh := H.singularChainComplexFunctorObjMap' R
    rwa [F.map_comp, F.map_id] at hh
private theorem quasiIso_relativeChainMap_openEmbedding {Y Z : TopCat.{u}}
    (j : Y ⟶ Z) (hj : IsOpenEmbedding j) (s : Set Y) (t : Set Z)
    (he : ∀ x, x ∈ s ↔ j x ∈ t) (ht : IsOpen t) (hcover : Set.range j ∪ t = Set.univ) :
    QuasiIso (DifferentialGeometry.Homology.relativeChainMap R j (fun x hx ↦ (he x).mp hx)) := by
  let e := hj.isEmbedding.toHomeomorph
  let q := DifferentialGeometry.Homology.relativeChainIso (X := Y) (Y := TopCat.of (Set.range j))
    (s := s) (t := {x : Set.range j | x.val ∈ t}) R e (fun x ↦ he x)
  let i : TopCat.of (Set.range j) ⟶ Z :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q' := DifferentialGeometry.Homology.relativeChainMap R i
    (show Set.MapsTo i {x : Set.range j | x.val ∈ t} t from fun _ hx ↦ hx)
  have : QuasiIso q' := DifferentialGeometry.Homology.quasiIso_relativeChainMap_of_openCover
    Z (Set.range j) t R hj.isOpen_range ht hcover
  have heq : DifferentialGeometry.Homology.relativeChainMap R j (fun x hx ↦ (he x).mp hx) = CategoryTheory.CategoryStruct.comp (q.hom) (q') := by
    exact DifferentialGeometry.Homology.relativeChainMap_comp R
      (TopCat.ofHom (⟨e, e.continuous⟩ : C(Y, Set.range j)))
      (fun x hx ↦ (he x).mp hx) i (fun _ hx ↦ hx)
  rw [heq]
  exact quasiIso_comp _ _
variable {I : Type u} [Fintype I] [Nonempty I]
  {X P : TopCat.{u}} {g : TopCat.of (boundary I) ⟶ X}
  {r : TopCat.of (coordinateSet ℝ I) ⟶ P} {b : X ⟶ P}
  (h : IsPushout boundaryι g r b)
include h
omit [Nonempty I] in
theorem mapsTo_boundary_range_inr : Set.MapsTo r (boundary I) (Set.range b) := by
  intro d hd
  exact ⟨g ⟨d, hd⟩, (ConcreteCategory.congr_hom h.w ⟨d, hd⟩).symm⟩
def cellRelativeChainMap :
    DifferentialGeometry.Homology.relativeChainComplex (TopCat.of (coordinateSet ℝ I)) (boundary I) R ⟶
      DifferentialGeometry.Homology.relativeChainComplex P (Set.range b) R :=
  DifferentialGeometry.Homology.relativeChainMap R r (mapsTo_boundary_range_inr h)
def openCellMap : TopCat.of (openCell I) ⟶ P :=
  TopCat.ofHom ⟨fun d ↦ r d.val, r.hom.continuous.comp continuous_subtype_val⟩
omit h [Nonempty I] in
private theorem range_boundaryι : Set.range (boundaryι (I := I)) = boundary I := by
  ext d
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property
  · intro hd
    exact ⟨⟨d, hd⟩, rfl⟩
omit [Nonempty I] in
theorem isOpenEmbedding_openCellMap : IsOpenEmbedding (openCellMap (r := r)) := by
  let e : openCell I ≃ₜ {d : coordinateSet ℝ I // d ∉ Set.range (boundaryι (I := I))} :=
    Homeomorph.setCongr (by rw [range_boundaryι, openCell_eq_compl_boundary]; rfl)
  exact (DifferentialGeometry.TopCat.Pushout.isOpenEmbedding_inlComplement h
    isClosedEmbedding_boundaryι).comp e.isOpenEmbedding
omit h in
theorem openCellMap_range_union_neighborhood :
    Set.range (openCellMap (r := r)) ∪ puncturedNeighborhood (r := r) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  by_cases hp : p = r coordinateBarycenter
  · exact Or.inl ⟨⟨coordinateBarycenter, barycenter_mem_openCell⟩, hp.symm⟩
  · exact Or.inr hp
theorem mapsTo_punctured_neighborhood :
    Set.MapsTo r (punctured I) (puncturedNeighborhood (r := r)) := by
  intro d hd he
  exact hd ((inl_eq_barycenter_iff h d).mp he)
def puncturedCellRelativeChainMap :
    DifferentialGeometry.Homology.relativeChainComplex (TopCat.of (coordinateSet ℝ I)) (punctured I) R ⟶
      DifferentialGeometry.Homology.relativeChainComplex P (puncturedNeighborhood (r := r)) R :=
  DifferentialGeometry.Homology.relativeChainMap R r (mapsTo_punctured_neighborhood h)
theorem quasiIso_puncturedCellRelativeChainMap :
    QuasiIso (puncturedCellRelativeChainMap R h) := by
  let j : TopCat.of (openCell I) ⟶ TopCat.of (coordinateSet ℝ I) :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hlocal : ∀ d : openCell I, d.val ∈ punctured I ↔
      openCellMap (r := r) d ∈ puncturedNeighborhood (r := r) :=
    fun d ↦ (not_congr (inl_eq_barycenter_iff h d.val)).symm
  have hq := quasiIso_relativeChainMap_openEmbedding R (openCellMap (r := r))
    (isOpenEmbedding_openCellMap h) {d : openCell I | d.val ∈ punctured I}
    (puncturedNeighborhood (r := r)) hlocal (isOpen_puncturedNeighborhood h)
    openCellMap_range_union_neighborhood
  have heq : CategoryTheory.CategoryStruct.comp (openCellExcisionChainMap (I := I) R) (puncturedCellRelativeChainMap R h) =
      DifferentialGeometry.Homology.relativeChainMap R (openCellMap (r := r))
        (fun d hd ↦ (hlocal d).mp hd) :=
    (DifferentialGeometry.Homology.relativeChainMap_comp R j (fun _ hx ↦ hx) r
      (mapsTo_punctured_neighborhood h)).symm
  have : QuasiIso (openCellExcisionChainMap (I := I) R) := quasiIso_openCellExcisionChainMap R
  have : QuasiIso (CategoryTheory.CategoryStruct.comp (openCellExcisionChainMap (I := I) R) (puncturedCellRelativeChainMap R h)) := by
    rw [heq]
    exact hq
  exact quasiIso_of_comp_left (openCellExcisionChainMap R) _
theorem mapsTo_range_inr_neighborhood :
    Set.MapsTo (𝟙 P) (Set.range b) (puncturedNeighborhood (r := r)) := by
  rintro p ⟨x, rfl⟩
  exact inr_ne_barycenter h x
def neighborhoodRelativeChainMap :
    DifferentialGeometry.Homology.relativeChainComplex P (Set.range b) R ⟶
      DifferentialGeometry.Homology.relativeChainComplex P (puncturedNeighborhood (r := r)) R :=
  DifferentialGeometry.Homology.relativeChainMap R (𝟙 P) (mapsTo_range_inr_neighborhood h)
theorem quasiIso_neighborhoodRelativeChainMap :
    QuasiIso (neighborhoodRelativeChainMap R h) := by
  let F := (singularChainComplexFunctor' (ModuleCat.{u} k)).obj R
  let a := DifferentialGeometry.Homology.relativeSubspaceMap (𝟙 P) (mapsTo_range_inr_neighborhood h)
  let e : X ≃ₜ Set.range b :=
    (DifferentialGeometry.TopCat.Pushout.isClosedEmbedding_inr h
      isClosedEmbedding_boundaryι).isEmbedding.toHomeomorph
  let i : X ⟶ TopCat.of (Set.range b) := (TopCat.isoOfHomeo e).hom
  have hia : CategoryTheory.CategoryStruct.comp (i) (a) = TopCat.ofHom (oldToNeighborhood h) := by
    ext x
    rfl
  have : IsIso i := by dsimp [i]; infer_instance
  have : QuasiIso (CategoryTheory.CategoryStruct.comp (F.map i) (F.map a)) := by
    rw [← F.map_comp, hia]
    exact (singularChainHomotopyEquiv (Y := TopCat.of (puncturedNeighborhood (r := r)))
      (Z := X) R (neighborhoodHomotopyEquiv h)).quasiIso_inv
  have ha : QuasiIso (F.map a) := quasiIso_of_comp_left (F.map i) (F.map a)
  unfold neighborhoodRelativeChainMap DifferentialGeometry.Homology.relativeChainMap
  exact DifferentialGeometry.HomologicalComplex.quasiIso_cokernel_map _ _ _ _ _ ha (quasiIso_of_isIso _)
theorem cellRelativeChainMap_neighborhood :
    CategoryTheory.CategoryStruct.comp (cellRelativeChainMap R h) (neighborhoodRelativeChainMap R h) =
      CategoryTheory.CategoryStruct.comp (boundaryToPuncturedChainMap R) (puncturedCellRelativeChainMap R h) := by
  unfold cellRelativeChainMap neighborhoodRelativeChainMap boundaryToPuncturedChainMap
    puncturedCellRelativeChainMap
  erw [← DifferentialGeometry.Homology.relativeChainMap_comp, ← DifferentialGeometry.Homology.relativeChainMap_comp]
  exact DifferentialGeometry.Homology.relativeChainMap_congr R _ _ (by simp)
theorem quasiIso_cellRelativeChainMap : QuasiIso (cellRelativeChainMap R h) := by
  have : QuasiIso (neighborhoodRelativeChainMap R h) := quasiIso_neighborhoodRelativeChainMap R h
  have : QuasiIso (CategoryTheory.CategoryStruct.comp (cellRelativeChainMap R h) (neighborhoodRelativeChainMap R h)) := by
    rw [cellRelativeChainMap_neighborhood]
    have : QuasiIso (boundaryToPuncturedChainMap (I := I) R) :=
      quasiIso_boundaryToPuncturedChainMap R
    have : QuasiIso (puncturedCellRelativeChainMap R h) := quasiIso_puncturedCellRelativeChainMap R h
    infer_instance
  exact quasiIso_of_comp_right (cellRelativeChainMap R h) (neighborhoodRelativeChainMap R h)
end DifferentialGeometry.Simplex.Attachment
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial Topology
open Convexity.StdSimplex (coordinateSet coordinateHomeomorph)
universe u
namespace DifferentialGeometry.SSet
private def simplexCoordinateULiftHomeomorph (n : ℕ) :
    SimplexCategory.toTop'.{u}.obj ⦋n⦌ ≃ₜ ULift.{u} (coordinateSet ℝ (Fin (n + 1))) :=
  Homeomorph.ulift.trans ((coordinateHomeomorph ℝ _).trans Homeomorph.ulift.symm)
private def boundaryCoordinateULiftHomeomorph (n : ℕ) :
    simplexBoundarySet.{u} n ≃ₜ
      {p : ULift.{u} (coordinateSet ℝ (Fin (n + 1))) //
        p.down ∈ DifferentialGeometry.Simplex.boundary (Fin (n + 1))} :=
  (simplexCoordinateULiftHomeomorph n).subtype (fun _ => Iff.rfl)
def nativeSimplexHomeomorph (n : ℕ) :
    _root_.SSet.toTop'.obj (Δ[n] : _root_.SSet.{u}) ≃ₜ
      coordinateSet ℝ (ULift.{u} (Fin (n + 1))) :=
  (TopCat.homeoOfIso (_root_.SSet.toTopSimplex'.app ⦋n⦌)).trans
    ((simplexCoordinateULiftHomeomorph n).trans
      (DifferentialGeometry.Simplex.uliftHomeomorph (Fin (n + 1))))
def nativeBoundaryHomeomorph (n : ℕ) :
    _root_.SSet.toTop'.obj (_root_.SSet.boundary n : _root_.SSet.{u}) ≃ₜ
      DifferentialGeometry.Simplex.boundary (ULift.{u} (Fin (n + 1))) :=
  (boundaryRealizationHomeomorph n).trans
    ((boundaryCoordinateULiftHomeomorph n).trans
      (DifferentialGeometry.Simplex.boundaryUliftHomeomorph (Fin (n + 1))))
theorem nativeBoundaryHomeomorph_inclusion (n : ℕ) :
    CategoryTheory.CategoryStruct.comp (_root_.SSet.toTop'.map (_root_.SSet.boundary n).ι) ((TopCat.isoOfHomeo (nativeSimplexHomeomorph.{u} n)).hom) =
      CategoryTheory.CategoryStruct.comp ((TopCat.isoOfHomeo (nativeBoundaryHomeomorph n)).hom) (DifferentialGeometry.Simplex.Attachment.boundaryι) := by
  apply ConcreteCategory.hom_ext
  intro x
  change DifferentialGeometry.Simplex.uliftHomeomorph (Fin (n + 1))
      (simplexCoordinateULiftHomeomorph n
        ((_root_.SSet.toTopSimplex'.hom.app ⦋n⦌)
          ((_root_.SSet.toTop'.map (_root_.SSet.boundary n).ι) x))) =
    DifferentialGeometry.Simplex.uliftHomeomorph (Fin (n + 1))
      (simplexCoordinateULiftHomeomorph n (boundaryRealizationHomeomorph n x).val)
  exact congrArg (fun p => DifferentialGeometry.Simplex.uliftHomeomorph (Fin (n + 1))
    (simplexCoordinateULiftHomeomorph n p)) (boundaryRealizationHomeomorph_ambient n x).symm
theorem nativeSimplexHomeomorph_mem_boundary (n : ℕ)
    (x : _root_.SSet.toTop'.obj (Δ[n] : _root_.SSet.{u})) :
    x ∈ Set.range (_root_.SSet.toTop'.map (_root_.SSet.boundary n).ι) ↔
      nativeSimplexHomeomorph n x ∈ DifferentialGeometry.Simplex.boundary (ULift.{u} (Fin (n + 1))) := by
  have he (a : _root_.SSet.toTop'.obj (_root_.SSet.boundary n : _root_.SSet.{u})) :
      nativeSimplexHomeomorph n ((_root_.SSet.toTop'.map (_root_.SSet.boundary n).ι) a) =
        (nativeBoundaryHomeomorph n a).val :=
    ConcreteCategory.congr_hom (nativeBoundaryHomeomorph_inclusion n) a
  constructor
  · rintro ⟨a, rfl⟩
    rw [he]
    exact (nativeBoundaryHomeomorph n a).property
  · intro hx
    refine ⟨(nativeBoundaryHomeomorph n).symm ⟨nativeSimplexHomeomorph n x, hx⟩, ?_⟩
    apply (nativeSimplexHomeomorph n).injective
    rw [he, Homeomorph.apply_symm_apply]
theorem isClosedEmbedding_toTop_boundaryι (n : ℕ) :
    IsClosedEmbedding (_root_.SSet.toTop'.map (_root_.SSet.boundary n :
      (Δ[n] : _root_.SSet.{u}).Subcomplex).ι) := by
  have heq : (fun a ↦ (nativeSimplexHomeomorph n).symm (nativeBoundaryHomeomorph n a).val) =
      (_root_.SSet.toTop'.map (_root_.SSet.boundary n : (Δ[n] : _root_.SSet.{u}).Subcomplex).ι) := by
    funext a
    apply (nativeSimplexHomeomorph n).injective
    rw [Homeomorph.apply_symm_apply]
    exact (ConcreteCategory.congr_hom (nativeBoundaryHomeomorph_inclusion n) a).symm
  rw [← heq]
  exact (nativeSimplexHomeomorph n).symm.isClosedEmbedding.comp
    (DifferentialGeometry.Simplex.isClosed_boundary.isClosedEmbedding_subtypeVal.comp
      (nativeBoundaryHomeomorph n).isClosedEmbedding)
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
def nativeSimplexRelativeChainIso (n : ℕ) :
    DifferentialGeometry.Homology.relativeChainComplex (_root_.SSet.toTop'.obj (Δ[n] : _root_.SSet.{u}))
        (Set.range (_root_.SSet.toTop'.map (_root_.SSet.boundary n).ι)) R ≅
      DifferentialGeometry.Homology.relativeChainComplex
        (TopCat.of (coordinateSet ℝ (ULift.{u} (Fin (n + 1)))))
        (DifferentialGeometry.Simplex.boundary (ULift.{u} (Fin (n + 1)))) R :=
  DifferentialGeometry.Homology.relativeChainIso R (nativeSimplexHomeomorph n)
    (nativeSimplexHomeomorph_mem_boundary n)
variable {n : ℕ} {X Y : _root_.SSet.{u}}
  (g : (_root_.SSet.boundary n : _root_.SSet.{u}) ⟶ X) (r : Δ[n] ⟶ Y)
def nativeAttachingMap :
    TopCat.of (DifferentialGeometry.Simplex.boundary (ULift.{u} (Fin (n + 1)))) ⟶ _root_.SSet.toTop'.obj X :=
  CategoryTheory.CategoryStruct.comp ((TopCat.isoOfHomeo (nativeBoundaryHomeomorph n)).inv) (_root_.SSet.toTop'.map g)
def nativeCellMap :
    TopCat.of (coordinateSet ℝ (ULift.{u} (Fin (n + 1)))) ⟶ _root_.SSet.toTop'.obj Y :=
  CategoryTheory.CategoryStruct.comp ((TopCat.isoOfHomeo (nativeSimplexHomeomorph n)).inv) (_root_.SSet.toTop'.map r)
theorem nativeSimplexHomeomorph_nativeCellMap :
    CategoryTheory.CategoryStruct.comp ((TopCat.isoOfHomeo (nativeSimplexHomeomorph n)).hom) (nativeCellMap r) =
      _root_.SSet.toTop'.map r := by
  apply ConcreteCategory.hom_ext
  intro x
  change (_root_.SSet.toTop'.map r)
    ((nativeSimplexHomeomorph n).symm (nativeSimplexHomeomorph n x)) = _
  rw [Homeomorph.symm_apply_apply]
variable {g r} {b : X ⟶ Y} (h : IsPushout (_root_.SSet.boundary n).ι g r b)
include h
theorem nativeAttachment_isPushout :
    IsPushout DifferentialGeometry.Simplex.Attachment.boundaryι (nativeAttachingMap g)
      (nativeCellMap r) (_root_.SSet.toTop'.map b) := by
  apply (h.map _root_.SSet.toTop').of_iso
    (TopCat.isoOfHomeo (nativeBoundaryHomeomorph n))
    (TopCat.isoOfHomeo (nativeSimplexHomeomorph n)) (Iso.refl _) (Iso.refl _)
  · exact nativeBoundaryHomeomorph_inclusion n
  · apply ConcreteCategory.hom_ext
    intro x
    change (_root_.SSet.toTop'.map g) x = (_root_.SSet.toTop'.map g)
      ((nativeBoundaryHomeomorph n).symm (nativeBoundaryHomeomorph n x))
    rw [Homeomorph.symm_apply_apply]
  · simpa only [Iso.refl_hom, Category.comp_id] using
      (nativeSimplexHomeomorph_nativeCellMap r).symm
  · simp
theorem isClosedEmbedding_toTop_attachment : IsClosedEmbedding (_root_.SSet.toTop'.map b) :=
  DifferentialGeometry.TopCat.Pushout.isClosedEmbedding_inr (nativeAttachment_isPushout h)
    DifferentialGeometry.Simplex.Attachment.isClosedEmbedding_boundaryι
theorem realizedCell_mapsTo_range :
    Set.MapsTo (_root_.SSet.toTop'.map r)
      (Set.range (_root_.SSet.toTop'.map (_root_.SSet.boundary n).ι))
      (Set.range (_root_.SSet.toTop'.map b)) := by
  rintro x ⟨a, rfl⟩
  exact ⟨(_root_.SSet.toTop'.map g) a,
    (ConcreteCategory.congr_hom (h.map _root_.SSet.toTop').w a).symm⟩
def realizedCellRelativeChainMap :
    DifferentialGeometry.Homology.relativeChainComplex (_root_.SSet.toTop'.obj (Δ[n] : _root_.SSet.{u}))
        (Set.range (_root_.SSet.toTop'.map (_root_.SSet.boundary n).ι)) R ⟶
      DifferentialGeometry.Homology.relativeChainComplex (_root_.SSet.toTop'.obj Y)
        (Set.range (_root_.SSet.toTop'.map b)) R :=
  DifferentialGeometry.Homology.relativeChainMap R (_root_.SSet.toTop'.map r) (realizedCell_mapsTo_range h)
theorem nativeSimplexRelativeChainIso_cellMap :
    CategoryTheory.CategoryStruct.comp ((nativeSimplexRelativeChainIso R n).hom) (DifferentialGeometry.Simplex.Attachment.cellRelativeChainMap R (nativeAttachment_isPushout h)) =
      realizedCellRelativeChainMap R h := by
  change CategoryTheory.CategoryStruct.comp (DifferentialGeometry.Homology.relativeChainMap R (TopCat.isoOfHomeo (nativeSimplexHomeomorph n)).hom (fun x hx ↦ (nativeSimplexHomeomorph_mem_boundary n x).mp hx)) (DifferentialGeometry.Homology.relativeChainMap R (nativeCellMap r) (DifferentialGeometry.Simplex.Attachment.mapsTo_boundary_range_inr (nativeAttachment_isPushout h))) =
    DifferentialGeometry.Homology.relativeChainMap R (_root_.SSet.toTop'.map r) (realizedCell_mapsTo_range h)
  erw [← DifferentialGeometry.Homology.relativeChainMap_comp]
  exact DifferentialGeometry.Homology.relativeChainMap_congr R _ _ (nativeSimplexHomeomorph_nativeCellMap r)
theorem quasiIso_realizedCellRelativeChainMap : QuasiIso (realizedCellRelativeChainMap R h) := by
  rw [← nativeSimplexRelativeChainIso_cellMap]
  have : QuasiIso (DifferentialGeometry.Simplex.Attachment.cellRelativeChainMap R
      (nativeAttachment_isPushout h)) :=
    DifferentialGeometry.Simplex.Attachment.quasiIso_cellRelativeChainMap R (nativeAttachment_isPushout h)
  exact quasiIso_comp _ _
end DifferentialGeometry.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits Simplicial
universe u
namespace DifferentialGeometry.SSet
variable {k : Type u} [Ring k]
def realizationChainMap (X : _root_.SSet.{u}) (R : ModuleCat.{u} k) :
    X.chainComplex R ⟶
      ((AlgebraicTopology.singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).obj
        (_root_.SSet.toTop'.obj X) :=
  _root_.SSet.chainComplexMap (sSetTopAdj'.unit.app X) R
theorem realizationChainMap_naturality {X Y : _root_.SSet.{u}} (f : X ⟶ Y)
    (R : ModuleCat.{u} k) :
    CategoryTheory.CategoryStruct.comp (_root_.SSet.chainComplexMap f R) (realizationChainMap Y R) =
      CategoryTheory.CategoryStruct.comp (realizationChainMap X R) (((AlgebraicTopology.singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map (_root_.SSet.toTop'.map f)) := by
  have h : CategoryTheory.CategoryStruct.comp (f) (sSetTopAdj'.unit.app Y) = CategoryTheory.CategoryStruct.comp (sSetTopAdj'.unit.app X) (TopCat.toSSet'.map (_root_.SSet.toTop'.map f)) := sSetTopAdj'.unit.naturality f
  change CategoryTheory.CategoryStruct.comp ((((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map f)) ((((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map (sSetTopAdj'.unit.app Y))) = _
  rw [← Functor.map_comp, h]
  exact Functor.map_comp _ _ _
theorem homologyMap_homology₀ε {X Y : _root_.SSet.{u}} (f : X ⟶ Y) (R : ModuleCat.{u} k) :
    CategoryTheory.CategoryStruct.comp (_root_.SSet.homologyMap f R 0) (Y.homology₀ε R) = X.homology₀ε R := by
  apply (cancel_epi ((X.chainComplex R).homologyπ 0)).mp
  apply (cancel_epi ((X.chainComplex R).cycles₀Iso.inv)).mp
  apply X.chainComplex_hom_ext
  intro x
  have hX : CategoryTheory.CategoryStruct.comp (X.ιChainComplex x) ((X.chainComplex R).cycles₀Iso.inv) =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) := by
    apply (cancel_mono ((X.chainComplex R).iCycles 0)).mp
    simp
  rw [← Category.assoc, hX]
  simp only [_root_.SSet.homologyMap, HomologicalComplex.homologyπ_naturality_assoc]
  rw [← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]
  simp only [_root_.SSet.ι_chainComplexMap_f,
    _root_.SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε]
  rw [← Category.assoc, hX]
  simp
theorem isConnected_stdSimplex (n : ℕ) : (Δ[n] : _root_.SSet.{u}).IsConnected := by
  let ed := _root_.SSet.Augmented.StandardSimplex.extraDegeneracy.{u} ⦋n⦌
  let v : (Δ[n] : _root_.SSet.{u}) _⦋0⦌ := ed.s' (default : terminal (Type u))
  have hv (x : (Δ[n] : _root_.SSet.{u}) _⦋0⦌) : _root_.SSet.π₀.mk v = _root_.SSet.π₀.mk x := by
    have h := _root_.SSet.π₀.sound (_root_.SSet.Edge.mk' (ed.s 0 x))
    have h0 : (Δ[n] : _root_.SSet.{u}).δ 0 (ed.s 0 x) = x :=
      ConcreteCategory.congr_hom (ed.s_comp_δ₀ 0) x
    have h1 : (Δ[n] : _root_.SSet.{u}).δ 1 (ed.s 0 x) = v := by
      have h := ConcreteCategory.congr_hom ed.s₀_comp_δ₁ x
      have ha : @Eq (terminal (Type u))
          ((_root_.SSet.Augmented.stdSimplex.obj ⦋n⦌).hom.app (Opposite.op ⦋0⦌) x) default :=
        Subsingleton.elim _ _
      exact h.trans (congrArg (fun p : terminal (Type u) => ed.s' p) ha)
    change _root_.SSet.π₀.mk ((Δ[n] : _root_.SSet.{u}).δ 1 (ed.s 0 x)) =
      _root_.SSet.π₀.mk ((Δ[n] : _root_.SSet.{u}).δ 0 (ed.s 0 x)) at h
    rwa [h0, h1] at h
  refine { allEq := ?_, nonempty := ⟨v⟩ }
  intro x y
  obtain ⟨x, rfl⟩ := _root_.SSet.π₀.mk_surjective x
  obtain ⟨y, rfl⟩ := _root_.SSet.π₀.mk_surjective y
  exact (hv x).symm.trans (hv y)
theorem isZero_homology_stdSimplex (n m : ℕ) (hm : m ≠ 0) (R : ModuleCat.{u} k) :
    IsZero ((Δ[n] : _root_.SSet.{u}).homology (C := ModuleCat.{u} k) R m) := by
  let e : HomotopyEquiv ((Δ[n] : _root_.SSet.{u}).chainComplex R)
      ((ChainComplex.single₀ (ModuleCat.{u} k)).obj (∐ fun (_ : terminal (Type u)) => R)) :=
    ((_root_.SSet.Augmented.StandardSimplex.extraDegeneracy ⦋n⦌).map (sigmaConst.obj R)).homotopyEquiv
  have hz : IsZero (((ChainComplex.single₀ (ModuleCat.{u} k)).obj
      (∐ fun (_ : terminal (Type u)) => R)).X m) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 _ m hm
  exact (HomologicalComplex.ExactAt.of_isZero hz).isZero_homology.of_iso (e.toHomologyIso m)
private theorem isZero_homology_toSSet_of_contractible (X : TopCat.{u}) [ContractibleSpace X]
    (R : ModuleCat.{u} k) (n : ℕ) (hn : n ≠ 0) :
    IsZero ((TopCat.toSSet'.obj X).homology (C := ModuleCat.{u} k) R n) := by
  let Y : TopCat.{u} := TopCat.of PUnit.{u + 1}
  obtain ⟨e⟩ := ContractibleSpace.hequiv X Y
  let F := (AlgebraicTopology.singularChainComplexFunctor' (ModuleCat.{u} k)).obj R
  let ec : HomotopyEquiv (F.obj X) (F.obj Y) :=
    { hom := F.map (TopCat.ofHom e.toFun)
      inv := F.map (TopCat.ofHom e.invFun)
      homotopyHomInvId := by
        have H : TopCat.Homotopy
            (CategoryTheory.CategoryStruct.comp (TopCat.ofHom e.toFun) (TopCat.ofHom e.invFun)) (𝟙 X) := e.left_inv.some
        have h : Homotopy (F.map (CategoryTheory.CategoryStruct.comp (TopCat.ofHom e.toFun) (TopCat.ofHom e.invFun)))
            (F.map (𝟙 X)) := H.singularChainComplexFunctorObjMap' R
        rwa [F.map_comp, F.map_id] at h
      homotopyInvHomId := by
        have H : TopCat.Homotopy
            (CategoryTheory.CategoryStruct.comp (TopCat.ofHom e.invFun) (TopCat.ofHom e.toFun)) (𝟙 Y) := e.right_inv.some
        have h : Homotopy (F.map (CategoryTheory.CategoryStruct.comp (TopCat.ofHom e.invFun) (TopCat.ofHom e.toFun)))
            (F.map (𝟙 Y)) := H.singularChainComplexFunctorObjMap' R
        rwa [F.map_comp, F.map_id] at h }
  exact (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace'
    (ModuleCat.{u} k) n R Y hn).of_iso (ec.toHomologyIso n)
theorem contractibleSpace_realization_stdSimplex (n : ℕ) :
    ContractibleSpace (_root_.SSet.toTop'.obj (Δ[n] : _root_.SSet.{u})) := by
  exact (SimplexCategory.toTopHomeo' ⦋n⦌).contractibleSpace
theorem quasiIso_realizationChainMap_stdSimplex (n : ℕ) (R : ModuleCat.{u} k) :
    QuasiIso (realizationChainMap (Δ[n] : _root_.SSet.{u}) R) := by
  have : (Δ[n] : _root_.SSet.{u}).IsConnected := isConnected_stdSimplex n
  have : ContractibleSpace (_root_.SSet.toTop'.obj (Δ[n] : _root_.SSet.{u})) :=
    contractibleSpace_realization_stdSimplex n
  have : (TopCat.toSSet'.obj (_root_.SSet.toTop'.obj (Δ[n] : _root_.SSet.{u}))).IsConnected :=
    inferInstance
  rw [quasiIso_iff]
  intro m
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hm : m = 0
  · subst m
    have : IsIso ((TopCat.toSSet'.obj
        (_root_.SSet.toTop'.obj (Δ[n] : _root_.SSet.{u}))).homology₀ε
          (C := ModuleCat.{u} k) R) := inferInstance
    have h := homologyMap_homology₀ε (X := Δ[n])
      (Y := TopCat.toSSet'.obj (_root_.SSet.toTop'.obj (Δ[n] : _root_.SSet.{u})))
      (sSetTopAdj'.unit.app (Δ[n] : _root_.SSet.{u})) R
    have : IsIso (CategoryTheory.CategoryStruct.comp (_root_.SSet.homologyMap (sSetTopAdj'.unit.app (Δ[n] : _root_.SSet.{u})) R 0) ((TopCat.toSSet'.obj (_root_.SSet.toTop'.obj (Δ[n] : _root_.SSet.{u}))).homology₀ε R)) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_right
      (_root_.SSet.homologyMap (sSetTopAdj'.unit.app (Δ[n] : _root_.SSet.{u})) R 0)
      ((TopCat.toSSet'.obj (_root_.SSet.toTop'.obj (Δ[n] : _root_.SSet.{u}))).homology₀ε
        (C := ModuleCat.{u} k) R)
  · exact (isZero_homology_stdSimplex n m hm R).isIso
      (isZero_homology_toSSet_of_contractible _ R m hm) _
end DifferentialGeometry.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology
universe u
namespace DifferentialGeometry.SSet
variable {A B X Y : _root_.SSet.{u}}
def realizationToRange (f : A ⟶ X) :
    _root_.SSet.toTop'.obj A ⟶ TopCat.of (Set.range (_root_.SSet.toTop'.map f)) :=
  TopCat.ofHom ⟨fun a ↦ ⟨(_root_.SSet.toTop'.map f) a, ⟨a, rfl⟩⟩,
    (_root_.SSet.toTop'.map f).hom.continuous.subtype_mk _⟩
@[simp]
theorem realizationToRange_inclusion (f : A ⟶ X) :
    CategoryTheory.CategoryStruct.comp (realizationToRange f) (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.range (_root_.SSet.toTop'.map f), _root_.SSet.toTop'.obj X))) =
      _root_.SSet.toTop'.map f := rfl
theorem isIso_realizationToRange (f : A ⟶ X) (hf : IsEmbedding (_root_.SSet.toTop'.map f)) :
    IsIso (realizationToRange f) := by
  let e : _root_.SSet.toTop'.obj A ≅ TopCat.of (Set.range (_root_.SSet.toTop'.map f)) :=
    TopCat.isoOfHomeo hf.toHomeomorph
  change IsIso e.hom
  infer_instance
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
theorem relativeRealizationSquare (f : A ⟶ X) :
    CategoryTheory.CategoryStruct.comp (_root_.SSet.chainComplexMap f R) (realizationChainMap X R) =
      CategoryTheory.CategoryStruct.comp ((CategoryTheory.CategoryStruct.comp (realizationChainMap A R) (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map (realizationToRange f)))) (DifferentialGeometry.Homology.relativeInclusion (_root_.SSet.toTop'.obj X)
        (Set.range (_root_.SSet.toTop'.map f)) R) := by
  rw [realizationChainMap_naturality]
  unfold DifferentialGeometry.Homology.relativeInclusion
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, realizationToRange_inclusion]
def relativeRealizationChainMap (f : A ⟶ X) :
    cokernel (_root_.SSet.chainComplexMap f R) ⟶
      DifferentialGeometry.Homology.relativeChainComplex (_root_.SSet.toTop'.obj X)
        (Set.range (_root_.SSet.toTop'.map f)) R :=
  cokernel.map (_root_.SSet.chainComplexMap f R)
    (DifferentialGeometry.Homology.relativeInclusion (_root_.SSet.toTop'.obj X)
      (Set.range (_root_.SSet.toTop'.map f)) R)
    (CategoryTheory.CategoryStruct.comp (realizationChainMap A R) (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map (realizationToRange f)))
    (realizationChainMap X R) (relativeRealizationSquare R f)
@[simp]
theorem relativeRealizationProjection (f : A ⟶ X) :
    CategoryTheory.CategoryStruct.comp (cokernel.π (_root_.SSet.chainComplexMap f R)) (relativeRealizationChainMap R f) =
      CategoryTheory.CategoryStruct.comp (realizationChainMap X R) (DifferentialGeometry.Homology.relativeProjection (_root_.SSet.toTop'.obj X) (Set.range (_root_.SSet.toTop'.map f)) R) :=
  cokernel.π_desc _ _ _
theorem relativeRealizationProjection_assoc (f : A ⟶ X) {Z : ChainComplex (ModuleCat.{u} k) ℕ}
    (h : DifferentialGeometry.Homology.relativeChainComplex (_root_.SSet.toTop'.obj X)
      (Set.range (_root_.SSet.toTop'.map f)) R ⟶ Z) :
    CategoryTheory.CategoryStruct.comp (cokernel.π (_root_.SSet.chainComplexMap f R)) (CategoryTheory.CategoryStruct.comp (relativeRealizationChainMap R f) (h)) =
      CategoryTheory.CategoryStruct.comp (realizationChainMap X R) (CategoryTheory.CategoryStruct.comp (DifferentialGeometry.Homology.relativeProjection (_root_.SSet.toTop'.obj X) (Set.range (_root_.SSet.toTop'.map f)) R) (h)) := by
  rw [← Category.assoc, relativeRealizationProjection, Category.assoc]
theorem quasiIso_relativeRealizationChainMap (f : A ⟶ X) [Mono f]
    (hf : IsEmbedding (_root_.SSet.toTop'.map f))
    (hA : QuasiIso (realizationChainMap A R)) (hX : QuasiIso (realizationChainMap X R)) :
    QuasiIso (relativeRealizationChainMap R f) := by
  have : Mono (_root_.SSet.chainComplexMap f R) := by
    unfold _root_.SSet.chainComplexMap
    infer_instance
  have : IsIso (realizationToRange f) := isIso_realizationToRange f hf
  have : QuasiIso (realizationChainMap A R) := hA
  unfold relativeRealizationChainMap
  exact DifferentialGeometry.HomologicalComplex.quasiIso_cokernel_map _ _ _ _ _
    (quasiIso_comp (realizationChainMap A R)
      (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map (realizationToRange f))) hX
def relativeRealizationShortComplexMap (f : A ⟶ X) :
    DifferentialGeometry.HomologicalComplex.cokernelSequence (_root_.SSet.chainComplexMap f R) ⟶
      DifferentialGeometry.Homology.relativeShortComplex (_root_.SSet.toTop'.obj X)
        (Set.range (_root_.SSet.toTop'.map f)) R where
  τ₁ := CategoryTheory.CategoryStruct.comp (realizationChainMap A R) (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map (realizationToRange f))
  τ₂ := realizationChainMap X R
  τ₃ := relativeRealizationChainMap R f
  comm₁₂ := (relativeRealizationSquare R f).symm
  comm₂₃ := (relativeRealizationProjection R f).symm
variable {f : A ⟶ X} {g : B ⟶ Y} {a : A ⟶ B} {b : X ⟶ Y}
  (w : CategoryTheory.CategoryStruct.comp (f) (b) = CategoryTheory.CategoryStruct.comp (a) (g))
include w
theorem simplicialChainSquare :
    CategoryTheory.CategoryStruct.comp (_root_.SSet.chainComplexMap f R) (_root_.SSet.chainComplexMap b R) =
      CategoryTheory.CategoryStruct.comp (_root_.SSet.chainComplexMap a R) (_root_.SSet.chainComplexMap g R) := by
  change CategoryTheory.CategoryStruct.comp ((((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map f)) ((((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map b)) =
    CategoryTheory.CategoryStruct.comp ((((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map a)) ((((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R).map g))
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, w]
def relativeSimplicialChainMap :
    cokernel (_root_.SSet.chainComplexMap f R) ⟶ cokernel (_root_.SSet.chainComplexMap g R) :=
  cokernel.map _ _ (_root_.SSet.chainComplexMap a R) (_root_.SSet.chainComplexMap b R)
    (simplicialChainSquare R w)
@[simp]
theorem relativeSimplicialProjection :
    CategoryTheory.CategoryStruct.comp (cokernel.π (_root_.SSet.chainComplexMap f R)) (relativeSimplicialChainMap R w) =
      CategoryTheory.CategoryStruct.comp (_root_.SSet.chainComplexMap b R) (cokernel.π (_root_.SSet.chainComplexMap g R)) :=
  cokernel.π_desc _ _ _
theorem relativeSimplicialProjection_assoc {Z : ChainComplex (ModuleCat.{u} k) ℕ}
    (h : cokernel (_root_.SSet.chainComplexMap g R) ⟶ Z) :
    CategoryTheory.CategoryStruct.comp (cokernel.π (_root_.SSet.chainComplexMap f R)) (CategoryTheory.CategoryStruct.comp (relativeSimplicialChainMap R w) (h)) =
      CategoryTheory.CategoryStruct.comp (_root_.SSet.chainComplexMap b R) (CategoryTheory.CategoryStruct.comp (cokernel.π (_root_.SSet.chainComplexMap g R)) (h)) := by
  rw [← Category.assoc, relativeSimplicialProjection, Category.assoc]
theorem realizationRange_mapsTo :
    Set.MapsTo (_root_.SSet.toTop'.map b) (Set.range (_root_.SSet.toTop'.map f))
      (Set.range (_root_.SSet.toTop'.map g)) := by
  rintro x ⟨z, rfl⟩
  have hw := congrArg (fun v ↦ _root_.SSet.toTop'.map v) w
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hw
  exact ⟨(_root_.SSet.toTop'.map a) z, (ConcreteCategory.congr_hom hw z).symm⟩
theorem relativeRealizationChainMap_naturality :
    CategoryTheory.CategoryStruct.comp (relativeSimplicialChainMap R w) (relativeRealizationChainMap R g) =
      CategoryTheory.CategoryStruct.comp (relativeRealizationChainMap R f) (DifferentialGeometry.Homology.relativeChainMap R (_root_.SSet.toTop'.map b) (realizationRange_mapsTo w)) := by
  apply (cancel_epi (cokernel.π (_root_.SSet.chainComplexMap f R))).mp
  simp only [relativeSimplicialProjection_assoc, relativeRealizationProjection,
    relativeRealizationProjection_assoc,
    DifferentialGeometry.Homology.relativeProjection_chainMap]
  exact congrArg (fun v ↦ CategoryTheory.CategoryStruct.comp (v) (DifferentialGeometry.Homology.relativeProjection (_root_.SSet.toTop'.obj Y) (Set.range (_root_.SSet.toTop'.map g)) R)) (realizationChainMap_naturality b R)
end DifferentialGeometry.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial
universe u
namespace DifferentialGeometry.SSet
theorem isIso_realizationChainMap_of_isEmpty {k : Type u} [Ring k]
    (R : ModuleCat.{u} k) (X : _root_.SSet.{u}) [IsEmpty (_root_.SSet.toTop'.obj X)] :
    IsIso (realizationChainMap X R) := by
  have he (m : ℕ) (x : (TopCat.toSSet'.obj (_root_.SSet.toTop'.obj X)) _⦋m⦌) : False :=
    isEmptyElim ((show SimplexCategory.toTop'.obj ⦋m⦌ ⟶ _root_.SSet.toTop'.obj X from x.down)
      (Classical.ofNonempty : SimplexCategory.toTop'.obj ⦋m⦌))
  have hs (m : ℕ) : IsZero ((X.chainComplex R).X m) := by
    rw [IsZero.iff_id_eq_zero]
    apply _root_.SSet.chainComplex_hom_ext
    intro x
    exact (he m ((sSetTopAdj'.unit.app X).app _ x)).elim
  have ht (m : ℕ) :
      IsZero (((TopCat.toSSet'.obj (_root_.SSet.toTop'.obj X)).chainComplex R).X m) := by
    rw [IsZero.iff_id_eq_zero]
    apply _root_.SSet.chainComplex_hom_ext
    intro x
    exact (he m x).elim
  have (m : ℕ) : IsIso ((realizationChainMap X R).f m) := (hs m).isIso (ht m) _
  exact _root_.HomologicalComplex.Hom.isIso_of_components _
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
  {n : ℕ} {X Y : _root_.SSet.{u}}
  {g : (_root_.SSet.boundary n : _root_.SSet) ⟶ X}
  {r : (Δ[n] : _root_.SSet) ⟶ Y} {b : X ⟶ Y}
  (h : IsPushout (_root_.SSet.boundary n).ι g r b)
include h
theorem isIso_relativeSimplicialChainMap_of_isPushout :
    IsIso (relativeSimplicialChainMap R h.w) := by
  exact isIso_cokernel_map_of_isPushout
    (h.map ((_root_.SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R))
theorem relativeRealizationChainMap_cell :
    CategoryTheory.CategoryStruct.comp (relativeSimplicialChainMap R h.w) (relativeRealizationChainMap R b) =
      CategoryTheory.CategoryStruct.comp (relativeRealizationChainMap R (_root_.SSet.boundary n).ι) (realizedCellRelativeChainMap R h) :=
  relativeRealizationChainMap_naturality R h.w
theorem quasiIso_relativeRealizationChainMap_of_cell
    (hBoundary : QuasiIso (realizationChainMap (_root_.SSet.boundary n : _root_.SSet) R)) :
    QuasiIso (relativeRealizationChainMap R b) := by
  have : IsIso (relativeSimplicialChainMap R h.w) :=
    isIso_relativeSimplicialChainMap_of_isPushout R h
  have : QuasiIso (relativeRealizationChainMap R (_root_.SSet.boundary n).ι) :=
    quasiIso_relativeRealizationChainMap R _ (isClosedEmbedding_toTop_boundaryι n).isEmbedding
      hBoundary (quasiIso_realizationChainMap_stdSimplex n R)
  have : QuasiIso (realizedCellRelativeChainMap R h) :=
    quasiIso_realizedCellRelativeChainMap R h
  have : QuasiIso (CategoryTheory.CategoryStruct.comp (relativeSimplicialChainMap R h.w) (relativeRealizationChainMap R b)) := by
    rw [relativeRealizationChainMap_cell R h]
    exact quasiIso_comp _ _
  exact quasiIso_of_comp_left (relativeSimplicialChainMap R h.w) _
theorem quasiIso_realizationChainMap_of_cell
    (hBoundary : QuasiIso (realizationChainMap (_root_.SSet.boundary n : _root_.SSet) R))
    (hX : QuasiIso (realizationChainMap X R)) :
    QuasiIso (realizationChainMap Y R) := by
  have : Mono b := Adhesive.mono_of_isPushout_of_mono_left h
  have : Mono (_root_.SSet.chainComplexMap b R) := by
    unfold _root_.SSet.chainComplexMap
    infer_instance
  have : IsIso (realizationToRange b) :=
    isIso_realizationToRange b (isClosedEmbedding_toTop_attachment h).isEmbedding
  have : QuasiIso (realizationChainMap X R) := hX
  exact DifferentialGeometry.HomologicalComplex.quasiIso_middle (relativeRealizationShortComplexMap R b)
    (DifferentialGeometry.HomologicalComplex.cokernelSequence_shortExact _)
    (DifferentialGeometry.Homology.relativeShortExact _ _ R)
    (quasiIso_comp (realizationChainMap X R)
      (((singularChainComplexFunctor' (ModuleCat.{u} k)).obj R).map (realizationToRange b)))
    (quasiIso_relativeRealizationChainMap_of_cell R h hBoundary)
end DifferentialGeometry.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
universe u
namespace DifferentialGeometry.SSet
variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
theorem quasiIso_realizationChainMap_of_finite (X : _root_.SSet.{u}) [X.Finite] :
    QuasiIso (realizationChainMap X R) := by
  apply finite_cell_induction (fun Y ↦ QuasiIso (realizationChainMap Y R)) ?_ ?_ X
  · intro Y hY
    let e : _root_.SSet.toTop'.obj Y ≅ TopCat.of PEmpty.{u + 1} :=
      (hY.isInitialObj _root_.SSet.toTop' Y).uniqueUpToIso TopCat.isInitialPEmpty
    have : IsEmpty (_root_.SSet.toTop'.obj Y) := ⟨fun y ↦ isEmptyElim (e.hom y)⟩
    have : IsIso (realizationChainMap Y R) := isIso_realizationChainMap_of_isEmpty R Y
    infer_instance
  · intro n A B g r b h hBoundary hA
    exact quasiIso_realizationChainMap_of_cell R h hBoundary hA
def realizationHomologyIso (X : _root_.SSet.{u}) [X.Finite] (n : ℕ) :
    X.homology R n ≅
      ((singularHomologyFunctor' (ModuleCat.{u} k) n).obj R).obj (_root_.SSet.toTop'.obj X) := by
  have : QuasiIso (realizationChainMap X R) := quasiIso_realizationChainMap_of_finite R X
  exact isoOfQuasiIsoAt (realizationChainMap X R) n
end DifferentialGeometry.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits DirectSum
universe u
namespace DifferentialGeometry.SSet
variable {k : Type u} [Field k] (X : _root_.SSet.{u}) (R : ModuleCat.{u} k)
private def normalizedChainComplexXIso (n : ℕ) :
    (X.normalizedChainComplex R).X n ≅ ModuleCat.of k (⨁ (_ : X.nonDegenerate n), R) := by
  classical
  exact (X.isColimitCofanNormalizedChainComplex R n).coconePointUniqueUpToIso
    (ModuleCat.coproductCoconeIsColimit (fun _ : X.nonDegenerate n => R))
theorem finiteDimensional_normalizedChainComplex_X (n : ℕ)
    [Finite (X.nonDegenerate n)] [FiniteDimensional k R] :
    FiniteDimensional k ((X.normalizedChainComplex R).X n) := by
  classical
  let : Fintype (X.nonDegenerate n) := Fintype.ofFinite (X.nonDegenerate n)
  let e := (normalizedChainComplexXIso X R n).toLinearEquiv.trans
    (DirectSum.linearEquivFunOnFintype k (X.nonDegenerate n) (fun _ => R))
  exact e.symm.finiteDimensional
theorem finrank_normalizedChainComplex_X (n : ℕ) [Finite (X.nonDegenerate n)] :
    Module.finrank k ((X.normalizedChainComplex R).X n) =
      Nat.card (X.nonDegenerate n) * Module.finrank k R := by
  classical
  let : Fintype (X.nonDegenerate n) := Fintype.ofFinite (X.nonDegenerate n)
  let e := (normalizedChainComplexXIso X R n).toLinearEquiv.trans
    (finsuppLEquivDirectSum k R (X.nonDegenerate n)).symm
  rw [e.finrank_eq, Module.finrank_finsupp]
  simp
theorem homologyEulerChar_chainComplex_eq_normalizedChainComplex :
    (X.chainComplex R).homologyEulerChar = (X.normalizedChainComplex R).homologyEulerChar := by
  unfold _root_.HomologicalComplex.homologyEulerChar GradedObject.eulerChar
  congr 1
  funext n
  congr 2
  exact (isoOfQuasiIsoAt (X.toNormalizedChainComplex R) n).toLinearEquiv.finrank_eq
theorem eulerChar_normalizedChainComplex_eq_homologyEulerChar
    [X.Finite] [FiniteDimensional k R] :
    (X.normalizedChainComplex R).eulerChar = (X.chainComplex R).homologyEulerChar := by
  have : ∀ n : ℕ, FiniteDimensional k ((X.normalizedChainComplex R).X n) :=
    fun n => finiteDimensional_normalizedChainComplex_X X R n
  rw [homologyEulerChar_chainComplex_eq_normalizedChainComplex]
  apply DifferentialGeometry.HomologicalComplex.eulerChar_eq_homologyEulerChar
  obtain ⟨d, _⟩ := X.hasDimensionLT_of_finite
  exact ⟨d, fun n hn => X.isZero_normalizedChainComplex_X_of_hasDimensionLT R n d hn.le⟩
variable (k)
theorem homologyEulerChar_eq_sum_card_nonDegenerate [X.Finite]
    (d : ℕ) [X.HasDimensionLT d] :
    (X.chainComplex (ModuleCat.of k k)).homologyEulerChar =
      ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * Nat.card (X.nonDegenerate n) := by
  rw [← eulerChar_normalizedChainComplex_eq_homologyEulerChar]
  have hs : GradedObject.finrankSupport (X.normalizedChainComplex (ModuleCat.of k k)).X ⊆
      Finset.range d := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro n hn
    have := ModuleCat.subsingleton_of_isZero
      (X.isZero_normalizedChainComplex_X_of_hasDimensionLT (ModuleCat.of k k) n d
        (by simpa [Finset.mem_range] using hn))
    exact Module.finrank_zero_of_subsingleton
  rw [_root_.HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ hs]
  simp [finrank_normalizedChainComplex_X, ComplexShape.χ]
end DifferentialGeometry.SSet
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
universe u
namespace DifferentialGeometry.SSet
variable (k : Type u) [Field k] (X : _root_.SSet.{u}) [X.Finite]
theorem eulerChar_realization_eq_homologyEulerChar :
    DifferentialGeometry.Homology.eulerChar k (_root_.SSet.toTop'.obj X) =
      (X.chainComplex (ModuleCat.of k k)).homologyEulerChar := by
  apply finsum_congr
  intro n
  rw [(realizationHomologyIso (ModuleCat.of k k) X n).toLinearEquiv.finrank_eq]
theorem eulerChar_realization_eq_sum_card_nonDegenerate (d : ℕ) [X.HasDimensionLT d] :
    DifferentialGeometry.Homology.eulerChar k (_root_.SSet.toTop'.obj X) =
      ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * Nat.card (X.nonDegenerate n) := by
  rw [eulerChar_realization_eq_homologyEulerChar,
    homologyEulerChar_eq_sum_card_nonDegenerate (X := X) (k := k) d]
end DifferentialGeometry.SSet
end
end
section
noncomputable section
open CategoryTheory
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {ι : Type u} [LinearOrder ι] (K : PreAbstractSimplicialComplex ι) [Finite K.faces]
theorem card_orderedSimplicialSet_nonDegenerate (n : ℕ) :
    Nat.card ((orderedSimplicialSet K).nonDegenerate n) = (facesOfCard K (n + 1)).card := by
  let e : {s : Finset ι // s ∈ K ∧ s.card = n + 1} ≃ (facesOfCard K (n + 1)) :=
    Equiv.subtypeEquivRight (fun _ => (mem_facesOfCard K).symm)
  rw [Nat.card_congr ((orderedNondegenerateFaceEquiv K n).trans e), Nat.card_eq_fintype_card]
  exact Fintype.card_coe _
theorem eulerChar_orderedRealization_eq_faceEulerChar (k : Type u) [Field k] :
    DifferentialGeometry.Homology.eulerChar k (SSet.toTop'.obj (orderedSimplicialSet K)) = faceEulerChar K := by
  classical
  let d := (Set.toFinite K.faces).toFinset.sup Finset.card
  have hd : ∀ s ∈ K, s.card ≤ d := by
    intro s hs
    exact Finset.le_sup (f := Finset.card) ((Set.toFinite K.faces).mem_toFinset.mpr hs)
  have : (orderedSimplicialSet K).HasDimensionLT d := orderedSimplicialSet_hasDimensionLT K d hd
  rw [DifferentialGeometry.SSet.eulerChar_realization_eq_sum_card_nonDegenerate k _ d,
    faceEulerChar_eq_sum K d hd, Finset.sum_range_succ']
  simp only [pow_zero, facesOfCard_zero, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro n _
  rw [card_orderedSimplicialSet_nonDegenerate, pow_succ]
  ring
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
noncomputable section
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
  (k : Type u) [Field k]
theorem eulerChar_geometricSpace_eq_faceEulerChar :
    DifferentialGeometry.Homology.eulerChar k (TopCat.of K.space) =
      faceEulerChar K.toPreAbstractSimplicialComplex := by
  classical
  let := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  exact (DifferentialGeometry.Homology.eulerChar_eq_of_homeomorph k
    (Y := TopCat.of K.space) (geometricRealizationHomeomorphism K)).symm.trans
    (eulerChar_orderedRealization_eq_faceEulerChar K.toPreAbstractSimplicialComplex k)
end DifferentialGeometry.Topology.SimplicialComplex
end
end
section
open Finset
namespace DifferentialGeometry.Topology.SimplicialComplex
variable {ι : Type*}
def simplex (vertices : Finset ι) : PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ s ⊆ vertices}
  isRelLowerSet_faces := fun {_s} hs => ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans hs.2⟩⟩
def boundarySimplex (vertices : Finset ι) : PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ s ⊂ vertices}
  isRelLowerSet_faces := fun {_s} hs => ⟨hs.1, fun _ hts ht => ⟨ht, lt_of_le_of_lt hts hs.2⟩⟩
theorem boundarySimplex_le_simplex (vertices : Finset ι) :
    boundarySimplex vertices ≤ simplex vertices :=
  fun _ hs => ⟨hs.1, hs.2.le⟩
instance (vertices : Finset ι) : Finite (simplex vertices).faces := by
  classical
  apply Set.Finite.to_subtype
  exact vertices.powerset.finite_toSet.subset fun s hs => mem_powerset.mpr hs.2
instance (vertices : Finset ι) : Finite (boundarySimplex vertices).faces :=
  Set.Finite.to_subtype ((Set.toFinite (simplex vertices).faces).subset
    (boundarySimplex_le_simplex vertices))
noncomputable section
private theorem simplex_faces_toFinset [DecidableEq ι] (vertices : Finset ι) :
    (Set.toFinite (simplex vertices).faces).toFinset = vertices.powerset.erase ∅ := by
  ext s
  simp only [Set.Finite.mem_toFinset, mem_erase, mem_powerset]
  change (s.Nonempty ∧ s ⊆ vertices) ↔ (s ≠ ∅ ∧ s ⊆ vertices)
  rw [nonempty_iff_ne_empty]
private theorem boundarySimplex_faces_toFinset [DecidableEq ι] (vertices : Finset ι) :
    (Set.toFinite (boundarySimplex vertices).faces).toFinset =
      (Set.toFinite (simplex vertices).faces).toFinset.erase vertices := by
  ext s
  simp only [Set.Finite.mem_toFinset, mem_erase]
  change (s.Nonempty ∧ s ⊂ vertices) ↔ (s ≠ vertices ∧ s.Nonempty ∧ s ⊆ vertices)
  rw [lt_iff_le_and_ne]
  tauto
theorem faceEulerChar_simplex {vertices : Finset ι} (hvertices : vertices.Nonempty) :
    faceEulerChar (simplex vertices) = 1 := by
  classical
  rw [faceEulerChar, simplex_faces_toFinset, sum_neg_distrib]
  have hsum := sum_erase_add (s := vertices.powerset)
    (f := fun s : Finset ι => (-1 : ℤ) ^ s.card) (mem_powerset.mpr (empty_subset vertices))
  rw [sum_powerset_neg_one_pow_card_of_nonempty hvertices] at hsum
  simp only [card_empty, pow_zero] at hsum
  omega
theorem faceEulerChar_boundarySimplex {vertices : Finset ι} (hvertices : vertices.Nonempty) :
    faceEulerChar (boundarySimplex vertices) = 1 + (-1 : ℤ) ^ vertices.card := by
  classical
  have hmem : vertices ∈ (Set.toFinite (simplex vertices).faces).toFinset := by
    exact (Set.toFinite (simplex vertices).faces).mem_toFinset.mpr ⟨hvertices, subset_refl _⟩
  have hsum := sum_erase_add (s := (Set.toFinite (simplex vertices).faces).toFinset)
    (f := fun s : Finset ι => -(-1 : ℤ) ^ s.card) hmem
  have hsimplex := faceEulerChar_simplex hvertices
  rw [faceEulerChar, boundarySimplex_faces_toFinset]
  change (∑ s ∈ (Set.toFinite (simplex vertices).faces).toFinset.erase vertices,
    -(-1 : ℤ) ^ s.card) + -(-1 : ℤ) ^ vertices.card =
    faceEulerChar (simplex vertices) at hsum
  rw [hsimplex] at hsum
  omega
end
end DifferentialGeometry.Topology.SimplicialComplex
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
noncomputable def IsPLHomeomorphOn.homeomorph [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} {P : Set E} {Q : Set F} (h : IsPLHomeomorphOn f P Q) : P ≃ₜ Q where
  toFun x := ⟨f x, h.bijOn.mapsTo x.2⟩
  invFun y := ⟨Function.invFunOn f P y, h.bijOn.surjOn.mapsTo_invFunOn y.2⟩
  left_inv x := Subtype.ext (h.bijOn.invOn_invFunOn.1 x.2)
  right_inv y := Subtype.ext (h.bijOn.invOn_invFunOn.2 y.2)
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.mp h.isPiecewiseAffineOn.continuousOn).subtype_mk _
  continuous_invFun :=
    (continuousOn_iff_continuous_domRestrict.mp
      h.isPiecewiseAffineOn_invFunOn.continuousOn).subtype_mk _
theorem eulerChar_stdSimplex (n : ℕ) :
    Homology.eulerChar ℚ (TopCat.of (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1)))) = 1 := by
  have : ContractibleSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) :=
    (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (n + 1))).contractibleSpace
      ⟨_, Convexity.StdSimplex.single_mem_coordinateSet ℝ (0 : Fin (n + 1))⟩
  exact Homology.eulerChar_of_contractible ℚ
theorem simplexBoundary_toPreAbstractSimplicialComplex {T : Finset E}
    (hT : AffineIndependent ℝ ((↑) : T → E)) :
    (simplexBoundary T hT).toPreAbstractSimplicialComplex = SimplicialComplex.boundarySimplex T :=
        by
  ext s
  change s ⊆ T ∧ s.Nonempty ∧ s ≠ T ↔ s.Nonempty ∧ s ⊂ T
  rw [Finset.ssubset_iff_subset_ne]
  tauto
theorem faceEulerChar_congr {ι : Type*} {K₁ K₂ : PreAbstractSimplicialComplex ι}
    [Finite K₁.faces] [Finite K₂.faces] (h : K₁ = K₂) :
    SimplicialComplex.faceEulerChar K₁ = SimplicialComplex.faceEulerChar K₂ := by
  subst h
  rfl
theorem faceEulerChar_simplexBoundary {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
    [Finite (simplexBoundary T hT).faces] (hne : T.Nonempty) :
    SimplicialComplex.faceEulerChar (simplexBoundary T hT).toPreAbstractSimplicialComplex =
      1 + (-1 : ℤ) ^ T.card :=
  (faceEulerChar_congr (simplexBoundary_toPreAbstractSimplicialComplex hT)).trans
    (SimplicialComplex.faceEulerChar_boundarySimplex hne)
theorem eulerChar_stdSimplexBoundary (n : ℕ) :
    Homology.eulerChar ℚ (TopCat.of (stdSimplexBoundary (n + 1))) = 1 + (-1 : ℤ) ^ n := by
  obtain ⟨f, hf⟩ := isPLSphere_simplexBoundary_std n
  have hfin :=
    (simplexBoundary_faces_finite (stdVertices n) (stdVertices_affineIndependent n)).to_subtype
  have hne : (stdVertices n).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le two_pos (two_le_card_stdVertices n))
  rw [Homology.eulerChar_eq_of_homeomorph ℚ (X := TopCat.of (stdSimplexBoundary (n + 1)))
    (Y := TopCat.of (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).space)
    hf.homeomorph, SimplicialComplex.eulerChar_geometricSpace_eq_faceEulerChar,
    faceEulerChar_simplexBoundary _ hne, card_stdVertices, pow_succ, pow_succ]
  ring
theorem not_isPLHomeomorphOn_stdSimplex_stdSimplexBoundary (n : ℕ)
    (f : (Fin (n + 1) → ℝ) → (Fin (n + 2) → ℝ)) :
    ¬ IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) (stdSimplexBoundary (n + 1)) := by
  intro hf
  have h := Homology.eulerChar_eq_of_homeomorph ℚ
    (X := TopCat.of (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))))
    (Y := TopCat.of (stdSimplexBoundary (n + 1))) hf.homeomorph
  rw [eulerChar_stdSimplex, eulerChar_stdSimplexBoundary] at h
  have hzero : ((-1 : ℤ) ^ n) = 0 := by linarith
  exact pow_ne_zero n (by norm_num) hzero
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
section Star
variable [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) (v : E)
end Star
section LinkIso
variable [DecidableEq E] [DecidableEq F] {K : Geometry.SimplicialComplex ℝ E}
  {L : Geometry.SimplicialComplex ℝ F} {φ : E → F} {φ' : F → E}
end LinkIso
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Facet
variable [DecidableEq E] {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E)) {a : E}
  (ha : a ∈ T) {p : E} (hp : p ∈ openSimplex (T.erase a))
include hT hp
end Facet
section FarComplex
variable [DecidableEq E] {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E)) {a : E}
  (ha : a ∈ T)
include hT ha
end FarComplex
section HalfSimplex
end HalfSimplex
section Cover
variable [DecidableEq E]
end Cover
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Simplex
variable (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
end Simplex
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Avoiding
variable (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E)) (A : Finset (Finset E))
end Avoiding
section Weights
variable {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
include hT
variable {A : Finset (Finset E)} {σ₀ : Finset E} (hσ₀ : σ₀ ∈ A) (hσ₀T : σ₀ ⊆ T) {p : E}
  (hp : p ∈ openSimplex σ₀)
include hσ₀ hσ₀T
include hp
end Weights
section Ball
variable {T : Finset E} (hT : AffineIndependent ℝ ((↑) : T → E))
end Ball
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section UnionComplex
variable (K₁ K₂ : Geometry.SimplicialComplex ℝ E)
  (h : ∀ s ∈ K₁.faces, ∀ t ∈ K₂.faces,
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆ convexHull ℝ ((s : Set E) ∩ (t : Set E)))
end UnionComplex
section Swap
variable {α : Type*} [DecidableEq α]
end Swap
section Stellar
variable [DecidableEq E] {T σ₀ : Finset E} {a c : E} (hT : AffineIndependent ℝ ((↑) : T → E))
  (hT' : AffineIndependent ℝ ((↑) : T.erase a → E)) (hσ₀T : σ₀ ⊆ T) (ha : a ∈ σ₀)
  (hc : c ∈ openSimplex (T \ σ₀))
include hT' ha hc
end Stellar
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [DecidableEq E] {T : Finset E}
  (hT : AffineIndependent ℝ ((↑) : T → E))
  {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
include hT
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section Boundary
variable [DecidableEq E] (n : ℕ) (K : Geometry.SimplicialComplex ℝ E)
end Boundary
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
section JoinData


variable [DecidableEq E] [DecidableEq F]
end JoinData
section JoinComplex
variable [DecidableEq E] [DecidableEq F] (K : Geometry.SimplicialComplex ℝ E)
  (L : Geometry.SimplicialComplex ℝ F)
end JoinComplex
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
section InternalJoin
variable [DecidableEq E] (K A B : Geometry.SimplicialComplex ℝ E)
variable (hA : A.faces ⊆ K.faces) (hB : B.faces ⊆ K.faces)
  (hunion : ∀ s ∈ A.faces, ∀ t ∈ B.faces, s ∪ t ∈ K.faces)
end InternalJoin
section VertexMap
variable (A : Geometry.SimplicialComplex ℝ E)
end VertexMap
section GlueIso
end GlueIso
section SimplexInstances
end SimplexInstances
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [DecidableEq E] [DecidableEq F] {σ : Finset E}
  (hσ : AffineIndependent ℝ ((↑) : σ → E)) {τ : Finset F}
  (hτ : AffineIndependent ℝ ((↑) : τ → F))
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) {t : Finset E} (ht : t ∈ K.faces)
include ht
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
section Ball
variable [DecidableEq E]
end Ball
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
open scoped Manifold
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
section Zero
variable (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
end Zero
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
open scoped Manifold
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {n m : ℕ}
variable (n m) {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
variable {n m}
universe u
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
open scoped Manifold
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {n m p : ℕ} {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin p)) P]
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
universe u
section HomeomorphInto
variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
variable {f : M → N} {K : Set M}
end HomeomorphInto
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
section PLLocal
variable {n m p : ℕ} {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin p)) P]
end PLLocal
section CollarOrder
variable {E : Type*}
end CollarOrder
section CollarMetric
variable {E : Type*} [NormedAddCommGroup E]
end CollarMetric
section Inward
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
end Inward
section Manifold
variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]
end Manifold
section Witness
end Witness
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
section Composition
variable {n m p : ℕ} {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin p)) P]
end Composition
section Glue
variable {X Y : Type*}
end Glue
section Stages
variable {n : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [MetricSpace M₂]
end Stages
section Witness
variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]
end Witness
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
section Union
variable {n m : ℕ} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
end Union
section Pasting
variable {n : ℕ} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
end Pasting
end DifferentialGeometry.Topology.PiecewiseLinear
end
section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
section ModelBridge
end ModelBridge
section Conjugation
variable {M₁ M₂ : Type*} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [TopologicalSpace M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
end Conjugation
section CellExtension
variable {M₁ M₂ : Type*} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [TopologicalSpace M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
end CellExtension
section Assembly
universe u
variable {Λ : Type u} {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [TopologicalSpace M₂] [T2Space M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] [Nonempty M₂]
end Assembly
end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace MoiseBridge
def HPs {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : Set A) : Prop :=
  IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {x | ∀ i, l i x ≤ c i}

def PAs {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) : Prop :=
  ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
    (∀ i, HPs (C i) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x

theorem hps_iff {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : Set A) :
    HPs C ↔ IsHPolytope C := by
  constructor
  · rintro ⟨hc, k, l, c, rfl⟩
    exact ⟨hc, Fin k, inferInstance, l, c, rfl⟩
  · rintro ⟨hc, ι, hι, l, c, rfl⟩
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    refine ⟨hc, k, fun i => l (e.symm i), fun i => c (e.symm i), ?_⟩
    ext x
    simp only [mem_setOf_eq]
    exact ⟨fun h i => h (e.symm i), fun h i => by simpa using h (e i)⟩

theorem pas_iff {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) :
    PAs f s x ↔ IsPiecewiseAffineWithinAt f s x := by
  constructor
  · rintro ⟨m, C, F, hC, hx⟩
    exact ⟨Fin m, inferInstance, C, F, fun i => ⟨(hps_iff _).1 (hC i).1, (hC i).2⟩, hx⟩
  · rintro ⟨ι, hι, C, F, hC, hx⟩
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    refine ⟨m, fun i => C (e.symm i), fun i => F (e.symm i),
      fun i => ⟨(hps_iff _).2 (hC _).1, (hC _).2⟩, ?_⟩
    rwa [e.symm.surjective.iUnion_comp C]

end MoiseBridge

open MoiseBridge in
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2]
  intro n g ⟨hb, hg, hinv⟩
  exact not_isPLHomeomorphOn_stdSimplex_stdSimplexBoundary n g
    ⟨hb, fun x hx => (pas_iff _ _ _).1 (hg x hx), fun y hy => (pas_iff _ _ _).1 (hinv y hy)⟩
