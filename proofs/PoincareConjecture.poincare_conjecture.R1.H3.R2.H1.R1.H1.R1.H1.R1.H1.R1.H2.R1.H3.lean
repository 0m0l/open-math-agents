import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
/-!
Proof of the invariance-of-domain step `H3` of the reduction above. The development below is derived from
`liao9yuan/differential-geometry-mathdb` (`9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568`, Apache-2.0,
Copyright (c) 2026 DifferentialGeometry contributors), cut to what invariance of domain needs,
with Mathlib definitions backported where the site's Mathlib differs (credits below).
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
  CategoryTheory.CategoryStruct.comp (SSet.stdSimplex.whiskerLeft sSetTopAdj'.unit)
    (Functor.whiskerRight SSet.toTopSimplex'.hom TopCat.toSSet')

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
    CategoryTheory.CategoryStruct.comp (stdSimplex.δ 1) toSSetObjI'.{u} = SSet.const (TopCat.toSSetObj₀Equiv'.symm 0) := by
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
    CategoryTheory.CategoryStruct.comp (stdSimplex.δ 0) toSSetObjI'.{u} = SSet.const (TopCat.toSSetObj₀Equiv'.symm 1) := by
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
  trans CategoryTheory.CategoryStruct.comp (stdSimplex.δ 1) toSSetObjI'
  · simp [← yonedaEquiv_symm_comp, stdSimplex.δ_one_eq_const]
  · simp [δ_one_toSSetObjI']

lemma toSSetObj_app_const_one' :
    toSSetObjI'.app (op ⦋0⦌) (const _ 1 _) = TopCat.toSSetObj₀Equiv'.symm 1 := by
  apply yonedaEquiv.symm.injective
  trans CategoryTheory.CategoryStruct.comp (stdSimplex.δ 0) toSSetObjI'
  · simp [← yonedaEquiv_symm_comp, stdSimplex.δ_zero_eq_const]
  · simp [δ_zero_toSSetObjI']

open Functor.Monoidal in
lemma ι₀_whiskerLeft_toSSetObjI'_μ (X : TopCat.{u}) :
    CategoryTheory.CategoryStruct.comp SSet.ι₀ (CategoryTheory.CategoryStruct.comp (TopCat.toSSet'.obj X ◁ SSet.stdSimplex.toSSetObjI')
      (Functor.LaxMonoidal.μ TopCat.toSSet' X TopCat.I)) = TopCat.toSSet'.map TopCat.ι₀ := by
  rw [← cancel_mono (μIso _ _ _).inv, Category.assoc, Category.assoc, μIso_inv,
    μ_δ, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [← Functor.map_comp, toSSetObj_app_const_zero']

open Functor.Monoidal in
lemma ι₁_whiskerLeft_toSSetObjI'_μ (X : TopCat.{u}) :
    CategoryTheory.CategoryStruct.comp SSet.ι₁ (CategoryTheory.CategoryStruct.comp (TopCat.toSSet'.obj X ◁ SSet.stdSimplex.toSSetObjI')
      (Functor.LaxMonoidal.μ TopCat.toSSet' X TopCat.I)) = TopCat.toSSet'.map TopCat.ι₁ := by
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

namespace Convexity.StdSimplex
noncomputable def barycenter {M : Type*} [Nonempty M] [Fintype M] : StdSimplex ℝ M where
  weights := Finsupp.equivFunOnFinite.symm (fun _ => (Fintype.card M : ℝ)⁻¹)
  nonneg i := by simp
  total := by
    simp [Finsupp.sum_fintype, Finset.card_univ]
theorem weights_barycenter_apply {M : Type*} [Nonempty M] [Fintype M] (m : M) :
    (barycenter (M := M)).weights m = (Fintype.card M : ℝ)⁻¹ := by
  simp [barycenter]
end Convexity.StdSimplex
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
section








noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap

universe u

namespace DifferentialGeometry.Topology


abbrev integralSingularCoefficients : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)



abbrev integralSingularChains (X : Type u) [TopologicalSpace X] : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ((singularChainComplexFunctor' (ModuleCat.{u} ℤ)).obj integralSingularCoefficients).obj (TopCat.of X)


abbrev integralSingularHomology (n : ℕ) (X : Type u) [TopologicalSpace X] : ModuleCat.{u} ℤ :=
  (integralSingularChains X).homology n

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]


def integralSingularHomologyMap (n : ℕ) (f : C(X, Y)) :
    integralSingularHomology n X →ₗ[ℤ] integralSingularHomology n Y :=
  (((singularHomologyFunctor' (ModuleCat.{u} ℤ) n).obj integralSingularCoefficients).map
    (TopCat.ofHom f)).hom


theorem integralSingularHomologyMap_id (n : ℕ) :
    integralSingularHomologyMap n (.id X) = LinearMap.id :=
  congrArg ModuleCat.Hom.hom
    (((singularHomologyFunctor' (ModuleCat.{u} ℤ) n).obj integralSingularCoefficients).map_id
      (TopCat.of X))


theorem integralSingularHomologyMap_comp (n : ℕ) (f : C(X, Y)) (g : C(Y, Z)) :
    integralSingularHomologyMap n (g.comp f) =
      (integralSingularHomologyMap n g).comp (integralSingularHomologyMap n f) :=
  congrArg ModuleCat.Hom.hom
    (((singularHomologyFunctor' (ModuleCat.{u} ℤ) n).obj integralSingularCoefficients).map_comp
      (TopCat.ofHom f) (TopCat.ofHom g))



theorem integralSingularHomologyMap_homotopic (n : ℕ) {f g : C(X, Y)} (h : f.Homotopic g) :
    integralSingularHomologyMap n f = integralSingularHomologyMap n g := by
  obtain ⟨H⟩ := h
  exact congrArg ModuleCat.Hom.hom
    (@TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor' (ModuleCat.{u} ℤ)
      _ _ _ (TopCat.of X) (TopCat.of Y) (TopCat.ofHom f) (TopCat.ofHom g) _ H
        integralSingularCoefficients n)



end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open scoped Topology

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]



def integralSingularHomologyHomotopyEquiv (n : ℕ) (e : X ≃ₕ Y) :
    integralSingularHomology n X ≃ₗ[ℤ] integralSingularHomology n Y where
  toLinearMap := integralSingularHomologyMap n e.toFun
  invFun := integralSingularHomologyMap n e.invFun
  left_inv a := by
    have h := (integralSingularHomologyMap_comp n e.toFun e.invFun).symm.trans
      ((integralSingularHomologyMap_homotopic n e.left_inv).trans (integralSingularHomologyMap_id n))
    exact LinearMap.congr_fun h a
  right_inv a := by
    have h := (integralSingularHomologyMap_comp n e.invFun e.toFun).symm.trans
      ((integralSingularHomologyMap_homotopic n e.right_inv).trans (integralSingularHomologyMap_id n))
    exact LinearMap.congr_fun h a



theorem integralSingularHomology_subsingleton_of_totallyDisconnected (n : ℕ) (hn : n ≠ 0)
    (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    Subsingleton (integralSingularHomology n X) :=
  ModuleCat.subsingleton_of_isZero
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace' (ModuleCat.{u} ℤ) n
      integralSingularCoefficients (TopCat.of X) hn)



theorem integralSingularHomologyMap_const (n : ℕ) (hn : n ≠ 0) (y : Y) :
    integralSingularHomologyMap n (ContinuousMap.const X y) = 0 := by
  let f : C(X, PUnit.{u + 1}) := .const X PUnit.unit
  let g : C(PUnit.{u + 1}, Y) := .const _ y
  let := integralSingularHomology_subsingleton_of_totallyDisconnected n hn PUnit.{u + 1}
  have h : ContinuousMap.const X y = g.comp f := rfl
  rw [h, integralSingularHomologyMap_comp]
  ext a
  have ha : integralSingularHomologyMap n f a = 0 := Subsingleton.elim _ _
  simp only [LinearMap.comp_apply, ha, map_zero, LinearMap.zero_apply]


theorem integralSingularHomologyMap_nullhomotopic (n : ℕ) (hn : n ≠ 0)
    {f : C(X, Y)} (h : f.Nullhomotopic) : integralSingularHomologyMap n f = 0 := by
  obtain ⟨y, hy⟩ := h
  exact (integralSingularHomologyMap_homotopic n hy).trans
    (integralSingularHomologyMap_const n hn y)



theorem integralSingularHomology_subsingleton_of_contractible (n : ℕ) (hn : n ≠ 0)
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X] :
    Subsingleton (integralSingularHomology n X) := by
  have h := (integralSingularHomologyMap_id (X := X) n).symm.trans
    (integralSingularHomologyMap_nullhomotopic n hn (id_nullhomotopic X))
  have hz : ∀ a : integralSingularHomology n X, a = 0 := fun a => LinearMap.congr_fun h a
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Relative
section









noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]


abbrev integralSingularChainMap (f : C(X, Y)) : integralSingularChains X ⟶ integralSingularChains Y :=
  ((singularChainComplexFunctor' (ModuleCat.{u} ℤ)).obj integralSingularCoefficients).map (TopCat.ofHom f)


def singularSubspaceInclusion (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩


instance integralSingularChainMap_subspace_mono (A : Set X) :
    Mono (integralSingularChainMap (singularSubspaceInclusion A)) := by
  have : Mono (TopCat.ofHom (singularSubspaceInclusion A)) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  exact Functor.map_mono _ _



def integralRelativeChains (A : Set X) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  cokernel (integralSingularChainMap (singularSubspaceInclusion A))


def integralRelativeChainSequence (A : Set X) : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (integralSingularChainMap (singularSubspaceInclusion A))
    (cokernel.π _) (cokernel.condition _)


theorem integralRelativeChainSequence_shortExact (A : Set X) :
    (integralRelativeChainSequence A).ShortExact where
  exact := (integralRelativeChainSequence A).exact_of_g_is_cokernel (cokernelIsCokernel _)
  mono_f := integralSingularChainMap_subspace_mono A
  epi_g := inferInstanceAs (Epi (cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))))


abbrev integralRelativeHomology (n : ℕ) (A : Set X) : ModuleCat.{u} ℤ :=
  (integralRelativeChains A).homology n


def integralAbsoluteToRelative (n : ℕ) (A : Set X) :
    integralSingularHomology n X →ₗ[ℤ] integralRelativeHomology n A :=
  (HomologicalComplex.homologyMap (integralRelativeChainSequence A).g n).hom


def integralRelativeConnecting (n : ℕ) (A : Set X) :
    integralRelativeHomology (n + 1) A →ₗ[ℤ] integralSingularHomology n A :=
  ((integralRelativeChainSequence_shortExact A).δ (n + 1) n (by simp)).hom


theorem integralRelative_exact_relative (n : ℕ) (A : Set X) :
    Function.Exact (integralAbsoluteToRelative (n + 1) A) (integralRelativeConnecting n A) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((integralRelativeChainSequence_shortExact A).homology_exact₃ (n + 1) n (by simp))


theorem integralRelative_exact_subspace (n : ℕ) (A : Set X) :
    Function.Exact (integralRelativeConnecting n A)
      (integralSingularHomologyMap n (singularSubspaceInclusion A)) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((integralRelativeChainSequence_shortExact A).homology_exact₁ (n + 1) n (by simp))



def integralRelativeConnectingEquivOfContractible [ContractibleSpace X]
    (n : ℕ) (hn : n ≠ 0) (A : Set X) :
    integralRelativeHomology (n + 1) A ≃ₗ[ℤ] integralSingularHomology n A := by
  let := integralSingularHomology_subsingleton_of_contractible n hn X
  let := integralSingularHomology_subsingleton_of_contractible (n + 1) (by omega) X
  exact ((integralRelativeChainSequence_shortExact A).δIso (n + 1) n (by simp)
    (ModuleCat.isZero_of_subsingleton (integralSingularHomology (n + 1) X))
    (ModuleCat.isZero_of_subsingleton (integralSingularHomology n X))).toLinearEquiv

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexBasis
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology


abbrev integralSingularSimplex (n : ℕ) (X : Type u) [TopologicalSpace X] :=
  (TopCat.toSSet'.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌)


def integralSingularSimplexEquiv (n : ℕ) (X : Type u) [TopologicalSpace X] :
    integralSingularSimplex n X ≃ C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) :=
  (TopCat.of X).toSSetObjEquiv' (Opposite.op ⦋n⦌)



def integralSingularChainFinsuppIso (n : ℕ) (X : Type u) [TopologicalSpace X] :
    (integralSingularChains X).X n ≅
      ModuleCat.of ℤ (integralSingularSimplex n X →₀ ULift.{u} ℤ) :=
  ((TopCat.toSSet'.obj (TopCat.of X)).isColimitChainComplexXCofan
    integralSingularCoefficients n).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{u} ℤ) (integralSingularSimplex n X))



def integralSingularChainRepr (n : ℕ) (X : Type u) [TopologicalSpace X] :
    (integralSingularChains X).X n ≃ₗ[ℤ] (integralSingularSimplex n X →₀ ℤ) :=
  (integralSingularChainFinsuppIso n X).toLinearEquiv.trans
    (Finsupp.mapRange.linearEquiv ULift.moduleEquiv)



def integralSingularChainBasis (n : ℕ) (X : Type u) [TopologicalSpace X] :
    Basis (integralSingularSimplex n X) ℤ ((integralSingularChains X).X n) :=
  Basis.ofRepr (integralSingularChainRepr n X)


end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexBoundary
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]


def integralSimplexChain (n : ℕ) (σ : integralSingularSimplex n X) :
    (integralSingularChains X).X n :=
  (TopCat.toSSet'.obj (TopCat.of X)).ιChainComplex (R := integralSingularCoefficients) σ (ULift.up 1)


theorem integralSingularChainRepr_simplex (n : ℕ) (σ : integralSingularSimplex n X) :
    integralSingularChainRepr n X (integralSimplexChain n σ) = Finsupp.single σ 1 := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((TopCat.toSSet'.obj (TopCat.of X)).isColimitChainComplexXCofan integralSingularCoefficients n)
    (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{u} ℤ) (integralSingularSimplex n X)) ⟨σ⟩
  have he : (integralSingularChainFinsuppIso n X).hom (integralSimplexChain n σ) =
      Finsupp.single σ (ULift.up 1) := congrArg (fun k => k (ULift.up 1)) h
  change Finsupp.mapRange ULift.down (by rfl) ((integralSingularChainFinsuppIso n X).hom
    (integralSimplexChain n σ)) = _
  rw [he, Finsupp.mapRange_single]


theorem integralSingularChainBasis_apply (n : ℕ) (σ : integralSingularSimplex n X) :
    integralSingularChainBasis n X σ = integralSimplexChain n σ := by
  apply (integralSingularChainRepr n X).injective
  rw [integralSingularChainRepr_simplex]
  exact (integralSingularChainBasis n X).repr_self σ


theorem integralSimplexChain_boundary (n : ℕ) (σ : integralSingularSimplex (n + 1) X) :
    (integralSingularChains X).d (n + 1) n (integralSimplexChain (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        integralSimplexChain n ((TopCat.toSSet'.obj (TopCat.of X)).δ i σ) := by
  have h := (TopCat.toSSet'.obj (TopCat.of X)).ιChainComplex_d
    (R := integralSingularCoefficients) σ
  let ev : (integralSingularCoefficients.{u} ⟶
      ((TopCat.toSSet'.obj (TopCat.of X)).chainComplex integralSingularCoefficients).X n) →+
      ((TopCat.toSSet'.obj (TopCat.of X)).chainComplex integralSingularCoefficients).X n :=
    { toFun := fun f => f (ULift.up 1)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he := congrArg ev h
  refine he.trans ?_
  refine (map_sum ev _ Finset.univ).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact map_zsmul ev _ _



theorem integralSimplexChain_boundary_one (σ : integralSingularSimplex 1 X) :
    (integralSingularChains X).d 1 0 (integralSimplexChain 1 σ) =
      integralSimplexChain 0 ((TopCat.toSSet'.obj (TopCat.of X)).δ 0 σ) -
        integralSimplexChain 0 ((TopCat.toSSet'.obj (TopCat.of X)).δ 1 σ) := by
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using integralSimplexChain_boundary 0 σ


end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexMaps
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]


def integralSingularSimplexMap (n : ℕ) (f : C(X, Y)) (σ : integralSingularSimplex n X) :
    integralSingularSimplex n Y :=
  (TopCat.toSSet'.map (TopCat.ofHom f)).app (Opposite.op ⦋n⦌) σ


theorem integralSingularSimplexMap_apply (n : ℕ) (f : C(X, Y)) (σ : integralSingularSimplex n X) :
    integralSingularSimplexEquiv n Y (integralSingularSimplexMap n f σ) =
      f.comp (integralSingularSimplexEquiv n X σ) := rfl



theorem integralSimplexChain_map (n : ℕ) (f : C(X, Y)) (σ : integralSingularSimplex n X) :
    (integralSingularChainMap f).f n (integralSimplexChain n σ) =
      integralSimplexChain n (integralSingularSimplexMap n f σ) := by
  exact congrArg (fun h : integralSingularCoefficients.{u} ⟶
    (integralSingularChains Y).X n => h (ULift.up 1))
      (SSet.ι_chainComplexMap_f (TopCat.toSSet'.obj (TopCat.of X)) (TopCat.toSSet'.obj (TopCat.of Y))
        (TopCat.toSSet'.map (TopCat.ofHom f))
        integralSingularCoefficients σ)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.AffineSimplex
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]


def affineSimplexMap {ι : Type*} [Fintype ι] (v : ι → E) : C(Convexity.StdSimplex ℝ ι, E) :=
  ⟨fun t => ∑ i, t.weights i • v i,
    continuous_finsetSum _ (fun i _ =>
      (Convexity.StdSimplex.continuous_weights_apply ℝ i).smul continuous_const)⟩


theorem affineSimplexMap_vertex {ι : Type*} [Fintype ι]
    (v : ι → E) (i : ι) : affineSimplexMap v (Convexity.StdSimplex.single i) = v i := by
  classical
  change ∑ j, (Finsupp.single i (1 : ℝ)) j • v j = v i
  simp [Finsupp.single_apply]



theorem affineSimplexMap_mem_convexHull {ι : Type*} [Fintype ι] (v : ι → E)
    (t : Convexity.StdSimplex ℝ ι) : affineSimplexMap v t ∈ convexHull ℝ (range v) :=
  (convex_convexHull ℝ (range v)).sum_mem (fun i _ => t.weights_nonneg i) t.total_of_fintype
    (fun i _ => subset_convexHull ℝ (range v) ⟨i, rfl⟩)



theorem affineSimplexMap_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → κ) (v : κ → E) (t : Convexity.StdSimplex ℝ ι) :
    affineSimplexMap v (Convexity.StdSimplex.map f t) = affineSimplexMap (v ∘ f) t := by
  classical
  change (∑ j, (t.weights.mapDomain f) j • v j) = ∑ i, t.weights i • v (f i)
  calc
    (∑ j, (t.weights.mapDomain f) j • v j) =
        (t.weights.mapDomain f).sum (fun j r => r • v j) :=
      (Finsupp.sum_fintype (t.weights.mapDomain f) (fun j r => r • v j)
        (fun _ => zero_smul ℝ _)).symm
    _ = t.weights.sum (fun i r => r • v (f i)) :=
      Finsupp.sum_mapDomain_index (fun _ => zero_smul ℝ _) (fun _ _ _ => add_smul _ _ _)
    _ = ∑ i, t.weights i • v (f i) := Finsupp.sum_fintype _ _ (by simp)


def affineSingularSimplex (n : ℕ) (v : Fin (n + 1) → E) : integralSingularSimplex n E :=
  (integralSingularSimplexEquiv n E).symm (affineSimplexMap v)


theorem affineSingularSimplex_face (n : ℕ) (v : Fin (n + 2) → E) (i : Fin (n + 2)) :
    (TopCat.toSSet'.obj (TopCat.of E)).δ i (affineSingularSimplex (n + 1) v) =
      affineSingularSimplex n (v ∘ i.succAbove) := by
  apply (integralSingularSimplexEquiv n E).injective
  apply ContinuousMap.ext
  intro t
  change (TopCat.of E).toSSetObjEquiv' _ ((TopCat.toSSet'.obj (TopCat.of E)).δ i
    (affineSingularSimplex (n + 1) v)) t = _
  rw [TopCat.toSSetObjEquiv'_δ_apply]
  change integralSingularSimplexEquiv (n + 1) E
    ((integralSingularSimplexEquiv (n + 1) E).symm (affineSimplexMap v))
      (Convexity.StdSimplex.map i.succAbove t) =
    integralSingularSimplexEquiv n E ((integralSingularSimplexEquiv n E).symm
      (affineSimplexMap (v ∘ i.succAbove))) t
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact affineSimplexMap_map i.succAbove v t

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.AffineChains
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]


def affineSingularChain (n : ℕ) (v : Fin (n + 1) → E) : (integralSingularChains E).X n :=
  integralSimplexChain n (affineSingularSimplex n v)


theorem affineSingularChain_boundary (n : ℕ) (v : Fin (n + 2) → E) :
    (integralSingularChains E).d (n + 1) n (affineSingularChain (n + 1) v) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • affineSingularChain n (v ∘ i.succAbove) := by
  unfold affineSingularChain
  rw [integralSimplexChain_boundary]
  simp only [affineSingularSimplex_face]


theorem affineSingularSimplex_injective (n : ℕ) :
    Function.Injective (affineSingularSimplex (E := E) n) := by
  intro v w h
  have he := congrArg (integralSingularSimplexEquiv n E) h
  change integralSingularSimplexEquiv n E ((integralSingularSimplexEquiv n E).symm
    (affineSimplexMap v)) = integralSingularSimplexEquiv n E
      ((integralSingularSimplexEquiv n E).symm (affineSimplexMap w)) at he
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
  funext i
  simpa only [affineSimplexMap_vertex] using congrArg
    (fun F : C(Convexity.StdSimplex ℝ (Fin (n + 1)), E) => F (Convexity.StdSimplex.single i)) he



theorem affineSingularChain_cone_boundary (n : ℕ) (a : E) (v : Fin (n + 2) → E) :
    (integralSingularChains E).d (n + 2) (n + 1)
        (affineSingularChain (n + 2) (Fin.cons a v)) =
      affineSingularChain (n + 1) v -
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          affineSingularChain (n + 1) (Fin.cons a (v ∘ i.succAbove)) := by
  rw [affineSingularChain_boundary, Fin.sum_univ_succ]
  have hzero : Fin.cons a v ∘ (0 : Fin (n + 3)).succAbove = v := by
    funext i
    simp
  rw [hzero]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    Fin.cons_comp_succ_succAbove, pow_succ, mul_neg_one]
  have hn (k : ℤ) (c : (integralSingularChains E).X (n + 1)) : (-k) • c = -(k • c) :=
    neg_zsmul c k
  simp only [hn]
  rw [Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.AffineCones
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]



def affineSingularConeBasis (n : ℕ) (a : E) (σ : integralSingularSimplex n E) :
    (integralSingularChains E).X (n + 1) := by
  classical
  exact if h : ∃ v, affineSingularSimplex n v = σ then
    affineSingularChain (n + 1) (Fin.cons a h.choose) else 0


theorem affineSingularConeBasis_affine (n : ℕ) (a : E) (v : Fin (n + 1) → E) :
    affineSingularConeBasis n a (affineSingularSimplex n v) =
      affineSingularChain (n + 1) (Fin.cons a v) := by
  classical
  unfold affineSingularConeBasis
  let h : ∃ w, affineSingularSimplex n w = affineSingularSimplex n v := ⟨v, rfl⟩
  rw [dite_eq_left h, affineSingularSimplex_injective n h.choose_spec]


def affineSingularCone (n : ℕ) (a : E) :
    (integralSingularChains E).X n →ₗ[ℤ] (integralSingularChains E).X (n + 1) :=
  (integralSingularChainBasis n E).constr (M' := (integralSingularChains E).X (n + 1)) ℕ
    (affineSingularConeBasis n a)


theorem affineSingularCone_affine (n : ℕ) (a : E) (v : Fin (n + 1) → E) :
    affineSingularCone n a (affineSingularChain n v) =
      affineSingularChain (n + 1) (Fin.cons a v) := by
  change affineSingularCone n a (integralSimplexChain n (affineSingularSimplex n v)) = _
  rw [← integralSingularChainBasis_apply]
  exact ((integralSingularChainBasis n E).constr_basis ℕ _ (affineSingularSimplex n v)).trans
    (affineSingularConeBasis_affine n a v)


theorem affineSingularCone_boundary_affine (n : ℕ) (a : E) (v : Fin (n + 2) → E) :
    (integralSingularChains E).d (n + 2) (n + 1)
      (affineSingularCone (n + 1) a (affineSingularChain (n + 1) v)) =
        affineSingularChain (n + 1) v - affineSingularCone n a
          ((integralSingularChains E).d (n + 1) n (affineSingularChain (n + 1) v)) := by
  rw [affineSingularCone_affine, affineSingularChain_cone_boundary,
    affineSingularChain_boundary, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, affineSingularCone_affine]

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ChainsIn
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]



def integralSingularChainsIn (n : ℕ) (A : Set X) :
    Submodule ℤ ((integralSingularChains X).X n) :=
  Submodule.span ℤ {c | ∃ σ : integralSingularSimplex n X,
    range (integralSingularSimplexEquiv n X σ) ⊆ A ∧ c = integralSimplexChain n σ}


def integralSingularSimplexRestriction (n : ℕ) (A : Set X) (σ : integralSingularSimplex n X)
    (hσ : range (integralSingularSimplexEquiv n X σ) ⊆ A) : integralSingularSimplex n A :=
  (integralSingularSimplexEquiv n A).symm
    ⟨fun t => ⟨integralSingularSimplexEquiv n X σ t, hσ ⟨t, rfl⟩⟩,
      (integralSingularSimplexEquiv n X σ).continuous.subtype_mk _⟩


theorem integralSingularSimplexRestriction_inclusion (n : ℕ) (A : Set X)
    (σ : integralSingularSimplex n X) (hσ : range (integralSingularSimplexEquiv n X σ) ⊆ A) :
    integralSingularSimplexMap n (singularSubspaceInclusion A)
      (integralSingularSimplexRestriction n A σ hσ) = σ := by
  apply (integralSingularSimplexEquiv n X).injective
  rw [integralSingularSimplexMap_apply]
  unfold integralSingularSimplexRestriction
  rw [Equiv.apply_symm_apply]
  rfl



theorem integralSingularChainsIn_eq_range (n : ℕ) (A : Set X) :
    integralSingularChainsIn n A =
      LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro c ⟨σ, hσ, rfl⟩
    refine ⟨integralSimplexChain n (integralSingularSimplexRestriction n A σ hσ), ?_⟩
    rw [integralSimplexChain_map, integralSingularSimplexRestriction_inclusion]
  · have htop : Submodule.comap
        ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom
          (integralSingularChainsIn n A) = ⊤ := by
      apply top_unique
      rw [← (integralSingularChainBasis n A).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨σ, rfl⟩
      change (integralSingularChainMap (singularSubspaceInclusion A)).f n
        (integralSingularChainBasis n A σ) ∈ integralSingularChainsIn n A
      rw [integralSingularChainBasis_apply, integralSimplexChain_map]
      apply Submodule.subset_span
      refine ⟨integralSingularSimplexMap n (singularSubspaceInclusion A) σ, ?_, rfl⟩
      rintro _ ⟨t, rfl⟩
      rw [integralSingularSimplexMap_apply]
      exact (integralSingularSimplexEquiv n A σ t).property
    rintro c ⟨b, rfl⟩
    exact show b ∈ Submodule.comap
      ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom
        (integralSingularChainsIn n A) from htop.symm ▸ Submodule.mem_top


theorem integralSingularChainsIn_boundary (n : ℕ) (A : Set X)
    {c : (integralSingularChains X).X (n + 1)} (hc : c ∈ integralSingularChainsIn (n + 1) A) :
    (integralSingularChains X).d (n + 1) n c ∈ integralSingularChainsIn n A := by
  rw [integralSingularChainsIn_eq_range] at hc ⊢
  obtain ⟨b, rfl⟩ := hc
  refine ⟨(integralSingularChains A).d (n + 1) n b, ?_⟩
  exact (congrArg (fun h : (integralSingularChains A).X (n + 1) ⟶
    (integralSingularChains X).X n => h b)
      ((integralSingularChainMap (singularSubspaceInclusion A)).comm (n + 1) n)).symm

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ChainSupport
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]



theorem integralSingularChainsIn_eq_span_basis (n : ℕ) (A : Set X) :
    integralSingularChainsIn n A = Submodule.span ℤ
      (integralSingularChainBasis n X ''
        {σ | range (integralSingularSimplexEquiv n X σ) ⊆ A}) := by
  unfold integralSingularChainsIn
  congr 1
  ext c
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, integralSingularChainBasis_apply n σ⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, integralSingularChainBasis_apply n σ⟩



theorem integralSingularChainsIn_mem_iff (n : ℕ) (A : Set X)
    (c : (integralSingularChains X).X n) :
    c ∈ integralSingularChainsIn n A ↔
      ∀ σ : integralSingularSimplex n X, integralSingularChainRepr n X c σ ≠ 0 →
        range (integralSingularSimplexEquiv n X σ) ⊆ A := by
  rw [integralSingularChainsIn_eq_span_basis, (integralSingularChainBasis n X).mem_span_image]
  change (↑(integralSingularChainRepr n X c).support : Set _) ⊆
    {σ | range (integralSingularSimplexEquiv n X σ) ⊆ A} ↔ _
  constructor
  · intro h σ hσ
    exact h (Finsupp.mem_support_iff.mpr hσ)
  · intro h σ hσ
    exact h σ (Finsupp.mem_support_iff.mp hσ)


theorem integralSingularChainsIn_mono (n : ℕ) {A B : Set X} (h : A ⊆ B) :
    integralSingularChainsIn n A ≤ integralSingularChainsIn n B := by
  intro c hc
  rw [integralSingularChainsIn_mem_iff] at hc ⊢
  exact fun σ hσ => (hc σ hσ).trans h



theorem integralSingularChainsIn_inter (n : ℕ) (A B : Set X) :
    integralSingularChainsIn n (A ∩ B) =
      integralSingularChainsIn n A ⊓ integralSingularChainsIn n B := by
  apply le_antisymm
  · exact le_inf (integralSingularChainsIn_mono n inter_subset_left)
      (integralSingularChainsIn_mono n inter_subset_right)
  · intro c hc
    rw [integralSingularChainsIn_mem_iff]
    intro σ hσ
    exact subset_inter ((integralSingularChainsIn_mem_iff n A c).mp hc.1 σ hσ)
      ((integralSingularChainsIn_mem_iff n B c).mp hc.2 σ hσ)


end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.AffineCarriers
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]


def affineSingularChainsIn (n : ℕ) (A : Set E) :
    Submodule ℤ ((integralSingularChains E).X n) :=
  Submodule.span ℤ {c | ∃ v : Fin (n + 1) → E,
    (∀ i, v i ∈ A) ∧ c = affineSingularChain n v}


theorem affineSingularChain_mem (n : ℕ) (A : Set E) (v : Fin (n + 1) → E)
    (hv : ∀ i, v i ∈ A) : affineSingularChain n v ∈ affineSingularChainsIn n A :=
  Submodule.subset_span ⟨v, hv, rfl⟩



theorem affineSingularChainsIn_le (n : ℕ) {A : Set E} (hA : Convex ℝ A) :
    affineSingularChainsIn n A ≤ integralSingularChainsIn n A := by
  apply Submodule.span_le.mpr
  rintro c ⟨v, hv, rfl⟩
  apply Submodule.subset_span
  refine ⟨affineSingularSimplex n v, ?_, rfl⟩
  rintro _ ⟨t, rfl⟩
  change integralSingularSimplexEquiv n E ((integralSingularSimplexEquiv n E).symm
    (affineSimplexMap v)) t ∈ A
  rw [Equiv.apply_symm_apply]
  exact (convexHull_min (range_subset_iff.mpr hv) hA) (affineSimplexMap_mem_convexHull v t)


theorem affineSingularChainsIn_boundary (n : ℕ) (A : Set E)
    {c : (integralSingularChains E).X (n + 1)} (hc : c ∈ affineSingularChainsIn (n + 1) A) :
    (integralSingularChains E).d (n + 1) n c ∈ affineSingularChainsIn n A := by
  have h : affineSingularChainsIn (n + 1) A ≤
      Submodule.comap ((integralSingularChains E).d (n + 1) n).hom (affineSingularChainsIn n A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change (integralSingularChains E).d (n + 1) n (affineSingularChain (n + 1) v) ∈ affineSingularChainsIn n A
    rw [affineSingularChain_boundary]
    exact Submodule.sum_mem (affineSingularChainsIn n A) (fun i _ =>
      (affineSingularChainsIn n A).toAddSubgroup.zsmul_mem
        (affineSingularChain_mem n A (v ∘ i.succAbove) (fun j => hv _)) _)
  exact h hc


theorem affineSingularCone_mem (n : ℕ) {A : Set E} {a : E} (ha : a ∈ A)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    affineSingularCone n a c ∈ affineSingularChainsIn (n + 1) A := by
  have h : affineSingularChainsIn n A ≤
      Submodule.comap (affineSingularCone n a) (affineSingularChainsIn (n + 1) A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change affineSingularCone n a (affineSingularChain n v) ∈ affineSingularChainsIn (n + 1) A
    rw [affineSingularCone_affine]
    exact affineSingularChain_mem (n + 1) A (Fin.cons a v) (Fin.cases ha hv)
  exact h hc



theorem affineSingularCone_boundary (n : ℕ) (a : E) (A : Set E)
    {c : (integralSingularChains E).X (n + 1)} (hc : c ∈ affineSingularChainsIn (n + 1) A) :
    (integralSingularChains E).d (n + 2) (n + 1) (affineSingularCone (n + 1) a c) =
      c - affineSingularCone n a ((integralSingularChains E).d (n + 1) n c) := by
  let F := ((integralSingularChains E).d (n + 2) (n + 1)).hom.comp (affineSingularCone (n + 1) a) -
    (LinearMap.id - (affineSingularCone n a).comp ((integralSingularChains E).d (n + 1) n).hom)
  have h : affineSingularChainsIn (n + 1) A ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, _, rfl⟩
    change F (affineSingularChain (n + 1) v) = 0
    exact sub_eq_zero.mpr (affineSingularCone_boundary_affine n a v)
  exact sub_eq_zero.mp (h hc)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Augmentation
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]


def integralSingularAugmentation : (integralSingularChains X).X 0 →ₗ[ℤ] ℤ :=
  (integralSingularChainBasis 0 X).constr (M' := ℤ) ℕ (fun _ => 1)


theorem integralSingularAugmentation_simplex (σ : integralSingularSimplex 0 X) :
    integralSingularAugmentation (integralSimplexChain 0 σ) = 1 := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis 0 X).constr_basis ℕ _ σ


theorem integralSingularAugmentation_boundary :
    integralSingularAugmentation.comp ((integralSingularChains X).d 1 0).hom = 0 := by
  apply (integralSingularChainBasis 1 X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  change integralSingularAugmentation ((integralSingularChains X).d 1 0
    (integralSimplexChain 1 σ)) = 0
  rw [integralSimplexChain_boundary_one, map_sub,
    integralSingularAugmentation_simplex, integralSingularAugmentation_simplex, sub_self]

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.AffineZeroCone
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]


def affineSingularAugmentationChain (a : E) :
    (integralSingularChains E).X 0 →ₗ[ℤ] (integralSingularChains E).X 0 where
  toFun c := integralSingularAugmentation c • affineSingularChain 0 (fun _ => a)
  map_add' c d := by rw [map_add, add_zsmul]
  map_smul' k c := by
    have hε := integralSingularAugmentation.map_smul k c
    change integralSingularAugmentation _ = k * integralSingularAugmentation c at hε
    rw [hε]
    exact (mul_zsmul _ _ _).trans
      (int_smul_eq_zsmul ((integralSingularChains E).X 0).isModule k _).symm



theorem affineSingularAugmentationChain_affine (a : E) (v : Fin 1 → E) :
    affineSingularAugmentationChain a (affineSingularChain 0 v) =
      affineSingularChain 0 (fun _ => a) := by
  change integralSingularAugmentation (integralSimplexChain 0 (affineSingularSimplex 0 v)) •
    affineSingularChain 0 (fun _ => a) = _
  rw [integralSingularAugmentation_simplex, one_zsmul]


theorem affineSingularCone_boundary_zero_affine (a : E) (v : Fin 1 → E) :
    (integralSingularChains E).d 1 0 (affineSingularCone 0 a (affineSingularChain 0 v)) =
      affineSingularChain 0 v - affineSingularAugmentationChain a (affineSingularChain 0 v) := by
  rw [affineSingularAugmentationChain_affine, affineSingularCone_affine,
    affineSingularChain_boundary, Fin.sum_univ_two]
  have h0 : Fin.cons a v ∘ (0 : Fin 2).succAbove = v := by funext i; simp
  have h1 : Fin.cons a v ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 => a := by
    funext i
    fin_cases i
    rfl
  rw [h0, h1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    sub_eq_add_neg]


theorem affineSingularCone_boundary_zero (a : E) (A : Set E)
    {c : (integralSingularChains E).X 0} (hc : c ∈ affineSingularChainsIn 0 A) :
    (integralSingularChains E).d 1 0 (affineSingularCone 0 a c) =
      c - affineSingularAugmentationChain a c := by
  let F := ((integralSingularChains E).d 1 0).hom.comp (affineSingularCone 0 a) -
    (LinearMap.id - affineSingularAugmentationChain a)
  have h : affineSingularChainsIn 0 A ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, _, rfl⟩
    change F (affineSingularChain 0 v) = 0
    exact sub_eq_zero.mpr (affineSingularCone_boundary_zero_affine a v)
  exact sub_eq_zero.mp (h hc)


theorem affineSingularCone_bounds_zero (a : E) (A : Set E)
    {c : (integralSingularChains E).X 0} (hc : c ∈ affineSingularChainsIn 0 A)
    (hε : integralSingularAugmentation c = 0) :
    (integralSingularChains E).d 1 0 (affineSingularCone 0 a c) = c := by
  rw [affineSingularCone_boundary_zero a A hc]
  have h : affineSingularAugmentationChain a c = 0 := by
    change integralSingularAugmentation c • affineSingularChain 0 (fun _ => a) = 0
    rw [hε, zero_zsmul]
  rw [h, sub_zero]

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.AffineSubdivision
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]


def affineSimplexBarycenter (n : ℕ) (v : Fin (n + 1) → E) : E :=
  affineSimplexMap v Convexity.StdSimplex.barycenter


theorem affineSimplexBarycenter_mem (n : ℕ) (v : Fin (n + 1) → E)
    {A : Set E} (hA : Convex ℝ A) (hv : ∀ i, v i ∈ A) : affineSimplexBarycenter n v ∈ A :=
  convexHull_min (range_subset_iff.mpr hv) hA (affineSimplexMap_mem_convexHull v _)




def affineSingularSubdivision (n : ℕ) :
    (integralSingularChains E).X n →ₗ[ℤ] (integralSingularChains E).X n :=
  match n with
  | 0 => LinearMap.id
  | n + 1 => by
    classical
    exact (integralSingularChainBasis (n + 1) E).constr
      (M' := (integralSingularChains E).X (n + 1)) ℕ (fun σ =>
        if h : ∃ v, affineSingularSimplex (n + 1) v = σ then
          affineSingularCone n (affineSimplexBarycenter (n + 1) h.choose)
            (affineSingularSubdivision n ((integralSingularChains E).d (n + 1) n
              (integralSimplexChain (n + 1) σ))) else 0)


theorem affineSingularSubdivision_zero (c : (integralSingularChains E).X 0) :
    affineSingularSubdivision 0 c = c := rfl



theorem affineSingularSubdivision_succ (n : ℕ) (v : Fin (n + 2) → E) :
    affineSingularSubdivision (n + 1) (affineSingularChain (n + 1) v) =
      affineSingularCone n (affineSimplexBarycenter (n + 1) v)
        (affineSingularSubdivision n ((integralSingularChains E).d (n + 1) n
          (affineSingularChain (n + 1) v))) := by
  classical
  rw [affineSingularSubdivision]
  change ((integralSingularChainBasis (n + 1) E).constr
    (M' := (integralSingularChains E).X (n + 1)) ℕ _)
      (integralSimplexChain (n + 1) (affineSingularSimplex (n + 1) v)) = _
  rw [← integralSingularChainBasis_apply, Basis.constr_basis]
  let h : ∃ w, affineSingularSimplex (n + 1) w = affineSingularSimplex (n + 1) v := ⟨v, rfl⟩
  rw [dite_eq_left h, affineSingularSimplex_injective (n + 1) h.choose_spec]
  rfl


theorem affineSingularSubdivision_mem (n : ℕ) {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    affineSingularSubdivision n c ∈ affineSingularChainsIn n A := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    have h : affineSingularChainsIn (n + 1) A ≤
        Submodule.comap (affineSingularSubdivision (n + 1)) (affineSingularChainsIn (n + 1) A) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change affineSingularSubdivision (n + 1) (affineSingularChain (n + 1) v) ∈
        affineSingularChainsIn (n + 1) A
      rw [affineSingularSubdivision_succ]
      exact affineSingularCone_mem n (affineSimplexBarycenter_mem (n + 1) v hA hv)
        (ih (affineSingularChainsIn_boundary n A (affineSingularChain_mem (n + 1) A v hv)))
    exact h hc

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.BarycenterBounds
section



noncomputable section

open Set

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]



theorem affineSimplexBarycenter_sub (n : ℕ) (v : Fin (n + 1) → E) (x : E) :
    affineSimplexBarycenter n v - x = ((n + 1 : ℝ)⁻¹) • ∑ i, (v i - x) := by
  have hs : (∑ _i : Fin (n + 1), x) = (n + 1 : ℝ) • x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_smul_eq_nsmul ℝ (n + 1) x).symm
  change (∑ i : Fin (n + 1), Convexity.StdSimplex.barycenter.weights i • v i) - x = _
  simp only [Convexity.StdSimplex.weights_barycenter_apply, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, hs, smul_sub, smul_smul,
    inv_mul_cancel₀ (by positivity : (n + 1 : ℝ) ≠ 0), one_smul]

omit [NormedSpace ℝ E] in


theorem affineSimplex_vertex_distance_sum (n : ℕ) (v : Fin (n + 1) → E) (j : Fin (n + 1)) :
    (∑ i, ‖v i - v j‖) ≤ (n : ℝ) * Metric.diam (range v) := by
  rw [Fin.sum_univ_succAbove _ j]
  simp only [sub_self, norm_zero, zero_add]
  calc
    (∑ i : Fin n, ‖v (j.succAbove i) - v j‖) ≤ ∑ _i : Fin n, Metric.diam (range v) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem (finite_range v).isBounded ⟨j.succAbove i, rfl⟩ ⟨j, rfl⟩
    _ = (n : ℝ) * Metric.diam (range v) := by simp



theorem affineSimplexBarycenter_dist_vertex (n : ℕ) (v : Fin (n + 1) → E) (j : Fin (n + 1)) :
    dist (affineSimplexBarycenter n v) (v j) ≤
      ((n : ℝ) / (n + 1)) * Metric.diam (range v) := by
  rw [dist_eq_norm, affineSimplexBarycenter_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ)⁻¹)]
  calc
    (n + 1 : ℝ)⁻¹ * ‖∑ i, (v i - v j)‖ ≤
        (n + 1 : ℝ)⁻¹ * ((n : ℝ) * Metric.diam (range v)) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (affineSimplex_vertex_distance_sum n v j))
        (by positivity)
    _ = _ := by ring


theorem affineSimplexBarycenter_dist_convexHull (n : ℕ) (v : Fin (n + 1) → E)
    {x : E} (hx : x ∈ convexHull ℝ (range v)) :
    dist (affineSimplexBarycenter n v) x ≤
      ((n : ℝ) / (n + 1)) * Metric.diam (range v) := by
  obtain ⟨y, ⟨j, rfl⟩, hj⟩ := convexHull_exists_dist_ge hx (affineSimplexBarycenter n v)
  rw [dist_comm x, dist_comm (v j)] at hj
  exact hj.trans (affineSimplexBarycenter_dist_vertex n v j)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.AffineMesh
section



noncomputable section

open CategoryTheory Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]



def affineSingularMesh (n : ℕ) (A : Set E) (δ : ℝ) :
    Submodule ℤ ((integralSingularChains E).X n) :=
  Submodule.span ℤ {c | ∃ v : Fin (n + 1) → E,
    (∀ i, v i ∈ A) ∧ Metric.diam (range v) ≤ δ ∧ c = affineSingularChain n v}


theorem affineSingularMesh_generator (n : ℕ) (A : Set E) (δ : ℝ) (v : Fin (n + 1) → E)
    (hv : ∀ i, v i ∈ A) (hd : Metric.diam (range v) ≤ δ) :
    affineSingularChain n v ∈ affineSingularMesh n A δ :=
  Submodule.subset_span ⟨v, hv, hd, rfl⟩


theorem affineSingularMesh_mono (n : ℕ) {A B : Set E} {δ ε : ℝ} (hAB : A ⊆ B) (hδε : δ ≤ ε) :
    affineSingularMesh n A δ ≤ affineSingularMesh n B ε := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, hd, rfl⟩
  exact affineSingularMesh_generator n B ε v (fun i => hAB (hv i)) (hd.trans hδε)


theorem affineSingularMesh_le (n : ℕ) (A : Set E) (δ : ℝ) :
    affineSingularMesh n A δ ≤ affineSingularChainsIn n A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, _, rfl⟩
  exact affineSingularChain_mem n A v hv


theorem affineSingularChainsIn_zero_mesh (A : Set E) :
    affineSingularChainsIn 0 A ≤ affineSingularMesh 0 A 0 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  apply affineSingularMesh_generator 0 A 0 v hv
  have hr : range v = {v 0} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      rfl
    · rintro rfl
      exact ⟨0, rfl⟩
  rw [hr, Metric.diam_singleton]



theorem affineSingularMesh_cone (n : ℕ) {A : Set E} {δ : ℝ} {a : E}
    (ha : a ∈ A) (hδ : 0 ≤ δ) (hD : ∀ x ∈ A, dist a x ≤ δ)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularMesh n A δ) :
    affineSingularCone n a c ∈ affineSingularMesh (n + 1) A δ := by
  have h : affineSingularMesh n A δ ≤
      Submodule.comap (affineSingularCone n a) (affineSingularMesh (n + 1) A δ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, hd, rfl⟩
    change affineSingularCone n a (affineSingularChain n v) ∈ affineSingularMesh (n + 1) A δ
    rw [affineSingularCone_affine]
    apply affineSingularMesh_generator (n + 1) A δ (Fin.cons a v) (Fin.cases ha hv)
    apply Metric.diam_le_of_forall_dist_le hδ
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hδ
      · exact hD (v j) (hv j)
    · refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [Fin.cons_zero, Fin.cons_succ, dist_comm] using hD (v i) (hv i)
      · exact (Metric.dist_le_diam_of_mem (finite_range v).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩).trans hd
  exact h hc

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SubdivisionBoundary
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]



theorem affineSingularSubdivision_boundary (n : ℕ) {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X (n + 1)} (hc : c ∈ affineSingularChainsIn (n + 1) A) :
    (integralSingularChains E).d (n + 1) n (affineSingularSubdivision (n + 1) c) =
      affineSingularSubdivision n ((integralSingularChains E).d (n + 1) n c) := by
  induction n with
  | zero =>
    let F := ((integralSingularChains E).d 1 0).hom.comp (affineSingularSubdivision 1) -
      (affineSingularSubdivision 0).comp ((integralSingularChains E).d 1 0).hom
    have h : affineSingularChainsIn 1 A ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change F (affineSingularChain 1 v) = 0
      apply sub_eq_zero.mpr
      change (integralSingularChains E).d 1 0
        (affineSingularSubdivision 1 (affineSingularChain 1 v)) = _
      rw [affineSingularSubdivision_succ, affineSingularSubdivision_zero]
      exact affineSingularCone_bounds_zero (affineSimplexBarycenter 1 v) A
        (affineSingularChainsIn_boundary 0 A (affineSingularChain_mem 1 A v hv))
          (LinearMap.congr_fun integralSingularAugmentation_boundary (affineSingularChain 1 v))
    exact sub_eq_zero.mp (h hc)
  | succ n ih =>
    let F := ((integralSingularChains E).d (n + 2) (n + 1)).hom.comp
      (affineSingularSubdivision (n + 2)) - (affineSingularSubdivision (n + 1)).comp
        ((integralSingularChains E).d (n + 2) (n + 1)).hom
    have h : affineSingularChainsIn (n + 2) A ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change F (affineSingularChain (n + 2) v) = 0
      apply sub_eq_zero.mpr
      have hδ := affineSingularChainsIn_boundary (n + 1) A
        (affineSingularChain_mem (n + 2) A v hv)
      have hS := affineSingularSubdivision_mem (n + 1) hA hδ
      have hz := ih hδ
      have hdd : (integralSingularChains E).d (n + 1) n
          ((integralSingularChains E).d (n + 2) (n + 1) (affineSingularChain (n + 2) v)) = 0 :=
        congrArg (fun f : (integralSingularChains E).X (n + 2) ⟶
          (integralSingularChains E).X n => f (affineSingularChain (n + 2) v))
            ((integralSingularChains E).d_comp_d (n + 2) (n + 1) n)
      rw [hdd, map_zero] at hz
      change (integralSingularChains E).d (n + 2) (n + 1)
        (affineSingularSubdivision (n + 2) (affineSingularChain (n + 2) v)) = _
      rw [affineSingularSubdivision_succ, affineSingularCone_boundary n _ A hS,
        hz, map_zero, sub_zero]
      rfl
    exact sub_eq_zero.mp (h hc)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SubdivisionHomotopy
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]



def affineSubdivisionHomotopy (n : ℕ) :
    (integralSingularChains E).X n →ₗ[ℤ] (integralSingularChains E).X (n + 1) :=
  match n with
  | 0 => 0
  | n + 1 => by
    classical
    exact (integralSingularChainBasis (n + 1) E).constr
      (M' := (integralSingularChains E).X (n + 2)) ℕ (fun σ =>
        if h : ∃ v, affineSingularSimplex (n + 1) v = σ then
          affineSingularCone (n + 1) (affineSimplexBarycenter (n + 1) h.choose)
            (integralSimplexChain (n + 1) σ -
              affineSingularSubdivision (n + 1) (integralSimplexChain (n + 1) σ) -
              affineSubdivisionHomotopy n ((integralSingularChains E).d (n + 1) n
                (integralSimplexChain (n + 1) σ))) else 0)


theorem affineSubdivisionHomotopy_zero (c : (integralSingularChains E).X 0) :
    affineSubdivisionHomotopy 0 c = 0 := rfl



theorem affineSubdivisionHomotopy_succ (n : ℕ) (v : Fin (n + 2) → E) :
    affineSubdivisionHomotopy (n + 1) (affineSingularChain (n + 1) v) =
      affineSingularCone (n + 1) (affineSimplexBarycenter (n + 1) v)
        (affineSingularChain (n + 1) v -
          affineSingularSubdivision (n + 1) (affineSingularChain (n + 1) v) -
          affineSubdivisionHomotopy n ((integralSingularChains E).d (n + 1) n
            (affineSingularChain (n + 1) v))) := by
  classical
  rw [affineSubdivisionHomotopy]
  change ((integralSingularChainBasis (n + 1) E).constr
    (M' := (integralSingularChains E).X (n + 2)) ℕ _)
      (integralSimplexChain (n + 1) (affineSingularSimplex (n + 1) v)) = _
  rw [← integralSingularChainBasis_apply, Basis.constr_basis]
  let h : ∃ w, affineSingularSimplex (n + 1) w = affineSingularSimplex (n + 1) v := ⟨v, rfl⟩
  rw [dite_eq_left h, affineSingularSimplex_injective (n + 1) h.choose_spec]
  rfl


theorem affineSubdivisionHomotopy_mem (n : ℕ) {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    affineSubdivisionHomotopy n c ∈ affineSingularChainsIn (n + 1) A := by
  induction n with
  | zero => exact Submodule.zero_mem _
  | succ n ih =>
    have h : affineSingularChainsIn (n + 1) A ≤
        Submodule.comap (affineSubdivisionHomotopy (n + 1)) (affineSingularChainsIn (n + 2) A) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change affineSubdivisionHomotopy (n + 1) (affineSingularChain (n + 1) v) ∈
        affineSingularChainsIn (n + 2) A
      rw [affineSubdivisionHomotopy_succ]
      have hgen := affineSingularChain_mem (n + 1) A v hv
      exact affineSingularCone_mem (n + 1) (affineSimplexBarycenter_mem (n + 1) v hA hv)
        (Submodule.sub_mem _ (Submodule.sub_mem _ hgen
          (affineSingularSubdivision_mem (n + 1) hA hgen))
            (ih (affineSingularChainsIn_boundary n A hgen)))
    exact h hc

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SubdivisionHomotopyIdentity
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]



theorem affineSubdivisionHomotopy_boundary (n : ℕ) {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X (n + 1)} (hc : c ∈ affineSingularChainsIn (n + 1) A) :
    (integralSingularChains E).d (n + 2) (n + 1) (affineSubdivisionHomotopy (n + 1) c) =
      c - affineSingularSubdivision (n + 1) c -
        affineSubdivisionHomotopy n ((integralSingularChains E).d (n + 1) n c) := by
  induction n with
  | zero =>
    let F := ((integralSingularChains E).d 2 1).hom.comp (affineSubdivisionHomotopy 1) -
      (LinearMap.id - affineSingularSubdivision 1 -
        (affineSubdivisionHomotopy 0).comp ((integralSingularChains E).d 1 0).hom)
    have h : affineSingularChainsIn 1 A ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change F (affineSingularChain 1 v) = 0
      apply sub_eq_zero.mpr
      have hgen := affineSingularChain_mem 1 A v hv
      have hb : affineSingularChain 1 v - affineSingularSubdivision 1 (affineSingularChain 1 v) ∈
          affineSingularChainsIn 1 A :=
        Submodule.sub_mem _ hgen (affineSingularSubdivision_mem 1 hA hgen)
      have hz : (integralSingularChains E).d 1 0
          (affineSingularChain 1 v - affineSingularSubdivision 1 (affineSingularChain 1 v)) = 0 := by
        rw [map_sub, affineSingularSubdivision_boundary 0 hA hgen, affineSingularSubdivision_zero,
          sub_self]
      change (integralSingularChains E).d 2 1
        (affineSubdivisionHomotopy 1 (affineSingularChain 1 v)) = _
      rw [affineSubdivisionHomotopy_succ, affineSubdivisionHomotopy_zero, sub_zero,
        affineSingularCone_boundary 0 _ A hb, hz, map_zero, sub_zero]
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        affineSubdivisionHomotopy_zero, sub_zero]
    exact sub_eq_zero.mp (h hc)
  | succ n ih =>
    let F := ((integralSingularChains E).d (n + 3) (n + 2)).hom.comp
      (affineSubdivisionHomotopy (n + 2)) -
        (LinearMap.id - affineSingularSubdivision (n + 2) -
          (affineSubdivisionHomotopy (n + 1)).comp ((integralSingularChains E).d (n + 2) (n + 1)).hom)
    have h : affineSingularChainsIn (n + 2) A ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change F (affineSingularChain (n + 2) v) = 0
      apply sub_eq_zero.mpr
      have hgen := affineSingularChain_mem (n + 2) A v hv
      have hδ := affineSingularChainsIn_boundary (n + 1) A hgen
      have hb := Submodule.sub_mem (affineSingularChainsIn (n + 2) A)
        (Submodule.sub_mem _ hgen (affineSingularSubdivision_mem (n + 2) hA hgen))
          (affineSubdivisionHomotopy_mem (n + 1) hA hδ)
      have hz : (integralSingularChains E).d (n + 2) (n + 1)
          (affineSingularChain (n + 2) v - affineSingularSubdivision (n + 2) (affineSingularChain (n + 2) v) -
            affineSubdivisionHomotopy (n + 1)
              ((integralSingularChains E).d (n + 2) (n + 1) (affineSingularChain (n + 2) v))) = 0 := by
        rw [map_sub, map_sub, affineSingularSubdivision_boundary (n + 1) hA hgen, ih hδ]
        have hdd : (integralSingularChains E).d (n + 1) n
            ((integralSingularChains E).d (n + 2) (n + 1) (affineSingularChain (n + 2) v)) = 0 :=
          congrArg (fun f : (integralSingularChains E).X (n + 2) ⟶
            (integralSingularChains E).X n => f (affineSingularChain (n + 2) v))
              ((integralSingularChains E).d_comp_d (n + 2) (n + 1) n)
        rw [hdd, map_zero]
        abel
      change (integralSingularChains E).d (n + 3) (n + 2)
        (affineSubdivisionHomotopy (n + 2) (affineSingularChain (n + 2) v)) = _
      rw [affineSubdivisionHomotopy_succ, affineSingularCone_boundary (n + 1) _ A hb,
        hz, map_zero, sub_zero]
      rfl
    exact sub_eq_zero.mp (h hc)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.AffineNaturality
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


theorem affineSimplexMap_linear {ι : Type*} [Fintype ι] (f : E →L[ℝ] F)
    (v : ι → E) (t : Convexity.StdSimplex ℝ ι) :
    f (affineSimplexMap v t) = affineSimplexMap (f ∘ v) t := by
  change f (∑ i, t.weights i • v i) = ∑ i, t.weights i • f (v i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact f.map_smul _ _


theorem affineSingularSimplex_linear (n : ℕ) (f : E →L[ℝ] F) (v : Fin (n + 1) → E) :
    integralSingularSimplexMap n ⟨f, f.continuous⟩ (affineSingularSimplex n v) =
      affineSingularSimplex n (f ∘ v) := by
  apply (integralSingularSimplexEquiv n F).injective
  rw [integralSingularSimplexMap_apply]
  unfold affineSingularSimplex
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  exact affineSimplexMap_linear f v t


theorem affineSingularChain_linear (n : ℕ) (f : E →L[ℝ] F) (v : Fin (n + 1) → E) :
    (integralSingularChainMap ⟨f, f.continuous⟩).f n (affineSingularChain n v) =
      affineSingularChain n (f ∘ v) := by
  unfold affineSingularChain
  rw [integralSimplexChain_map, affineSingularSimplex_linear]


theorem affineSingularChainsIn_linear (n : ℕ) (f : E →L[ℝ] F) (A : Set E)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    (integralSingularChainMap ⟨f, f.continuous⟩).f n c ∈ affineSingularChainsIn n (f '' A) := by
  have h : affineSingularChainsIn n A ≤
      Submodule.comap ((integralSingularChainMap ⟨f, f.continuous⟩).f n).hom
        (affineSingularChainsIn n (f '' A)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    change (integralSingularChainMap ⟨f, f.continuous⟩).f n (affineSingularChain n v) ∈
      affineSingularChainsIn n (f '' A)
    rw [affineSingularChain_linear]
    exact affineSingularChain_mem n (f '' A) (f ∘ v) (fun i => ⟨v i, hv i, rfl⟩)
  exact h hc



theorem affineSingularCone_linear (n : ℕ) (f : E →L[ℝ] F) (a : E) (A : Set E)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    (integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1) (affineSingularCone n a c) =
      affineSingularCone n (f a) ((integralSingularChainMap ⟨f, f.continuous⟩).f n c) := by
  let D := ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)).hom.comp (affineSingularCone n a) -
    (affineSingularCone n (f a)).comp ((integralSingularChainMap ⟨f, f.continuous⟩).f n).hom
  have h : affineSingularChainsIn n A ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, _, rfl⟩
    change D (affineSingularChain n v) = 0
    apply sub_eq_zero.mpr
    change (integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)
      (affineSingularCone n a (affineSingularChain n v)) = _
    rw [affineSingularCone_affine, affineSingularChain_linear]
    change affineSingularChain (n + 1) (f ∘ Fin.cons a v) =
      affineSingularCone n (f a) ((integralSingularChainMap ⟨f, f.continuous⟩).f n (affineSingularChain n v))
    rw [affineSingularChain_linear, affineSingularCone_affine]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact sub_eq_zero.mp (h hc)


theorem affineSimplexBarycenter_linear (n : ℕ) (f : E →L[ℝ] F) (v : Fin (n + 1) → E) :
    f (affineSimplexBarycenter n v) = affineSimplexBarycenter n (f ∘ v) :=
  affineSimplexMap_linear f v _

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SubdivisionNaturality
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology


theorem integralSingularChainMap_boundary {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : C(X, Y)) (c : (integralSingularChains X).X (n + 1)) :
    (integralSingularChainMap f).f n ((integralSingularChains X).d (n + 1) n c) =
      (integralSingularChains Y).d (n + 1) n ((integralSingularChainMap f).f (n + 1) c) :=
  (congrArg (fun h : (integralSingularChains X).X (n + 1) ⟶
    (integralSingularChains Y).X n => h c) ((integralSingularChainMap f).comm (n + 1) n)).symm

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]



theorem affineSingularSubdivision_linear (n : ℕ) (f : E →L[ℝ] F)
    {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    (integralSingularChainMap ⟨f, f.continuous⟩).f n (affineSingularSubdivision n c) =
      affineSingularSubdivision n ((integralSingularChainMap ⟨f, f.continuous⟩).f n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let D := ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)).hom.comp
      (affineSingularSubdivision (n + 1)) - (affineSingularSubdivision (n + 1)).comp
        ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)).hom
    have h : affineSingularChainsIn (n + 1) A ≤ LinearMap.ker D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change D (affineSingularChain (n + 1) v) = 0
      apply sub_eq_zero.mpr
      have hgen := affineSingularChain_mem (n + 1) A v hv
      have hδ := affineSingularChainsIn_boundary n A hgen
      have hS := affineSingularSubdivision_mem n hA hδ
      change (integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)
        (affineSingularSubdivision (n + 1) (affineSingularChain (n + 1) v)) =
          affineSingularSubdivision (n + 1) ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)
            (affineSingularChain (n + 1) v))
      rw [affineSingularSubdivision_succ, affineSingularCone_linear n f _ A hS, ih hδ,
        integralSingularChainMap_boundary, affineSingularChain_linear, affineSimplexBarycenter_linear,
        affineSingularSubdivision_succ]
    exact sub_eq_zero.mp (h hc)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CarrierRestriction
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]


instance integralSingularChainsInModule (n : ℕ) (A : Set X) :
    Module ℤ (integralSingularChainsIn n A) := (integralSingularChainsIn n A).module


theorem integralSingularChainInclusion_injective (n : ℕ) (A : Set X) :
    Function.Injective ((integralSingularChainMap (singularSubspaceInclusion A)).f n) :=
  (ModuleCat.mono_iff_injective _).mp inferInstance



def integralSingularChainCarrierEquiv (n : ℕ) (A : Set X) :
    (integralSingularChains A).X n ≃ₗ[ℤ] integralSingularChainsIn n A :=
  (LinearEquiv.ofInjective ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom
    (integralSingularChainInclusion_injective n A)).trans
      (LinearEquiv.ofEq _ _ (integralSingularChainsIn_eq_range n A).symm)


theorem integralSingularChainCarrierEquiv_coe (n : ℕ) (A : Set X)
    (c : (integralSingularChains A).X n) :
    (integralSingularChainCarrierEquiv n A c).val =
      (integralSingularChainMap (singularSubspaceInclusion A)).f n c := rfl


def integralSingularChainRestriction (n : ℕ) (A : Set X) :
    integralSingularChainsIn n A →ₗ[ℤ] (integralSingularChains A).X n :=
  (integralSingularChainCarrierEquiv n A).symm.toLinearMap


theorem integralSingularChainRestriction_inclusion (n : ℕ) (A : Set X)
    (c : integralSingularChainsIn n A) :
    (integralSingularChainMap (singularSubspaceInclusion A)).f n
      (integralSingularChainRestriction n A c) = c.val :=
  congrArg Subtype.val ((integralSingularChainCarrierEquiv n A).apply_symm_apply c)



theorem integralSingularChainRestriction_boundary (n : ℕ) (A : Set X)
    (c : integralSingularChainsIn (n + 1) A) :
    integralSingularChainRestriction n A
      ⟨(integralSingularChains X).d (n + 1) n c.val, integralSingularChainsIn_boundary n A c.property⟩ =
      (integralSingularChains A).d (n + 1) n (integralSingularChainRestriction (n + 1) A c) := by
  apply integralSingularChainInclusion_injective n A
  rw [integralSingularChainRestriction_inclusion, integralSingularChainMap_boundary,
    integralSingularChainRestriction_inclusion]

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap

universe u

namespace DifferentialGeometry.Topology

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]


theorem integralSingularChainMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    integralSingularChainMap (g.comp f) = CategoryTheory.CategoryStruct.comp (integralSingularChainMap f) (integralSingularChainMap g) :=
  ((singularChainComplexFunctor' (ModuleCat.{u} ℤ)).obj integralSingularCoefficients).map_comp
    (TopCat.ofHom f) (TopCat.ofHom g)


def singularPairRestriction (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) : C(A, B) :=
  ⟨fun x => ⟨f x.val, hf x.property⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩


theorem integralSingularChainMap_pair_square (f : C(X, Y))
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) :
    CategoryTheory.CategoryStruct.comp (integralSingularChainMap (singularSubspaceInclusion A)) (integralSingularChainMap f) =
      CategoryTheory.CategoryStruct.comp (integralSingularChainMap (singularPairRestriction f hf))
        (integralSingularChainMap (singularSubspaceInclusion B)) := by
  rw [← integralSingularChainMap_comp, ← integralSingularChainMap_comp]
  rfl


def integralRelativeChainMap (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) :
    integralRelativeChains A ⟶ integralRelativeChains B :=
  cokernel.map _ _ (integralSingularChainMap (singularPairRestriction f hf))
    (integralSingularChainMap f) (integralSingularChainMap_pair_square f hf)


end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CarrierMaps
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]



theorem integralSingularChainsIn_map (n : ℕ) (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularChainsIn n A) :
    (integralSingularChainMap f).f n c ∈ integralSingularChainsIn n B := by
  have h : integralSingularChainsIn n A ≤
      Submodule.comap ((integralSingularChainMap f).f n).hom (integralSingularChainsIn n B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change (integralSingularChainMap f).f n (integralSimplexChain n σ) ∈ integralSingularChainsIn n B
    rw [integralSimplexChain_map]
    apply Submodule.subset_span
    refine ⟨integralSingularSimplexMap n f σ, ?_, rfl⟩
    rintro _ ⟨t, rfl⟩
    rw [integralSingularSimplexMap_apply]
    exact hf (hσ ⟨t, rfl⟩)
  exact h hc


def singularCarrierMap (n : ℕ) (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B) :
    integralSingularChainsIn n A →ₗ[ℤ] integralSingularChainsIn n B :=
  ((integralSingularChainMap f).f n).hom.restrict (fun _ hc => integralSingularChainsIn_map n f hf hc)


theorem integralSingularChainRestriction_map (n : ℕ) (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) (c : integralSingularChainsIn n A) :
    integralSingularChainRestriction n B (singularCarrierMap n f hf c) =
      (integralSingularChainMap (singularPairRestriction f hf)).f n (integralSingularChainRestriction n A c) := by
  apply integralSingularChainInclusion_injective n B
  rw [integralSingularChainRestriction_inclusion]
  have h := congrArg (fun h : integralSingularChains A ⟶ integralSingularChains Y =>
    h.f n (integralSingularChainRestriction n A c)) (integralSingularChainMap_pair_square f hf)
  change (integralSingularChainMap f).f n ((integralSingularChainMap (singularSubspaceInclusion A)).f n
    (integralSingularChainRestriction n A c)) =
      (integralSingularChainMap (singularSubspaceInclusion B)).f n
        ((integralSingularChainMap (singularPairRestriction f hf)).f n
          (integralSingularChainRestriction n A c)) at h
  rw [integralSingularChainRestriction_inclusion] at h
  exact h

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ChainCokernelElements
section



noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace DifferentialGeometry.Topology

variable {R : Type u} [Ring R] {K L K' L' : ChainComplex (ModuleCat.{v} R) ℕ}



theorem chainCokernelπ_surjective (f : K ⟶ L) (n : ℕ) :
    Function.Surjective ((cokernel.π f).f n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance



theorem chainCokernelπ_eq_zero_iff (f : K ⟶ L) (n : ℕ) (c : L.X n) :
    (cokernel.π f).f n c = 0 ↔ ∃ b : K.X n, f.f n b = c := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.Exact := S.exact_of_g_is_cokernel (cokernelIsCokernel f)
  have hSn := hS.map (eval (ModuleCat.{v} R) (ComplexShape.down ℕ) n)
  constructor
  · exact (ShortComplex.moduleCat_exact_iff _).mp hSn c
  · rintro ⟨b, rfl⟩
    exact congrArg (fun k : K ⟶ cokernel f => k.f n b) (cokernel.condition f)


theorem chainCokernelπ_eq_iff (f : K ⟶ L) (n : ℕ) (c d : L.X n) :
    (cokernel.π f).f n c = (cokernel.π f).f n d ↔ ∃ b : K.X n, f.f n b = c - d := by
  rw [← sub_eq_zero, ← map_sub, chainCokernelπ_eq_zero_iff]



theorem chainCokernelMap_π (f : K ⟶ L) (g : K' ⟶ L') (p : K ⟶ K') (q : L ⟶ L')
    (h : CategoryTheory.CategoryStruct.comp f q = CategoryTheory.CategoryStruct.comp p g) (n : ℕ) (c : L.X n) :
    (cokernel.map f g p q h).f n ((cokernel.π f).f n c) = (cokernel.π g).f n (q.f n c) :=
  congrArg (fun k : L ⟶ cokernel g => k.f n c) (cokernel.π_desc f _ _)




theorem isIso_chainCokernelMap_of_representatives (f : K ⟶ L) (g : K' ⟶ L')
    (p : K ⟶ K') (q : L ⟶ L') (h : CategoryTheory.CategoryStruct.comp f q = CategoryTheory.CategoryStruct.comp p g)
    (hinj : ∀ n, ∀ c : L.X n, ∀ b : K'.X n, g.f n b = q.f n c →
      ∃ a : K.X n, f.f n a = c)
    (hsurj : ∀ n, ∀ d : L'.X n, ∃ c : L.X n, ∃ b : K'.X n, g.f n b = d - q.f n c) :
    IsIso (cokernel.map f g p q h) := by
  have hcomp (n : ℕ) : IsIso ((cokernel.map f g p q h).f n) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    constructor
    · apply (injective_iff_map_eq_zero ((cokernel.map f g p q h).f n).hom).mpr
      intro z hz
      obtain ⟨c, rfl⟩ := chainCokernelπ_surjective f n z
      change (cokernel.map f g p q h).f n ((cokernel.π f).f n c) = 0 at hz
      rw [chainCokernelMap_π, chainCokernelπ_eq_zero_iff] at hz
      obtain ⟨b, hb⟩ := hz
      exact (chainCokernelπ_eq_zero_iff f n c).mpr (hinj n c b hb)
    · intro z
      obtain ⟨d, rfl⟩ := chainCokernelπ_surjective g n z
      obtain ⟨c, b, hb⟩ := hsurj n d
      refine ⟨(cokernel.π f).f n c, ?_⟩
      rw [chainCokernelMap_π]
      exact ((chainCokernelπ_eq_iff g n d (q.f n c)).mpr ⟨b, hb⟩).symm
  let := hcomp
  exact HomologicalComplex.Hom.isIso_of_components _

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyClasses
section



noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace DifferentialGeometry.Topology

variable {R : Type u} [Ring R]



def moduleHomologyClass (S : ShortComplex (ModuleCat.{v} R)) :
    LinearMap.ker S.g.hom →ₗ[R] S.homology :=
  S.homologyπ.hom.comp S.moduleCatCyclesIso.inv.hom



theorem moduleHomologyClass_quotient (S : ShortComplex (ModuleCat.{v} R))
    (c : LinearMap.ker S.g.hom) :
    S.moduleCatHomologyIso.hom (moduleHomologyClass S c) =
      (LinearMap.range S.moduleCatToCycles).mkQ c := by
  change (CategoryTheory.CategoryStruct.comp S.moduleCatCyclesIso.inv (CategoryTheory.CategoryStruct.comp S.homologyπ S.moduleCatHomologyIso.hom)) c = _
  rw [S.moduleCatCyclesIso_inv_π_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl


theorem moduleHomologyClass_surjective (S : ShortComplex (ModuleCat.{v} R)) :
    Function.Surjective (moduleHomologyClass S) :=
  (ModuleCat.epi_iff_surjective (CategoryTheory.CategoryStruct.comp S.moduleCatCyclesIso.inv S.homologyπ)).mp inferInstance


theorem moduleHomologyClass_eq_zero_iff (S : ShortComplex (ModuleCat.{v} R))
    (c : LinearMap.ker S.g.hom) :
    moduleHomologyClass S c = 0 ↔ ∃ b : S.X₁, S.f b = c.val := by
  have hi := (ModuleCat.mono_iff_injective S.moduleCatHomologyIso.hom).mp inferInstance
  rw [← hi.eq_iff, moduleHomologyClass_quotient, map_zero]
  change (Submodule.Quotient.mk c : LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, congrArg Subtype.val hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext hb⟩



theorem moduleHomologyClass_eq_iff (S : ShortComplex (ModuleCat.{v} R))
    (c d : LinearMap.ker S.g.hom) :
    moduleHomologyClass S c = moduleHomologyClass S d ↔
      ∃ b : S.X₁, S.f b = c.val - d.val := by
  rw [← sub_eq_zero, ← map_sub, moduleHomologyClass_eq_zero_iff]
  rfl

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps
section



noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace DifferentialGeometry.Topology

variable {R : Type u} [Ring R] {S T : ShortComplex (ModuleCat.{v} R)}


def moduleCycleMap (φ : S ⟶ T) : LinearMap.ker S.g.hom →ₗ[R] LinearMap.ker T.g.hom :=
  (φ.τ₂.hom.comp (LinearMap.ker S.g.hom).subtype).codRestrict _ (fun c => by
    have h := congrArg (fun f : S.X₂ ⟶ T.X₃ => f c.val) φ.comm₂₃
    change T.g (φ.τ₂ c.val) = φ.τ₃ (S.g c.val) at h
    rw [show S.g c.val = 0 from c.property, map_zero] at h
    exact h)


theorem moduleCycleMap_cyclesIso (φ : S ⟶ T) (c : LinearMap.ker S.g.hom) :
    ShortComplex.cyclesMap φ (S.moduleCatCyclesIso.inv c) =
      T.moduleCatCyclesIso.inv (moduleCycleMap φ c) := by
  apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
  have h := congrArg (fun f : S.cycles ⟶ T.X₂ => f (S.moduleCatCyclesIso.inv c))
    (ShortComplex.cyclesMap_i φ)
  have hs := congrArg (fun f : S.moduleCatLeftHomologyData.K ⟶ S.X₂ => f c)
    S.moduleCatCyclesIso_inv_iCycles
  have ht := congrArg (fun f : T.moduleCatLeftHomologyData.K ⟶ T.X₂ => f (moduleCycleMap φ c))
    T.moduleCatCyclesIso_inv_iCycles
  change T.iCycles (ShortComplex.cyclesMap φ (S.moduleCatCyclesIso.inv c)) =
    φ.τ₂ (S.iCycles (S.moduleCatCyclesIso.inv c)) at h
  change S.iCycles (S.moduleCatCyclesIso.inv c) = c.val at hs
  change T.iCycles (T.moduleCatCyclesIso.inv (moduleCycleMap φ c)) = φ.τ₂ c.val at ht
  rw [h, hs, ht]



theorem moduleHomologyClass_map (φ : S ⟶ T) (c : LinearMap.ker S.g.hom) :
    ShortComplex.homologyMap φ (moduleHomologyClass S c) =
      moduleHomologyClass T (moduleCycleMap φ c) := by
  have h := congrArg (fun f : S.cycles ⟶ T.homology => f (S.moduleCatCyclesIso.inv c))
    (ShortComplex.homologyπ_naturality φ)
  change ShortComplex.homologyMap φ (moduleHomologyClass S c) =
    T.homologyπ (ShortComplex.cyclesMap φ (S.moduleCatCyclesIso.inv c)) at h
  rw [h, moduleCycleMap_cyclesIso]
  rfl

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.PathChains
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Module
open scoped Simplicial Topology

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {x y : X}


def integralVertexChain (x : X) : (integralSingularChains X).X 0 :=
  integralSimplexChain 0 (TopCat.toSSetObj₀Equiv'.symm x)


def integralPathSimplex (p : Path x y) : integralSingularSimplex 1 X :=
  TopCat.toSSetObj₁Equiv'.symm (TopCat.pathEquiv.symm p).hom


def integralPathChain (p : Path x y) : (integralSingularChains X).X 1 :=
  integralSimplexChain 1 (integralPathSimplex p)


theorem integralPathChain_boundary (p : Path x y) :
    (integralSingularChains X).d 1 0 (integralPathChain p) =
      integralVertexChain y - integralVertexChain x := by
  change (integralSingularChains X).d 1 0 (integralSimplexChain 1
    (TopCat.toSSetObj₁Equiv'.symm (TopCat.pathEquiv.symm p).hom)) = _
  rw [integralSimplexChain_boundary_one]
  simp only [TopCat.δ_zero_toSSetObj₁Equiv'_symm, TopCat.δ_one_toSSetObj₁Equiv'_symm]
  change integralVertexChain (p 1) - integralVertexChain (p 0) = _
  rw [Path.target, Path.source]


def integralSimplexPath (σ : integralSingularSimplex 1 X) :
    Path (TopCat.toSSetObj₀Equiv' ((TopCat.toSSet'.obj (TopCat.of X)).δ 1 σ))
      (TopCat.toSSetObj₀Equiv' ((TopCat.toSSet'.obj (TopCat.of X)).δ 0 σ)) where
  toFun t := TopCat.toSSetObj₁Equiv' σ (TopCat.I.homeomorph.symm t)
  continuous_toFun := (TopCat.toSSetObj₁Equiv' σ).hom.continuous.comp TopCat.I.homeomorph.symm.continuous
  source' := TopCat.toSSetObj₁Equiv'_apply_zero σ
  target' := TopCat.toSSetObj₁Equiv'_apply_one σ



theorem integralPathSimplex_simplexPath (σ : integralSingularSimplex 1 X) :
    integralPathSimplex (integralSimplexPath σ) = σ := by
  apply TopCat.toSSetObj₁Equiv'.injective
  change TopCat.toSSetObj₁Equiv' (TopCat.toSSetObj₁Equiv'.symm
    (TopCat.pathEquiv.symm (integralSimplexPath σ)).hom) = TopCat.toSSetObj₁Equiv' σ
  rw [Equiv.apply_symm_apply]
  ext t
  change TopCat.toSSetObj₁Equiv' σ (TopCat.I.homeomorph.symm (TopCat.I.homeomorph t)) =
    TopCat.toSSetObj₁Equiv' σ t
  rw [Homeomorph.symm_apply_apply]



theorem integralPathChain_simplexPath (σ : integralSingularSimplex 1 X) :
    integralPathChain (integralSimplexPath σ) = integralSimplexChain 1 σ := by
  unfold integralPathChain
  rw [integralPathSimplex_simplexPath]

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ZeroChainClasses
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]


instance integralZeroCyclesModule : Module ℤ (LinearMap.ker ((integralSingularChains X).sc 0).g.hom) :=
  (LinearMap.ker ((integralSingularChains X).sc 0).g.hom).module


def integralZeroCycleInclusion : (integralSingularChains X).X 0 →ₗ[ℤ]
    LinearMap.ker ((integralSingularChains X).sc 0).g.hom :=
  (LinearMap.id : (integralSingularChains X).X 0 →ₗ[ℤ] (integralSingularChains X).X 0).codRestrict
    (LinearMap.ker ((integralSingularChains X).sc 0).g.hom) (fun c => by
    change (integralSingularChains X).d 0 ((ComplexShape.down ℕ).next 0) c = 0
    rw [ChainComplex.next_nat_zero, (integralSingularChains X).shape 0 0 (by simp)]
    rfl)


def integralZeroChainClass : (integralSingularChains X).X 0 →ₗ[ℤ] integralSingularHomology 0 X :=
  (moduleHomologyClass ((integralSingularChains X).sc 0)).comp integralZeroCycleInclusion


theorem integralZeroChainClass_surjective : Function.Surjective (integralZeroChainClass (X := X)) := by
  intro a
  obtain ⟨c, hc⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc 0) a
  exact ⟨c.val, hc⟩


theorem integralZeroChainClass_eq_zero_iff (c : (integralSingularChains X).X 0) :
    integralZeroChainClass c = 0 ↔ ∃ b : (integralSingularChains X).X 1,
      (integralSingularChains X).d 1 0 b = c := by
  have h := moduleHomologyClass_eq_zero_iff ((integralSingularChains X).sc 0) (integralZeroCycleInclusion c)
  change (integralZeroChainClass c = 0 ↔ ∃ b : (integralSingularChains X).X ((ComplexShape.down ℕ).prev 0),
    (integralSingularChains X).d ((ComplexShape.down ℕ).prev 0) 0 b = c) at h
  exact h.trans (congrArg (fun i => ∃ b : (integralSingularChains X).X i,
    (integralSingularChains X).d i 0 b = c) (ChainComplex.prev ℕ 0)).to_iff


theorem integralZeroChainClass_eq_iff (c d : (integralSingularChains X).X 0) :
    integralZeroChainClass c = integralZeroChainClass d ↔ ∃ b : (integralSingularChains X).X 1,
      (integralSingularChains X).d 1 0 b = c - d := by
  rw [← sub_eq_zero, ← map_sub, integralZeroChainClass_eq_zero_iff]



theorem integralZeroChainClass_map (f : C(X, Y)) (c : (integralSingularChains X).X 0) :
    integralSingularHomologyMap 0 f (integralZeroChainClass c) =
      integralZeroChainClass ((integralSingularChainMap f).f 0 c) :=
  moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) 0).map
      (integralSingularChainMap f)) (integralZeroCycleInclusion c)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ZeroHomologyMaps
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Module

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]


theorem integralSimplexChain_zero_vertex (σ : integralSingularSimplex 0 X) :
    integralSimplexChain 0 σ = integralVertexChain (TopCat.toSSetObj₀Equiv' σ) := by
  unfold integralVertexChain
  rw [Equiv.symm_apply_apply]


theorem integralVertexChain_map (f : C(X, Y)) (x : X) :
    (integralSingularChainMap f).f 0 (integralVertexChain x) = integralVertexChain (f x) := by
  unfold integralVertexChain
  rw [integralSimplexChain_map]
  rfl



theorem integralZeroVertexClass_eq_of_joined {x y : X} (h : Joined x y) :
    integralZeroChainClass (integralVertexChain x) = integralZeroChainClass (integralVertexChain y) := by
  obtain ⟨p⟩ := h
  exact ((integralZeroChainClass_eq_iff (integralVertexChain y) (integralVertexChain x)).mpr
    ⟨integralPathChain p, integralPathChain_boundary p⟩).symm




theorem integralSingularHomologyMap_zero_eq_of_joined (f g : C(X, Y))
    (h : ∀ x, Joined (f x) (g x)) : integralSingularHomologyMap 0 f = integralSingularHomologyMap 0 g := by
  have he : (integralSingularHomologyMap 0 f).comp integralZeroChainClass =
      (integralSingularHomologyMap 0 g).comp integralZeroChainClass := by
    apply (integralSingularChainBasis 0 X).ext
    intro σ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply]
    rw [integralSimplexChain_zero_vertex, integralZeroChainClass_map, integralZeroChainClass_map,
      integralVertexChain_map, integralVertexChain_map]
    exact integralZeroVertexClass_eq_of_joined (h _)
  apply LinearMap.ext
  intro a
  obtain ⟨c, rfl⟩ := integralZeroChainClass_surjective a
  exact LinearMap.congr_fun he c

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ConnectedZeroHomology
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [PathConnectedSpace X] [PathConnectedSpace Y]




def integralSingularHomologyZeroMapEquiv (f : C(X, Y)) :
    integralSingularHomology 0 X ≃ₗ[ℤ] integralSingularHomology 0 Y where
  toLinearMap := integralSingularHomologyMap 0 f
  invFun := integralSingularHomologyMap 0 (ContinuousMap.const Y (Classical.arbitrary X))
  left_inv a := by
    let g := ContinuousMap.const Y (Classical.arbitrary X)
    have he := (integralSingularHomologyMap_comp 0 f g).symm.trans
      ((integralSingularHomologyMap_zero_eq_of_joined (g.comp f) (ContinuousMap.id X)
        (fun x => ⟨PathConnectedSpace.somePath _ _⟩)).trans (integralSingularHomologyMap_id 0))
    exact LinearMap.congr_fun he a
  right_inv a := by
    let g := ContinuousMap.const Y (Classical.arbitrary X)
    have he := (integralSingularHomologyMap_comp 0 g f).symm.trans
      ((integralSingularHomologyMap_zero_eq_of_joined (f.comp g) (ContinuousMap.id Y)
        (fun y => ⟨PathConnectedSpace.somePath _ _⟩)).trans (integralSingularHomologyMap_id 0))
    exact LinearMap.congr_fun he a



theorem integralSingularHomologyZeroMap_isIso (f : C(X, Y)) :
    IsIso (HomologicalComplex.homologyMap (integralSingularChainMap f) 0) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (integralSingularHomologyZeroMapEquiv f).bijective

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LiftedSimplex
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology


abbrev liftedSimplexSpace (n : ℕ) := ULift.{u} (Fin (n + 1) → ℝ)


def liftedSimplexBody (n : ℕ) : Set (liftedSimplexSpace.{u} n) :=
  range (fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) =>
    ULift.up.{u} (t.weights : Fin (n + 1) → ℝ))


def liftedSimplexVertex (n : ℕ) (i : Fin (n + 1)) : liftedSimplexSpace.{u} n :=
  ULift.up (Pi.single i 1)


theorem convex_liftedSimplexBody (n : ℕ) : Convex ℝ (liftedSimplexBody.{u} n) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ a b ha hb hab
  refine ⟨Convexity.convexCombPair a b ha hb hab s t, ?_⟩
  apply ULift.ext
  change (⇑(Convexity.convexCombPair a b ha hb hab s t).weights) =
    a • (⇑s.weights) + b • (⇑t.weights)
  simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul]


theorem liftedSimplexVertex_mem (n : ℕ) (i : Fin (n + 1)) :
    liftedSimplexVertex.{u} n i ∈ liftedSimplexBody n := by
  refine ⟨Convexity.StdSimplex.single i, ?_⟩
  apply ULift.ext
  exact Finsupp.single_eq_pi_single i (1 : ℝ)



def liftedSimplexHomeomorph (n : ℕ) :
    Convexity.StdSimplex ℝ (Fin (n + 1)) ≃ₜ liftedSimplexBody.{u} n :=
  ((Homeomorph.ulift : liftedSimplexSpace.{u} n ≃ₜ (Fin (n + 1) → ℝ)).symm.isEmbedding.comp
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1)))).toHomeomorph



theorem affineSimplexMap_liftedSimplexVertex (n : ℕ) (t : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    affineSimplexMap (liftedSimplexVertex.{u} n) t = ULift.up t.weights := by
  apply (ULift.moduleEquiv : liftedSimplexSpace.{u} n ≃ₗ[ℝ] (Fin (n + 1) → ℝ)).injective
  change (ULift.moduleEquiv : liftedSimplexSpace.{u} n ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (∑ i, t.weights i • liftedSimplexVertex n i) = t.weights
  rw [map_sum]
  simp only [map_smul]
  funext j
  simp [Finset.sum_apply, liftedSimplexVertex, Pi.single_apply]


theorem liftedSimplexChain_mem (n : ℕ) :
    affineSingularChain n (liftedSimplexVertex.{u} n) ∈ affineSingularChainsIn n (liftedSimplexBody n) :=
  affineSingularChain_mem n _ _ (liftedSimplexVertex_mem n)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexEvaluation
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology


def liftedSimplexIdentity (n : ℕ) : integralSingularSimplex n (liftedSimplexBody.{u} n) :=
  (integralSingularSimplexEquiv n _).symm ⟨liftedSimplexHomeomorph.{u} n,
    (liftedSimplexHomeomorph.{u} n).continuous⟩


theorem liftedSimplexIdentity_inclusion (n : ℕ) :
    integralSingularSimplexMap n (singularSubspaceInclusion (liftedSimplexBody.{u} n))
      (liftedSimplexIdentity n) = affineSingularSimplex n (liftedSimplexVertex n) := by
  apply (integralSingularSimplexEquiv n _).injective
  rw [integralSingularSimplexMap_apply]
  unfold liftedSimplexIdentity affineSingularSimplex
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  exact (affineSimplexMap_liftedSimplexVertex n t).symm



theorem liftedSimplexChain_restriction (n : ℕ) :
    integralSingularChainRestriction n (liftedSimplexBody.{u} n)
      ⟨affineSingularChain n (liftedSimplexVertex n),
        affineSingularChainsIn_le n (convex_liftedSimplexBody n) (liftedSimplexChain_mem n)⟩ =
      integralSimplexChain n (liftedSimplexIdentity n) := by
  apply integralSingularChainInclusion_injective n (liftedSimplexBody n)
  rw [integralSingularChainRestriction_inclusion, integralSimplexChain_map, liftedSimplexIdentity_inclusion]
  rfl

variable {X : Type u} [TopologicalSpace X]


def singularSimplexEvaluation (n : ℕ) (σ : integralSingularSimplex n X) :
    C(liftedSimplexBody.{u} n, X) :=
  (integralSingularSimplexEquiv n X σ).comp
    ⟨(liftedSimplexHomeomorph.{u} n).symm, (liftedSimplexHomeomorph.{u} n).symm.continuous⟩



theorem singularSimplexEvaluation_identity (n : ℕ) (σ : integralSingularSimplex n X) :
    integralSingularSimplexMap n (singularSimplexEvaluation n σ) (liftedSimplexIdentity n) = σ := by
  apply (integralSingularSimplexEquiv n X).injective
  rw [integralSingularSimplexMap_apply]
  unfold liftedSimplexIdentity
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  change integralSingularSimplexEquiv n X σ
    ((liftedSimplexHomeomorph.{u} n).symm (liftedSimplexHomeomorph.{u} n t)) = _
  rw [Homeomorph.symm_apply_apply]



def singularSimplexChainPush (n k : ℕ) (σ : integralSingularSimplex n X) :
    integralSingularChainsIn k (liftedSimplexBody.{u} n) →ₗ[ℤ] (integralSingularChains X).X k :=
  ((integralSingularChainMap (singularSimplexEvaluation n σ)).f k).hom.comp
    (integralSingularChainRestriction k (liftedSimplexBody n))


theorem singularSimplexChainPush_identity (n : ℕ) (σ : integralSingularSimplex n X) :
    singularSimplexChainPush n n σ
      ⟨affineSingularChain n (liftedSimplexVertex n),
        affineSingularChainsIn_le n (convex_liftedSimplexBody n) (liftedSimplexChain_mem n)⟩ =
      integralSimplexChain n σ := by
  unfold singularSimplexChainPush
  rw [LinearMap.comp_apply, liftedSimplexChain_restriction, integralSimplexChain_map,
    singularSimplexEvaluation_identity]


theorem singularSimplexChainPush_boundary (n k : ℕ) (σ : integralSingularSimplex n X)
    (c : integralSingularChainsIn (k + 1) (liftedSimplexBody.{u} n)) :
    singularSimplexChainPush n k σ
      ⟨(integralSingularChains (liftedSimplexSpace n)).d (k + 1) k c.val,
        integralSingularChainsIn_boundary k _ c.property⟩ =
      (integralSingularChains X).d (k + 1) k (singularSimplexChainPush n (k + 1) σ c) := by
  unfold singularSimplexChainPush
  rw [LinearMap.comp_apply, integralSingularChainRestriction_boundary,
    integralSingularChainMap_boundary]
  rfl

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SubdivisionHomotopyNaturality
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]



theorem affineSubdivisionHomotopy_linear (n : ℕ) (f : E →L[ℝ] F)
    {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    (integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1) (affineSubdivisionHomotopy n c) =
      affineSubdivisionHomotopy n ((integralSingularChainMap ⟨f, f.continuous⟩).f n c) := by
  induction n with
  | zero => simp only [affineSubdivisionHomotopy_zero, map_zero]
  | succ n ih =>
    let D := ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 2)).hom.comp
      (affineSubdivisionHomotopy (n + 1)) - (affineSubdivisionHomotopy (n + 1)).comp
        ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)).hom
    have h : affineSingularChainsIn (n + 1) A ≤ LinearMap.ker D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change D (affineSingularChain (n + 1) v) = 0
      apply sub_eq_zero.mpr
      have hgen := affineSingularChain_mem (n + 1) A v hv
      have hδ := affineSingularChainsIn_boundary n A hgen
      have hb := Submodule.sub_mem (affineSingularChainsIn (n + 1) A)
        (Submodule.sub_mem _ hgen (affineSingularSubdivision_mem (n + 1) hA hgen))
          (affineSubdivisionHomotopy_mem n hA hδ)
      change (integralSingularChainMap ⟨f, f.continuous⟩).f (n + 2)
        (affineSubdivisionHomotopy (n + 1) (affineSingularChain (n + 1) v)) =
          affineSubdivisionHomotopy (n + 1) ((integralSingularChainMap ⟨f, f.continuous⟩).f (n + 1)
            (affineSingularChain (n + 1) v))
      rw [affineSubdivisionHomotopy_succ, affineSingularCone_linear (n + 1) f _ A hb]
      simp only [map_sub]
      rw [affineSingularSubdivision_linear (n + 1) f hA hgen, ih hδ,
        integralSingularChainMap_boundary, affineSingularChain_linear, affineSimplexBarycenter_linear,
        affineSubdivisionHomotopy_succ]
      simp only [map_sub]
    exact sub_eq_zero.mp (h hc)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SingularSubdivision
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology



def universalSimplexSubdivision (n : ℕ) : integralSingularChainsIn n (liftedSimplexBody.{u} n) :=
  ⟨affineSingularSubdivision n (affineSingularChain n (liftedSimplexVertex n)),
    affineSingularChainsIn_le n (convex_liftedSimplexBody n)
      (affineSingularSubdivision_mem n (convex_liftedSimplexBody n) (liftedSimplexChain_mem n))⟩


def universalSimplexHomotopy (n : ℕ) : integralSingularChainsIn (n + 1) (liftedSimplexBody.{u} n) :=
  ⟨affineSubdivisionHomotopy n (affineSingularChain n (liftedSimplexVertex n)),
    affineSingularChainsIn_le (n + 1) (convex_liftedSimplexBody n)
      (affineSubdivisionHomotopy_mem n (convex_liftedSimplexBody n) (liftedSimplexChain_mem n))⟩

variable {X : Type u} [TopologicalSpace X]



def integralSingularSubdivision (n : ℕ) :
    (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X n :=
  (integralSingularChainBasis n X).constr (M' := (integralSingularChains X).X n) ℕ
    (fun σ => singularSimplexChainPush n n σ (universalSimplexSubdivision n))


theorem integralSingularSubdivision_simplex (n : ℕ) (σ : integralSingularSimplex n X) :
    integralSingularSubdivision n (integralSimplexChain n σ) =
      singularSimplexChainPush n n σ (universalSimplexSubdivision n) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis n X).constr_basis ℕ _ σ


def integralSingularSubdivisionHomotopy (n : ℕ) :
    (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X (n + 1) :=
  (integralSingularChainBasis n X).constr (M' := (integralSingularChains X).X (n + 1)) ℕ
    (fun σ => singularSimplexChainPush n (n + 1) σ (universalSimplexHomotopy n))


theorem integralSingularSubdivisionHomotopy_simplex (n : ℕ) (σ : integralSingularSimplex n X) :
    integralSingularSubdivisionHomotopy n (integralSimplexChain n σ) =
      singularSimplexChainPush n (n + 1) σ (universalSimplexHomotopy n) := by
  rw [← integralSingularChainBasis_apply]
  exact (integralSingularChainBasis n X).constr_basis ℕ _ σ


theorem integralSingularSubdivision_zero :
    integralSingularSubdivision (X := X) 0 = LinearMap.id := by
  apply (integralSingularChainBasis 0 X).ext
  intro σ
  rw [integralSingularChainBasis_apply, integralSingularSubdivision_simplex]
  exact singularSimplexChainPush_identity 0 σ


end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LiftedFaces
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology



def liftedSimplexLinearMap (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1)) :
    liftedSimplexSpace.{u} n →L[ℝ] liftedSimplexSpace.{u} m :=
  (ContinuousLinearEquiv.ulift : liftedSimplexSpace.{u} m ≃L[ℝ] (Fin (m + 1) → ℝ)).symm.toContinuousLinearMap ∘L
    (⟨FunOnFinite.linearMap ℝ ℝ f, FunOnFinite.continuous_linearMap ℝ ℝ f⟩ :
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) ∘L
        (ContinuousLinearEquiv.ulift : liftedSimplexSpace.{u} n ≃L[ℝ] (Fin (n + 1) → ℝ)).toContinuousLinearMap


theorem liftedSimplexLinearMap_vertex (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1)) (i : Fin (n + 1)) :
    liftedSimplexLinearMap.{u} n m f (liftedSimplexVertex n i) = liftedSimplexVertex m (f i) := by
  apply ULift.ext
  exact FunOnFinite.linearMap_piSingle ℝ ℝ f i 1


theorem liftedSimplexLinearMap_body (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1)) :
    MapsTo (liftedSimplexLinearMap.{u} n m f) (liftedSimplexBody n) (liftedSimplexBody m) := by
  rintro _ ⟨t, rfl⟩
  refine ⟨Convexity.StdSimplex.map f t, ?_⟩
  apply ULift.ext
  change (⇑(t.weights.mapDomain f)) =
    Finsupp.equivFunOnFinite (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm t.weights))
  rw [Finsupp.equivFunOnFinite_symm_coe]
  rfl


def liftedSimplexBodyMap (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1)) :
    C(liftedSimplexBody.{u} n, liftedSimplexBody.{u} m) :=
  singularPairRestriction ⟨liftedSimplexLinearMap n m f, (liftedSimplexLinearMap n m f).continuous⟩
    (liftedSimplexLinearMap_body n m f)



theorem liftedSimplexBodyMap_apply (n m : ℕ) (f : Fin (n + 1) → Fin (m + 1))
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    liftedSimplexBodyMap.{u} n m f (liftedSimplexHomeomorph.{u} n t) =
      liftedSimplexHomeomorph.{u} m (Convexity.StdSimplex.map f t) := by
  apply Subtype.ext
  apply ULift.ext
  change Finsupp.equivFunOnFinite
      (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm t.weights)) =
    (⇑(t.weights.mapDomain f))
  rw [Finsupp.equivFunOnFinite_symm_coe]
  rfl

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SimplexPushFaces
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]



theorem singularSimplexEvaluation_face (n : ℕ) (σ : integralSingularSimplex (n + 1) X)
    (i : Fin (n + 2)) :
    singularSimplexEvaluation n ((TopCat.toSSet'.obj (TopCat.of X)).δ i σ) =
      (singularSimplexEvaluation (n + 1) σ).comp (liftedSimplexBodyMap n (n + 1) i.succAbove) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, rfl⟩ := (liftedSimplexHomeomorph.{u} n).surjective z
  simp only [ContinuousMap.comp_apply, liftedSimplexBodyMap_apply]
  change integralSingularSimplexEquiv n X _
      ((liftedSimplexHomeomorph.{u} n).symm (liftedSimplexHomeomorph.{u} n t)) =
    integralSingularSimplexEquiv (n + 1) X σ
      ((liftedSimplexHomeomorph.{u} (n + 1)).symm
        (liftedSimplexHomeomorph.{u} (n + 1) (Convexity.StdSimplex.map i.succAbove t)))
  simp only [Homeomorph.symm_apply_apply]
  exact TopCat.toSSetObjEquiv'_δ_apply σ i t



theorem singularSimplexChainPush_face (n k : ℕ) (σ : integralSingularSimplex (n + 1) X)
    (i : Fin (n + 2)) (c : integralSingularChainsIn k (liftedSimplexBody.{u} n)) :
    singularSimplexChainPush (n + 1) k σ
      (singularCarrierMap k ⟨liftedSimplexLinearMap n (n + 1) i.succAbove,
        (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩
          (liftedSimplexLinearMap_body n (n + 1) i.succAbove) c) =
      singularSimplexChainPush n k ((TopCat.toSSet'.obj (TopCat.of X)).δ i σ) c := by
  unfold singularSimplexChainPush
  rw [LinearMap.comp_apply, integralSingularChainRestriction_map, LinearMap.comp_apply]
  have hmap : integralSingularChainMap
      (singularSimplexEvaluation n ((TopCat.toSSet'.obj (TopCat.of X)).δ i σ)) =
        CategoryTheory.CategoryStruct.comp (integralSingularChainMap (liftedSimplexBodyMap n (n + 1) i.succAbove))
          (integralSingularChainMap (singularSimplexEvaluation (n + 1) σ)) := by
    rw [singularSimplexEvaluation_face, integralSingularChainMap_comp]
  exact (congrArg (fun h : integralSingularChains (liftedSimplexBody.{u} n) ⟶ integralSingularChains X =>
    h.f k (integralSingularChainRestriction k (liftedSimplexBody n) c)) hmap).symm

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.UniversalSubdivisionFaces
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology



theorem universalSimplexSubdivision_face (n : ℕ) (i : Fin (n + 2)) :
    affineSingularSubdivision n
      (affineSingularChain n (liftedSimplexVertex.{u} (n + 1) ∘ i.succAbove)) =
      (singularCarrierMap n ⟨liftedSimplexLinearMap n (n + 1) i.succAbove,
        (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩
          (liftedSimplexLinearMap_body n (n + 1) i.succAbove) (universalSimplexSubdivision n)).val := by
  change _ = (integralSingularChainMap
    ⟨liftedSimplexLinearMap n (n + 1) i.succAbove, (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩).f n
      (affineSingularSubdivision n (affineSingularChain n (liftedSimplexVertex.{u} n)))
  rw [affineSingularSubdivision_linear n _ (convex_liftedSimplexBody n) (liftedSimplexChain_mem n),
    affineSingularChain_linear]
  have hv : liftedSimplexLinearMap.{u} n (n + 1) i.succAbove ∘ liftedSimplexVertex n =
      liftedSimplexVertex (n + 1) ∘ i.succAbove :=
    funext (liftedSimplexLinearMap_vertex n (n + 1) i.succAbove)
  rw [hv]


theorem universalSimplexHomotopy_face (n : ℕ) (i : Fin (n + 2)) :
    affineSubdivisionHomotopy n
      (affineSingularChain n (liftedSimplexVertex.{u} (n + 1) ∘ i.succAbove)) =
      (singularCarrierMap (n + 1) ⟨liftedSimplexLinearMap n (n + 1) i.succAbove,
        (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩
          (liftedSimplexLinearMap_body n (n + 1) i.succAbove) (universalSimplexHomotopy n)).val := by
  change _ = (integralSingularChainMap
    ⟨liftedSimplexLinearMap n (n + 1) i.succAbove, (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩).f (n + 1)
      (affineSubdivisionHomotopy n (affineSingularChain n (liftedSimplexVertex.{u} n)))
  rw [affineSubdivisionHomotopy_linear n _ (convex_liftedSimplexBody n) (liftedSimplexChain_mem n),
    affineSingularChain_linear]
  have hv : liftedSimplexLinearMap.{u} n (n + 1) i.succAbove ∘ liftedSimplexVertex n =
      liftedSimplexVertex (n + 1) ∘ i.succAbove :=
    funext (liftedSimplexLinearMap_vertex n (n + 1) i.succAbove)
  rw [hv]



theorem universalSimplexSubdivision_boundary (n : ℕ) :
    (⟨(integralSingularChains (liftedSimplexSpace.{u} (n + 1))).d (n + 1) n
        (universalSimplexSubdivision (n + 1)).val,
      integralSingularChainsIn_boundary n _ (universalSimplexSubdivision (n + 1)).property⟩ :
        integralSingularChainsIn n (liftedSimplexBody (n + 1))) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        singularCarrierMap n ⟨liftedSimplexLinearMap n (n + 1) i.succAbove,
          (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩
            (liftedSimplexLinearMap_body n (n + 1) i.succAbove) (universalSimplexSubdivision n) := by
  apply Subtype.ext
  change (integralSingularChains (liftedSimplexSpace.{u} (n + 1))).d (n + 1) n
    (affineSingularSubdivision (n + 1) (affineSingularChain (n + 1) (liftedSimplexVertex (n + 1)))) =
      (integralSingularChainsIn n (liftedSimplexBody (n + 1))).subtype (∑ i : Fin (n + 2),
        (-1 : ℤ) ^ i.val • singularCarrierMap n
          ⟨liftedSimplexLinearMap n (n + 1) i.succAbove, (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩
            (liftedSimplexLinearMap_body n (n + 1) i.succAbove) (universalSimplexSubdivision n))
  rw [map_sum, affineSingularSubdivision_boundary n (convex_liftedSimplexBody (n + 1))
    (liftedSimplexChain_mem (n + 1)), affineSingularChain_boundary, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, map_zsmul, universalSimplexSubdivision_face]
  rfl

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SingularSubdivisionBoundary
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]



theorem integralSingularSubdivision_boundary_simplex (n : ℕ)
    (σ : integralSingularSimplex (n + 1) X) :
    (integralSingularChains X).d (n + 1) n
      (integralSingularSubdivision (n + 1) (integralSimplexChain (n + 1) σ)) =
        integralSingularSubdivision n ((integralSingularChains X).d (n + 1) n
          (integralSimplexChain (n + 1) σ)) := by
  rw [integralSingularSubdivision_simplex, ← singularSimplexChainPush_boundary,
    universalSimplexSubdivision_boundary, map_sum, integralSimplexChain_boundary, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, map_zsmul, singularSimplexChainPush_face, integralSingularSubdivision_simplex]



theorem integralSingularSubdivision_boundary (n : ℕ) :
    ((integralSingularChains X).d (n + 1) n).hom.comp (integralSingularSubdivision (n + 1)) =
      (integralSingularSubdivision n).comp ((integralSingularChains X).d (n + 1) n).hom := by
  apply (integralSingularChainBasis (n + 1) X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  exact integralSingularSubdivision_boundary_simplex n σ



end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.UniversalHomotopyBoundary
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology



theorem universalSimplexHomotopy_boundary (n : ℕ) :
    (⟨(integralSingularChains (liftedSimplexSpace.{u} (n + 1))).d (n + 2) (n + 1)
        (universalSimplexHomotopy (n + 1)).val,
      integralSingularChainsIn_boundary (n + 1) _ (universalSimplexHomotopy (n + 1)).property⟩ :
        integralSingularChainsIn (n + 1) (liftedSimplexBody (n + 1))) =
      ⟨affineSingularChain (n + 1) (liftedSimplexVertex (n + 1)),
        affineSingularChainsIn_le (n + 1) (convex_liftedSimplexBody (n + 1)) (liftedSimplexChain_mem (n + 1))⟩ -
      universalSimplexSubdivision (n + 1) -
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        singularCarrierMap (n + 1) ⟨liftedSimplexLinearMap n (n + 1) i.succAbove,
          (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩
            (liftedSimplexLinearMap_body n (n + 1) i.succAbove) (universalSimplexHomotopy n) := by
  apply Subtype.ext
  change (integralSingularChains (liftedSimplexSpace.{u} (n + 1))).d (n + 2) (n + 1)
      (affineSubdivisionHomotopy (n + 1) (affineSingularChain (n + 1) (liftedSimplexVertex (n + 1)))) =
    (integralSingularChainsIn (n + 1) (liftedSimplexBody (n + 1))).subtype
      (⟨affineSingularChain (n + 1) (liftedSimplexVertex (n + 1)), _⟩ -
        universalSimplexSubdivision (n + 1) - ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          singularCarrierMap (n + 1)
            ⟨liftedSimplexLinearMap n (n + 1) i.succAbove, (liftedSimplexLinearMap n (n + 1) i.succAbove).continuous⟩
              (liftedSimplexLinearMap_body n (n + 1) i.succAbove) (universalSimplexHomotopy n))
  simp only [map_sub, map_sum, map_zsmul]
  rw [affineSubdivisionHomotopy_boundary n (convex_liftedSimplexBody (n + 1)) (liftedSimplexChain_mem (n + 1))]
  change affineSingularChain (n + 1) (liftedSimplexVertex (n + 1)) -
    affineSingularSubdivision (n + 1) (affineSingularChain (n + 1) (liftedSimplexVertex (n + 1))) -
      affineSubdivisionHomotopy n ((integralSingularChains (liftedSimplexSpace (n + 1))).d (n + 1) n
        (affineSingularChain (n + 1) (liftedSimplexVertex (n + 1)))) =
      affineSingularChain (n + 1) (liftedSimplexVertex (n + 1)) -
        affineSingularSubdivision (n + 1) (affineSingularChain (n + 1) (liftedSimplexVertex (n + 1))) - _
  congr 1
  rw [affineSingularChain_boundary, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, universalSimplexHomotopy_face]
  rfl

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SingularSubdivisionHomotopy
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]


theorem integralSingularSubdivisionHomotopy_boundary_simplex (n : ℕ)
    (σ : integralSingularSimplex (n + 1) X) :
    (integralSingularChains X).d (n + 2) (n + 1)
      (integralSingularSubdivisionHomotopy (n + 1) (integralSimplexChain (n + 1) σ)) =
        integralSimplexChain (n + 1) σ - integralSingularSubdivision (n + 1) (integralSimplexChain (n + 1) σ) -
          integralSingularSubdivisionHomotopy n ((integralSingularChains X).d (n + 1) n
            (integralSimplexChain (n + 1) σ)) := by
  rw [integralSingularSubdivisionHomotopy_simplex, ← singularSimplexChainPush_boundary,
    universalSimplexHomotopy_boundary]
  simp only [map_sub, map_sum, map_zsmul]
  rw [singularSimplexChainPush_identity, integralSingularSubdivision_simplex,
    integralSimplexChain_boundary, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [singularSimplexChainPush_face, map_zsmul, integralSingularSubdivisionHomotopy_simplex]



theorem integralSingularSubdivisionHomotopy_boundary (n : ℕ) :
    ((integralSingularChains X).d (n + 2) (n + 1)).hom.comp (integralSingularSubdivisionHomotopy (n + 1)) =
      LinearMap.id - integralSingularSubdivision (n + 1) -
        (integralSingularSubdivisionHomotopy n).comp ((integralSingularChains X).d (n + 1) n).hom := by
  apply (integralSingularChainBasis (n + 1) X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  exact integralSingularSubdivisionHomotopy_boundary_simplex n σ



end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SingularSubdivisionNaturality
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]


theorem singularSimplexEvaluation_map (n : ℕ) (f : C(X, Y))
    (σ : integralSingularSimplex n X) :
    singularSimplexEvaluation n (integralSingularSimplexMap n f σ) =
      f.comp (singularSimplexEvaluation n σ) := by
  unfold singularSimplexEvaluation
  rw [integralSingularSimplexMap_apply]
  rfl


theorem singularSimplexChainPush_map (n k : ℕ) (f : C(X, Y))
    (σ : integralSingularSimplex n X)
    (c : integralSingularChainsIn k (liftedSimplexBody.{u} n)) :
    singularSimplexChainPush n k (integralSingularSimplexMap n f σ) c =
      (integralSingularChainMap f).f k (singularSimplexChainPush n k σ c) := by
  unfold singularSimplexChainPush
  rw [singularSimplexEvaluation_map, integralSingularChainMap_comp]
  rfl


theorem integralSingularSubdivision_map (n : ℕ) (f : C(X, Y))
    (c : (integralSingularChains X).X n) :
    integralSingularSubdivision n ((integralSingularChainMap f).f n c) =
      (integralSingularChainMap f).f n (integralSingularSubdivision n c) := by
  have h : (integralSingularSubdivision n).comp ((integralSingularChainMap f).f n).hom =
      ((integralSingularChainMap f).f n).hom.comp (integralSingularSubdivision n) := by
    apply (integralSingularChainBasis n X).ext
    intro σ
    rw [integralSingularChainBasis_apply]
    simp only [LinearMap.comp_apply]
    change integralSingularSubdivision n ((integralSingularChainMap f).f n (integralSimplexChain n σ)) = _
    rw [integralSimplexChain_map, integralSingularSubdivision_simplex,
      singularSimplexChainPush_map, integralSingularSubdivision_simplex]
  exact LinearMap.congr_fun h c


theorem integralSingularSubdivisionHomotopy_map (n : ℕ) (f : C(X, Y))
    (c : (integralSingularChains X).X n) :
    integralSingularSubdivisionHomotopy n ((integralSingularChainMap f).f n c) =
      (integralSingularChainMap f).f (n + 1) (integralSingularSubdivisionHomotopy n c) := by
  have h : (integralSingularSubdivisionHomotopy n).comp ((integralSingularChainMap f).f n).hom =
      ((integralSingularChainMap f).f (n + 1)).hom.comp (integralSingularSubdivisionHomotopy n) := by
    apply (integralSingularChainBasis n X).ext
    intro σ
    rw [integralSingularChainBasis_apply]
    simp only [LinearMap.comp_apply]
    change integralSingularSubdivisionHomotopy n
      ((integralSingularChainMap f).f n (integralSimplexChain n σ)) = _
    rw [integralSimplexChain_map, integralSingularSubdivisionHomotopy_simplex,
      singularSimplexChainPush_map, integralSingularSubdivisionHomotopy_simplex]
  exact LinearMap.congr_fun h c

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SmallChains
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}



def integralSingularSmallChains (n : ℕ) (U : ι → Set X) :
    Submodule ℤ ((integralSingularChains X).X n) :=
  ⨆ i, integralSingularChainsIn n (U i)



theorem integralSingularSmallChains_eq_span_basis (n : ℕ) (U : ι → Set X) :
    integralSingularSmallChains n U = Submodule.span ℤ
      (integralSingularChainBasis n X ''
        {σ | ∃ i, range (integralSingularSimplexEquiv n X σ) ⊆ U i}) := by
  unfold integralSingularSmallChains
  simp_rw [integralSingularChainsIn_eq_span_basis]
  rw [← Submodule.span_iUnion, ← Set.image_iUnion]
  have hs : (⋃ i, {σ | range (integralSingularSimplexEquiv n X σ) ⊆ U i}) =
      {σ | ∃ i, range (integralSingularSimplexEquiv n X σ) ⊆ U i} := by
    ext σ
    simp
  rw [hs]



theorem integralSingularSmallChains_mem_iff (n : ℕ) (U : ι → Set X)
    (c : (integralSingularChains X).X n) :
    c ∈ integralSingularSmallChains n U ↔
      ∀ σ : integralSingularSimplex n X, integralSingularChainRepr n X c σ ≠ 0 →
        ∃ i, range (integralSingularSimplexEquiv n X σ) ⊆ U i := by
  rw [integralSingularSmallChains_eq_span_basis, (integralSingularChainBasis n X).mem_span_image]
  change (↑(integralSingularChainRepr n X c).support : Set _) ⊆
    {σ | ∃ i, range (integralSingularSimplexEquiv n X σ) ⊆ U i} ↔ _
  constructor
  · intro h σ hσ
    exact h (Finsupp.mem_support_iff.mpr hσ)
  · intro h σ hσ
    exact h σ (Finsupp.mem_support_iff.mp hσ)


theorem integralSingularSmallChains_boundary (n : ℕ) (U : ι → Set X)
    {c : (integralSingularChains X).X (n + 1)} (hc : c ∈ integralSingularSmallChains (n + 1) U) :
    (integralSingularChains X).d (n + 1) n c ∈ integralSingularSmallChains n U := by
  have h : integralSingularSmallChains (n + 1) U ≤
      Submodule.comap ((integralSingularChains X).d (n + 1) n).hom
        (integralSingularSmallChains n U) := by
    apply iSup_le
    intro i b hb
    exact Submodule.mem_iSup_of_mem i (integralSingularChainsIn_boundary n (U i) hb)
  exact h hc



theorem integralSingularSmallChains_d (i j : ℕ) (U : ι → Set X)
    {c : (integralSingularChains X).X i} (hc : c ∈ integralSingularSmallChains i U) :
    (integralSingularChains X).d i j c ∈ integralSingularSmallChains j U := by
  by_cases h : j + 1 = i
  · subst i
    exact integralSingularSmallChains_boundary j U hc
  · rw [(integralSingularChains X).shape i j h]
    exact Submodule.zero_mem _


end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SubdivisionCarriers
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}


theorem integralSingularSubdivision_mem (n : ℕ) (A : Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularChainsIn n A) :
    integralSingularSubdivision n c ∈ integralSingularChainsIn n A := by
  rw [integralSingularChainsIn_eq_range] at hc ⊢
  obtain ⟨b, rfl⟩ := hc
  exact ⟨integralSingularSubdivision n b, (integralSingularSubdivision_map n _ b).symm⟩


theorem integralSingularSubdivisionHomotopy_mem (n : ℕ) (A : Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularChainsIn n A) :
    integralSingularSubdivisionHomotopy n c ∈ integralSingularChainsIn (n + 1) A := by
  rw [integralSingularChainsIn_eq_range] at hc ⊢
  obtain ⟨b, rfl⟩ := hc
  exact ⟨integralSingularSubdivisionHomotopy n b, (integralSingularSubdivisionHomotopy_map n _ b).symm⟩


theorem integralSingularSubdivision_small (n : ℕ) (U : ι → Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularSmallChains n U) :
    integralSingularSubdivision n c ∈ integralSingularSmallChains n U := by
  have h : integralSingularSmallChains n U ≤
      Submodule.comap (integralSingularSubdivision n) (integralSingularSmallChains n U) := by
    apply iSup_le
    intro i b hb
    exact Submodule.mem_iSup_of_mem i (integralSingularSubdivision_mem n (U i) hb)
  exact h hc


theorem integralSingularSubdivisionHomotopy_small (n : ℕ) (U : ι → Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularSmallChains n U) :
    integralSingularSubdivisionHomotopy n c ∈ integralSingularSmallChains (n + 1) U := by
  have h : integralSingularSmallChains n U ≤
      Submodule.comap (integralSingularSubdivisionHomotopy n) (integralSingularSmallChains (n + 1) U) := by
    apply iSup_le
    intro i b hb
    exact Submodule.mem_iSup_of_mem i (integralSingularSubdivisionHomotopy_mem n (U i) hb)
  exact h hc

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.MeshBoundary
section



noncomputable section

open CategoryTheory Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]



theorem affineSingularMesh_boundary (n : ℕ) (A : Set E) (δ : ℝ)
    {c : (integralSingularChains E).X (n + 1)} (hc : c ∈ affineSingularMesh (n + 1) A δ) :
    (integralSingularChains E).d (n + 1) n c ∈ affineSingularMesh n A δ := by
  have h : affineSingularMesh (n + 1) A δ ≤
      Submodule.comap ((integralSingularChains E).d (n + 1) n).hom (affineSingularMesh n A δ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, hd, rfl⟩
    change (integralSingularChains E).d (n + 1) n (affineSingularChain (n + 1) v) ∈
      affineSingularMesh n A δ
    rw [affineSingularChain_boundary]
    apply Submodule.sum_mem
    intro i _
    apply (affineSingularMesh n A δ).toAddSubgroup.zsmul_mem
    apply affineSingularMesh_generator n A δ (v ∘ i.succAbove) (fun j => hv _)
    apply le_trans _ hd
    apply Metric.diam_mono _ (finite_range v).isBounded
    rintro _ ⟨j, rfl⟩
    exact ⟨i.succAbove j, rfl⟩
  exact h hc

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SubdivisionMesh
section



noncomputable section

open CategoryTheory Set Module

universe u

namespace DifferentialGeometry.Topology


def affineSubdivisionFactor (n : ℕ) : ℝ := (n : ℝ) / (n + 1)


theorem affineSubdivisionFactor_nonneg (n : ℕ) : 0 ≤ affineSubdivisionFactor n := by
  unfold affineSubdivisionFactor
  positivity


theorem affineSubdivisionFactor_lt_one (n : ℕ) : affineSubdivisionFactor n < 1 := by
  unfold affineSubdivisionFactor
  rw [div_lt_one (by positivity)]
  linarith


theorem affineSubdivisionFactor_le_succ (n : ℕ) :
    affineSubdivisionFactor n ≤ affineSubdivisionFactor (n + 1) := by
  unfold affineSubdivisionFactor
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]



theorem affineSingularSubdivision_mesh (n : ℕ) {A : Set E} (hA : Convex ℝ A) (δ : ℝ)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularMesh n A δ) :
    affineSingularSubdivision n c ∈ affineSingularMesh n A (affineSubdivisionFactor n * δ) := by
  induction n generalizing A δ with
  | zero =>
    change c ∈ affineSingularMesh 0 A (affineSubdivisionFactor 0 * δ)
    have hzero : affineSubdivisionFactor 0 * δ = 0 := by simp [affineSubdivisionFactor]
    rw [hzero]
    exact affineSingularChainsIn_zero_mesh A (affineSingularMesh_le 0 A δ hc)
  | succ n ih =>
    have h : affineSingularMesh (n + 1) A δ ≤
        Submodule.comap (affineSingularSubdivision (n + 1))
          (affineSingularMesh (n + 1) A (affineSubdivisionFactor (n + 1) * δ)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, hd, rfl⟩
      change affineSingularSubdivision (n + 1) (affineSingularChain (n + 1) v) ∈
        affineSingularMesh (n + 1) A (affineSubdivisionFactor (n + 1) * δ)
      rw [affineSingularSubdivision_succ]
      let B := convexHull ℝ (range v)
      let D := Metric.diam (range v)
      have hB : Convex ℝ B := convex_convexHull ℝ (range v)
      have hvB : ∀ i, v i ∈ B := fun i => subset_convexHull ℝ (range v) ⟨i, rfl⟩
      have hD : 0 ≤ D := Metric.diam_nonneg
      have hδc := affineSingularMesh_boundary n B D (affineSingularMesh_generator (n + 1) B D v hvB le_rfl)
      have hS := ih hB D hδc
      have hSm : affineSingularSubdivision n
          ((integralSingularChains E).d (n + 1) n (affineSingularChain (n + 1) v)) ∈
            affineSingularMesh n B (affineSubdivisionFactor (n + 1) * D) :=
        affineSingularMesh_mono n (Subset.refl B)
          (mul_le_mul_of_nonneg_right (affineSubdivisionFactor_le_succ n) hD) hS
      have hcone := affineSingularMesh_cone n (affineSimplexBarycenter_mem (n + 1) v hB hvB)
        (mul_nonneg (affineSubdivisionFactor_nonneg (n + 1)) hD)
          (fun x hx => affineSimplexBarycenter_dist_convexHull (n + 1) v hx) hSm
      exact affineSingularMesh_mono (n + 1) (convexHull_min (range_subset_iff.mpr hv) hA)
        (mul_le_mul_of_nonneg_left hd (affineSubdivisionFactor_nonneg (n + 1))) hcone
    exact h hc

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.MeshIteration
section



noncomputable section

open CategoryTheory Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]



theorem affineSingularChainsIn_exists_mesh (n : ℕ) (A : Set E)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    ∃ δ : ℝ, 0 < δ ∧ c ∈ affineSingularMesh n A δ := by
  change c ∈ Submodule.span ℤ _ at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨v, hv, rfl⟩ := hc
    refine ⟨max 1 (Metric.diam (range v)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    exact affineSingularMesh_generator n A _ v hv (le_max_right _ _)
  | zero => exact ⟨1, zero_lt_one, Submodule.zero_mem _⟩
  | add c d _ _ hc hd =>
    obtain ⟨δ, hδ, hc⟩ := hc
    obtain ⟨ε, _, hd⟩ := hd
    refine ⟨max δ ε, hδ.trans_le (le_max_left _ _), ?_⟩
    exact Submodule.add_mem _ (affineSingularMesh_mono n (Subset.refl A) (le_max_left δ ε) hc)
      (affineSingularMesh_mono n (Subset.refl A) (le_max_right δ ε) hd)
  | smul a c _ hc =>
    obtain ⟨δ, hδ, hc⟩ := hc
    exact ⟨δ, hδ, Submodule.smul_mem _ a hc⟩


def affineSubdivisionIterate (n k : ℕ) :
    (integralSingularChains E).X n →ₗ[ℤ] (integralSingularChains E).X n :=
  (affineSingularSubdivision n) ^ k


theorem affineSubdivisionIterate_succ (n k : ℕ) (c : (integralSingularChains E).X n) :
    affineSubdivisionIterate n (k + 1) c = affineSingularSubdivision n (affineSubdivisionIterate n k c) := by
  unfold affineSubdivisionIterate
  rw [pow_succ']
  rfl


theorem affineSubdivisionIterate_mesh (n k : ℕ) {A : Set E} (hA : Convex ℝ A) (δ : ℝ)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularMesh n A δ) :
    affineSubdivisionIterate n k c ∈ affineSingularMesh n A ((affineSubdivisionFactor n) ^ k * δ) := by
  induction k with
  | zero =>
    change c ∈ affineSingularMesh n A (affineSubdivisionFactor n ^ 0 * δ)
    simpa only [pow_zero, one_mul] using hc
  | succ k ih =>
    rw [affineSubdivisionIterate_succ]
    have h := affineSingularSubdivision_mesh n hA _ ih
    have he : affineSubdivisionFactor n * (affineSubdivisionFactor n ^ k * δ) =
        affineSubdivisionFactor n ^ (k + 1) * δ := by rw [pow_succ']; ring
    rwa [he] at h



theorem exists_affineSubdivisionIterate_fine (n : ℕ) {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, affineSubdivisionIterate n k c ∈ affineSingularMesh n A ε := by
  obtain ⟨δ, hδ, hcδ⟩ := affineSingularChainsIn_exists_mesh n A hc
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hδ) (affineSubdivisionFactor_lt_one n)
  exact ⟨k, affineSingularMesh_mono n (Subset.refl A) ((lt_div_iff₀ hδ).mp hk).le
    (affineSubdivisionIterate_mesh n k hA δ hcδ)⟩

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SubdivisionAffineAgreement
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]



def liftedAffineSimplexLinearMap (n : ℕ) (v : Fin (n + 1) → E) :
    liftedSimplexSpace.{u} n →L[ℝ] E where
  toFun x := ∑ i, x.down i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, smul_smul]
  cont := continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp Homeomorph.ulift.continuous).smul continuous_const)


theorem liftedAffineSimplexLinearMap_vertex (n : ℕ) (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    liftedAffineSimplexLinearMap n v (liftedSimplexVertex n i) = v i := by
  change ∑ j, (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j • v j = v i
  simp [Pi.single_apply]



theorem singularSimplexEvaluation_affine (n : ℕ) (v : Fin (n + 1) → E) :
    singularSimplexEvaluation n (affineSingularSimplex n v) =
      (⟨liftedAffineSimplexLinearMap n v, (liftedAffineSimplexLinearMap n v).continuous⟩ :
        C(liftedSimplexSpace n, E)).comp (singularSubspaceInclusion (liftedSimplexBody n)) := by
  unfold singularSimplexEvaluation affineSingularSimplex
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro z
  obtain ⟨t, rfl⟩ := (liftedSimplexHomeomorph.{u} n).surjective z
  change affineSimplexMap v
      ((liftedSimplexHomeomorph.{u} n).symm (liftedSimplexHomeomorph.{u} n t)) =
    affineSimplexMap v t
  rw [Homeomorph.symm_apply_apply]



theorem singularSimplexChainPush_affine (n k : ℕ) (v : Fin (n + 1) → E)
    (c : integralSingularChainsIn k (liftedSimplexBody.{u} n)) :
    singularSimplexChainPush n k (affineSingularSimplex n v) c =
      (integralSingularChainMap ⟨liftedAffineSimplexLinearMap n v,
        (liftedAffineSimplexLinearMap n v).continuous⟩).f k c.val := by
  unfold singularSimplexChainPush
  rw [singularSimplexEvaluation_affine, integralSingularChainMap_comp]
  change (integralSingularChainMap _).f k
    ((integralSingularChainMap (singularSubspaceInclusion (liftedSimplexBody n))).f k
      (integralSingularChainRestriction k (liftedSimplexBody n) c)) = _
  rw [integralSingularChainRestriction_inclusion]



theorem integralSingularSubdivision_affine_simplex (n : ℕ) (v : Fin (n + 1) → E) :
    integralSingularSubdivision n (affineSingularChain n v) =
      affineSingularSubdivision n (affineSingularChain n v) := by
  change integralSingularSubdivision n (integralSimplexChain n (affineSingularSimplex n v)) = _
  rw [integralSingularSubdivision_simplex, singularSimplexChainPush_affine]
  change (integralSingularChainMap _).f n
    (affineSingularSubdivision n (affineSingularChain n (liftedSimplexVertex n))) = _
  rw [affineSingularSubdivision_linear n _ (convex_liftedSimplexBody n) (liftedSimplexChain_mem n),
    affineSingularChain_linear]
  have hv : liftedAffineSimplexLinearMap n v ∘ liftedSimplexVertex n = v :=
    funext (liftedAffineSimplexLinearMap_vertex n v)
  rw [hv]


theorem integralSingularSubdivision_affine (n : ℕ) (A : Set E)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    integralSingularSubdivision n c = affineSingularSubdivision n c := by
  have h : affineSingularChainsIn n A ≤
      LinearMap.ker (integralSingularSubdivision n - affineSingularSubdivision n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, _, rfl⟩
    exact sub_eq_zero.mpr (integralSingularSubdivision_affine_simplex n v)
  exact sub_eq_zero.mp (h hc)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SingularSubdivisionIteration
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type v}


def integralSingularSubdivisionIterate (n k : ℕ) :
    (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X n :=
  (integralSingularSubdivision n) ^ k


theorem integralSingularSubdivisionIterate_succ (n k : ℕ) (c : (integralSingularChains X).X n) :
    integralSingularSubdivisionIterate n (k + 1) c =
      integralSingularSubdivision n (integralSingularSubdivisionIterate n k c) := by
  unfold integralSingularSubdivisionIterate
  rw [pow_succ']
  rfl


theorem integralSingularSubdivisionIterate_map (n k : ℕ) (f : C(X, Y))
    (c : (integralSingularChains X).X n) :
    integralSingularSubdivisionIterate n k ((integralSingularChainMap f).f n c) =
      (integralSingularChainMap f).f n (integralSingularSubdivisionIterate n k c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [integralSingularSubdivisionIterate_succ, ih, integralSingularSubdivision_map,
      integralSingularSubdivisionIterate_succ]


theorem integralSingularSubdivisionIterate_boundary (n k : ℕ)
    (c : (integralSingularChains X).X (n + 1)) :
    (integralSingularChains X).d (n + 1) n (integralSingularSubdivisionIterate (n + 1) k c) =
      integralSingularSubdivisionIterate n k ((integralSingularChains X).d (n + 1) n c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [integralSingularSubdivisionIterate_succ]
    have h := LinearMap.congr_fun (integralSingularSubdivision_boundary n)
      (integralSingularSubdivisionIterate (n + 1) k c)
    change (integralSingularChains X).d (n + 1) n
      (integralSingularSubdivision (n + 1) (integralSingularSubdivisionIterate (n + 1) k c)) =
        integralSingularSubdivision n ((integralSingularChains X).d (n + 1) n
          (integralSingularSubdivisionIterate (n + 1) k c)) at h
    rw [h, ih, integralSingularSubdivisionIterate_succ]


theorem integralSingularSubdivisionIterate_mem (n k : ℕ) (A : Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularChainsIn n A) :
    integralSingularSubdivisionIterate n k c ∈ integralSingularChainsIn n A := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [integralSingularSubdivisionIterate_succ]
    exact integralSingularSubdivision_mem n A ih


theorem integralSingularSubdivisionIterate_small (n k : ℕ) (U : ι → Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularSmallChains n U) :
    integralSingularSubdivisionIterate n k c ∈ integralSingularSmallChains n U := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [integralSingularSubdivisionIterate_succ]
    exact integralSingularSubdivision_small n U ih



theorem integralSingularSubdivisionIterate_affine {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n k : ℕ) {A : Set E} (hA : Convex ℝ A)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularChainsIn n A) :
    integralSingularSubdivisionIterate n k c = affineSubdivisionIterate n k c := by
  obtain ⟨δ, _, hcδ⟩ := affineSingularChainsIn_exists_mesh n A hc
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [integralSingularSubdivisionIterate_succ, ih, affineSubdivisionIterate_succ]
    exact integralSingularSubdivision_affine n A
      (affineSingularMesh_le n A _ (affineSubdivisionIterate_mesh n k hA δ hcδ))

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SubdivisionIterationHomotopy
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}



def integralSingularSubdivisionIterateHomotopy (n k : ℕ) :
    (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X (n + 1) :=
  match k with
  | 0 => 0
  | k + 1 => integralSingularSubdivisionIterateHomotopy n k +
      (integralSingularSubdivisionHomotopy n).comp (integralSingularSubdivisionIterate n k)


theorem integralSingularSubdivisionIterateHomotopy_boundary (n k : ℕ)
    (c : (integralSingularChains X).X (n + 1)) :
    (integralSingularChains X).d (n + 2) (n + 1)
      (integralSingularSubdivisionIterateHomotopy (n + 1) k c) =
        c - integralSingularSubdivisionIterate (n + 1) k c -
          integralSingularSubdivisionIterateHomotopy n k ((integralSingularChains X).d (n + 1) n c) := by
  induction k with
  | zero =>
    change (integralSingularChains X).d (n + 2) (n + 1) 0 = c - c - 0
    simp only [map_zero, sub_self]
  | succ k ih =>
    simp only [integralSingularSubdivisionIterateHomotopy, LinearMap.add_apply, LinearMap.comp_apply,
      map_add] at ih ⊢
    rw [ih]
    have h := LinearMap.congr_fun (integralSingularSubdivisionHomotopy_boundary n)
      (integralSingularSubdivisionIterate (n + 1) k c)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at h
    rw [h, integralSingularSubdivisionIterate_boundary, integralSingularSubdivisionIterate_succ]
    abel



theorem integralSingularSubdivisionIterateHomotopy_cycle (n k : ℕ)
    (c : (integralSingularChains X).X (n + 1)) (hc : (integralSingularChains X).d (n + 1) n c = 0) :
    (integralSingularChains X).d (n + 2) (n + 1)
      (integralSingularSubdivisionIterateHomotopy (n + 1) k c) =
        c - integralSingularSubdivisionIterate (n + 1) k c := by
  rw [integralSingularSubdivisionIterateHomotopy_boundary, hc, map_zero, sub_zero]


theorem integralSingularSubdivisionIterateHomotopy_mem (n k : ℕ) (A : Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularChainsIn n A) :
    integralSingularSubdivisionIterateHomotopy n k c ∈ integralSingularChainsIn (n + 1) A := by
  induction k with
  | zero => exact Submodule.zero_mem _
  | succ k ih =>
    exact Submodule.add_mem _ ih (integralSingularSubdivisionHomotopy_mem n A
      (integralSingularSubdivisionIterate_mem n k A hc))



theorem integralSingularSubdivisionIterateHomotopy_small (n k : ℕ) (U : ι → Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularSmallChains n U) :
    integralSingularSubdivisionIterateHomotopy n k c ∈ integralSingularSmallChains (n + 1) U := by
  induction k with
  | zero => exact Submodule.zero_mem _
  | succ k ih =>
    exact Submodule.add_mem _ ih (integralSingularSubdivisionHomotopy_small n U
      (integralSingularSubdivisionIterate_small n k U hc))

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.FineAffineImages
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] {ι : Type v}


theorem integralSingularChainRestriction_simplex (n : ℕ) (A : Set X)
    (σ : integralSingularSimplex n X) (hσ : range (integralSingularSimplexEquiv n X σ) ⊆ A) :
    integralSingularChainRestriction n A
      ⟨integralSimplexChain n σ, Submodule.subset_span ⟨σ, hσ, rfl⟩⟩ =
        integralSimplexChain n (integralSingularSimplexRestriction n A σ hσ) := by
  apply integralSingularChainInclusion_injective n A
  rw [integralSingularChainRestriction_inclusion, integralSimplexChain_map,
    integralSingularSimplexRestriction_inclusion]



theorem affineSimplexMap_dist_vertex_zero (n : ℕ) (v : Fin (n + 1) → E)
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    dist (affineSimplexMap v t) (v 0) ≤ Metric.diam (range v) := by
  have hb : Bornology.IsBounded (convexHull ℝ (range v)) :=
    isBounded_convexHull.mpr (Set.finite_range v).isBounded
  simpa only [convexHull_diam] using Metric.dist_le_diam_of_mem hb
    (affineSimplexMap_mem_convexHull v t) (subset_convexHull ℝ (range v) ⟨0, rfl⟩)




theorem fineAffineChain_image_small (n : ℕ) {A : Set E} (hA : Convex ℝ A)
    (f : C(A, X)) (U : ι → Set X) {δ ε : ℝ} (hεδ : ε < δ)
    (hδ : ∀ a : A, ∃ i, ∀ b : A, dist b a < δ → f b ∈ U i)
    {c : (integralSingularChains E).X n} (hc : c ∈ affineSingularMesh n A ε)
    (hcarrier : c ∈ integralSingularChainsIn n A) :
    (integralSingularChainMap f).f n
      (integralSingularChainRestriction n A ⟨c, hcarrier⟩) ∈ integralSingularSmallChains n U := by
  let F : integralSingularChainsIn n A →ₗ[ℤ] (integralSingularChains X).X n :=
    ((integralSingularChainMap f).f n).hom.comp (integralSingularChainRestriction n A)
  change F ⟨c, hcarrier⟩ ∈ integralSingularSmallChains n U
  let Q := (Submodule.comap F (integralSingularSmallChains n U)).map
    (integralSingularChainsIn n A).subtype
  have h : affineSingularMesh n A ε ≤ Q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, hdiam, rfl⟩
    obtain ⟨i, hi⟩ := hδ ⟨v 0, hv 0⟩
    have hσ : range (integralSingularSimplexEquiv n E (affineSingularSimplex n v)) ⊆ A := by
      rintro _ ⟨t, rfl⟩
      change affineSimplexMap v t ∈ A
      exact (convexHull_min (by rintro _ ⟨j, rfl⟩; exact hv j) hA)
        (affineSimplexMap_mem_convexHull v t)
    have hvcarrier := affineSingularChainsIn_le n hA (affineSingularChain_mem n A v hv)
    refine ⟨⟨affineSingularChain n v, hvcarrier⟩, ?_, rfl⟩
    change (integralSingularChainMap f).f n
      (integralSingularChainRestriction n A ⟨integralSimplexChain n (affineSingularSimplex n v), hvcarrier⟩) ∈ integralSingularSmallChains n U
    rw [integralSingularChainRestriction_simplex n A _ hσ, integralSimplexChain_map]
    apply Submodule.mem_iSup_of_mem i
    apply Submodule.subset_span
    refine ⟨_, ?_, rfl⟩
    rintro _ ⟨t, rfl⟩
    rw [integralSingularSimplexMap_apply]
    apply hi
    change dist (affineSimplexMap v t) (v 0) < δ
    exact ((affineSimplexMap_dist_vertex_zero n v t).trans hdiam).trans_lt hεδ
  obtain ⟨b, hb, he⟩ := h hc
  have he' : b = ⟨c, hcarrier⟩ := Subtype.ext he
  rw [← he']
  exact hb

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.UniversalSubdivisionIteration
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]


theorem integralSingularSubdivisionIterate_restriction (n k : ℕ) (A : Set X)
    (c : integralSingularChainsIn n A) :
    integralSingularChainRestriction n A
      ⟨integralSingularSubdivisionIterate n k c.val, integralSingularSubdivisionIterate_mem n k A c.property⟩ =
        integralSingularSubdivisionIterate n k (integralSingularChainRestriction n A c) := by
  apply integralSingularChainInclusion_injective n A
  rw [integralSingularChainRestriction_inclusion, ← integralSingularSubdivisionIterate_map,
    integralSingularChainRestriction_inclusion]


theorem singularSimplexChainPush_iterate (n m k : ℕ) (σ : integralSingularSimplex n X)
    (c : integralSingularChainsIn m (liftedSimplexBody.{u} n)) :
    singularSimplexChainPush n m σ
      ⟨integralSingularSubdivisionIterate m k c.val,
        integralSingularSubdivisionIterate_mem m k _ c.property⟩ =
          integralSingularSubdivisionIterate m k (singularSimplexChainPush n m σ c) := by
  unfold singularSimplexChainPush
  rw [LinearMap.comp_apply, integralSingularSubdivisionIterate_restriction,
    ← integralSingularSubdivisionIterate_map]
  rfl



theorem integralSingularSubdivisionIterate_simplex (n k : ℕ) (σ : integralSingularSimplex n X) :
    integralSingularSubdivisionIterate n k (integralSimplexChain n σ) =
      singularSimplexChainPush n n σ
        ⟨affineSubdivisionIterate n k (affineSingularChain n (liftedSimplexVertex n)),
          affineSingularChainsIn_le n (convex_liftedSimplexBody n)
            (affineSingularMesh_le n _ _ (affineSubdivisionIterate_mesh n k (convex_liftedSimplexBody n)
              (Metric.diam (range (liftedSimplexVertex n)))
              (affineSingularMesh_generator n _ _ _ (liftedSimplexVertex_mem n) le_rfl)))⟩ := by
  have h := singularSimplexChainPush_iterate n n k σ
    ⟨affineSingularChain n (liftedSimplexVertex n),
      affineSingularChainsIn_le n (convex_liftedSimplexBody n) (liftedSimplexChain_mem n)⟩
  rw [singularSimplexChainPush_identity] at h
  rw [← h]
  congr 1
  apply Subtype.ext
  exact integralSingularSubdivisionIterate_affine n k (convex_liftedSimplexBody n) (liftedSimplexChain_mem n)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SubdivisionSmallness
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}



theorem exists_integralSingularSubdivisionIterate_simplex_small (n : ℕ) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (σ : integralSingularSimplex n X) :
    ∃ k : ℕ, integralSingularSubdivisionIterate n k (integralSimplexChain n σ) ∈
      integralSingularSmallChains n U := by
  let : CompactSpace (liftedSimplexBody.{u} n) := (liftedSimplexHomeomorph.{u} n).compactSpace
  let f := singularSimplexEvaluation n σ
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (s := (univ : Set (liftedSimplexBody.{u} n)))
    (c := fun i => f ⁻¹' U i) isCompact_univ (fun i => (hU i).preimage f.continuous)
    (by intro x _; exact mem_iUnion.mpr (hcover (f x)))
  obtain ⟨k, hk⟩ := exists_affineSubdivisionIterate_fine n (convex_liftedSimplexBody n)
    (liftedSimplexChain_mem n) (half_pos hδ)
  refine ⟨k, ?_⟩
  rw [integralSingularSubdivisionIterate_simplex]
  exact fineAffineChain_image_small n (convex_liftedSimplexBody n) f U (half_lt_self hδ)
    (fun a => by
      obtain ⟨i, hi⟩ := hball a (mem_univ a)
      exact ⟨i, fun b hb => hi hb⟩) hk _



theorem integralSingularSubdivisionIterate_add (n k l : ℕ) (c : (integralSingularChains X).X n) :
    integralSingularSubdivisionIterate n (k + l) c =
      integralSingularSubdivisionIterate n l (integralSingularSubdivisionIterate n k c) := by
  unfold integralSingularSubdivisionIterate
  rw [Nat.add_comm k l, pow_add]
  rfl



theorem integralSingularSubdivisionIterate_small_of_le (n k l : ℕ) (U : ι → Set X)
    (hkl : k ≤ l) {c : (integralSingularChains X).X n}
    (hc : integralSingularSubdivisionIterate n k c ∈ integralSingularSmallChains n U) :
    integralSingularSubdivisionIterate n l c ∈ integralSingularSmallChains n U := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [integralSingularSubdivisionIterate_add]
  exact integralSingularSubdivisionIterate_small n m U hc




theorem exists_integralSingularSubdivisionIterate_small (n : ℕ) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : (integralSingularChains X).X n) :
    ∃ N : ℕ, ∀ k ≥ N, integralSingularSubdivisionIterate n k c ∈ integralSingularSmallChains n U := by
  have hc : c ∈ Submodule.span ℤ (range (integralSingularChainBasis n X)) := by
    rw [(integralSingularChainBasis n X).span_eq]
    exact Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨σ, rfl⟩ := hc
    rw [integralSingularChainBasis_apply]
    obtain ⟨N, hN⟩ := exists_integralSingularSubdivisionIterate_simplex_small n U hU hcover σ
    exact ⟨N, fun k hk => integralSingularSubdivisionIterate_small_of_le n N k U hk hN⟩
  | zero =>
    refine ⟨0, fun k _ => ?_⟩
    rw [map_zero]
    exact Submodule.zero_mem _
  | add c d _ _ hc hd =>
    obtain ⟨N, hN⟩ := hc
    obtain ⟨M, hM⟩ := hd
    refine ⟨max N M, fun k hk => ?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (hN k ((le_max_left N M).trans hk))
      (hM k ((le_max_right N M).trans hk))
  | smul a c _ hc =>
    obtain ⟨N, hN⟩ := hc
    refine ⟨N, fun k hk => ?_⟩
    rw [(integralSingularSubdivisionIterate n k).map_smul]
    exact Submodule.smul_mem _ a (hN k hk)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SmallComplex
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}


instance integralSingularSmallChainsModule (n : ℕ) (U : ι → Set X) :
    Module ℤ (integralSingularSmallChains n U) := (integralSingularSmallChains n U).module


def integralSingularSmallBoundary (i j : ℕ) (U : ι → Set X) :
    integralSingularSmallChains i U →ₗ[ℤ] integralSingularSmallChains j U :=
  ((integralSingularChains X).d i j).hom.restrict
    (fun _ hc => integralSingularSmallChains_d i j U hc)


def integralSingularSmallComplex (U : ι → Set X) : ChainComplex (ModuleCat.{u} ℤ) ℕ where
  X n := ModuleCat.of ℤ (integralSingularSmallChains n U)
  d i j := ModuleCat.ofHom (integralSingularSmallBoundary i j U)
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change (integralSingularChains X).d i j c.val = 0
    rw [(integralSingularChains X).shape i j h]
    rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change (integralSingularChains X).d j k ((integralSingularChains X).d i j c.val) = 0
    exact congrArg (fun f : (integralSingularChains X).X i ⟶
      (integralSingularChains X).X k => f c.val) ((integralSingularChains X).d_comp_d i j k)


def integralSingularSmallInclusion (U : ι → Set X) :
    integralSingularSmallComplex U ⟶ integralSingularChains X where
  f n := ModuleCat.ofHom (integralSingularSmallChains n U).subtype
  comm' _ _ _ := rfl


instance integralSingularSmallInclusion_mono (U : ι → Set X) :
    Mono (integralSingularSmallInclusion U) :=
  HomologicalComplex.mono_of_mono_f _ (fun _n =>
    (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SmallCycles
section



noncomputable section

open CategoryTheory AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}



theorem exists_small_cycle_representative (n : ℕ) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : (integralSingularChains X).X (n + 1)) (hc : (integralSingularChains X).d (n + 1) n c = 0) :
    ∃ s : (integralSingularChains X).X (n + 1), s ∈ integralSingularSmallChains (n + 1) U ∧
      (integralSingularChains X).d (n + 1) n s = 0 ∧
        ∃ b : (integralSingularChains X).X (n + 2), (integralSingularChains X).d (n + 2) (n + 1) b = c - s := by
  obtain ⟨k, hk⟩ := exists_integralSingularSubdivisionIterate_small (n + 1) U hU hcover c
  refine ⟨integralSingularSubdivisionIterate (n + 1) k c, hk k le_rfl, ?_,
    integralSingularSubdivisionIterateHomotopy (n + 1) k c,
    integralSingularSubdivisionIterateHomotopy_cycle n k c hc⟩
  rw [integralSingularSubdivisionIterate_boundary, hc, map_zero]



theorem exists_small_boundary_of_boundary (n : ℕ) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : (integralSingularChains X).X (n + 1)) (hsmall : c ∈ integralSingularSmallChains (n + 1) U)
    (hc : (integralSingularChains X).d (n + 1) n c = 0)
    (b : (integralSingularChains X).X (n + 2)) (hb : (integralSingularChains X).d (n + 2) (n + 1) b = c) :
    ∃ a : (integralSingularChains X).X (n + 2), a ∈ integralSingularSmallChains (n + 2) U ∧
      (integralSingularChains X).d (n + 2) (n + 1) a = c := by
  obtain ⟨k, hk⟩ := exists_integralSingularSubdivisionIterate_small (n + 2) U hU hcover b
  refine ⟨integralSingularSubdivisionIterate (n + 2) k b +
    integralSingularSubdivisionIterateHomotopy (n + 1) k c,
    Submodule.add_mem _ (hk k le_rfl) (integralSingularSubdivisionIterateHomotopy_small (n + 1) k U hsmall), ?_⟩
  rw [map_add, integralSingularSubdivisionIterate_boundary, hb,
    integralSingularSubdivisionIterateHomotopy_cycle n k c hc]
  abel


theorem integralSingularSubdivisionIterate_zero (k : ℕ) :
    integralSingularSubdivisionIterate (X := X) 0 k = LinearMap.id := by
  unfold integralSingularSubdivisionIterate
  rw [integralSingularSubdivision_zero]
  exact one_pow k


theorem integralSingularSmallChains_zero_all (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : (integralSingularChains X).X 0) : c ∈ integralSingularSmallChains 0 U := by
  obtain ⟨k, hk⟩ := exists_integralSingularSubdivisionIterate_small 0 U hU hcover c
  have h := hk k le_rfl
  rwa [integralSingularSubdivisionIterate_zero, LinearMap.id_apply] at h



theorem exists_small_zero_boundary_of_boundary (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : (integralSingularChains X).X 0)
    (b : (integralSingularChains X).X 1) (hb : (integralSingularChains X).d 1 0 b = c) :
    ∃ a : (integralSingularChains X).X 1, a ∈ integralSingularSmallChains 1 U ∧
      (integralSingularChains X).d 1 0 a = c := by
  obtain ⟨k, hk⟩ := exists_integralSingularSubdivisionIterate_small 1 U hU hcover b
  refine ⟨integralSingularSubdivisionIterate 1 k b, hk k le_rfl, ?_⟩
  rw [integralSingularSubdivisionIterate_boundary 0, hb, integralSingularSubdivisionIterate_zero,
    LinearMap.id_apply]

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyCriterion
section



noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace DifferentialGeometry.Topology

variable {R : Type u} [Ring R] {S T : ShortComplex (ModuleCat.{v} R)}



theorem isIso_moduleHomologyMap_of_cycles (φ : S ⟶ T)
    (hinj : ∀ c : LinearMap.ker S.g.hom, ∀ b : T.X₁, T.f b = φ.τ₂ c.val →
      ∃ a : S.X₁, S.f a = c.val)
    (hsurj : ∀ d : LinearMap.ker T.g.hom, ∃ c : LinearMap.ker S.g.hom,
      ∃ b : T.X₁, T.f b = d.val - φ.τ₂ c.val) :
    IsIso (ShortComplex.homologyMap φ) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply (injective_iff_map_eq_zero (ShortComplex.homologyMap φ).hom).mpr
    intro a ha
    obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective S a
    change ShortComplex.homologyMap φ (moduleHomologyClass S c) = 0 at ha
    rw [moduleHomologyClass_map, moduleHomologyClass_eq_zero_iff] at ha
    obtain ⟨b, hb⟩ := ha
    exact (moduleHomologyClass_eq_zero_iff S c).mpr (hinj c b hb)
  · intro a
    obtain ⟨d, rfl⟩ := moduleHomologyClass_surjective T a
    obtain ⟨c, b, hb⟩ := hsurj d
    refine ⟨moduleHomologyClass S c, ?_⟩
    rw [moduleHomologyClass_map]
    exact ((moduleHomologyClass_eq_iff T d (moduleCycleMap φ c)).mpr ⟨b, hb⟩).symm

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SmallHomology
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}



theorem integralSingularSmallInclusion_quasiIsoAt_succ (n : ℕ) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    QuasiIsoAt (integralSingularSmallInclusion U) (n + 1) := by
  rw [quasiIsoAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.quasiIso_iff]
  apply isIso_moduleHomologyMap_of_cycles
  · intro c b hb
    change (integralSingularChains X).d (n + 2) (n + 1) b = c.val.val at hb
    have hc : (integralSingularChains X).d (n + 1) n c.val.val = 0 :=
      congrArg Subtype.val c.property
    obtain ⟨a, ha, hab⟩ := exists_small_boundary_of_boundary n U hU hcover c.val.val c.val.property hc b hb
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  · intro d
    obtain ⟨s, hs, hcycle, b, hb⟩ := exists_small_cycle_representative n U hU hcover d.val d.property
    exact ⟨⟨⟨s, hs⟩, Subtype.ext hcycle⟩, b, hb⟩


theorem integralSingularSmallInclusion_quasiIsoAt_zero (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    QuasiIsoAt (integralSingularSmallInclusion U) 0 := by
  rw [quasiIsoAt_iff' _ 1 0 0 (by simp) (by simp),
    ShortComplex.quasiIso_iff]
  apply isIso_moduleHomologyMap_of_cycles
  · intro c b hb
    change (integralSingularChains X).d 1 0 b = c.val.val at hb
    obtain ⟨a, ha, hab⟩ := exists_small_zero_boundary_of_boundary U hU hcover c.val.val b hb
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  · intro d
    refine ⟨⟨⟨d.val, integralSingularSmallChains_zero_all U hU hcover d.val⟩,
      Subtype.ext d.property⟩, 0, ?_⟩
    change (integralSingularChains X).d 1 0 0 = d.val - d.val
    rw [map_zero, sub_self]
    rfl



theorem integralSingularSmallInclusion_quasiIso (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) :
    QuasiIso (integralSingularSmallInclusion U) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero => exact integralSingularSmallInclusion_quasiIsoAt_zero U hU hcover
  | succ n => exact integralSingularSmallInclusion_quasiIsoAt_succ n U hU hcover



end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SmallSubspaceInclusion
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}



theorem integralSingularChainToSmall_mem (n : ℕ) (U : ι → Set X) (i : ι)
    (c : (integralSingularChains (U i)).X n) :
    (integralSingularChainMap (singularSubspaceInclusion (U i))).f n c ∈ integralSingularSmallChains n U := by
  apply Submodule.mem_iSup_of_mem i
  rw [integralSingularChainsIn_eq_range]
  exact ⟨c, rfl⟩


def integralSingularChainToSmall (U : ι → Set X) (i : ι) :
    integralSingularChains (U i) ⟶ integralSingularSmallComplex U where
  f n := ModuleCat.ofHom (((integralSingularChainMap (singularSubspaceInclusion (U i))).f n).hom.codRestrict
    (integralSingularSmallChains n U) (integralSingularChainToSmall_mem n U i))
  comm' j k _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun f : (integralSingularChains (U i)).X j ⟶ (integralSingularChains X).X k => f c)
      ((integralSingularChainMap (singularSubspaceInclusion (U i))).comm j k)


theorem integralSingularChainToSmall_inclusion (U : ι → Set X) (i : ι) :
    CategoryTheory.CategoryStruct.comp (integralSingularChainToSmall U i) (integralSingularSmallInclusion U) =
      integralSingularChainMap (singularSubspaceInclusion (U i)) := rfl


instance integralSingularChainToSmall_mono (U : ι → Set X) (i : ι) :
    Mono (integralSingularChainToSmall U i) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply integralSingularChainInclusion_injective n (U i)
  exact congrArg Subtype.val h

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SmallRelative
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u v

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] {ι : Type v}



def integralSmallRelativeChains (U : ι → Set X) (i : ι) : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  cokernel (integralSingularChainToSmall U i)


def integralSmallRelativeSequence (U : ι → Set X) (i : ι) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (integralSingularChainToSmall U i) (cokernel.π _) (cokernel.condition _)


theorem integralSmallRelativeSequence_shortExact (U : ι → Set X) (i : ι) :
    (integralSmallRelativeSequence U i).ShortExact where
  exact := (integralSmallRelativeSequence U i).exact_of_g_is_cokernel (cokernelIsCokernel _)
  mono_f := integralSingularChainToSmall_mono U i
  epi_g := inferInstanceAs (Epi (cokernel.π (integralSingularChainToSmall U i)))



def integralSmallRelativeComparison (U : ι → Set X) (i : ι) :
    integralSmallRelativeChains U i ⟶ integralRelativeChains (U i) :=
  cokernel.map _ _ (𝟙 _) (integralSingularSmallInclusion U)
    (by rw [integralSingularChainToSmall_inclusion, Category.id_comp])


def integralSmallRelativeSequenceComparison (U : ι → Set X) (i : ι) :
    integralSmallRelativeSequence U i ⟶ integralRelativeChainSequence (U i) where
  τ₁ := 𝟙 _
  τ₂ := integralSingularSmallInclusion U
  τ₃ := integralSmallRelativeComparison U i
  comm₁₂ := by
    change CategoryTheory.CategoryStruct.comp (𝟙 _) (integralSingularChainMap (singularSubspaceInclusion (U i))) =
      CategoryTheory.CategoryStruct.comp (integralSingularChainToSmall U i) (integralSingularSmallInclusion U)
    rw [Category.id_comp, integralSingularChainToSmall_inclusion]
  comm₂₃ := (cokernel.π_desc _ _ _).symm



theorem integralSmallRelativeComparison_quasiIso (U : ι → Set X) (i : ι)
    (hU : ∀ j, IsOpen (U j)) (hcover : ∀ x, ∃ j, x ∈ U j) :
    QuasiIso (integralSmallRelativeComparison U i) := by
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃
    (integralSmallRelativeSequenceComparison U i)
    (integralSmallRelativeSequence_shortExact U i)
    (integralRelativeChainSequence_shortExact (U i))
    (inferInstanceAs (QuasiIso (𝟙 (integralSingularChains (U i)))))
    (integralSingularSmallInclusion_quasiIso U hU hcover)



end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SubspaceCarriers
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]


def subspaceIntersection (A B : Set X) : Set B := {b | b.val ∈ A}



theorem integralSingularChainsIn_subspace_iff (n : ℕ) (A B : Set X)
    (c : (integralSingularChains B).X n) :
    c ∈ integralSingularChainsIn n (subspaceIntersection A B) ↔
      (integralSingularChainMap (singularSubspaceInclusion B)).f n c ∈ integralSingularChainsIn n A := by
  constructor
  · intro hc
    exact integralSingularChainsIn_map n (singularSubspaceInclusion B) (fun _ h => h) hc
  · intro hc
    have hB : (integralSingularChainMap (singularSubspaceInclusion B)).f n c ∈
        integralSingularChainsIn n B := by
      rw [integralSingularChainsIn_eq_range]
      exact ⟨c, rfl⟩
    have hAB : (integralSingularChainMap (singularSubspaceInclusion B)).f n c ∈
        integralSingularChainsIn n (A ∩ B) := by
      rw [integralSingularChainsIn_inter]
      exact ⟨hc, hB⟩
    let b := integralSingularChainRestriction n (A ∩ B)
      ⟨(integralSingularChainMap (singularSubspaceInclusion B)).f n c, hAB⟩
    let f : C(↥(A ∩ B), subspaceIntersection A B) :=
      ⟨fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    rw [integralSingularChainsIn_eq_range]
    refine ⟨(integralSingularChainMap f).f n b, ?_⟩
    apply integralSingularChainInclusion_injective n B
    have he : CategoryTheory.CategoryStruct.comp (integralSingularChainMap f)
        (CategoryTheory.CategoryStruct.comp (integralSingularChainMap (singularSubspaceInclusion (subspaceIntersection A B)))
          (integralSingularChainMap (singularSubspaceInclusion B))) =
            integralSingularChainMap (singularSubspaceInclusion (A ∩ B)) := by
      rw [← integralSingularChainMap_comp, ← integralSingularChainMap_comp]
      rfl
    have h := congrArg (fun k : integralSingularChains ↥(A ∩ B) ⟶ integralSingularChains X => k.f n b) he
    exact h.trans (integralSingularChainRestriction_inclusion n (A ∩ B) _)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.TwoSetSmallChains
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]


abbrev twoSetCover (A B : Set X) : Bool → Set X := fun b => if b then B else A


theorem integralSingularTwoSetSmallChains_eq (n : ℕ) (A B : Set X) :
    integralSingularSmallChains n (twoSetCover A B) =
      integralSingularChainsIn n A ⊔ integralSingularChainsIn n B := by
  simp [integralSingularSmallChains, twoSetCover, iSup_bool_eq, sup_comm]



theorem integralSingularTwoSetSmallChains_decompose (n : ℕ) (A B : Set X)
    (c : integralSingularSmallChains n (twoSetCover A B)) :
    ∃ a : (integralSingularChains A).X n, ∃ b : (integralSingularChains B).X n,
      (integralSingularChainMap (singularSubspaceInclusion A)).f n a +
        (integralSingularChainMap (singularSubspaceInclusion B)).f n b = c.val := by
  have hc := (integralSingularTwoSetSmallChains_eq n A B).le c.property
  rw [Submodule.mem_sup] at hc
  obtain ⟨a, ha, b, hb, hab⟩ := hc
  rw [integralSingularChainsIn_eq_range] at ha hb
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  exact ⟨a', b', hab⟩


theorem subspaceIntersection_mapsTo (A B : Set X) :
    MapsTo (singularSubspaceInclusion B) (subspaceIntersection A B) A := fun _ h => h


theorem integralSingularTwoSetSmall_square (A B : Set X) :
    CategoryTheory.CategoryStruct.comp (integralSingularChainMap (singularSubspaceInclusion (subspaceIntersection A B)))
      (integralSingularChainToSmall (twoSetCover A B) true) =
        CategoryTheory.CategoryStruct.comp (integralSingularChainMap (singularPairRestriction (singularSubspaceInclusion B)
          (subspaceIntersection_mapsTo A B))) (integralSingularChainToSmall (twoSetCover A B) false) := by
  apply (cancel_mono (integralSingularSmallInclusion (twoSetCover A B))).mp
  exact integralSingularChainMap_pair_square (singularSubspaceInclusion B) (subspaceIntersection_mapsTo A B)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ExcisionQuotient
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]



def integralExcisionSmallMap (A B : Set X) :
    integralRelativeChains (subspaceIntersection A B) ⟶ integralSmallRelativeChains (twoSetCover A B) false :=
  cokernel.map _ _
    (integralSingularChainMap (singularPairRestriction (singularSubspaceInclusion B)
      (subspaceIntersection_mapsTo A B)))
    (integralSingularChainToSmall (twoSetCover A B) true)
    (integralSingularTwoSetSmall_square A B)




instance integralExcisionSmallMap_isIso (A B : Set X) :
    IsIso (integralExcisionSmallMap A B) := by
  unfold integralExcisionSmallMap
  apply isIso_chainCokernelMap_of_representatives _ _
    (integralSingularChainMap (singularPairRestriction (singularSubspaceInclusion B)
      (subspaceIntersection_mapsTo A B))) _ (integralSingularTwoSetSmall_square A B)
  · intro n c b hb
    have he := congrArg Subtype.val hb
    change (integralSingularChainMap (singularSubspaceInclusion A)).f n b =
      (integralSingularChainMap (singularSubspaceInclusion B)).f n c at he
    have hcA : (integralSingularChainMap (singularSubspaceInclusion B)).f n c ∈
        integralSingularChainsIn n A := by
      rw [← he, integralSingularChainsIn_eq_range]
      exact ⟨b, rfl⟩
    have hc := (integralSingularChainsIn_subspace_iff n A B c).mpr hcA
    rw [integralSingularChainsIn_eq_range] at hc
    exact hc
  · intro n d
    obtain ⟨a, b, hab⟩ := integralSingularTwoSetSmallChains_decompose n A B d
    refine ⟨b, a, ?_⟩
    apply Subtype.ext
    change (integralSingularChainMap (singularSubspaceInclusion A)).f n a =
      d.val - (integralSingularChainMap (singularSubspaceInclusion B)).f n b
    rw [← hab]
    abel



set_option maxHeartbeats 2000000 in
theorem integralExcisionSmallMap_comparison (A B : Set X) :
    CategoryTheory.CategoryStruct.comp (integralExcisionSmallMap A B) (integralSmallRelativeComparison (twoSetCover A B) false) =
      integralRelativeChainMap (singularSubspaceInclusion B) (subspaceIntersection_mapsTo A B) := by
  apply (cancel_epi (cokernel.π (integralSingularChainMap
    (singularSubspaceInclusion (subspaceIntersection A B))))).mp
  dsimp only [integralExcisionSmallMap, integralSmallRelativeComparison,
    integralRelativeChainMap, cokernel.map]
  erw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc, cokernel.π_desc,
    ← Category.assoc, integralSingularChainToSmall_inclusion]

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.OpenExcision
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]




theorem integralRelativeChainMap_openExcision (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ) :
    QuasiIso (integralRelativeChainMap (singularSubspaceInclusion B) (subspaceIntersection_mapsTo A B)) := by
  have hU : ∀ i, IsOpen (twoSetCover A B i) := by
    intro i
    cases i with
    | false => exact hA
    | true => exact hB
  have hc : ∀ x, ∃ i, x ∈ twoSetCover A B i := by
    intro x
    have hx : x ∈ A ∪ B := hcover.symm ▸ mem_univ x
    rcases hx with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩
  let := integralSmallRelativeComparison_quasiIso (twoSetCover A B) false hU hc
  rw [← integralExcisionSmallMap_comparison]
  infer_instance



def integralRelativeOpenExcisionIso (n : ℕ) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ) :
    integralRelativeHomology n (subspaceIntersection A B) ≅ integralRelativeHomology n A := by
  letI := integralRelativeChainMap_openExcision A B hA hB hcover
  exact asIso (HomologicalComplex.homologyMap
    (integralRelativeChainMap (singularSubspaceInclusion B) (subspaceIntersection_mapsTo A B)) n)


end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ContractiblePair
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]



theorem integralAbsoluteToRelative_isIso_of_contractible (n : ℕ) (A : Set X) [ContractibleSpace A] :
    IsIso (HomologicalComplex.homologyMap (integralRelativeChainSequence A).g (n + 2)) := by
  let := integralSingularHomology_subsingleton_of_contractible (n + 2) (by omega) A
  let := integralSingularHomology_subsingleton_of_contractible (n + 1) (by omega) A
  have hz₂ := ModuleCat.isZero_of_subsingleton (integralSingularHomology (n + 2) A)
  have hz₁ := ModuleCat.isZero_of_subsingleton (integralSingularHomology (n + 1) A)
  have hm := ((integralRelativeChainSequence_shortExact A).homology_exact₂ (n + 2)).mono_g
    (hz₂.eq_of_src _ _)
  have he := ((integralRelativeChainSequence_shortExact A).homology_exact₃ (n + 2) (n + 1) (by simp)).epi_f
    (hz₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _


def integralAbsoluteToRelativeIsoOfContractible (n : ℕ) (A : Set X) [ContractibleSpace A] :
    integralSingularHomology (n + 2) X ≅ integralRelativeHomology (n + 2) A := by
  exact @asIso _ _ _ _ (HomologicalComplex.homologyMap (integralRelativeChainSequence A).g (n + 2))
    (integralAbsoluteToRelative_isIso_of_contractible n A)




def integralHomologyContractibleCoverEquiv (n : ℕ) (A B : Set X)
    [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ) :
    integralSingularHomology (n + 2) X ≃ₗ[ℤ] integralSingularHomology (n + 1) (subspaceIntersection A B) :=
  ((integralAbsoluteToRelativeIsoOfContractible n A).toLinearEquiv.trans
    (integralRelativeOpenExcisionIso (n + 2) A B hA hB hcover).symm.toLinearEquiv).trans
      (integralRelativeConnectingEquivOfContractible (n + 1) (by omega) (subspaceIntersection A B))

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ContractiblePairOne
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]



theorem integralAbsoluteToRelative_one_isIso_of_contractible [PathConnectedSpace X]
    (A : Set X) [ContractibleSpace A] :
    IsIso (HomologicalComplex.homologyMap (integralRelativeChainSequence A).g 1) := by
  let := integralSingularHomology_subsingleton_of_contractible 1 (by omega) A
  have hz := ModuleCat.isZero_of_subsingleton (integralSingularHomology 1 A)
  have hm := ((integralRelativeChainSequence_shortExact A).homology_exact₂ 1).mono_g (hz.eq_of_src _ _)
  have hi := integralSingularHomologyZeroMap_isIso (singularSubspaceInclusion A)
  have hs := (integralRelativeChainSequence_shortExact A).homology_exact₁ 1 0 (by simp)
  have hδ := hs.mono_g_iff.mp (IsIso.mono_of_iso
    (HomologicalComplex.homologyMap (integralSingularChainMap (singularSubspaceInclusion A)) 0))
  have he := ((integralRelativeChainSequence_shortExact A).homology_exact₃ 1 0 (by simp)).epi_f hδ
  exact isIso_of_mono_of_epi _


def integralAbsoluteToRelativeOneIsoOfContractible [PathConnectedSpace X]
    (A : Set X) [ContractibleSpace A] :
    integralSingularHomology 1 X ≅ integralRelativeHomology 1 A :=
  @asIso _ _ _ _ (HomologicalComplex.homologyMap (integralRelativeChainSequence A).g 1)
    (integralAbsoluteToRelative_one_isIso_of_contractible A)



theorem integralRelativeConnecting_zero_injective [ContractibleSpace X] (A : Set X) :
    Function.Injective (integralRelativeConnecting 0 A) := by
  let := integralSingularHomology_subsingleton_of_contractible 1 (by omega) X
  have hz := ModuleCat.isZero_of_subsingleton (integralSingularHomology 1 X)
  have hm := ((integralRelativeChainSequence_shortExact A).homology_exact₃ 1 0 (by simp)).mono_g
    (hz.eq_of_src _ _)
  exact (ModuleCat.mono_iff_injective _).mp hm

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ContractibleCoverOne
section



noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]


instance integralRelativeZeroKernelModule (A : Set X) :
    Module ℤ (LinearMap.ker (integralSingularHomologyMap 0 (singularSubspaceInclusion A))) :=
  (LinearMap.ker (integralSingularHomologyMap 0 (singularSubspaceInclusion A))).module



def integralRelativeConnectingZeroKernelEquiv [ContractibleSpace X] (A : Set X) :
    integralRelativeHomology 1 A ≃ₗ[ℤ]
      LinearMap.ker (integralSingularHomologyMap 0 (singularSubspaceInclusion A)) :=
  (LinearEquiv.ofInjective (integralRelativeConnecting 0 A)
    (integralRelativeConnecting_zero_injective A)).trans
      (LinearEquiv.ofEq _ _ ((LinearMap.exact_iff.mp (integralRelative_exact_subspace 0 A)).symm))




def integralHomologyOneContractibleCoverEquiv [PathConnectedSpace X] (A B : Set X)
    [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ) :
    integralSingularHomology 1 X ≃ₗ[ℤ]
      LinearMap.ker (integralSingularHomologyMap 0 (singularSubspaceInclusion (subspaceIntersection A B))) :=
  ((integralAbsoluteToRelativeOneIsoOfContractible A).toLinearEquiv.trans
    (integralRelativeOpenExcisionIso 1 A B hA hB hcover).symm.toLinearEquiv).trans
      (integralRelativeConnectingZeroKernelEquiv (subspaceIntersection A B))

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RadialHomotopy
section



noncomputable section

open CategoryTheory ContinuousMap Set Metric
open scoped Topology

universe u

namespace DifferentialGeometry.Topology




def positiveRadiusProdHomotopyEquiv (X : Type u) [TopologicalSpace X] :
    (X × Ioi (0 : ℝ)) ≃ₕ X where
  toFun := ⟨Prod.fst, continuous_fst⟩
  invFun := ⟨fun x => (x, (⟨1, by norm_num⟩ : Ioi (0 : ℝ))), by fun_prop⟩
  left_inv := by
    refine ⟨⟨⟨fun p => (p.2.1, ⟨(1 - p.1.val) • (1 : ℝ) + p.1.val • p.2.2.val, ?_⟩), ?_⟩, ?_, ?_⟩⟩
    · exact (show Convex ℝ (Ioi (0 : ℝ)) from convex_Ioi 0) (by norm_num) p.2.2.property
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel 1 _)
    · fun_prop
    · intro x
      refine Prod.ext ?_ ?_
      · rfl
      · apply Subtype.ext
        simp
    · intro x
      refine Prod.ext ?_ ?_
      · rfl
      · apply Subtype.ext
        simp
  right_inv := Homotopic.refl _

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]



def puncturedSpaceSphereHomotopyEquiv : ({0}ᶜ : Set E) ≃ₕ sphere (0 : E) 1 :=
  (homeomorphUnitSphereProd E).toHomotopyEquiv.trans
    (positiveRadiusProdHomotopyEquiv (sphere (0 : E) 1))


end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SpherePuncture
section



noncomputable section

open ContinuousMap Set Metric
open scoped Topology

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E]

section

variable [NormedSpace ℝ E]


theorem unitSphere_ne_antipode (v : sphere (0 : E) 1) : v ≠ -v := by
  intro h
  have he : (v : E) = -(v : E) := congrArg Subtype.val h
  have hz : (2 : ℝ) • (v : E) = 0 := by
    rw [two_smul]
    exact (congrArg (fun x : E => x + (v : E)) he).trans (neg_add_cancel _)
  have hv : (v : E) = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hn := norm_eq_of_mem_sphere v
  rw [hv, norm_zero] at hn
  norm_num at hn

end

variable [InnerProductSpace ℝ E]



def spherePunctureHomeomorph (v : sphere (0 : E) 1) :
    ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ (ℝ ∙ (v : E))ᗮ :=
  (stereographic (norm_eq_of_mem_sphere v)).toHomeomorphSourceTarget.trans
    (Homeomorph.Set.univ _)


theorem spherePunctureHomeomorph_apply (v : sphere (0 : E) 1)
    (x : ({v}ᶜ : Set (sphere (0 : E) 1))) :
    spherePunctureHomeomorph v x = stereographic (norm_eq_of_mem_sphere v) x.val := rfl


theorem spherePuncture_contractible (v : sphere (0 : E) 1) :
    ContractibleSpace ({v}ᶜ : Set (sphere (0 : E) 1)) :=
  (spherePunctureHomeomorph v).contractibleSpace



theorem spherePunctures_cover (v : sphere (0 : E) 1) :
    ({v}ᶜ : Set (sphere (0 : E) 1)) ∪ {-v}ᶜ = univ := by
  ext x
  simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
  by_cases h : x = v
  · exact Or.inr (h ▸ unitSphere_ne_antipode v)
  · exact Or.inl h



def sphereDoublePunctureHomeomorph (v : sphere (0 : E) 1) :
    {x : ({-v}ᶜ : Set (sphere (0 : E) 1)) | x.val ≠ v} ≃ₜ
      ({0}ᶜ : Set (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ) := by
  let p : ({-v}ᶜ : Set (sphere (0 : E) 1)) := ⟨v, unitSphere_ne_antipode v⟩
  have hp : spherePunctureHomeomorph (-v) p = 0 := stereographic_neg_apply v
  refine (spherePunctureHomeomorph (-v)).subtype (fun x => ?_)
  change (x.val ≠ v) ↔ spherePunctureHomeomorph (-v) x ≠ 0
  rw [← hp, (spherePunctureHomeomorph (-v)).injective.ne_iff]
  apply not_congr
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    exact congrArg Subtype.val h

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.OneDimensionalSphere
section



noncomputable section

open Set Metric Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]



theorem oneDimUnitSphere_eq_or_antipode (hd : finrank ℝ E = 1)
    (v x : sphere (0 : E) 1) : x = v ∨ x = -v := by
  let : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hd
  have hv : (v : E) ≠ 0 := by
    intro h
    have hn := norm_eq_of_mem_sphere v
    rw [h, norm_zero] at hn
    norm_num at hn
  have hspan : ℝ ∙ (v : E) = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_span_singleton hv).trans hd.symm)
  have hx : (x : E) ∈ ℝ ∙ (v : E) := hspan.symm ▸ Submodule.mem_top
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
  have hn : |r| = 1 := by
    have h := congrArg norm hr
    simpa [norm_smul, norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere x, Real.norm_eq_abs] using h
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hn with h | h
  · left
    apply Subtype.ext
    simpa [h] using hr.symm
  · right
    apply Subtype.ext
    simpa [h] using hr.symm


def oneDimUnitSphereEquivBool (hd : finrank ℝ E = 1) (v : sphere (0 : E) 1) :
    sphere (0 : E) 1 ≃ Bool := (Equiv.ofBijective (fun b : Bool => if b then -v else v) (by
  constructor
  · intro a b h
    cases a <;> cases b <;> simp_all [unitSphere_ne_antipode v, (unitSphere_ne_antipode v).symm]
  · intro x
    rcases oneDimUnitSphere_eq_or_antipode hd v x with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩)).symm


theorem oneDimUnitSphere_finite (hd : finrank ℝ E = 1) (v : sphere (0 : E) 1) :
    Finite (sphere (0 : E) 1) := Finite.of_equiv Bool (oneDimUnitSphereEquivBool hd v).symm

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.TotallyDisconnectedZero
section



noncomputable section

open CategoryTheory ContinuousMap Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] [TotallyDisconnectedSpace X]


theorem path_endpoints_eq_of_totallyDisconnected {x y : X} (p : Path x y) : x = y := by
  have hs := (isPreconnected_range p.continuous).subsingleton
  exact hs ⟨0, p.source⟩ ⟨1, p.target⟩



theorem integralBoundary_one_eq_zero_of_totallyDisconnected :
    ((integralSingularChains X).d 1 0).hom = 0 := by
  apply (integralSingularChainBasis 1 X).ext
  intro σ
  rw [integralSingularChainBasis_apply, ← integralPathChain_simplexPath,
    integralPathChain_boundary]
  change _ - _ = 0
  rw [path_endpoints_eq_of_totallyDisconnected (integralSimplexPath σ)]
  exact sub_self _



theorem integralZeroChainClass_bijective_of_totallyDisconnected :
    Function.Bijective (integralZeroChainClass (X := X)) := by
  refine ⟨?_, integralZeroChainClass_surjective⟩
  intro c d h
  obtain ⟨b, hb⟩ := (integralZeroChainClass_eq_iff c d).mp h
  have hz : (integralSingularChains X).d 1 0 b = 0 :=
    LinearMap.congr_fun integralBoundary_one_eq_zero_of_totallyDisconnected b
  exact sub_eq_zero.mp (hb.symm.trans hz)



def integralTotallyDisconnectedZeroEquiv :
    integralSingularHomology 0 X ≃ₗ[ℤ] (X →₀ ℤ) :=
  (LinearEquiv.ofBijective integralZeroChainClass
    integralZeroChainClass_bijective_of_totallyDisconnected).symm.trans
      ((integralSingularChainRepr 0 X).trans (Finsupp.domLCongr TopCat.toSSetObj₀Equiv'))



theorem integralTotallyDisconnectedZeroEquiv_vertex (x : X) :
    integralTotallyDisconnectedZeroEquiv (integralZeroChainClass (integralVertexChain x)) =
      Finsupp.single x 1 := by
  change Finsupp.domLCongr (R := ℤ) (M := ℤ) TopCat.toSSetObj₀Equiv' (integralSingularChainRepr 0 X
    ((LinearEquiv.ofBijective integralZeroChainClass
      integralZeroChainClass_bijective_of_totallyDisconnected).symm
        (integralZeroChainClass (integralVertexChain x)))) = _
  have hi : (LinearEquiv.ofBijective integralZeroChainClass
      integralZeroChainClass_bijective_of_totallyDisconnected).symm
        (integralZeroChainClass (integralVertexChain x)) = integralVertexChain x :=
    (LinearEquiv.ofBijective integralZeroChainClass
      integralZeroChainClass_bijective_of_totallyDisconnected).symm_apply_apply _
  rw [hi]
  unfold integralVertexChain
  rw [integralSingularChainRepr_simplex]
  simp

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ZeroAugmentation
section



noncomputable section

open CategoryTheory ContinuousMap

universe u

namespace DifferentialGeometry.Topology


def integralPointZeroEquiv :
    integralSingularHomology 0 PUnit.{u + 1} ≃ₗ[ℤ] ℤ :=
  integralTotallyDisconnectedZeroEquiv.trans (Finsupp.uniqueLinearEquiv ℤ ℤ PUnit.unit)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]


def integralZeroAugmentation : integralSingularHomology 0 X →ₗ[ℤ] ℤ :=
  integralPointZeroEquiv.toLinearMap.comp
    (integralSingularHomologyMap 0 (ContinuousMap.const X PUnit.unit))


theorem integralZeroAugmentation_vertex (x : X) :
    integralZeroAugmentation (integralZeroChainClass (integralVertexChain x)) = 1 := by
  change integralPointZeroEquiv (integralSingularHomologyMap 0 (.const X PUnit.unit)
    (integralZeroChainClass (integralVertexChain x))) = _
  rw [integralZeroChainClass_map, integralVertexChain_map]
  change Finsupp.uniqueLinearEquiv ℤ ℤ PUnit.unit
    (integralTotallyDisconnectedZeroEquiv (integralZeroChainClass
      (integralVertexChain PUnit.unit))) = _
  rw [integralTotallyDisconnectedZeroEquiv_vertex]
  simp [Finsupp.uniqueLinearEquiv]


theorem integralZeroAugmentation_natural (f : C(X, Y)) :
    integralZeroAugmentation.comp (integralSingularHomologyMap 0 f) =
      integralZeroAugmentation := by
  unfold integralZeroAugmentation
  rw [LinearMap.comp_assoc, ← integralSingularHomologyMap_comp]
  rfl



def integralConnectedZeroAugmentationEquiv [PathConnectedSpace X] :
    integralSingularHomology 0 X ≃ₗ[ℤ] ℤ :=
  (integralSingularHomologyZeroMapEquiv (ContinuousMap.const X PUnit.unit)).trans
    integralPointZeroEquiv


theorem integralConnectedZeroAugmentationEquiv_toLinearMap [PathConnectedSpace X] :
    (integralConnectedZeroAugmentationEquiv (X := X)).toLinearMap = integralZeroAugmentation := rfl

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ReducedZero
section



noncomputable section

open CategoryTheory ContinuousMap

universe u

namespace DifferentialGeometry.Topology


abbrev integralReducedHomologyZero (X : Type u) [TopologicalSpace X] :=
  LinearMap.ker (integralZeroAugmentation (X := X))

instance integralReducedHomologyZeroModule (X : Type u) [TopologicalSpace X] :
    Module ℤ (integralReducedHomologyZero X) := (integralReducedHomologyZero X).module

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

instance integralZeroMapKernelModule (f : C(X, Y)) :
    Module ℤ (LinearMap.ker (integralSingularHomologyMap 0 f)) :=
  (LinearMap.ker (integralSingularHomologyMap 0 f)).module



theorem integralZeroMap_kernel_eq_reduced [PathConnectedSpace Y] (f : C(X, Y)) :
    LinearMap.ker (integralSingularHomologyMap 0 f) = integralReducedHomologyZero X := by
  have h := (integralConnectedZeroAugmentationEquiv (X := Y)).ker_comp
    (integralSingularHomologyMap 0 f)
  rw [integralConnectedZeroAugmentationEquiv_toLinearMap, integralZeroAugmentation_natural] at h
  exact h.symm


def integralZeroMapKernelReducedEquiv [PathConnectedSpace Y] (f : C(X, Y)) :
    LinearMap.ker (integralSingularHomologyMap 0 f) ≃ₗ[ℤ] integralReducedHomologyZero X :=
  LinearEquiv.ofEq _ _ (integralZeroMap_kernel_eq_reduced f)



def integralReducedZeroHomotopyEquiv (e : X ≃ₕ Y) :
    integralReducedHomologyZero X ≃ₗ[ℤ] integralReducedHomologyZero Y := by
  let h := integralSingularHomologyHomotopyEquiv 0 e
  have he : integralReducedHomologyZero X =
      (integralReducedHomologyZero Y).comap h.toLinearMap := by
    ext a
    change integralZeroAugmentation a = 0 ↔
      integralZeroAugmentation (integralSingularHomologyMap 0 e.toFun a) = 0
    have ha := LinearMap.congr_fun (integralZeroAugmentation_natural e.toFun) a
    exact (congrArg (fun b : ℤ => b = 0) ha.symm).to_iff
  exact (LinearEquiv.ofEq _ _ he).trans (h.ofSubmodule' (integralReducedHomologyZero Y))


end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereHomologyShift
section



noncomputable section

open CategoryTheory ContinuousMap Set Metric

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]



def spherePoleIntersectionHomotopyEquiv (v : sphere (0 : E) 1) :
    subspaceIntersection ({v}ᶜ : Set (sphere (0 : E) 1)) {-v}ᶜ ≃ₕ
      sphere (0 : (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ) 1 :=
  (sphereDoublePunctureHomeomorph v).toHomotopyEquiv.trans
    (puncturedSpaceSphereHomotopyEquiv _)




def integralSphereHomologyShiftEquiv (n : ℕ) (v : sphere (0 : E) 1) :
    integralSingularHomology (n + 2) (sphere (0 : E) 1) ≃ₗ[ℤ]
      integralSingularHomology (n + 1) (sphere (0 : (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ) 1) := by
  letI := spherePuncture_contractible v
  letI := spherePuncture_contractible (-v)
  exact (integralHomologyContractibleCoverEquiv n {v}ᶜ {-v}ᶜ
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v)).trans
      (integralSingularHomologyHomotopyEquiv (n + 1) (spherePoleIntersectionHomotopyEquiv v))



def integralSphereHomologyOneKernelEquiv [PathConnectedSpace (sphere (0 : E) 1)]
    (v : sphere (0 : E) 1) :
    integralSingularHomology 1 (sphere (0 : E) 1) ≃ₗ[ℤ]
      LinearMap.ker (integralSingularHomologyMap 0
        (singularSubspaceInclusion (subspaceIntersection ({v}ᶜ : Set (sphere (0 : E) 1)) {-v}ᶜ))) := by
  letI := spherePuncture_contractible v
  letI := spherePuncture_contractible (-v)
  exact integralHomologyOneContractibleCoverEquiv {v}ᶜ {-v}ᶜ
    isOpen_compl_singleton isOpen_compl_singleton (spherePunctures_cover v)

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereHomologyOne
section



noncomputable section

open ContinuousMap Set Metric

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]



def integralSphereHomologyOneReducedEquiv [PathConnectedSpace (sphere (0 : E) 1)]
    (v : sphere (0 : E) 1) :
    integralSingularHomology 1 (sphere (0 : E) 1) ≃ₗ[ℤ]
      integralReducedHomologyZero (sphere (0 : (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ) 1) := by
  letI := spherePuncture_contractible (-v)
  exact ((integralSphereHomologyOneKernelEquiv v).trans
    (integralZeroMapKernelReducedEquiv (singularSubspaceInclusion
      (subspaceIntersection ({v}ᶜ : Set (sphere (0 : E) 1)) {-v}ᶜ)))).trans
        (integralReducedZeroHomotopyEquiv (spherePoleIntersectionHomotopyEquiv v))



theorem unitSphere_pathConnected_of_rank (h : 1 < Module.rank ℝ E) :
    PathConnectedSpace (sphere (0 : E) 1) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere h 0 (by norm_num))

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.TwoPointReducedZero
section



noncomputable section

open ContinuousMap Module

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] [TotallyDisconnectedSpace X]


def integralZeroTwoCoordinates (e : X ≃ Bool) :
    integralSingularHomology 0 X ≃ₗ[ℤ] (Bool → ℤ) :=
  integralTotallyDisconnectedZeroEquiv.trans
    ((Finsupp.domLCongr e).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ Bool))


theorem integralZeroTwoCoordinates_vertex (e : X ≃ Bool) (x : X) (b : Bool) :
    integralZeroTwoCoordinates e (integralZeroChainClass (integralVertexChain x)) b =
      if e x = b then 1 else 0 := by
  change (Finsupp.domLCongr (R := ℤ) (M := ℤ) e
    (integralTotallyDisconnectedZeroEquiv (integralZeroChainClass (integralVertexChain x)))) b = _
  rw [integralTotallyDisconnectedZeroEquiv_vertex, Finsupp.domLCongr_single]
  exact Finsupp.single_apply


theorem integralZeroAugmentation_twoCoordinates (e : X ≃ Bool)
    (a : integralSingularHomology 0 X) :
    integralZeroAugmentation a = integralZeroTwoCoordinates e a false +
      integralZeroTwoCoordinates e a true := by
  let s : (Bool → ℤ) →ₗ[ℤ] ℤ := (LinearMap.proj false : (Bool → ℤ) →ₗ[ℤ] ℤ) + (LinearMap.proj true : (Bool → ℤ) →ₗ[ℤ] ℤ)
  have h : integralZeroAugmentation.comp integralZeroChainClass =
      (s.comp (integralZeroTwoCoordinates e).toLinearMap).comp integralZeroChainClass := by
    apply (integralSingularChainBasis 0 X).ext
    intro σ
    simp only [LinearMap.comp_apply, integralSingularChainBasis_apply]
    rw [integralSimplexChain_zero_vertex, integralZeroAugmentation_vertex]
    change 1 = integralZeroTwoCoordinates e
      (integralZeroChainClass (integralVertexChain (TopCat.toSSetObj₀Equiv' σ))) false +
        integralZeroTwoCoordinates e
          (integralZeroChainClass (integralVertexChain (TopCat.toSSetObj₀Equiv' σ))) true
    rw [integralZeroTwoCoordinates_vertex, integralZeroTwoCoordinates_vertex]
    cases e (TopCat.toSSetObj₀Equiv' σ) <;> norm_num
  obtain ⟨c, rfl⟩ := integralZeroChainClass_surjective a
  exact LinearMap.congr_fun h c


def twoCoordinateSumKernelEquiv :
    LinearMap.ker ((LinearMap.proj false : (Bool → ℤ) →ₗ[ℤ] ℤ) + (LinearMap.proj true : (Bool → ℤ) →ₗ[ℤ] ℤ) : (Bool → ℤ) →ₗ[ℤ] ℤ) ≃ₗ[ℤ] ℤ where
  toFun a := a.val true
  invFun z := ⟨fun b => if b then z else -z, by change -z + z = 0; exact neg_add_cancel z⟩
  left_inv a := by
    apply Subtype.ext
    funext b
    have h : a.val false + a.val true = 0 := a.property
    cases b
    · change -a.val true = a.val false
      omega
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl



def integralTwoPointReducedZeroEquiv (e : X ≃ Bool) :
    integralReducedHomologyZero X ≃ₗ[ℤ] ℤ := by
  let s : (Bool → ℤ) →ₗ[ℤ] ℤ := (LinearMap.proj false : (Bool → ℤ) →ₗ[ℤ] ℤ) + (LinearMap.proj true : (Bool → ℤ) →ₗ[ℤ] ℤ)
  have h : integralReducedHomologyZero X =
      (LinearMap.ker s).comap (integralZeroTwoCoordinates e).toLinearMap := by
    ext a
    change integralZeroAugmentation a = 0 ↔
      integralZeroTwoCoordinates e a false + integralZeroTwoCoordinates e a true = 0
    rw [integralZeroAugmentation_twoCoordinates e]
  exact ((LinearEquiv.ofEq _ _ h).trans
    ((integralZeroTwoCoordinates e).ofSubmodule' (LinearMap.ker s))).trans
      twoCoordinateSumKernelEquiv

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereRank
section



noncomputable section

open Set Metric Module

universe u

namespace DifferentialGeometry.Topology

variable {E : Type u} [NormedAddCommGroup E]

section

variable [NormedSpace ℝ E]


def unitSpherePointOfFinrankPos (h : 0 < finrank ℝ E) : sphere (0 : E) 1 := by
  letI := Module.nontrivial_of_finrank_pos h
  exact ⟨(NormedSpace.sphere_nonempty (E := E) (x := 0)).mpr (by norm_num) |>.choose,
    (NormedSpace.sphere_nonempty (E := E) (x := 0)).mpr (by norm_num) |>.choose_spec⟩



def integralZeroSphereReducedEquiv (hd : finrank ℝ E = 1) :
    integralReducedHomologyZero (sphere (0 : E) 1) ≃ₗ[ℤ] ℤ := by
  let v := unitSpherePointOfFinrankPos (E := E) (by omega)
  letI := oneDimUnitSphere_finite hd v
  exact integralTwoPointReducedZeroEquiv (oneDimUnitSphereEquivBool hd v)

end

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in

theorem unitSpherePoleHyperplane_finrank (n : ℕ) (hd : finrank ℝ E = n + 1)
    (v : sphere (0 : E) 1) : finrank ℝ (ℝ ∙ (v : E))ᗮ = n := by
  let : Fact (finrank ℝ E = n + 1) := ⟨hd⟩
  apply Submodule.finrank_orthogonal_span_singleton
  intro h
  have hn := norm_eq_of_mem_sphere v
  rw [h, norm_zero] at hn
  norm_num at hn


theorem unitSphere_pathConnected_of_finrank (hd : 1 < finrank ℝ E) :
    PathConnectedSpace (sphere (0 : E) 1) := by
  apply unitSphere_pathConnected_of_rank
  rw [← finrank_eq_rank ℝ E]
  exact_mod_cast hd

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology
section



noncomputable section

open Metric Module

universe u

namespace DifferentialGeometry.Topology





def integralSphereTopHomologyEquiv (n : ℕ) (E : Type u)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : finrank ℝ E = n + 2) :
    integralSingularHomology (n + 1) (sphere (0 : E) 1) ≃ₗ[ℤ] ℤ := by
  induction n generalizing E with
  | zero =>
      let v := unitSpherePointOfFinrankPos (E := E) (by omega)
      letI := unitSphere_pathConnected_of_finrank (E := E) (by omega)
      exact (integralSphereHomologyOneReducedEquiv v).trans
        (integralZeroSphereReducedEquiv (unitSpherePoleHyperplane_finrank 1 hd (-v)))
  | succ n ih =>
      let v := unitSpherePointOfFinrankPos (E := E) (by omega)
      exact (integralSphereHomologyShiftEquiv n v).trans
        (ih (ℝ ∙ ((-v : sphere (0 : E) 1) : E))ᗮ
          (unitSpherePoleHyperplane_finrank (n + 2) (by omega) (-v)))

end DifferentialGeometry.Topology

end
end
-- module DifferentialGeometry.External.ClassificationOfSurfaces.Moise.Brouwer
section






namespace DifferentialGeometry.Topology.FixedPoint

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]



noncomputable def fixedPointRayScale (p x : E) : ℝ :=
  let d := x - p
  let a := ⟪d, d⟫_ℝ
  let b := ⟪p, d⟫_ℝ
  (-b + Real.sqrt (b ^ 2 + a * (1 - ⟪p, p⟫_ℝ))) / a

private lemma fixedPointRayScale_mul_inner (p x : E) (hpx : p ≠ x) :
    ⟪x - p, x - p⟫_ℝ * fixedPointRayScale p x =
      -⟪p, x - p⟫_ℝ + Real.sqrt
        (⟪p, x - p⟫_ℝ ^ 2 + ⟪x - p, x - p⟫_ℝ * (1 - ⟪p, p⟫_ℝ)) := by
  rw [fixedPointRayScale]
  have hdenom : ⟪x - p, x - p⟫_ℝ ≠ 0 :=
    inner_self_ne_zero.mpr (sub_ne_zero.mpr hpx.symm)
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hdenom]

private lemma quadratic_root (a b c : ℝ) (ha : 0 < a) (hc : c ≤ 1) :
    a * ((-b + Real.sqrt (b ^ 2 + a * (1 - c))) / a) ^ 2 +
        2 * b * ((-b + Real.sqrt (b ^ 2 + a * (1 - c))) / a) + c = 1 := by
  let D := b ^ 2 + a * (1 - c)
  let t := (-b + Real.sqrt D) / a
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have ht : a * t = -b + Real.sqrt D := by
    dsimp [t]
    field_simp [ha.ne']
  have hsqrt : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD
  change a * t ^ 2 + 2 * b * t + c = 1
  have htb : a * t + b = Real.sqrt D := by
    linarith
  calc
    a * t ^ 2 + 2 * b * t + c = ((a * t + b) ^ 2 - b ^ 2) / a + c := by
      field_simp [ha.ne']
      ring
    _ = (D - b ^ 2) / a + c := by rw [htb, hsqrt]
    _ = 1 := by
      dsimp [D]
      field_simp [ha.ne']
      ring

private lemma fixedPointRayScale_quadratic (p x : E) (hpx : p ≠ x)
    (hp : ‖p‖ ≤ 1) :
    ⟪x - p, x - p⟫_ℝ * fixedPointRayScale p x ^ 2 +
        2 * ⟪p, x - p⟫_ℝ * fixedPointRayScale p x + ⟪p, p⟫_ℝ = 1 := by
  have ha : 0 < ⟪x - p, x - p⟫_ℝ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr hpx.symm)
  have hc : ⟪p, p⟫_ℝ ≤ 1 := by
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg p]
  simpa [fixedPointRayScale] using quadratic_root
    ⟪x - p, x - p⟫_ℝ ⟪p, x - p⟫_ℝ ⟪p, p⟫_ℝ ha hc

private lemma fixedPointRayEndpoint_mem_sphere (p x : E) (hpx : p ≠ x)
    (hp : ‖p‖ ≤ 1) :
    p + fixedPointRayScale p x • (x - p) ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hquad := fixedPointRayScale_quadratic p x hpx hp
  have hsq : ‖p + fixedPointRayScale p x • (x - p)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm p (x - p)]
    nlinarith [hquad]
  nlinarith [norm_nonneg (p + fixedPointRayScale p x • (x - p))]

private lemma fixedPointRayScale_eq_one_of_mem_sphere (p x : E) (hpx : p ≠ x)
    (hp : ‖p‖ ≤ 1) (hx : ‖x‖ = 1) :
    fixedPointRayScale p x = 1 := by
  let a := ⟪x - p, x - p⟫_ℝ
  let b := ⟪p, x - p⟫_ℝ
  let c := ⟪p, p⟫_ℝ
  let t := fixedPointRayScale p x
  have hroot : a * t ^ 2 + 2 * b * t + c = 1 := by
    simpa [a, b, c, t] using fixedPointRayScale_quadratic p x hpx hp
  have hxinner : ⟪x, x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx]
    norm_num
  have hrootOne : a + 2 * b + c = 1 := by
    rw [show x = p + (x - p) by abel] at hxinner
    simp only [inner_add_left, inner_add_right] at hxinner
    rw [real_inner_comm p (x - p)] at hxinner
    dsimp only [a, b, c]
    nlinarith [hxinner]
  let s : EuclideanGeometry.Sphere E := ⟨0, 1⟩
  have hxmem : x ∈ s := by
    change dist x (0 : E) = 1
    simpa [dist_zero_right] using hx
  have hple : dist p s.center ≤ s.radius := by
    simpa [s, dist_zero_right] using hp
  have hgeom : 0 < ⟪x - p, x⟫_ℝ := by
    simpa [s] using
      (EuclideanGeometry.inner_pos_or_eq_of_dist_le_radius hxmem hple).resolve_right hpx.symm
  have hab : 0 < a + b := by
    have hinner : ⟪x - p, x⟫_ℝ = a + b := by
      calc
        ⟪x - p, x⟫_ℝ = ⟪x - p, (x - p) + p⟫_ℝ := by
          congr 1
          abel
        _ = a + b := by
          rw [inner_add_right, real_inner_comm p (x - p)]
    rwa [hinner] at hgeom
  have ht : a * t = -b + Real.sqrt (b ^ 2 + a * (1 - c)) := by
    simpa [a, b, c, t] using fixedPointRayScale_mul_inner p x hpx
  have hfactor : 0 < a * (t + 1) + 2 * b := by
    nlinarith [Real.sqrt_nonneg (b ^ 2 + a * (1 - c))]
  have hprod : (t - 1) * (a * (t + 1) + 2 * b) = 0 := by
    nlinarith [hroot, hrootOne]
  have htOne : t = 1 := by
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exact False.elim (hfactor.ne' h)
  exact htOne

private lemma continuous_fixedPointRayScale
    (f : Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1)
    (hf : Continuous f) (hne : ∀ x, f x ≠ x) :
    Continuous fun x ↦ fixedPointRayScale (f x).1 x.1 := by
  have hfv : Continuous fun x ↦ (f x).1 := continuous_subtype_val.comp hf
  have hxv : Continuous fun x : Metric.closedBall (0 : E) 1 ↦ x.1 :=
    continuous_subtype_val
  have hd : Continuous fun x ↦ x.1 - (f x).1 := hxv.sub hfv
  have ha : Continuous fun x ↦ ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ := hd.inner hd
  have hb : Continuous fun x ↦ ⟪(f x).1, x.1 - (f x).1⟫_ℝ := hfv.inner hd
  have hc : Continuous fun x ↦ ⟪(f x).1, (f x).1⟫_ℝ := hfv.inner hfv
  have hdisc : Continuous fun x ↦
      ⟪(f x).1, x.1 - (f x).1⟫_ℝ ^ 2 +
        ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ * (1 - ⟪(f x).1, (f x).1⟫_ℝ) :=
    hb.pow 2 |>.add (ha.mul (continuous_const.sub hc))
  have hdenom : ∀ x, ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ ≠ 0 := by
    intro x
    apply inner_self_ne_zero.mpr
    apply sub_ne_zero.mpr
    intro h
    apply hne x
    exact Subtype.ext h.symm
  change Continuous fun x ↦
    (-⟪(f x).1, x.1 - (f x).1⟫_ℝ +
      Real.sqrt (⟪(f x).1, x.1 - (f x).1⟫_ℝ ^ 2 +
        ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ *
          (1 - ⟪(f x).1, (f x).1⟫_ℝ))) /
      ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ
  have hsqrt : Continuous fun x ↦
      Real.sqrt (⟪(f x).1, x.1 - (f x).1⟫_ℝ ^ 2 +
        ⟪x.1 - (f x).1, x.1 - (f x).1⟫_ℝ *
          (1 - ⟪(f x).1, (f x).1⟫_ℝ)) := by
    exact Real.continuous_sqrt.comp hdisc
  exact (hb.neg.add hsqrt).div ha hdenom


theorem exists_retraction_closedBall_sphere_of_continuous_of_no_fixedPoint
    (f : Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1)
    (hf : Continuous f) (hne : ∀ x, f x ≠ x) :
    ∃ r : Metric.closedBall (0 : E) 1 → Metric.sphere (0 : E) 1,
      Continuous r ∧ ∀ x : Metric.sphere (0 : E) 1,
        r ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = x := by
  let r : Metric.closedBall (0 : E) 1 → Metric.sphere (0 : E) 1 := fun x ↦
    ⟨(f x).1 + fixedPointRayScale (f x).1 x.1 • (x.1 - (f x).1), by
      apply fixedPointRayEndpoint_mem_sphere
      · intro heq
        apply hne x
        exact Subtype.ext heq
      · have hp := (f x).2
        rw [Metric.mem_closedBall, dist_zero_right] at hp
        exact hp⟩
  refine ⟨r, ?_, ?_⟩
  · apply Continuous.subtype_mk
    have hfv : Continuous fun x ↦ (f x).1 := continuous_subtype_val.comp hf
    have hxv : Continuous fun x : Metric.closedBall (0 : E) 1 ↦ x.1 :=
      continuous_subtype_val
    exact hfv.add ((continuous_fixedPointRayScale f hf hne).smul (hxv.sub hfv))
  · intro z
    apply Subtype.ext
    let x : Metric.closedBall (0 : E) 1 :=
      ⟨z.1, Metric.sphere_subset_closedBall z.2⟩
    have hpx : (f x).1 ≠ z.1 := by
      intro heq
      apply hne x
      exact Subtype.ext heq
    have hp : ‖(f x).1‖ ≤ 1 := by
      have hp := (f x).2
      rw [Metric.mem_closedBall, dist_zero_right] at hp
      exact hp
    have hz : ‖z.1‖ = 1 := by
      exact mem_sphere_zero_iff_norm.mp z.2
    have hscale := fixedPointRayScale_eq_one_of_mem_sphere (f x).1 z.1 hpx hp hz
    change (f x).1 + fixedPointRayScale (f x).1 z.1 • (z.1 - (f x).1) = z.1
    rw [hscale, one_smul]
    abel

end DifferentialGeometry.Topology.FixedPoint

end
-- module DifferentialGeometry.External.ClassificationOfSurfaces.Topology.InvarianceOfDomain
section











































namespace DifferentialGeometry.Topology

open MeasureTheory Metric Set ContinuousLinearMap LinearMap _root_.Topology Polynomial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (E) in




class BrouwerFixedPoint : Prop where
  brouwer_fixed_point (f : (closedBall (0 : E) 1) → (closedBall 0 1))
    (hf : Continuous f) : ∃ x, f x = x


theorem differentiable_approx_of_continuous {δ : ℝ} (hδ : 0 < δ) {U : Set E}
    (hUcompact : IsCompact U) (G : E → E) (hG_cont : Continuous G) [Nontrivial E] :
    ∃ (P : C(E, E)), Differentiable ℝ P ∧ ∀ y ∈ U, ‖P y - G y‖ < δ := by
  let basis := stdOrthonormalBasis ℝ E
  let n := Module.finrank ℝ E
  
  
  let coord (i : Fin n) : C(E, ℝ) :=
    { toFun := fun x => basis.toBasis.equivFunL x i
      continuous_toFun := by fun_prop}
  have hcoord_diff (i : Fin n) : Differentiable ℝ (coord i) :=
    ((ContinuousLinearMap.proj i).comp
    (basis.toBasis.equivFunL : E →L[ℝ] (Fin n → ℝ))).differentiable
  
  let generator : Set C(E, ℝ) := Set.range coord
  have hgen_diff : ∀ f ∈ generator, Differentiable ℝ f := by
    rintro _ ⟨i, rfl⟩
    exact hcoord_diff i
  let A : Subalgebra ℝ C(E, ℝ) := Algebra.adjoin ℝ generator
  have hA_diff : ∀ f ∈ A, Differentiable ℝ f := by
    let D : Subalgebra ℝ C(E, ℝ) :=
      { carrier := {f | Differentiable ℝ f}
        zero_mem' := differentiable_const 0
        one_mem' := differentiable_const 1
        add_mem' := fun hf hg => hf.add hg
        mul_mem' := fun hf hg => hf.mul hg
        algebraMap_mem' := fun r => differentiable_const r }
    have hA_sub : A ≤ D := Algebra.adjoin_le hgen_diff
    exact fun f hf => hA_sub hf
  
  have hAsep : A.SeparatesPoints := by
    intro x y hxy
    have hequiv: basis.toBasis.equivFunL x ≠ basis.toBasis.equivFunL y := by simpa
    obtain ⟨i, hi⟩ : ∃ i : (Fin n), basis.toBasis.equivFunL x i ≠ basis.toBasis.equivFunL y i := by
      contrapose! hequiv
      ext i
      exact (hequiv i)
    have hf_mem : coord i ∈ A := Algebra.subset_adjoin (Set.mem_range_self i)
    exact ⟨coord i, Set.mem_image_of_mem (fun f ↦ f.1) hf_mem, hi⟩
  let G_i (i : Fin n) : C(E, ℝ) :=
    {toFun := fun y => basis.toBasis.equivFunL (G y) i, continuous_toFun := by fun_prop}
  let coordEquiv := basis.toBasis.equivFunL
  have hpos_symm : 0 < ‖(coordEquiv.symm : ((Fin n) → ℝ) →L[ℝ] E)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h_eq => ?_
    let w : Fin n → ℝ := fun _ => 1
    have hw : w ≠ 0 := by
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp Module.finrank_pos
      obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
      intro h
      have : w i = 0 := congr_fun h i
      linarith
    have hw0 : (coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E) w = 0 := by
      rw [norm_eq_zero.1 h_eq.symm]
      rfl
    have hfalse : coordEquiv (coordEquiv.symm w) = coordEquiv 0 := congrArg coordEquiv hw0
    rw [coordEquiv.apply_symm_apply w, map_zero] at hfalse
    exact hw hfalse
  
  let C := ‖(coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E)‖
  let ε' := δ / (2 * C)
  have hε' : 0 < ε' := div_pos (hδ) (mul_pos zero_lt_two hpos_symm)
  
  have approx (i : Fin n) :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    hAsep (G_i i) hUcompact hε'
  choose p_i hp_i using approx
  
  let P : C(E, E) :=
    { toFun := fun y => basis.toBasis.equivFunL.symm (fun i => (p_i i : C(E, ℝ)) y),
      continuous_toFun := by fun_prop}
  
  have hP_bound : ∀ y ∈ U , ‖P y - G y‖ < δ := by
    intro y hy
    let v : Fin n → ℝ := fun i => (p_i i : C(E, ℝ)) y - (basis.toBasis.equivFunL (G y)) i
    have hv i : |v i| < ε' := by
      grind only [ContinuousMap.coe_mk, Real.norm_eq_abs, (hp_i i).2 y hy]
    have hnorm_v : ‖v‖ < ε' := by rw [pi_norm_lt_iff hε']; exact fun i => hv i
    have hP_eq : P y - G y = coordEquiv.symm v := by
      apply coordEquiv.injective
      rw [map_sub, coordEquiv.apply_symm_apply]
      ext i
      change
        (coordEquiv (coordEquiv.symm (fun j => (p_i j : C(E, ℝ)) y)) - coordEquiv (G y)) i =
          (fun j => (p_i j : C(E, ℝ)) y - coordEquiv (G y) j) i
      rw [coordEquiv.apply_symm_apply]
      rfl
    rw [hP_eq]
    calc
      ‖coordEquiv.symm v‖
      ≤ C * ‖v‖ := le_opNorm (coordEquiv.symm : (Fin n → ℝ) →L[ℝ] E) v
    _ < C * ε' := mul_lt_mul_of_pos_left hnorm_v hpos_symm
    _ = δ / 2 := by
        unfold ε'
        field_simp [ne_of_gt hpos_symm]
        exact div_self (ne_of_gt hpos_symm)
    _ < δ := half_lt_self hδ
  have hp_i_diff (i : Fin n) : Differentiable ℝ (p_i i) := hA_diff (p_i i) (hp_i i).1
  have hP_diff : Differentiable ℝ P :=
    (basis.toBasis.equivFunL.symm : (Fin n → ℝ) →L[ℝ] E).differentiable.comp
    (differentiable_pi.mpr hp_i_diff)
  use P

variable [BrouwerFixedPoint E]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in



lemma stability_of_zero (f : E → E) (hf_cont : ContinuousOn f (closedBall 0 1))
    (G : C(E, E)) (hG_left_inv : ∀ x ∈ closedBall 0 1, G (f x) = x)
    (Gtilde : E → E) (hGtilde_cont : ContinuousOn Gtilde (f '' closedBall 0 1))
    (hbound : ∀ y ∈ f '' closedBall 0 1, ‖G y - Gtilde y‖ ≤ 1) :
    ∃ y ∈ f '' closedBall 0 1, Gtilde y = 0 := by
  
  let diff_fun : E → E := fun x => x - Gtilde (f x)
  
  have hMapsTo : Set.MapsTo diff_fun (closedBall 0 1) (closedBall 0 1) :=
    fun x hx => by grind [mem_closedBall_zero_iff]
  
  have diff_fun_cont_on : ContinuousOn diff_fun (closedBall 0 1) :=
    (continuousOn_id' _).sub (hGtilde_cont.comp hf_cont (mapsTo_image f _))
  obtain ⟨x, hx⟩ := BrouwerFixedPoint.brouwer_fixed_point
    (Set.MapsTo.restrict diff_fun (closedBall 0 1) (closedBall 0 1) hMapsTo)
    (ContinuousOn.mapsToRestrict diff_fun_cont_on hMapsTo)
  have hx_eq : diff_fun (x : E) = (x : E) := congr_arg Subtype.val hx
  grind

omit [FiniteDimensional ℝ E] [BrouwerFixedPoint E] in
private theorem radialProjection_mem_sep_union_sphere (c : E) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) {s : Set E} (hc : c ∉ s) {y : E} (hy : y ∈ s) :
    c + max (epsilon / ‖y - c‖) (1 : ℝ) • (y - c) ∈
      {z ∈ s | ‖z - c‖ ≥ epsilon} ∪ sphere c epsilon := by
  by_cases h : epsilon < ‖y - c‖
  · have hyc : 0 < ‖y - c‖ := hepsilon.trans h
    grind [max_eq_right_of_lt, one_smul, add_sub_cancel, div_lt_one hyc]
  · right
    simp only [not_lt] at h
    have hy_neq_c : c ≠ y := fun hcy ↦ hc (hcy ▸ hy)
    have hleft : 1 ≤ epsilon / ‖y - c‖ :=
      (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr hy_neq_c.symm))).mpr h
    rw [max_eq_left hleft]
    simp [norm_smul, sub_ne_zero_of_ne hy_neq_c.symm, hepsilon.le]




theorem invariance_of_domain_interior (f : E → E)
    (hf_cont : ContinuousOn f (closedBall 0 1)) (hf_inj : Set.InjOn f (closedBall 0 1))
    : f 0 ∈ interior (f ''(closedBall 0 1)) := by
  
  cases subsingleton_or_nontrivial E
  · have himage : f '' closedBall 0 1 = Set.univ := by
      ext y
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      exact ⟨0, by simp, Subsingleton.elim _ _⟩
    rw [himage, interior_univ]; exact Set.mem_univ _
  
  let FEquiv := Equiv.Set.imageOfInjOn f (closedBall 0 1) hf_inj
  
  let FInvCmap : C(f '' closedBall 0 1, (closedBall (0 : E) 1)) :=
  ⟨FEquiv.symm,  Continuous.continuous_symm_of_equiv_compact_to_t2 (continuous_induced_rng.mpr <|
    ContinuousOn.domRestrict hf_cont)⟩
  
  have hballimageclosed : IsClosed (f '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn hf_cont).isClosed
  
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hballimageclosed FInvCmap
  
  have hG0 : G (f 0) = (0 : E) := by
    let fzero' : (f '' closedBall 0 1) := ⟨f 0, ⟨0, by simp, rfl⟩⟩
    have := congr($hG fzero')
    conv_lhs at this => simp [fzero']
    have H : (⟨f 0, ⟨0, by simp, rfl⟩⟩ : f '' closedBall 0 1) = FEquiv ⟨0, by simp⟩ :=
      Subtype.ext rfl
    simp [this, FInvCmap, fzero', H]
  let G' : C(E, E) := ⟨fun x => (G x : E), continuous_subtype_val.comp (ContinuousMap.continuous G)⟩
  
  have hG_eq : ∀ y (hy : y ∈ f '' closedBall 0 1), G y = FInvCmap ⟨y, hy⟩ := by
    grind [ContinuousMap.restrict_apply]
  
  have hG'_left_inv : ∀ x ∈ closedBall 0 1, G' (f x) = x := fun x hx =>
    (congr_arg Subtype.val (hG_eq (f x) (mem_image_of_mem f hx))).trans
    (congr_arg Subtype.val (FEquiv.symm_apply_apply ⟨x, hx⟩))
  
  
  have hStability_of_zero (Gtilde : E → E) (hGtilde : ContinuousOn Gtilde (f '' closedBall 0 1))
      (hy : ∀ y ∈ (f '' closedBall 0 1), ‖G y - Gtilde y‖ ≤ 1) :
      ∃ y ∈ f '' closedBall 0 1, Gtilde y = 0 :=
    stability_of_zero f hf_cont G' hG'_left_inv Gtilde hGtilde hy
  
  
  by_contra hnotinterior
  
  have hG_cont_at_f0 : ContinuousAt (fun x => (G x : E)) (f 0) := Continuous.continuousAt
    (continuous_subtype_val.comp (ContinuousMap.continuous G))
  rw [continuousAt_iff] at hG_cont_at_f0
  
  
  obtain ⟨twoε, h2εpos, h2ε1⟩ := hG_cont_at_f0 0.1 (by norm_num)
  let ε : ℝ := twoε /2
  have hε1 : ε > 0 := half_pos h2εpos
  have h2εeq : twoε = 2 * ε := by ring
  
  
  obtain ⟨c, hc1, hc2⟩ : ∃ c, dist c (f 0) < ε ∧ c ∉ f '' closedBall 0 1 := by
    rw [mem_interior] at hnotinterior
    push Not at hnotinterior
    specialize hnotinterior (ball (f 0) ε)
    simp only [isOpen_ball, mem_ball, dist_self, forall_const, imp_not_comm] at hnotinterior
    have hnotball := hnotinterior hε1
    rw [Set.not_subset] at hnotball
    obtain ⟨c, hc⟩ := hnotball
    exact ⟨c, ⟨mem_ball.mp hc.1, (Set.mem_compl_iff (f '' closedBall 0 1) c).mp hc.2⟩⟩
  
  have hG_small (y : E) (h : ‖y - c‖ ≤ ε) : ‖(G y : E)‖ ≤ 0.1 := by
    rw [dist_eq_norm] at hc1
    have hdist : ‖y - f 0‖ < 2 * ε := by
      have hineq := norm_add_le (y - c) (c - f 0)
      simp only [sub_add_sub_cancel] at hineq; linarith
    grind [dist_zero_right, dist_eq_norm]
  
  let sigma1 : Set (E) := {y ∈ f '' closedBall 0 1 | ‖y - c‖ ≥ ε}
  
  let sigma2 : Set (E) := sphere c ε
  
  let sigma := sigma1 ∪ sigma2
  
  
  have hsigma1compact : IsCompact sigma1 := by
    rw [isCompact_iff_isClosed_bounded]
    
    have hcompl : {y | ‖y - c‖ ≥ ε }ᶜ = ball c ε := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, mem_ball_iff_norm]
    have hopen : IsOpen {y | ‖y - c‖ ≥ ε }ᶜ := hcompl ▸ isOpen_ball
    
    
    have himgcompact := IsCompact.image_of_continuousOn (isCompact_closedBall 0 1) hf_cont
    exact ⟨(IsClosed.and hballimageclosed ({isOpen_compl := (hopen) })), Bornology.IsBounded.subset
    (IsCompact.isBounded himgcompact) (Set.sep_subset (f '' closedBall 0 1) fun x ↦ ‖x - c‖ ≥ ε)⟩
  
  have hsigmacompact : IsCompact sigma := IsCompact.union hsigma1compact (isCompact_sphere c ε)
  
  let Phi : (E) → (E) := fun y => c + (max (ε / ‖y - c‖) (1 : ℝ)) • (y - c)
  
  have hPhiimg (y : E) (hy : y ∈ f '' closedBall 0 1) : Phi y ∈ sigma := by
    simpa only [Phi, sigma, sigma1, sigma2] using
      radialProjection_mem_sep_union_sphere c hε1 hc2 hy
  
  have hPhicont : ContinuousOn Phi (f '' closedBall 0 1) := by
    refine ContinuousOn.add continuousOn_const (ContinuousOn.smul ?_
    (ContinuousOn.sub (continuousOn_id' (f '' closedBall 0 1)) continuousOn_const))
    rw [continuousOn_iff_continuous_domRestrict]
    exact Continuous.max ((Continuous.div continuous_const (Continuous.norm
    (Continuous.sub continuous_subtype_val continuous_const)))
    (fun y ↦ by
      change ‖(y : E) - c‖ ≠ 0
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro hyc
      exact hc2 (hyc ▸ y.property)))
      continuous_const
  
  have hGavoids : ∀ y ∈ sigma1, G y ≠ (0 : (E)) := by
    intro y hy
    by_contra hGeq
    have hG_inj_on_image : Set.InjOn G (f '' closedBall 0 1) := by
      intro x hx y hy h
      have hx_eq : G x = FInvCmap ⟨x, hx⟩ := by grind
      have hy_eq : G y = FInvCmap ⟨y, hy⟩ := by grind
      rw [hx_eq, hy_eq] at h
      exact congr_arg Subtype.val (FEquiv.symm.injective h)
    have hyeq : y = f 0 := by
      have hf0_image : f 0 ∈ f '' closedBall 0 1 := ⟨0, by simp, rfl⟩
      have heq : G y = G (f 0) := SetCoe.ext (Eq.trans hGeq hG0.symm)
      exact hG_inj_on_image hy.1 hf0_image heq
    rw [Set.mem_sep_iff, hyeq] at hy
    rw [dist_eq_norm, ← norm_neg, neg_sub] at hc1; linarith
  
  let normG : E → ℝ := fun y => ‖(G y : E)‖
  have hGconton : ContinuousOn G (f '' closedBall 0 1) := (ContinuousMap.continuous G).continuousOn
  have hgnormconton1 : ContinuousOn normG sigma1 :=
    ContinuousOn.norm (continuous_subtype_val.comp_continuousOn
    (ContinuousOn.mono hGconton (Set.sep_subset (f '' closedBall 0 1) fun x ↦ ‖x - c‖ ≥ ε)))
  
  
  obtain ⟨δ, hδ1, hδ2, hδ3⟩ : ∃ (δ : ℝ), 0 < δ ∧ δ < 0.1 ∧ ∀ y ∈ sigma1, δ ≤ ‖(G y : E)‖ := by
    by_cases hP : sigma1.Nonempty
    · obtain ⟨z, hz, hmin⟩ := IsCompact.exists_isMinOn hsigma1compact hP hgnormconton1
      let δ := min (normG z) (0.05)
      have hδ_pos : 0 < δ := lt_min_iff.mpr ⟨norm_pos_iff.mpr (hGavoids z hz), by norm_num⟩
      have hδ_lt_0_1 : δ < 0.1 := (min_le_right _ 0.05).trans_lt (by norm_num)
      have hδ_lower : ∀ y ∈ sigma1, normG y ≥ δ := fun y hy => (min_le_left _ _).trans (hmin hy)
      exact ⟨δ, hδ_pos, hδ_lt_0_1, hδ_lower⟩
    · exact ⟨0.05, by norm_num, by norm_num, fun y hy ↦ False.elim (hP ⟨y, hy⟩)⟩
  obtain ⟨P, hP_diff, hP_bound⟩ :=
    differentiable_approx_of_continuous hδ1 hsigmacompact (fun (y : E) => (G y : E)) (by fun_prop)
  have h0_notin_image : (0 : E) ∉ P '' sigma1 := by
    rintro ⟨y, hy, h⟩
    have hG : ‖(G y : E)‖ ≥ δ := hδ3 y hy
    have hP : ‖P y - G y‖ < δ := hP_bound y (Set.subset_union_left hy)
    simp only [h, _root_.zero_sub, norm_neg] at hP
    linarith
  
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  
  have hP_image_null : volume (P '' (sphere c ε)) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hP_diff.differentiableOn
    (MeasureTheory.Measure.addHaar_sphere_of_ne_zero volume c (ne_of_gt hε1))
  
  
  obtain ⟨v, hvnorm, hv1, hv2⟩ : ∃ (v : E), ‖v‖ < δ ∧ ¬ v ∈ P '' sigma1 ∧ ¬ v ∈ P '' sigma2 := by
    obtain hsigma1empty | hsigma1nonempty := sigma1.eq_empty_or_nonempty
    · have hball_pos := measure_ball_pos volume (0 : E) hδ1
      have hnot_subset2 : ¬ (ball 0 δ ⊆ P '' sigma2) := by
        intro hsub
        have : volume (ball (0 : E) δ) ≤ volume (P '' sigma2) := measure_mono hsub
        rw [show volume (P '' sigma2) = 0 by simpa [sigma2] using hP_image_null] at this
        exact (not_lt_of_ge this) (measure_ball_pos volume (0 : E) hδ1)
      rcases Set.not_subset.1 hnot_subset2 with ⟨v, hv_in_ball, hv_notin_sigma2⟩
      exact ⟨v, mem_ball_zero_iff.mp hv_in_ball, by simp [hsigma1empty], hv_notin_sigma2⟩
    have hP_cont : ContinuousOn (fun v => ‖P v‖) sigma1 := by fun_prop
    
    let ⟨d, _, hd⟩ := IsCompact.exists_isMinOn hsigma1compact hsigma1nonempty hP_cont
    
    let k := min ‖P d‖ δ
    obtain ⟨v, hvnorm, hv1⟩ : ∃ a ∈ ball 0 k, a ∉ P '' sphere c ε := by
      rw [← Set.not_subset]
      intro hsub
      have : volume (ball (0 : E) k) ≤ 0 := by rw [← hP_image_null]; exact measure_mono hsub
      exact LT.lt.false (lt_of_lt_of_le (measure_ball_pos volume (0 : E)
        (lt_min_iff.mpr ⟨by simp only [norm_pos_iff, ne_eq]; grind, hδ1⟩)) this)
    refine ⟨v, ⟨by linarith [mem_ball_zero_iff.mp hvnorm, min_le_right ‖P d‖ δ],
      ⟨fun hin1 => ?_, fun hin2 ↦ hv1 hin2⟩⟩⟩
    rcases hin1 with ⟨x, hx, rfl⟩
    linarith [(isMinOn_iff.mp hd) x hx, mem_ball_zero_iff.mp hvnorm, min_le_left ‖P d‖ δ]
  
  let P' : C(E, E) := {toFun := fun y => P y - v, continuous_toFun:= by fun_prop}
  
  have hv_notin_sigma : v ∉ P '' sigma := by grind
  
  let Gtilde : E → E := fun y => P' (Phi y)
  
  have hGtilde_cont : ContinuousOn Gtilde (f '' closedBall 0 1) :=
    (ContinuousMap.continuous P').comp_continuousOn hPhicont
  
  have hGtilde_nonzero : ∀ y ∈ f '' closedBall 0 1, (P' ∘ Phi) y ≠ 0 :=
    fun y hy h_eq => (hv_notin_sigma) ⟨Phi y, hPhiimg y hy, sub_eq_zero.mp h_eq⟩
  
  have hpeturb_bound : ∀ y ∈ f '' (closedBall (0 : E) 1), ‖G y - Gtilde y‖ ≤ 1 := by
    intro y hy
    
    by_cases hP : ε < ‖y - c‖
    · 
      
      have hPhi : Phi y = y := by
        have hright : ε / ‖y - c‖ < 1 := by
          have hyc : 0 < ‖y - c‖ := by linarith
          rwa [div_lt_one hyc]
        simp [Phi, max_eq_right_of_lt hright]
      simp only [hPhi, Gtilde]
      
      calc
        ‖G y - P' y‖ = ‖G y - (P y - v)‖ := rfl
        _ ≤ _ := by grw [sub_sub_eq_add_sub, add_sub_right_comm, norm_add_le, norm_sub_rev,
          hP_bound y (Or.inl ⟨hy, le_of_lt hP⟩), add_comm, hvnorm]
        _ ≤ _ := by linarith
    · 
      simp only [not_lt] at hP
      have hy_neq_c : c ≠ y := by grind
      have hleft : 1 ≤ ε / ‖y - c‖ :=
        (one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy_neq_c)))).mpr hP
      have hPhi : Phi y = c + (ε / ‖y - c‖) • (y - c) := by grind [max_eq_left]
      have hyimg : Phi y ∈ sphere c ε := by
        simp [hPhi, mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
          (sub_ne_zero_of_ne (Ne.symm hy_neq_c)), hε1.le]
      have hP_approx_le : ‖P (Phi y)‖ ≤ ‖(G (Phi y) : E)‖ + δ := by
        linarith [norm_sub_rev (P (Phi y)) (G (Phi y) : E), hP_bound (Phi y) (Or.inr hyimg),
        norm_le_norm_add_norm_sub' (P (Phi y)) (G (Phi y))]
      have hG_phi_small : ‖(G (Phi y) : E)‖ ≤ 0.1 := by
        rw [dist_eq_norm] at hc1
        have hdist : ‖Phi y - f 0‖ < 2 * ε := calc
          ‖Phi y - f 0‖  ≤ ‖Phi y - c‖ + ‖c - f 0‖ := by grw [← sub_add_sub_cancel,norm_add_le]
          _ = ε + ‖c - f 0‖ := by rw [mem_sphere_iff_norm.mp hyimg]
          _ < ε + ε := add_lt_add_right hc1 ε
          _ = 2 * ε := by ring
        rw [← h2εeq, ← dist_eq_norm] at hdist
        grind [h2ε1 hdist, dist_zero_right]
      specialize hG_small y hP
      calc
        ‖G y - P' (Phi y)‖
          = ‖G y - (P (Phi y) - v)‖ := rfl
        _ ≤ ‖(G y : E)‖ + ‖P (Phi y)‖ + ‖v‖ := by grw [sub_sub_eq_add_sub, add_sub_right_comm,
          norm_add_le, norm_sub_le]
        _ ≤ _ := by linarith
  
  obtain ⟨y, hy1, hy2⟩ := (((hStability_of_zero)) Gtilde hGtilde_cont) hpeturb_bound
  exact hGtilde_nonzero y hy1 hy2



theorem invariance_of_domain_open_map (f : E → E) (U : Set E) (hU : IsOpen U)
    (hf_cont : ContinuousOn f U) (hf_inj : Set.InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, hxU, hfx⟩
  rw [isOpen_iff] at hU
  have hclosedball: ∀ x' ∈ U, ∃ ε' > 0, closedBall x' ε' ⊆ U := by
    intro x' hx'
    obtain ⟨ε, hε, hball⟩ := hU x' hx'
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (div_two_lt_of_pos hε)).trans hball⟩
  obtain ⟨ε, hε , hclosedball⟩ := hclosedball x hxU
  
  let g := fun (v : E) => ε • v + x
  have hg_inj : Function.Injective g := by simp [Function.Injective, g, hε.ne']
  have h_g_eq : g '' closedBall 0 1 = closedBall x ε := by
    rw [← Set.image_image (fun v ↦ v + x) (fun v ↦ ε • v) (closedBall 0 1), Set.image_smul,
      smul_unitClosedBall]
    simp only [Real.norm_eq_abs, Set.image_add_right, preimage_add_right_closedBall,
      sub_neg_eq_add, zero_add]
    rw [abs_of_pos hε]
  let e := f ∘ g
  have he_cont : ContinuousOn e (closedBall 0 1):=
    ContinuousOn.image_comp_continuous (h_g_eq ▸ hf_cont.mono hclosedball) (by fun_prop)
  have he_inj : Set.InjOn e (closedBall 0 1) := by
    rw [Set.InjOn.comp_iff hg_inj.injOn, h_g_eq]
    exact Set.InjOn.mono hclosedball hf_inj
  
  have h_interior : e 0 ∈ interior (e '' closedBall 0 1) :=
    invariance_of_domain_interior e he_cont he_inj
  refine ⟨interior (f '' U), ⟨interior_subset, isOpen_interior, ?_⟩⟩
  unfold e g at h_interior
  rw [Set.image_comp, h_g_eq] at h_interior
  simp only [Function.comp_apply, smul_zero, zero_add] at h_interior
  grw [hfx, hclosedball] at h_interior
  exact h_interior



theorem invariance_of_domain_partial_equiv {x : E} {s : Set E} {f : PartialEquiv E E}
    (hCont : ContinuousOn f f.source) : s ∈ nhds x → s ⊆ f.source →
    f '' s ∈ nhds (f x) := by
  intro hsin hsubset
  obtain ⟨a, ha1, ha2, ha3⟩ := _root_.mem_nhds_iff.mp hsin
  exact _root_.mem_nhds_iff.mpr ⟨f '' a, Set.image_mono ha1, invariance_of_domain_open_map (↑f) a
  ha2 (ContinuousOn.mono hCont (ha1.trans hsubset)) (Set.InjOn.mono (ha1.trans hsubset)
  (PartialEquiv.injOn f)), Set.mem_image_of_mem (↑f) ha3⟩

open Function ModelWithCorners TopologicalSpace



class HasInvarianceOfDomain (X : Type*) [TopologicalSpace X] : Prop where
  invariance_of_domain {x : X} {s : Set X} {f : PartialEquiv X X}
      (hCont : ContinuousOn f f.source) :
    s ∈ nhds x → s ⊆ f.source → f '' s ∈ nhds (f x)


theorem maps_nhds_to_nhds (X : Type*) [TopologicalSpace X]
    [instID : HasInvarianceOfDomain X] {x : X} {s : Set X} {f : PartialEquiv X X}
    (hCont : ContinuousOn f f.source) :
    s ∈ nhds x → s ⊆ f.source → f '' s ∈ nhds (f x) :=
  instID.invariance_of_domain hCont



instance instHasInvarianceOfDomainOfBrouwerFixedPoint : HasInvarianceOfDomain E where
  invariance_of_domain := invariance_of_domain_partial_equiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [ChartedSpace H M] in
variable (I) (M) in


theorem independence_of_interior [HasInvarianceOfDomain E] {x : M}
    {f g : OpenPartialHomeomorph M H} (hfSource : x ∈ f.source) (hgSource : x ∈ g.source) :
    I (f x) ∈ interior (range I) → I (g x) ∈ interior (range I) := by
  intro hfInterior
  apply mem_interior_iff_mem_nhds.mp at hfInterior
  apply mem_interior_iff_mem_nhds.mpr
  let f' : PartialEquiv M E := f.toPartialEquiv.trans I.toPartialEquiv
  have hf'symmCont : ContinuousOn f'.symm f'.target := by
    apply ContinuousOn.comp (OpenPartialHomeomorph.continuousOn f.symm) ?_ ?_
    · simp only [PartialEquiv.restr_coe_symm, toPartialEquiv_coe_symm]
      exact continuousOn_symm I
    · simp only [PartialEquiv.symm_source, PartialEquiv.restr_coe_symm,
        toPartialEquiv_coe_symm, OpenPartialHomeomorph.symm_toPartialEquiv]
      simp only [f', PartialEquiv.trans_target, target_eq, toPartialEquiv_coe_symm]
      exact fun _ hy ↦ mem_preimage.mp <| mem_of_mem_inter_right hy
  let U₀ : Set M := f.source ∩ g.source
  have hU₀nhds : U₀ ∈ nhds x := by
    apply IsOpen.mem_nhds (IsOpen.inter f.open_source g.open_source) ⟨hfSource, hgSource⟩
  let U : Set E := (f') '' U₀
  have hUf'target : U ⊆ f'.target := by
    rw [← f'.image_source_eq_target]
    apply image_mono
    simpa only [f', PartialEquiv.trans_source, source_eq, preimage_univ, inter_univ] using
      (inter_subset_left : U₀ ⊆ f.source)
  have hf'MapsToU : MapsTo f'.symm U U₀ := by
    intro _ ⟨_, _, hzy⟩
    subst hzy
    simp_all [f', U₀]
  let g' : PartialEquiv M E := g.toPartialEquiv.trans I.toPartialEquiv
  have hg'Cont : ContinuousOn g' U₀ := by
    apply ContinuousOn.mono ?_ <| show U₀ ⊆ g.source by exact inter_subset_right
    apply ContinuousOn.comp ?_ g.continuousOn g.mapsTo
    apply ContinuousOn.mono ?_ (fun _ _ ↦ trivial)
    exact continuousOn_univ.mpr <| I.continuous
  let φ : PartialEquiv E E := f'.symm.trans g'
  have hφCont : ContinuousOn φ U := by
    simp only [PartialEquiv.coe_trans, φ]
    apply ContinuousOn.comp (g := g') hg'Cont ?_ hf'MapsToU
    exact ContinuousOn.mono hf'symmCont hUf'target
  rw [← show φ (I (f x)) = I (g x)
      by simp [φ, f', g', OpenPartialHomeomorph.left_inv f hfSource]]
  have hUφsource : U ⊆ φ.source := by
    rw [PartialEquiv.trans_source]
    simp only [PartialEquiv.symm_source, subset_inter_iff]
    simp_all only [PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      toPartialEquiv_coe_symm, PartialEquiv.trans_target, target_eq, Filter.inter_mem_iff,
      PartialEquiv.coe_trans, toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe, comp_apply,
      subset_inter_iff, image_subset_iff, mapsTo_inter, mapsTo_image_iff, and_self,
      PartialEquiv.trans_source, source_eq, preimage_univ, inter_univ, true_and, f', U₀, U, g', φ]
    exact hf'MapsToU.2
  have hUNhds : U ∈ nhds (I (f x)) := by
    apply nhds_of_nhdsWithin_of_nhds hfInterior
    rw [show U = I '' (f '' U₀) by rw [← image_comp I f U₀]; rfl]
    apply image_mem_nhdsWithin I
    exact OpenPartialHomeomorph.image_mem_nhds f hfSource hU₀nhds
  let φ' : PartialEquiv E E := φ.restr U
  have hφCont'U : ContinuousOn φ' U := by
    simpa only [φ', PartialEquiv.restr_coe] using hφCont
  have hφ'Cont : ContinuousOn φ' φ'.source := by
    rw [PartialEquiv.restr_source φ U]
    exact ContinuousOn.mono hφCont'U inter_subset_right
  have : U ⊆ φ'.source := by
    rw [PartialEquiv.restr_source]
    exact subset_inter hUφsource fun _ a ↦ a
  obtain hMapsNhds := maps_nhds_to_nhds E hφ'Cont hUNhds this
  have : (φ') '' U ⊆ range I := by
    rintro _ ⟨z, _, hzy⟩
    rw [← hzy]
    exact mem_range_self (g (f'.symm z))
  exact Filter.mem_of_superset hMapsNhds this

variable (I) in


theorem isInteriorPoint_iff_any_chart {x : M} [HasInvarianceOfDomain E]
    {f : OpenPartialHomeomorph M H} (hfSource : x ∈ f.source) :
    I.IsInteriorPoint x ↔ I (f x) ∈ interior (range I) := by
  constructor <;> intro hx
  · apply isInteriorPoint_iff.mp at hx
    exact (independence_of_interior I M (ChartedSpace.mem_chart_source x) hfSource)
          (by exact (interior_mono <| extChartAt_target_subset_range x) hx)
  · apply isInteriorPoint_iff.mpr
    apply (chartAt H x).mem_interior_extend_target
          ((chartAt H x).map_source <| ChartedSpace.mem_chart_source x)
    exact independence_of_interior I M hfSource (ChartedSpace.mem_chart_source x) hx

variable (I) in


theorem isBoundaryPoint_iff_any_chart {x : M} [HasInvarianceOfDomain E]
    {f : OpenPartialHomeomorph M H} (hfSource : x ∈ f.source) :
    (I.IsBoundaryPoint x ↔ I (f x) ∈ frontier (range I)) := by
  apply not_iff_not.mp
  apply Iff.trans <| Iff.symm <| I.isInteriorPoint_iff_not_isBoundaryPoint x
  obtain hInt := isInteriorPoint_iff_any_chart I hfSource
  rw [← self_sdiff_frontier] at hInt
  constructor <;> intro hx
  · exact notMem_of_mem_sdiff <| hInt.mp hx
  · exact hInt.mpr <| mem_sdiff_of_mem (mem_range_self (f x)) hx








theorem isOpen_range_of_isOpen_of_continuous_injective
    (I : ModelWithCorners 𝕜 E H) [HasInvarianceOfDomain E]
    {U : Set E} (hU : IsOpen U) (f : U → M)
    (hfcont : Continuous f) (hfinj : Function.Injective f) :
    IsOpen (Set.range f) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨u, rfl⟩
  let c : PartialEquiv M E := extChartAt I (f u)
  let f₀ : E → M :=
    Function.extend ((↑) : U → E) f (fun _ ↦ f u)
  have hf₀_eq (x : U) : f₀ x.1 = f x := by
    exact Function.Injective.extend_apply Subtype.val_injective f
      (fun _ ↦ f u) x
  have hf₀_cont : ContinuousOn f₀ U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hfcont using 1
    funext x
    exact hf₀_eq x
  let W : Set E := U ∩ f₀ ⁻¹' c.source
  have hWopen : IsOpen W :=
    hf₀_cont.isOpen_inter_preimage hU (isOpen_extChartAt_source (I := I) (f u))
  have huW : u.1 ∈ W := by
    refine ⟨u.2, ?_⟩
    change f₀ u.1 ∈ c.source
    rw [hf₀_eq u]
    exact mem_extChartAt_source (I := I) (f u)
  let g : E → E := fun x ↦ c (f₀ x)
  have hg_cont : ContinuousOn g W := by
    apply (continuousOn_extChartAt (I := I) (f u)).comp
      (hf₀_cont.mono inter_subset_left)
    exact fun x hx ↦ hx.2
  have hg_inj : Set.InjOn g W := by
    intro x hx y hy hxy
    have hf₀xy : f₀ x = f₀ y :=
      c.injOn hx.2 hy.2 hxy
    have hfx :
        f (⟨x, hx.1⟩ : U) = f (⟨y, hy.1⟩ : U) := by
      rw [← hf₀_eq ⟨x, hx.1⟩, ← hf₀_eq ⟨y, hy.1⟩]
      exact hf₀xy
    exact congrArg Subtype.val (hfinj hfx)
  let φ : PartialEquiv E E :=
    hg_inj.toPartialEquiv g W
  have hφ_cont : ContinuousOn φ φ.source := by
    change ContinuousOn g W
    exact hg_cont
  have hWnhds : W ∈ nhds u.1 :=
    hWopen.mem_nhds huW
  have himage :
      g '' W ∈ nhds (g u.1) := by
    have h :=
      maps_nhds_to_nhds E hφ_cont hWnhds
        (show W ⊆ φ.source by
          change W ⊆ W
          exact subset_rfl)
    change g '' W ∈ nhds (g u.1) at h
    exact h
  obtain ⟨O, hOsub, hOopen, hguO⟩ :=
    _root_.mem_nhds_iff.mp himage
  let Z : Set M := c.source ∩ c ⁻¹' O
  have hZopen : IsOpen Z :=
    (continuousOn_extChartAt (I := I) (f u)).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I) (f u)) hOopen
  have hfuZ : f u ∈ Z := by
    refine ⟨mem_extChartAt_source (I := I) (f u), ?_⟩
    change c (f u) ∈ O
    rw [← hf₀_eq u]
    exact hguO
  have hZrange : Z ⊆ Set.range f := by
    intro y hy
    have hcyO : c y ∈ O := hy.2
    obtain ⟨x, hxW, hxcoord⟩ := hOsub hcyO
    have hcy :
        c y = c (f₀ x) := by
      exact hxcoord.symm
    have hyf₀ : y = f₀ x :=
      c.injOn hy.1 hxW.2 hcy
    refine ⟨⟨x, hxW.1⟩, ?_⟩
    rw [← hf₀_eq ⟨x, hxW.1⟩]
    exact hyf₀.symm
  exact Filter.mem_of_superset (hZopen.mem_nhds hfuZ) hZrange



end DifferentialGeometry.Topology

end
-- module DifferentialGeometry.Topology.FixedPoint.NoRetraction
section






open Metric Module

namespace DifferentialGeometry.Topology.FixedPoint

theorem not_exists_retraction_closedBall_sphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : 0 < finrank ℝ E) :
    ¬ ∃ r : closedBall (0 : E) 1 → sphere (0 : E) 1,
      Continuous r ∧ ∀ x : sphere (0 : E) 1,
        r ⟨x.1, sphere_subset_closedBall x.2⟩ = x := by
  rintro ⟨r, hr, hret⟩
  let : ContractibleSpace (closedBall (0 : E) 1) :=
    (convex_closedBall (0 : E) 1).contractibleSpace ⟨0, by simp⟩
  let i : C(sphere (0 : E) 1, closedBall (0 : E) 1) :=
    ⟨fun x ↦ ⟨x.1, sphere_subset_closedBall x.2⟩,
      continuous_subtype_val.subtype_mk _⟩
  by_cases hdim : finrank ℝ E = 1
  · let v := unitSpherePointOfFinrankPos (E := E) hd
    let := oneDimUnitSphere_finite hdim v
    have h := TotallyDisconnectedSpace.eq_of_continuous r hr (i v) (i (-v))
    dsimp only [i, ContinuousMap.coe_mk] at h
    rw [hret v, hret (-v)] at h
    exact unitSphere_ne_antipode v h
  · let n := finrank ℝ E - 2
    have hn : finrank ℝ E = n + 2 := by omega
    let := integralSingularHomology_subsingleton_of_contractible (n + 1)
      (by omega) (closedBall (0 : E) 1)
    let p : C(closedBall (0 : E) 1, sphere (0 : E) 1) := ⟨r, hr⟩
    have hcomp : p.comp i = ContinuousMap.id (sphere (0 : E) 1) := by
      apply ContinuousMap.ext
      exact hret
    have hmap : (integralSingularHomologyMap (n + 1) p).comp
        (integralSingularHomologyMap (n + 1) i) = LinearMap.id := by
      rw [← integralSingularHomologyMap_comp, hcomp, integralSingularHomologyMap_id]
    have hleft : Function.LeftInverse (integralSingularHomologyMap (n + 1) p)
        (integralSingularHomologyMap (n + 1) i) :=
      fun a ↦ LinearMap.congr_fun hmap a
    let := hleft.injective.subsingleton
    let : Subsingleton ℤ := (integralSphereTopHomologyEquiv n E hn).symm.injective.subsingleton
    exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

end DifferentialGeometry.Topology.FixedPoint

end
-- module DifferentialGeometry.Topology.FixedPoint.Brouwer
section






namespace DifferentialGeometry.Topology.FixedPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_fixedPoint_closedBall_of_continuous
    (f : Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1)
    (hf : Continuous f) :
    ∃ x, f x = x := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hdim
    exact ⟨⟨0, by simp⟩, Subsingleton.elim _ _⟩
  have hd : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hdim
  by_contra hfixed
  have hne : ∀ x, f x ≠ x := by
    intro x hx
    exact hfixed ⟨x, hx⟩
  exact not_exists_retraction_closedBall_sphere hd
    (exists_retraction_closedBall_sphere_of_continuous_of_no_fixedPoint f hf hne)

instance : BrouwerFixedPoint E where
  brouwer_fixed_point := exists_fixedPoint_closedBall_of_continuous

end DifferentialGeometry.Topology.FixedPoint

end
-- module DifferentialGeometry.Topology.InvarianceOfDomainManifold
section






open Set
open scoped Topology

namespace DifferentialGeometry.Topology

theorem isOpen_image_of_continuousOn_injOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E M₁]
    [TopologicalSpace M₂] [ChartedSpace E M₂]
    {U : Set M₁} (hU : IsOpen U) {f : M₁ → M₂}
    (hf : ContinuousOn f U) (hinj : Set.InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hx, rfl⟩
  let c : OpenPartialHomeomorph M₁ E := chartAt E x
  let W : Set E := c.target ∩ c.symm ⁻¹' U
  have hWopen : IsOpen W := c.isOpen_inter_preimage_symm hU
  let g : W → M₂ := fun z ↦ f (c.symm z.1)
  have hgcont : Continuous g := by
    have hcomp : ContinuousOn (f ∘ c.symm) W :=
      hf.comp (c.continuousOn_symm.mono inter_subset_left) (fun z hz ↦ hz.2)
    exact hcomp.domRestrict
  have hginj : Function.Injective g := by
    intro z w hzw
    apply Subtype.ext
    exact c.symm.injOn z.2.1 w.2.1 (hinj z.2.2 w.2.2 hzw)
  have hopen : IsOpen (range g) :=
    isOpen_range_of_isOpen_of_continuous_injective
      (modelWithCornersSelf ℝ E) hWopen g hgcont hginj
  have hxsource : x ∈ c.source := mem_chart_source E x
  have hcxW : c x ∈ W := by
    refine ⟨c.map_source hxsource, ?_⟩
    change c.symm (c x) ∈ U
    rwa [c.left_inv hxsource]
  have hpoint : f x ∈ range g :=
    ⟨⟨c x, hcxW⟩, congrArg f (c.left_inv hxsource)⟩
  apply Filter.mem_of_superset (hopen.mem_nhds hpoint)
  rintro z ⟨w, rfl⟩
  exact ⟨c.symm w.1, w.2.2, rfl⟩

end DifferentialGeometry.Topology

end

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro M₁ M₂ _ _ a₁ a₂ U f hU hf hinj
  exact @DifferentialGeometry.Topology.isOpen_image_of_continuousOn_injOn _ _ _ _ M₁ M₂ _ a₁ _ a₂ U hU f hf hinj
