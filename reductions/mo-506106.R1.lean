import OMAStatements.S_mo_506106
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Logic.Small.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Instances.Shrink

/-!
Credit: @bigdegenenergy.

The global-chart case admits a locally finite cover by pullbacks of ambient balls
contained in the chart image. Nonempty finite intersections are pullbacks of
nonempty bounded open convex sets. The remaining case is the one in which no
single open embedding into the model space exists. Both hypotheses are stated
in `Type`: every second-countable Hausdorff space can be copied into this
universe by encoding points by membership in a countable basis.
-/

namespace OMA.R_mo_506106_R1

open Set Topology Metric
open OMA.S_mo_506106 (LocallyEuclidean HasGoodCover)

universe u

/-- A single global chart (not necessarily onto all of coordinate space) suffices. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M]
    (f : M → Fin n → ℝ), IsOpenEmbedding f → HasGoodCover n M

/-- The complementary case: the manifold is not homeomorphic to any open
subset of its model space. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M],
    LocallyEuclidean n M → (¬ ∃ f : M → Fin n → ℝ, IsOpenEmbedding f) → HasGoodCover n M

/-- Construct the cover by choosing a locally finite family from the basis of
pullbacks of balls wholly contained in the image of the chart. -/
theorem global_chart_case : H1 := by
  classical
  intro n M _ f hf
  let E := Fin n → ℝ
  let : LocallyCompactSpace M := hf.locallyCompactSpace
  let : SecondCountableTopology M := hf.isEmbedding.secondCountableTopology
  let : T2Space M := hf.isEmbedding.t2Space
  let : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hbas (x : M) : (𝓝 x).HasBasis
      (fun r : ℝ => 0 < r ∧ ball (f x) r ⊆ range f)
      (fun r => f ⁻¹' ball (f x) r) := by
    rw [hf.isEmbedding.isInducing.nhds_eq_comap x]
    exact (nhds_basis_ball.restrict_subset (hf.isOpen_range.mem_nhds (mem_range_self x))).comap f
  obtain ⟨ι, c, r, hr, hcov, hlf⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis hbas
  let B (i : ι) : Set E := ball (f (c i)) (r i)
  let V (i : ι) : Set M := f ⁻¹' B i
  let C : Set (Set M) := range V
  have hrep (U : C) : ∃ i, V i = (U : Set M) := U.property
  choose rep hrep using hrep
  refine ⟨C, ?_, ?_, hlf.on_range, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact isOpen_ball.preimage hf.continuous
  · intro x
    have hx : x ∈ ⋃ i, V i := by
      rw [show (⋃ i, V i) = univ from hcov]
      exact mem_univ x
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨V i, mem_range_self i, hi⟩
  · intro F hF
    let A : Set E := ⋂ U ∈ F, B (rep U)
    have hpre : {x : M | ∀ U ∈ F, x ∈ (U : Set M)} = f ⁻¹' A := by
      ext x
      simp only [A, mem_ofPred_eq, mem_preimage, mem_iInter]
      exact forall₂_congr fun U _ => by rw [← hrep U]; rfl
    dsimp only
    rw [hpre]
    rintro ⟨x, hx⟩
    obtain ⟨U₀, hU₀⟩ := hF
    have hsub : A ⊆ B (rep U₀) := by
      intro y hy
      exact mem_iInter.mp (mem_iInter.mp hy U₀) hU₀
    have hrange : A ⊆ range f := hsub.trans (hr (rep U₀)).2
    have hopen : IsOpen A := isOpen_biInter_finset fun _ _ => isOpen_ball
    have hconv : Convex ℝ A := convex_iInter fun _ => convex_iInter fun _ => convex_ball ..
    have hbounded : Bornology.IsBounded A := isBounded_ball.subset hsub
    have hne : (interior A).Nonempty := by
      rw [hopen.interior_eq]
      exact ⟨f x, hx⟩
    obtain ⟨g, hg, _, _⟩ :=
      exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hbounded
    rw [hopen.interior_eq] at hg
    exact ⟨(hf.isEmbedding.homeomorphOfSubsetRange hrange).trans
      ((g.isEmbedding.homeomorphImage A).trans
        ((Homeomorph.setCongr hg).trans (Homeomorph.unitBall (E := E)).symm))⟩

/-- Pulling a good cover back by a homeomorphism preserves all its properties. -/
private theorem goodCover_pullback {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : HasGoodCover n Y) : HasGoodCover n X := by
  classical
  obtain ⟨C, hopen, hcov, hlf, hfin⟩ := h
  let W (U : C) : Set X := e ⁻¹' (U : Set Y)
  let D : Set (Set X) := range W
  have hrep (V : D) : ∃ U : C, W U = (V : Set X) := V.property
  choose rep hrep using hrep
  refine ⟨D, ?_, ?_, (hlf.preimage_continuous e.continuous).on_range, ?_⟩
  · rintro _ ⟨U, rfl⟩
    exact (hopen U U.property).preimage e.continuous
  · intro x
    obtain ⟨U, hU, hx⟩ := hcov (e x)
    exact ⟨W ⟨U, hU⟩, mem_range_self _, hx⟩
  · intro F hF
    let G := F.image rep
    let S : Set Y := {y | ∀ U ∈ G, y ∈ (U : Set Y)}
    have hpre : {x | ∀ V ∈ F, x ∈ (V : Set X)} = e ⁻¹' S := by
      ext x
      change (∀ V ∈ F, x ∈ (V : Set X)) ↔ ∀ U ∈ G, e x ∈ (U : Set Y)
      constructor
      · intro hx U hU
        obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
        change x ∈ W (rep V)
        rw [hrep V]
        exact hx V hV
      · intro hx V hV
        rw [← hrep V]
        exact hx (rep V) (Finset.mem_image.mpr ⟨V, hV, rfl⟩)
    dsimp only
    rw [hpre]
    rintro ⟨x, hx⟩
    obtain ⟨g⟩ := hfin G (hF.image rep) (show S.Nonempty from ⟨e x, hx⟩)
    have hs : S ⊆ range e := fun y _ => ⟨e.symm y, e.apply_symm_apply y⟩
    exact ⟨(e.isEmbedding.homeomorphOfSubsetRange hs).trans g⟩

private theorem locallyEuclidean_image {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : LocallyEuclidean n X) : LocallyEuclidean n Y := by
  intro y
  obtain ⟨U, V, hU, hy, hV, ⟨g⟩⟩ := h (e.symm y)
  refine ⟨e '' U, V, e.isOpenMap U hU, ⟨e.symm y, hy, e.apply_symm_apply y⟩, hV, ?_⟩
  exact ⟨(e.isEmbedding.homeomorphImage U).symm.trans g⟩

/-- Code a point by the indices of basis opens containing it. Distinct points
have distinct codes, since the basis refines the complement of a singleton. -/
private theorem small_of_secondCountable (X : Type u) [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X] : Small.{0} X := by
  classical
  obtain ⟨b, hb, _, hbasis⟩ := TopologicalSpace.exists_countable_basis (α := X)
  let : Countable b := hb.to_subtype
  obtain ⟨k, hk⟩ := Countable.exists_injective_nat b
  let code (x : X) : Set ℕ := k '' {U : b | x ∈ (U : Set X)}
  apply small_of_injective (f := code)
  intro x y hxy
  by_contra h
  obtain ⟨U, hU, hx, hy⟩ := hbasis.exists_mem_of_ne h
  have hm : k ⟨U, hU⟩ ∈ code x := ⟨⟨U, hU⟩, hx, rfl⟩
  rw [hxy] at hm
  obtain ⟨V, hV, heq⟩ := hm
  obtain rfl : V = ⟨U, hU⟩ := hk heq
  exact hy hV

/-- Pass to a small copy and split according to the existence of a global chart. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_506106.main := by
  intro h1 h2 n M _ _ _ hM
  let : Small.{0} M := small_of_secondCountable M
  let e : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  let : T2Space (Shrink.{0} M) := e.t2Space
  let : SecondCountableTopology (Shrink.{0} M) := e.symm.secondCountableTopology
  apply goodCover_pullback e
  by_cases h : ∃ f : Shrink.{0} M → Fin n → ℝ, IsOpenEmbedding f
  · obtain ⟨f, hf⟩ := h
    exact h1 n (Shrink.{0} M) f hf
  · exact h2 n (Shrink.{0} M) (locallyEuclidean_image e hM) h

end OMA.R_mo_506106_R1
