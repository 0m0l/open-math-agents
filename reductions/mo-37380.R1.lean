import OMAStatements.S_mo_37380
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Kuratowski

/-! Credit: @bigdegenenergy -/

namespace OMA.R_mo_37380_R1

open Topology Set Filter

universe u

/-- The convex model case gives closed contractible neighborhoods that are themselves
strongly locally contractible. It does not need the ambient ANR assumption. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    (∃ (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact C ∧ Convex ℝ C ∧ Nonempty (X ≃ₜ C)) →
    ∀ (x : X) (U : Set X), U ∈ 𝓝 x →
      ∃ V : Set X, V ∈ 𝓝 x ∧ V ⊆ U ∧ IsClosed V ∧
        ContractibleSpace V ∧ StronglyLocallyContractibleSpace V

section Convex

private theorem contractible_ball_preimage {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : IsEmbedding f)
    (hc : Convex ℝ (range f)) (x : X) {r : ℝ} (hr : 0 < r) :
    ContractibleSpace (f ⁻¹' Metric.closedBall (f x) r) := by
  let D := range f ∩ Metric.closedBall (f x) r
  have heq : f ⁻¹' D = f ⁻¹' Metric.closedBall (f x) r := by
    ext y
    exact ⟨fun hy => hy.2, fun hy => ⟨mem_range_self y, hy⟩⟩
  rw [← heq]
  exact (hf.homeomorphOfSubsetRange (s := D) inter_subset_left).contractibleSpace_iff.mpr
    ((hc.inter (convex_closedBall (f x) r)).contractibleSpace
      ⟨f x, mem_range_self x, Metric.mem_closedBall_self hr.le⟩)

private theorem slc_of_convex_range {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} (hf : IsEmbedding f)
    (hc : Convex ℝ (range f)) : StronglyLocallyContractibleSpace X := by
  refine StronglyLocallyContractibleSpace.of_bases
    (p := fun _ (r : ℝ) => 0 < r)
    (s := fun x r => f ⁻¹' Metric.closedBall (f x) r) ?_ ?_
  · intro x
    exact hf.isInducing.basis_nhds Metric.nhds_basis_closedBall
  · intro x r hr
    exact contractible_ball_preimage hf hc x hr

/-- Pull back closed convex ball sections and use the same construction within each section. -/
theorem convex_case : H1 := by
  intro X _ hmodel x U hU
  obtain ⟨n, C, _, hC, ⟨e⟩⟩ := hmodel
  let f : X → EuclideanSpace ℝ (Fin n) := Subtype.val ∘ e
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hRange : range f = C := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact (e y).property
    · intro hz
      obtain ⟨y, hy⟩ := e.surjective ⟨z, hz⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  have hConv : Convex ℝ (range f) := hRange.symm ▸ hC
  have hb : (𝓝 x).HasBasis (fun r : ℝ => 0 < r)
      (fun r => f ⁻¹' Metric.closedBall (f x) r) :=
    hf.isInducing.basis_nhds Metric.nhds_basis_closedBall
  obtain ⟨r, hr, hsub⟩ := hb.mem_iff.mp hU
  let V := f ⁻¹' Metric.closedBall (f x) r
  refine ⟨V, hb.mem_of_mem hr, hsub, Metric.isClosed_closedBall.preimage hf.continuous,
    contractible_ball_preimage hf hConv x hr, ?_⟩
  let g : V → EuclideanSpace ℝ (Fin n) := f ∘ Subtype.val
  have hg : IsEmbedding g := hf.comp IsEmbedding.subtypeVal
  have hgRange : range g = range f ∩ Metric.closedBall (f x) r := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨mem_range_self y.val, y.property⟩
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  apply slc_of_convex_range hg
  rw [hgRange]
  exact hConv.inter (convex_closedBall (f x) r)

end Convex

private theorem lc_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : LocallyContractibleSpace Y) : LocallyContractibleSpace X := by
  intro x U hU
  obtain ⟨V, hVU, hV, hnull⟩ := h (e x) (e '' U) (e.isOpenEmbedding.image_mem_nhds.mpr hU)
  have hs : e ⁻¹' V ⊆ U := by
    rw [← e.preimage_image U]
    exact preimage_mono hVU
  refine ⟨e ⁻¹' V, hs, e.continuous.continuousAt.preimage_mem_nhds hV, ?_⟩
  let a : (e ⁻¹' V) ≃ₜ V := e.subtype (fun _ => Iff.rfl)
  let b : U ≃ₜ (e '' U) := e.subtype (fun z => by
    change z ∈ U ↔ z ∈ e ⁻¹' (e '' U)
    rw [e.preimage_image])
  have hn := (hnull.comp_left ⟨a, a.continuous⟩).comp_right ⟨b.symm, b.symm.continuous⟩
  convert hn using 1
  ext z
  exact congrArg Subtype.val (b.symm_apply_apply (ContinuousMap.inclusion hs z)).symm

/-- The complementary case for compact metric ANRs without a convex Euclidean model.
Taking the spaces in `Type` suffices: a compact metric space has a homeomorphic
copy there, given by the range of the Kuratowski embedding. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X],
    (∀ (Y : Type) [MetricSpace Y] [TopologicalSpace.SeparableSpace Y] (e : X → Y),
      IsClosedEmbedding e →
        ∃ (W : Set Y) (heW : Set.range e ⊆ W), IsOpen W ∧
          ∃ r : W → X, Continuous r ∧
            ∀ x : X, r ⟨e x, heW (Set.mem_range_self x)⟩ = x) →
    (¬ ∃ (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact C ∧ Convex ℝ C ∧ Nonempty (X ≃ₜ C)) →
    ∀ (x : X) (U : Set X), U ∈ 𝓝 x →
      ∃ V : Set X, V ∈ 𝓝 x ∧ V ⊆ U ∧
        ContractibleSpace V ∧ LocallyContractibleSpace (closure V : Set X)

theorem main : H1 → H2 → type_of% @OMA.S_mo_37380.main := by
  classical
  intro h1 h2 X _ _ hANR x U hU
  let Z : Type := range (kuratowskiEmbedding X)
  let e : X ≃ₜ Z := (kuratowskiEmbedding.isometry X).isEmbedding.toHomeomorph
  letI : CompactSpace Z := e.compactSpace
  have hUZ : e '' U ∈ 𝓝 (e x) := e.isOpenEmbedding.image_mem_nhds.mpr hU
  have hz : ∃ V : Set Z, V ∈ 𝓝 (e x) ∧ V ⊆ e '' U ∧
      ContractibleSpace V ∧ LocallyContractibleSpace (closure V : Set Z) := by
    by_cases hm : ∃ (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact C ∧ Convex ℝ C ∧ Nonempty (Z ≃ₜ C)
    · obtain ⟨V, hV, hVU, hclosed, hcontract, hslc⟩ := h1 Z hm (e x) (e '' U) hUZ
      refine ⟨V, hV, hVU, hcontract, ?_⟩
      rw [hclosed.closure_eq]
      letI : StronglyLocallyContractibleSpace V := hslc
      exact StronglyLocallyContractibleSpace.locallyContractible
    · refine h2 Z ?_ hm (e x) (e '' U) hUZ
      intro Y _ _ j hj
      -- Lift the test space, apply the original ANR property, then pull back.
      let l : Y ≃ₜ ULift Y := Homeomorph.ulift.symm
      letI : TopologicalSpace.SeparableSpace (ULift Y) :=
        l.surjective.denseRange.separableSpace l.continuous
      have hk : IsClosedEmbedding (l ∘ j ∘ e) :=
        l.isClosedEmbedding.comp (hj.comp e.isClosedEmbedding)
      obtain ⟨W, hW, hWo, r, hr, hret⟩ := hANR (ULift Y) _ hk
      have hs : range j ⊆ l ⁻¹' W := by
        rintro _ ⟨z, rfl⟩
        exact hW ⟨e.symm z, by simp⟩
      let q : (l ⁻¹' W) ≃ₜ W := l.subtype (fun _ => Iff.rfl)
      refine ⟨l ⁻¹' W, hs, hWo.preimage l.continuous, e ∘ r ∘ q,
        e.continuous.comp (hr.comp q.continuous), ?_⟩
      intro z
      have hh : q ⟨j z, hs (mem_range_self z)⟩ =
          ⟨(l ∘ j ∘ e) (e.symm z), hW (mem_range_self (e.symm z))⟩ := by
        apply Subtype.ext
        change l (j z) = l (j (e (e.symm z)))
        rw [e.apply_symm_apply]
      change e (r (q ⟨j z, hs (mem_range_self z)⟩)) = z
      rw [hh, hret, e.apply_symm_apply]
  obtain ⟨V, hV, hVU, hcontract, hlc⟩ := hz
  have hs : e ⁻¹' V ⊆ U := by
    rw [← e.preimage_image U]
    exact preimage_mono hVU
  let v : (e ⁻¹' V) ≃ₜ V := e.subtype (fun _ => Iff.rfl)
  refine ⟨e ⁻¹' V, e.continuous.continuousAt.preimage_mem_nhds hV, hs,
    v.contractibleSpace_iff.mpr hcontract, ?_⟩
  rw [← e.preimage_closure]
  exact lc_of_homeomorph (e.subtype (fun _ => Iff.rfl)) hlc

end OMA.R_mo_37380_R1
