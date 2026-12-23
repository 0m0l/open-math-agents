import OMAReductions.R_mo_498060_R1

/-!
# Sphere nullity for `n`-Hausdorff-absolutely-continuous measures supported on countably many `n`-planes (`mo-498060.R1.H1`)

Proves `OMA.R_mo_498060_R1.H1`: if `0 < n`, `μ ≪ Measure.euclideanHausdorffMeasure n`, and
`μ` is concentrated on a countable union of `n`-dimensional linear subspaces `P i` of
`EuclideanSpace ℝ (Fin d)`, then `μ (Metric.sphere 0 ρ) = 0` for every `ρ : ℝ`.

Each intersection `Metric.sphere 0 ρ ∩ P i` is the isometric image of the intrinsic sphere
`Metric.sphere (0 : P i) ρ`, which has zero `n`-dimensional Hausdorff measure because
`μH[n]` is an additive Haar measure on the nontrivial `n`-dimensional normed space `P i`.
Countable subadditivity and absolute continuity transfer nullity to `μ`.
-/

namespace OMA.P_mo_498060_R1_H1

open MeasureTheory Set
open OMA.S_mo_498060 (Space)

private lemma hausdorffMeasure_sphere_inter_submodule {n d : ℕ} (hn : 0 < n)
    (Q : Submodule ℝ (Space d)) (hdim : Module.finrank ℝ Q = n) (ρ : ℝ) :
    Measure.hausdorffMeasure (n : ℝ) (Metric.sphere (0 : Space d) ρ ∩ (Q : Set (Space d))) = 0 := by
  have himg : Metric.sphere (0 : Space d) ρ ∩ (Q : Set (Space d)) =
      (Subtype.val : Q → Space d) '' Metric.sphere (0 : Q) ρ := by
    ext x
    constructor
    · rintro ⟨hxS, hxQ⟩
      refine ⟨⟨x, hxQ⟩, ?_, rfl⟩
      simpa [Metric.mem_sphere, dist_zero_right] using hxS
    · rintro ⟨⟨x, hxQ⟩, hxS, rfl⟩
      exact ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hxS, hxQ⟩
  rw [himg, isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))]
  have hnt : Nontrivial Q := Module.nontrivial_of_finrank_pos (hdim.symm ▸ hn)
  rw [← hdim]
  exact Measure.addHaar_sphere (μ := Measure.hausdorffMeasure (Module.finrank ℝ Q : ℝ)) 0 ρ

private lemma euclideanHausdorffMeasure_eq_zero_of_hausdorffMeasure_eq_zero {n d : ℕ}
    {S : Set (Space d)} (h : Measure.hausdorffMeasure (n : ℝ) S = 0) :
    Measure.euclideanHausdorffMeasure n S = 0 := by
  unfold Measure.euclideanHausdorffMeasure
  simp [h]

end OMA.P_mo_498060_R1_H1

theorem OMA.solution : OMA.R_mo_498060_R1.H1 := by
  open MeasureTheory Set OMA.S_mo_498060 OMA.P_mo_498060_R1_H1 in
  intro n d hn μ hac ⟨P, hdim, hcov⟩ ρ
  have hsub : Metric.sphere (0 : Space d) ρ ⊆
      (⋃ i, (P i : Set (Space d)))ᶜ ∪
        ⋃ i, (Metric.sphere (0 : Space d) ρ ∩ (P i : Set (Space d))) := by
    intro x hx
    by_cases hmem : x ∈ ⋃ i, (P i : Set (Space d))
    · right
      obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
      exact mem_iUnion.mpr ⟨i, hx, hi⟩
    · left
      exact hmem
  refine measure_mono_null hsub (measure_union_null hcov (measure_iUnion_null fun i => ?_))
  exact hac (euclideanHausdorffMeasure_eq_zero_of_hausdorffMeasure_eq_zero
    (hausdorffMeasure_sphere_inter_submodule hn (P i) (hdim i) ρ))
