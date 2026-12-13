import OMAStatements.S_mo_140581
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_140581.main := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ {1}
  have h0 : Measurable (fun s : ℝ => (s, (0 : ℝ))) := by
    measurability
  have h1 : Measurable (fun t : ℝ => (t, (1 : ℝ))) := by
    measurability
  have hadd : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2) := by
    measurability
  have hprod : Measurable
      (Prod.map (fun s : ℝ => (s, (0 : ℝ))) (fun t : ℝ => (t, (1 : ℝ)))) := by
    measurability
  have hk : Measurable (fun p : ℝ × ℝ => (p.1 + p.2, (1 : ℝ))) := by
    measurability
  have hSmeas : MeasurableSet S := by
    exact MeasurableSet.univ.prod (measurableSet_singleton 1)
  have hvolS : volume S = 0 := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (Set.univ ×ˢ {1}) = 0
    rw [Measure.prod_prod]
    simp
  have hconv : OMA.S_mo_140581.conv =
      Measure.map (fun p : ℝ × ℝ => (p.1 + p.2, (1 : ℝ)))
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    unfold OMA.S_mo_140581.conv OMA.S_mo_140581.seg0 OMA.S_mo_140581.seg1
    rw [Measure.map_prod_map _ _ h0 h1, Measure.map_map hadd hprod]
    congr 1
    funext p
    simp [Function.comp_def]
  have hconvS : OMA.S_mo_140581.conv S = 1 := by
    rw [hconv, Measure.map_apply hk hSmeas]
    have hpre : (fun p : ℝ × ℝ => (p.1 + p.2, (1 : ℝ))) ⁻¹' S = Set.univ := by
      ext p
      simp [S]
    rw [hpre, ← Set.univ_prod_univ, Measure.prod_prod]
    simp
  intro h
  have hzero : OMA.S_mo_140581.conv S = 0 := h hvolS
  rw [hconvS] at hzero
  exact one_ne_zero hzero
