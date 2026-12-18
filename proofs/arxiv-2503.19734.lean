import OMAStatements.S_arxiv_2503_19734
import Mathlib
open MeasureTheory Metric Set
open scoped ENNReal Pointwise
open OMA.S_arxiv_2503_19734

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19734.main := by
  intro k hk f hf
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  constructor
  · intro A hA
    simpa [surface, Space] using (Measure.toSphere_apply' (volume : Measure (Space k)) hA)
  · let e := homeomorphUnitSphereProd (Space k)
    let g := fun p : sphere (0 : Space k) 1 × Ioi (0 : ℝ) => f ((p.2 : ℝ) • (p.1 : Space k))
    have hg : Measurable g := hf.comp (by fun_prop)
    have H := (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Space k)))
    have H' := H.lintegral_comp_emb e.measurableEmbedding g
    rw [lintegral_prod_symm _ hg.aemeasurable, Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)] at H'
    have hnorm (a : ({0}ᶜ : Set (Space k))) : ‖(a : Space k)‖ ≠ 0 := norm_ne_zero_iff.mpr a.property
    simp [g, smul_smul, hnorm, Space, Pi.mul_apply] at H'
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton] at H'
    rw [← lintegral_subtype_comap measurableSet_Ioi]
    exact H'
