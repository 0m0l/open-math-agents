import OMAStatements.S_mo_126994

open OMA.S_mo_126994
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_126994.main := by
  classical
  intro h
  let f : Bool → Bool := fun _ => false
  have hf : Measurable f := measurable_const
  rcases h Bool Bool f hf with ⟨L, hL⟩ | ⟨R, hR⟩
  · have hb := hL.le_u_l (Measure.dirac true)
    have he := Measure.le_iff'.mp hb {true}
    rw [Measure.map_apply hf (measurableSet_singleton true)] at he
    have hp : f ⁻¹' ({true} : Set Bool) = ∅ := by
      ext x
      simp [f]
    rw [hp] at he
    simpa [Measure.dirac_apply] using he
  · have hd (b : Bool) : Measure.dirac b ≤ R (Measure.dirac false) := by
      apply (hR _ _).mp
      rw [Measure.map_dirac' hf]
    have h0 := Measure.le_iff'.mp (hd false) {false}
    have h1 := Measure.le_iff'.mp (hd true) {true}
    simp [Measure.dirac_apply] at h0 h1
    have hu := Measure.le_iff'.mp (hR.l_u_le (Measure.dirac false)) univ
    rw [Measure.map_apply hf MeasurableSet.univ] at hu
    simp only [preimage_univ, Measure.dirac_apply_of_mem (mem_univ _)] at hu
    have hdis : Disjoint ({false} : Set Bool) {true} := by simp
    have hx : R (Measure.dirac false) ({false} ∪ {true}) ≤
        R (Measure.dirac false) univ := measure_mono (subset_univ _)
    rw [measure_union hdis (measurableSet_singleton true)] at hx
    have hab := (add_le_add h0 h1).trans (hx.trans hu)
    norm_num at hab
