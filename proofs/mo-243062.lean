import OMAStatements.S_mo_243062
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_243062.main := by
  intro V _ _ E P _ Q _ hQ
  have htr : ∀ (ω : OMA.S_mo_243062.Environment V E) (v : V) (B : Set V), MeasurableSet B →
      OMA.S_mo_243062.transition ω v B = (ω v : Measure {k : V // E v k}) {k | (k : V) ∈ B} := by
    intro ω v B hB
    unfold OMA.S_mo_243062.transition
    rw [Measure.map_apply measurable_subtype_coe hB]
    rfl
  have hsnd : Measure.map Prod.snd (P.compProd Q) = P.bind (fun ω => Q ω) := by
    have := Measure.snd_compProd P Q
    exact this
  refine ⟨?_, fun n => measurable_pi_apply n, fun n => (measurable_pi_apply n).comp measurable_snd,
    ?_, hsnd, ?_⟩
  · intro ω v
    refine ⟨?_, htr ω v⟩
    unfold OMA.S_mo_243062.transition
    exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  · intro ω n h k hne
    have h1 := hQ ω n h {k} (measurableSet_singleton k)
    have hset : {x : ℕ → V | x (n + 1) ∈ ({k} : Set V)} = {x | x (n + 1) = k} := by
      ext x
      simp
    rw [hset] at h1
    rw [h1, htr ω (h n) {k} (measurableSet_singleton k)]
    have hfin : Q ω (OMA.S_mo_243062.history n h) ≠ ⊤ := measure_ne_top _ _
    rw [mul_comm, ENNReal.mul_div_cancel_right hne hfin]
    simp
  · intro A hA
    rw [hsnd, Measure.bind_apply hA Q.measurable.aemeasurable]
