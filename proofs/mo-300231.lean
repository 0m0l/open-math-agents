import OMAStatements.S_mo_300231

namespace OMA.P_mo_300231
open MeasureTheory ProbabilityTheory OMA.S_mo_300231

lemma ms (s : Set PUnit) : MeasurableSet s := Subsingleton.measurableSet

lemma ae_P {p : PUnit → Prop} (h : ∀ᵐ ω ∂P, p ω) : p PUnit.unit := by
  rw [P, ae_dirac_iff (ms _)] at h
  exact h

lemma indep_P (m1 m2 : MeasurableSpace PUnit) : Indep m1 m2 P := by
  rw [Indep_iff]
  intro t1 t2 _ _
  simp only [P, Measure.dirac_apply]
  by_cases h1 : PUnit.unit ∈ t1 <;> by_cases h2 : PUnit.unit ∈ t2 <;>
    simp [Set.indicator, h1, h2]

noncomputable def v : H := lp.single 2 0 1

lemma v_ne : v ≠ 0 := by
  intro h
  have := congrArg (fun w : H => w 0) h
  simp [v] at this

noncomputable def fz (x : H) : ℝ := by
  classical
  exact if x = 0 then 0 else 1

end OMA.P_mo_300231

open OMA.P_mo_300231 MeasureTheory ProbabilityTheory in
/-- On the one-point space everything is deterministic: take W = 0, X t = t • v, and f t x = 1_{x ≠ 0}; then f(t, X t) jumps at t = 0, and no modification can be continuous. -/
theorem OMA.solution : type_of% @OMA.S_mo_300231.main := by
  refine ⟨⟨⟨LinearIsometryEquiv.refl ℝ _⟩⟩, ?_, ⟨fun s _ => ms s⟩, ⟨le_top⟩, 1, one_pos,
    fun _ _ => 0, fun t _ => t • v, fun _ x _ => fz x, fun _ _ => v, fun _ _ _ => 0,
    ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_300231.P; infer_instance
  · refine ⟨fun _ => rfl, fun _ _ => measurable_const, fun _ => continuousOn_const, ?_⟩
    intro s _ t _ _
    refine ⟨?_, indep_P _ _⟩
    simp only [sub_self]
    rw [gaussianReal_zero_var, Measure.map_const]
    simp [OMA.S_mo_300231.P]
  · intro t _ ω
    refine ⟨intervalIntegrable_const, ?_⟩
    simp
  · intro t _ x ω
    refine ⟨intervalIntegrable_const, ?_⟩
    simp
  · rintro ⟨Z, hZ, hc⟩
    have hc' := ae_P hc
    have hY : ContinuousOn (fun t : ℝ => fz (t • v)) (Set.Icc 0 1) := by
      refine hc'.congr fun t ht => ?_
      exact ae_P (hZ t ht)
    have h := intermediate_value_Icc zero_le_one hY
    have h0 : fz ((0 : ℝ) • v) = 0 := by simp [fz]
    have h1 : fz ((1 : ℝ) • v) = 1 := by simp [fz, v_ne]
    rw [h0, h1] at h
    obtain ⟨c, _, hc2⟩ := h (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    simp only [fz] at hc2
    split_ifs at hc2 <;> norm_num at hc2
