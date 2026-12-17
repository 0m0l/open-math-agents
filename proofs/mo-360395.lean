import OMAStatements.S_mo_360395
open OMA.S_mo_360395 Set MeasureTheory Filter Topology
namespace DiskJump
private noncomputable def step (y : ℝ) : ℝ := if 0 < y then 1 else 0
private theorem finiteSlit : IsFiniteMeasure (volume.restrict slit) := by
  apply isFiniteMeasure_restrict.mpr
  let B := Icc ((-1,-1) : ℝ × ℝ) (1,1)
  have hs : slit ⊆ B := by
    intro p hp
    have h : p.1^2 + p.2^2 < 1 := hp.1
    have h₁ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one p.1).mp (by nlinarith [sq_nonneg p.2]))
    have h₂ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one p.2).mp (by nlinarith [sq_nonneg p.1]))
    exact ⟨⟨h₁.1.le,h₂.1.le⟩,⟨h₁.2.le,h₂.2.le⟩⟩
  exact (lt_of_le_of_lt (measure_mono hs) isCompact_Icc.measure_lt_top).ne
private theorem step_cont {y : ℝ} (hy : y ≠ 0) : ContinuousAt step y := by
  rcases lt_or_gt_of_ne hy with h | h
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    simp [step,not_lt_of_ge hx.le]
  · apply (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx
    simp [step,hx]

private theorem onSlit : H1 slit (fun p => step p.2) := by
  let := finiteSlit
  have hm : Measurable (fun p : ℝ × ℝ => step p.2) := (measurable_const.ite (measurableSet_lt measurable_const measurable_snd) measurable_const)
  have hLp : MemLp (fun p : ℝ × ℝ => step p.2) 2 (volume.restrict slit) := by
    apply MemLp.of_bound hm.aestronglyMeasurable 1
    filter_upwards with p
    unfold step; split <;> norm_num
  refine ⟨hLp,0,0,MemLp.zero,MemLp.zero,?_,?_⟩
  · filter_upwards with y
    exact ⟨fun _ => step y,EventuallyEq.rfl,continuousOn_const,fun a b _ _ => by simp⟩
  · filter_upwards with x
    refine ⟨step,EventuallyEq.rfl,fun y hy => (step_cont hy.2).continuousWithinAt,?_⟩
    intro a b hab hI
    have he : step b = step a := by
      by_cases ha : 0 < a
      · simp [step,ha,ha.trans_le hab]
      · have hb : ¬ 0 < b := by
          intro hh
          exact (hI ⟨le_of_not_gt ha,hh.le⟩).2 rfl
        simp [step,ha,hb]
    simp [he]

private theorem fails {v : ℝ × ℝ → ℝ} (hv : H1 disk v)
    (he : EqOn v (fun p => step p.2) slit) : False := by
  obtain ⟨_,_,_,_,_,_,hvert⟩ := hv
  obtain ⟨x,hx,hsec⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo (-(1/2):ℝ) (1/2)) ≠ 0 by simp [Real.volume_Ioo])
    (ae_restrict_of_ae hvert)
  obtain ⟨g,ha,hc,_⟩ := hsec
  have inc : Icc (-(1/2):ℝ) (1/2) ⊆ {y | (x,y) ∈ disk} := by
    intro y hy
    change x^2+y^2<1
    have h1 := mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2.le)
    have h2 := mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)
    nlinarith
  have side (a b c : ℝ) (hab : a ≠ b) (hi : Icc a b ⊆ Icc (-(1/2):ℝ) (1/2))
      (hstep : ∀ y ∈ Icc a b, y ≠ 0 → step y = c) : EqOn g (fun _ => c) (Icc a b) := by
    apply Measure.eqOn_Icc_of_ae_eq volume hab _ (hc.mono (hi.trans inc)) continuousOn_const
    have hres := ae_restrict_of_ae_restrict_of_subset (hi.trans inc) ha
    filter_upwards [hres,ae_restrict_mem (μ := volume) measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne (0:ℝ))] with y hgy hy hne
    exact hgy.symm.trans ((he ⟨inc (hi hy),hne⟩).trans (hstep y hy hne))
  have hl := side (-(1/2)) 0 0 (by norm_num) (Icc_subset_Icc_right (by norm_num))
    (fun y hy _ => by simp [step,not_lt_of_ge hy.2]) (show 0 ∈ Icc (-(1/2):ℝ) 0 by constructor <;> norm_num)
  have hr := side 0 (1/2) 1 (by norm_num) (Icc_subset_Icc_left (by norm_num))
    (fun y hy hn => by simp [step,lt_of_le_of_ne hy.1 hn.symm]) (show 0 ∈ Icc (0:ℝ) (1/2) by constructor <;> norm_num)
  linarith
end DiskJump
open DiskJump in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360395.main) := by
  intro h
  obtain ⟨v,hv,he⟩ := h _ onSlit
  exact fails hv he

