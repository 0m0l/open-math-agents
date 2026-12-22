import OMAStatements.S_mo_296574
open OMA.S_mo_296574
open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_296574.main := by
  intro p q F f hq hqp hF hf hconv a b
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let C : ℝ≥0∞ := μ Set.univ ^ (1 / q.toReal - 1 / p.toReal)
  have hμ : μ Set.univ ≠ ∞ := by
    simp [μ, Real.volume_Icc]
  have hC : C ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ hμ
    by_cases hp : p = ∞
    · simp [hp, ENNReal.toReal_nonneg]
    · have hqp' := ENNReal.toReal_mono hp hqp
      have hq' : 0 < q.toReal := ENNReal.toReal_pos (by positivity) (ne_of_lt (lt_of_le_of_lt hqp (lt_top_iff_ne_top.mpr hp)))
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hq' hqp')
  have hbound (n : ℕ) : hseminorm q (F n - f) a b ≤ hseminorm p (F n - f) a b * C := by
    unfold hseminorm
    apply iSup_le
    intro y
    let s : ℝ → ℂ := fun x => (x : ℂ) + (y.val : ℂ) * Complex.I
    have hs : Continuous s := by
      dsimp [s]
      fun_prop
    have hmaps : MapsTo s univ {z : ℂ | 0 < z.im} := by
      intro x _
      simpa [s, Complex.mul_im] using y.property
    have hg : Continuous (fun x => (F n - f) (s x)) := by
      rw [← continuousOn_univ]
      exact ((hF n).continuousOn.sub hf.continuousOn).comp hs.continuousOn hmaps
    have hmeas : AEStronglyMeasurable (fun x => (F n - f) (s x)) μ :=
      hg.aestronglyMeasurable
    have hb : eLpNorm (fun x => (F n - f) (s x)) q μ ≤
        eLpNorm (fun x => (F n - f) (s x)) p μ * C := by
      dsimp [C]
      first
      | exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqp hmeas
      | exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hmeas hqp
      | exact?
    have hslice := le_iSup (fun y : {y : ℝ // 0 < y} =>
      eLpNorm (fun x : ℝ => (F n - f) ((x : ℂ) + (y.val : ℂ) * Complex.I)) p μ) y
    apply hb.trans
    gcongr
  have ht : Tendsto (fun n => hseminorm p (F n - f) a b * C) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (hconv a b) (Or.inr hC)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) hbound
