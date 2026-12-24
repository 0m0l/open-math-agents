import OMAStatements.S_mo_350269

open OMA.S_mo_350269 MeasureTheory Set Metric Filter
open scoped Topology

private theorem pointwise_nonneg {n : ℕ} {D : Set (E n)} (hD : IsOpen D)
    {g : E n → ℝ} (hg : ContinuousOn g D)
    (htest : ∀ f, Test D f → IntegrableOn (fun z => g z * f z) D ∧
      0 ≤ ∫ z in D, g z * f z) :
    ∀ y ∈ D, 0 ≤ g y := by
  intro y hy
  by_contra! hneg
  have hn := hD.mem_nhds hy
  have hc := (continuousWithinAt_iff_continuousAt hn).mp (hg y hy)
  have he : {z | z ∈ D ∧ g z < 0} ∈ 𝓝 y :=
    inter_mem hn (hc.eventually_lt continuousAt_const hneg)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  let f (z : E n) := max 0 (r / 2 - dist z y)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf0 (z : E n) : 0 ≤ f z := le_max_left _ _
  have half : closedBall y (r / 2) ⊆ ball y r := fun z hz =>
    (mem_closedBall.mp hz).trans_lt (by linarith)
  have hsub : closedBall y (r / 2) ⊆ D := fun z hz => (hball (half hz)).1
  have hzero (z : E n) (hz : z ∉ closedBall y (r / 2)) : f z = 0 := by
    exact max_eq_left (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hz)))
  obtain ⟨hint, hnonneg⟩ := htest f
    ⟨hf, hf0, closedBall y (r / 2), isCompact_closedBall _ _, hsub, hzero⟩
  have hgp (z : E n) : 0 ≤ -(g z * f z) := by
    by_cases hz : z ∈ closedBall y (r / 2)
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hball (half hz)).2.le (hf0 z))
    · simp [hzero z hz]
  have hpos : 0 < ∫ z in D, -(g z * f z) := by
    apply (integral_pos_iff_support_of_nonneg hgp hint.neg).2
    have hs : ball y (r / 2) ⊆ Function.support (fun z => -(g z * f z)) := by
      intro z hz
      have hz' := mem_ball.mp hz
      have hg' := (hball (mem_ball.mpr (hz'.trans (by linarith)))).2
      have hf' : 0 < f z := (sub_pos.mpr hz').trans_le (le_max_right _ _)
      exact (neg_pos.mpr (mul_neg_of_neg_of_pos hg' hf')).ne'
    have hm : 0 < volume (ball y (r / 2)) := measure_ball_pos volume y (by positivity)
    have hbd : ball y (r / 2) ⊆ D := ball_subset_closedBall.trans hsub
    have hm' : 0 < (volume.restrict D) (ball y (r / 2)) := by
      rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hbd]
      exact hm
    exact hm'.trans_le (measure_mono hs)
  rw [integral_neg] at hpos
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_350269.main := by
  intro n _ D hD _ s c _ _ _ cmp cmpAll k hcont hsolve x hx y hy t ht
  have reg0 : Regular (fun (_ : E n) (_ : ℝ) => 0) := by
    exact ⟨continuous_const, fun _ _ => ⟨0, by simp⟩⟩
  have heat0 (U : Set (E n)) : Heat s c U (fun _ _ => 0) := by
    intro z _ a _
    have hz : integrand s (fun (_ : E n) => 0) z = fun _ => 0 := by
      funext w
      simp [integrand]
    rw [hz]
    simpa using (hasDerivAt_const a (0 : ℝ))
  have tests (f : E n → ℝ) (hf : Test D f) :
      IntegrableOn (fun z => k x z t * f z) D ∧
      IntegrableOn (fun z => free s x z t * f z) D ∧
      0 ≤ (∫ z in D, k x z t * f z) ∧
      (∫ z in D, k x z t * f z) ≤ ∫ z in D, free s x z t * f z := by
    obtain ⟨u, v, hu, hv, eu, ev, hinit, hout, hi, hval⟩ := hsolve f hf
    have hv0 (z : E n) (a : ℝ) (ha : 0 < a) : 0 ≤ v z a :=
      cmpAll _ _ reg0 hv (heat0 univ) ev
        (fun w => (hinit w).2.symm ▸ hf.2.1 w) (by simp) z (mem_univ _) a ha
    have hu0 : 0 ≤ u x t :=
      cmp _ _ reg0 hu (heat0 D) eu
        (fun w => (hinit w).1.symm ▸ hf.2.1 w)
        (fun w hw a ha => (hout w hw a ha).ge) x hx t ht
    have huv : u x t ≤ v x t :=
      cmp _ _ hu hv eu (fun w _ => ev w (mem_univ _))
        (fun w => (hinit w).1.le.trans (hinit w).2.ge)
        (fun w hw a ha => (hout w hw a ha).le.trans (hv0 w a ha)) x hx t ht
    obtain ⟨ik, iF, hk⟩ := hi x hx t ht
    rw [hk] at hu0 huv
    rw [hval x hx t ht] at huv
    exact ⟨ik, iF, hu0, huv⟩
  constructor
  · exact pointwise_nonneg hD (hcont x hx t ht).1
      (fun f hf => ⟨(tests f hf).1, (tests f hf).2.2.1⟩) y hy
  · apply sub_nonneg.mp
    apply pointwise_nonneg hD ((hcont x hx t ht).2.sub (hcont x hx t ht).1) _ y hy
    intro f hf
    obtain ⟨ik, iF, _, hle⟩ := tests f hf
    change IntegrableOn (fun z => (free s x z t - k x z t) * f z) D ∧
      0 ≤ ∫ z in D, (free s x z t - k x z t) * f z
    simp only [sub_mul]
    exact ⟨iF.sub ik, by rw [integral_sub iF ik]; exact sub_nonneg.mpr hle⟩
