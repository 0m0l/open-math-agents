import OMAStatements.S_mo_378045

open OMA.S_mo_378045
open Set Filter MeasureTheory
open scoped Topology Interval

namespace OMA.P_mo_378045
open Real

noncomputable def F (p : ℝ × ℝ) : ℝ × ℝ :=
  (cos p.2 * cos p.1, cos p.2 * sin p.1)

noncomputable def s (p : ℝ × ℝ) : ℝ :=
  if 0 < cos p.2 then 1 else -1

lemma jac_eq (p : ℝ × ℝ) : jac F p = cos p.2 * sin p.2 := by
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).cos
  have hy := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).cos
  have hz := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sin
  have h := (hy.mul hx).prodMk (hy.mul hz)
  unfold jac
  change (fderiv ℝ F p (1, 0)).1 * (fderiv ℝ F p (0, 1)).2 -
    (fderiv ℝ F p (1, 0)).2 * (fderiv ℝ F p (0, 1)).1 = _
  rw [show fderiv ℝ F p = _ from h.fderiv]
  simp
  calc
    _ = cos p.2 * sin p.2 * (sin p.1 ^ 2 + cos p.1 ^ 2) := by ring
    _ = _ := by rw [sin_sq_add_cos_sq, mul_one]

lemma jac_transverse (p : ℝ × ℝ) (hp : jac F p = 0) :
    fderiv ℝ (jac F) p ≠ 0 := by
  rw [show jac F = fun q => cos q.2 * sin q.2 from funext jac_eq]
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).cos.mul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sin
  change fderiv ℝ ((fun q : ℝ × ℝ => cos q.2) * (fun q => sin q.2)) p ≠ 0
  rw [h.fderiv]
  intro hz
  have hh := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hz
  simp at hh
  rw [jac_eq] at hp
  rcases mul_eq_zero.mp hp with hcos | hsin
  · have ht := sin_sq_add_cos_sq p.2
    rw [hcos] at hh ht
    nlinarith
  · have ht := sin_sq_add_cos_sq p.2
    rw [hsin] at hh ht
    nlinarith

lemma dens (x y : ℝ) : s (x,y) * |jac F (x,y)| = cos y * |sin y| := by
  rw [jac_eq, abs_mul]
  simp only [s]
  split_ifs with h
  · rw [abs_of_pos h, one_mul]
  · rw [abs_of_nonpos (le_of_not_gt h)]
    ring

noncomputable def g (y : ℝ) : ℝ := cos y * |sin y|

lemma g_cont : Continuous g := by unfold g; fun_prop

lemma int_zero : (∫ y in (0 : ℝ)..2 * Real.pi, g y) = 0 := by
  have hshift : (∫ y in (0 : ℝ)..Real.pi, g (y + Real.pi)) = ∫ y in Real.pi..2 * Real.pi, g y := by
    rw [intervalIntegral.integral_comp_add_right]
    rw [zero_add, two_mul]
  have hneg : (fun y => g (y + Real.pi)) = fun y => -g y := by
    funext y
    simp [g, cos_add_pi, sin_add_pi]
  rw [hneg, intervalIntegral.integral_neg] at hshift
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (g_cont.intervalIntegrable 0 Real.pi) (g_cont.intervalIntegrable Real.pi (2*Real.pi)),
      ← hshift, add_neg_cancel]

end OMA.P_mo_378045

open OMA.P_mo_378045 Real

theorem OMA.solution : type_of% @OMA.S_mo_378045.main := by
  constructor
  · rintro ⟨a, ha, hn, ht, _⟩
    let b : ℝ → ℝ := fun x => a (x,0)
    have hb : Continuous b := ha.comp (continuous_id.prodMk continuous_const)
    have he : b (2*Real.pi) = -b 0 := by simpa [b, twist] using ht (0,0)
    have hp : 0 ≤ 2*Real.pi := by positivity
    rcases lt_or_gt_of_ne (hn (0,0)) with h | h
    · obtain ⟨x, _, hx⟩ := intermediate_value_Icc hp hb.continuousOn
        (show (0 : ℝ) ∈ Icc (b 0) (b (2*Real.pi)) by
          rw [he]; exact ⟨le_of_lt h, by linarith⟩)
      exact hn (x,0) hx
    · obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hp hb.continuousOn
        (show (0 : ℝ) ∈ Icc (b (2*Real.pi)) (b 0) by
          rw [he]; exact ⟨by linarith, le_of_lt h⟩)
      exact hn (x,0) hx
  · refine ⟨F, s, ?_, ?_, ?_, ?_, jac_transverse, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold F; fun_prop
    · intro p; simp [F, twist, cos_add_two_pi, sin_add_two_pi]
    · intro p; simp [F, OMA.S_mo_378045.translate, cos_add_two_pi]
    · refine ⟨(0,Real.pi/4), ?_⟩
      rw [jac_eq]
      simp only [Prod.snd, cos_pi_div_four, sin_pi_div_four]
      positivity
    · intro p; simp [s, twist]
    · intro p; simp [s, OMA.S_mo_378045.translate, cos_add_two_pi]
    · intro p hp
      rw [jac_eq] at hp
      have hc : Continuous (fun q : ℝ × ℝ => cos q.2) := by fun_prop
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hp) with h | h
      · refine ⟨Or.inr (by simp [s, not_lt_of_ge (le_of_lt h)]), ?_⟩
        have hh := hc.continuousAt.eventually_lt (continuousAt_const (x := p) (y := (0 : ℝ))) h
        filter_upwards [hh] with q hq
        simp [s, not_lt_of_ge (le_of_lt h), not_lt_of_ge (le_of_lt hq)]
      · refine ⟨Or.inl (by simp [s, h]), ?_⟩
        have hh := (continuousAt_const (x := p) (y := (0 : ℝ))).eventually_lt hc.continuousAt h
        filter_upwards [hh] with q hq
        simp [s, h, hq]
    · intro x
      simp only [dens]
      exact g_cont.intervalIntegrable _ _
    · simp only [dens]
      change IntervalIntegrable (fun _ => ∫ y in (0 : ℝ)..2*Real.pi, g y) volume _ _
      rw [int_zero]
      exact continuous_const.intervalIntegrable _ _
    · simp only [dens]
      change (∫ x in (0 : ℝ)..2*Real.pi, ∫ y in (0 : ℝ)..2*Real.pi, g y) = 0
      simp [int_zero]
