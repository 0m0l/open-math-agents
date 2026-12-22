import OMAStatements.S_mo_321948

open OMA.S_mo_321948
open MeasureTheory
open scoped ContDiff

namespace OMA.P_mo_321948

lemma const_harmonic (w : ℝ → ℝ) (c : ℝ) : Harmonic w (fun _ => c) := by
  refine ⟨⟨contDiff_const, fun _ => rfl⟩, ?_⟩
  simp

lemma harmonic_const {w h : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hp : ∀ x, 0 < w x) (hh : Harmonic w h) : ∀ x, h x = h 0 := by
  have hd : Differentiable ℝ h := hh.1.1.differentiable (by simp)
  have hdd : Differentiable ℝ (deriv h) :=
    (contDiff_infty_iff_deriv.mp hh.1.1).2.differentiable (by simp)
  have he : h 0 = h period := by
    simpa using (hh.1.2 0).symm
  obtain ⟨z, _, hz⟩ := exists_deriv_eq_zero
    (show 0 < period by unfold period; positivity) hd.continuous.continuousOn he
  have hc := is_const_of_deriv_eq_zero (hdd.div hw (fun x => (hp x).ne')) hh.2
  have hzero : ∀ x, deriv h x = 0 := by
    intro x
    have hx : deriv h x / w x = deriv h z / w z := hc x z
    rw [hz, zero_div] at hx
    exact (div_eq_zero_iff.mp hx).resolve_right (hp x).ne'
  exact fun x => is_const_of_deriv_eq_zero hd hzero x 0

lemma integral_residual (d : ℝ) :
    (∫ x in (0 : ℝ)..period, (Real.cos x - d / 2) * (1 + d * Real.cos x)) = 0 := by
  have he : (fun x : ℝ => (Real.cos x - d / 2) * (1 + d * Real.cos x)) =
      fun x => ((1 - d ^ 2 / 2) * Real.cos x + d * Real.cos x ^ 2) - d / 2 := by
    funext x
    ring
  rw [he]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add]
  · simp [period, Real.sin_two_pi]
    ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop

lemma residual_orth (d : ℝ) (hw : ∀ x : ℝ, 0 < 1 + d * Real.cos x) :
    HarmonicOrthogonal (fun x => 1 + d * Real.cos x) (fun x => Real.cos x - d / 2) := by
  intro h hh
  have hconst := harmonic_const (w := fun x => 1 + d * Real.cos x)
    (by fun_prop) hw hh
  unfold pairing
  calc
    (∫ x in (0 : ℝ)..period, (Real.cos x - d / 2) * h x * (1 + d * Real.cos x))
      = ∫ x in (0 : ℝ)..period, h 0 * ((Real.cos x - d / 2) * (1 + d * Real.cos x)) := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only
        rw [hconst x]
        ring
    _ = 0 := by rw [intervalIntegral.integral_const_mul, integral_residual, mul_zero]

lemma positive_weight (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    0 < 1 + (t - 1 / 2) * Real.cos x := by
  have ht1 := ht.1
  have ht2 := ht.2
  have hx1 := Real.neg_one_le_cos x
  have hx2 := Real.cos_le_one x
  by_cases h : 0 ≤ t - 1 / 2
  · nlinarith [mul_nonneg h (show 0 ≤ Real.cos x + 1 by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ -(t - 1 / 2) by linarith) (show 0 ≤ 1 - Real.cos x by linarith)]

end OMA.P_mo_321948

open OMA.P_mo_321948

theorem OMA.solution : type_of% @OMA.S_mo_321948.main := by
  refine ⟨fun t x => 1 + (t - 1 / 2) * Real.cos x,
    fun t _ => (t - 1 / 2) / 2, Real.cos, fun _ => 1 / 2, 1 / 2,
    ?_, by norm_num [Set.mem_Ioo], ⟨Real.contDiff_cos, Real.cos_periodic⟩,
    ⟨contDiff_const, fun _ => rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · change ContDiff ℝ ∞ (fun z : ℝ × ℝ => 1 + (z.1 - 1 / 2) * Real.cos z.2)
      fun_prop
    · intro t ht
      refine ⟨?_, positive_weight t ht⟩
      intro x
      change 1 + (t - 1 / 2) * Real.cos (x + period) = 1 + (t - 1 / 2) * Real.cos x
      rw [period, Real.cos_periodic x]
  · intro t ht
    exact ⟨const_harmonic _ _, residual_orth _ (positive_weight t ht)⟩
  · intro t x
    ring
  · intro x
    simpa only [id_eq] using (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).div_const 2)
  · have h := residual_orth 0 (by simp)
    simpa using h
  · intro h
    have he := h (fun _ => 1) (const_harmonic _ _)
    simp [pairing, period] at he
