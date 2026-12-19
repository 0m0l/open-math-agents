import OMAStatements.S_mo_303313
import Mathlib

/-!
Disproof: for `m ≥ 4`, on `(1/2, 1/2 + 1/(4m)]` the derivatives of `x_m` and `x_{2m}` are `m`
and `2m`, so `∫_0^1 (x_m' - x_{2m}')^2 ≥ m^2 / (4m) = m/4 ≥ 1` (the integrand is nonnegative,
measurable and bounded, since both functions are Lipschitz). So the distance is at least `1`.
-/

open Real OMA.S_mo_303313

private lemma clamp_lip (u v : ℝ) :
    |max 0 (min 1 u) - max 0 (min 1 v)| ≤ |u - v| := by
  have h1 := le_abs_self (u - v)
  have h2 := neg_abs_le (u - v)
  rw [abs_le]
  constructor <;> (simp only [max_def, min_def]; split_ifs <;> linarith)

private lemma x_lip (m : ℕ) : LipschitzWith (m : NNReal) (x m) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [Real.dist_eq, x, NNReal.coe_natCast]
  refine (clamp_lip _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  ring_nf
  rfl

private lemma x_deriv (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (h1 : 1 / 2 < t) (h2 : t < 1 / 2 + 1 / m) :
    deriv (x m) t = m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hev : x m =ᶠ[nhds t] fun s => (m : ℝ) * (s - 1 / 2) := by
    filter_upwards [Ioo_mem_nhds h1 h2] with s hs
    obtain ⟨hs1, hs2⟩ := hs
    have a1 : 0 < (m : ℝ) * (s - 1 / 2) := mul_pos hm0 (by linarith)
    have a2 : (m : ℝ) * (s - 1 / 2) < 1 := by
      have : s - 1 / 2 < 1 / m := by linarith
      calc (m : ℝ) * (s - 1 / 2) < m * (1 / m) := mul_lt_mul_of_pos_left this hm0
        _ = 1 := by field_simp
    simp only [x]
    rw [min_eq_right a2.le, max_eq_right a1.le]
  rw [hev.deriv_eq]
  have := ((hasDerivAt_id t).sub_const (1 / 2)).const_mul (m : ℝ)
  simpa using this.deriv

private lemma deriv_bound (m : ℕ) (t : ℝ) : |deriv (x m) t| ≤ m := by
  have := norm_deriv_le_of_lipschitz (x₀ := t) (x_lip m)
  simpa using this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303313.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 1 one_pos
  set m := N + 4 with hmdef
  have hlt := hN m (2 * m) (by omega) (by omega) (by omega) (by omega)
  have hm : (4 : ℝ) ≤ m := by rw [hmdef]; push_cast; linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have hm0 : (0 : ℝ) < m := by linarith
  set g : ℝ → ℝ := fun t => (deriv (x m) t - deriv (x (2 * m)) t) ^ 2 with hg
  have hg0 : ∀ t, 0 ≤ g t := fun t => sq_nonneg _
  have hgi : IntervalIntegrable g MeasureTheory.volume 0 1 := by
    have hmeas : Measurable g :=
      ((measurable_deriv (x m)).sub (measurable_deriv (x (2 * m)))).pow_const 2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine MeasureTheory.Measure.integrableOn_of_bounded (M := (3 * m) ^ 2)
      measure_Ioc_lt_top.ne hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have b1 := deriv_bound m t
    have b2 := deriv_bound (2 * m) t
    push_cast at b2
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 t), hg]
    simp only
    rw [abs_le] at b1 b2
    nlinarith
  set b := (1 : ℝ) / 2 + 1 / (4 * m) with hb
  have hb1 : 1 / 2 < b := by rw [hb]; have : 0 < 1 / (4 * (m : ℝ)) := by positivity
                             linarith
  have hb2 : b ≤ 1 := by
    rw [hb]
    have : 1 / (4 * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hsub : ∫ t in (1 / 2 : ℝ)..b, g t = (m : ℝ) ^ 2 * (b - 1 / 2) := by
    have : ∫ t in (1 / 2 : ℝ)..b, g t = ∫ t in (1 / 2 : ℝ)..b, (m : ℝ) ^ 2 := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
      rw [Set.uIoc_of_le hb1.le] at ht
      obtain ⟨t1, t2⟩ := ht
      have e1 : t < 1 / 2 + 1 / (m : ℝ) := by
        have : 1 / (4 * (m : ℝ)) < 1 / m := by
          rw [div_lt_div_iff₀ (by positivity) hm0]; linarith
        linarith
      have e2 : t < 1 / 2 + 1 / ((2 * m : ℕ) : ℝ) := by
        have : 1 / (4 * (m : ℝ)) < 1 / ((2 * m : ℕ) : ℝ) := by
          push_cast
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith
      rw [hg]
      simp only
      rw [x_deriv m (by omega) t t1 e1, x_deriv (2 * m) (by omega) t t1 e2]
      push_cast
      ring
    rw [this, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hmono : ∫ t in (1 / 2 : ℝ)..b, g t ≤ ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_mono_interval (by norm_num) hb1.le hb2
      (Filter.Eventually.of_forall fun t => hg0 t) hgi
  have hB : 1 ≤ ∫ t in (0 : ℝ)..1, g t := by
    have : (m : ℝ) ^ 2 * (b - 1 / 2) = m / 4 := by
      rw [hb]; field_simp; ring
    linarith
  have hA : 0 ≤ ∫ t in (0 : ℝ)..1, (x m t - x (2 * m) t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have : 1 ≤ dist1 (x m) (x (2 * m)) := by
    rw [dist1, Real.one_le_sqrt]
    rw [hg] at hB
    linarith
  linarith
