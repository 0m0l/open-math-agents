import OMAReductions.R_mo_507347_R1_H2_R2

-- Step mo-507347.R1.H2.R2.H1: strict positivity 0 < F t on [0, infinity) for k = 3
-- Credit: @chenyangsu
-- Reuses Gaussian IBP and W_upper techniques from mo-507347.R1.H2.R1 and mo-507347.R1.H2.R1.H1

namespace OMA.P_mo_507347_R1_H2_R2_H1

open Real Filter Topology MeasureTheory ProbabilityTheory Polynomial Set Complex
open scoped BigOperators NNReal

/-! ### Section 1: Explicit Hermite polynomials He_5, He_6, roots, and real bounds -/

lemma hermite_six_poly :
    Polynomial.hermite 6 =
      Polynomial.X ^ 6 - 15 * Polynomial.X ^ 4 + 45 * Polynomial.X ^ 2 - 15 := by
  have h1 : Polynomial.hermite 1 = Polynomial.X := by
    simp [Polynomial.hermite_succ, Polynomial.hermite_zero]
  have h2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
    rw [Polynomial.hermite_succ, h1]; simp [Polynomial.derivative_X]; ring
  have h3 : Polynomial.hermite 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
    rw [Polynomial.hermite_succ, h2]; simp; ring
  have h4 : Polynomial.hermite 4 = Polynomial.X ^ 4 - 6 * Polynomial.X ^ 2 + 3 := by
    rw [Polynomial.hermite_succ, h3]; simp; ring
  have h5 : Polynomial.hermite 5 =
      Polynomial.X ^ 5 - 10 * Polynomial.X ^ 3 + 15 * Polynomial.X := by
    rw [Polynomial.hermite_succ, h4]; simp; ring
  rw [Polynomial.hermite_succ, h5]; simp; ring

lemma hermite_five_poly :
    Polynomial.hermite 5 =
      Polynomial.X ^ 5 - 10 * Polynomial.X ^ 3 + 15 * Polynomial.X := by
  have h1 : Polynomial.hermite 1 = Polynomial.X := by
    simp [Polynomial.hermite_succ, Polynomial.hermite_zero]
  have h2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
    rw [Polynomial.hermite_succ, h1]; simp [Polynomial.derivative_X]; ring
  have h3 : Polynomial.hermite 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
    rw [Polynomial.hermite_succ, h2]; simp; ring
  have h4 : Polynomial.hermite 4 = Polynomial.X ^ 4 - 6 * Polynomial.X ^ 2 + 3 := by
    rw [Polynomial.hermite_succ, h3]; simp; ring
  rw [Polynomial.hermite_succ, h4]; simp; ring

lemma H6_eq (x : ℝ) :
    OMA.S_mo_507347.H 6 x = (x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15) / Real.sqrt 720 := by
  unfold OMA.S_mo_507347.H
  rw [hermite_six_poly]
  have hfac : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfac]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]

lemma H6_even (x : ℝ) : OMA.S_mo_507347.H 6 (-x) = OMA.S_mo_507347.H 6 x := by
  rw [H6_eq, H6_eq]; ring

def P6 (y : ℝ) : ℝ := y ^ 3 - 15 * y ^ 2 + 45 * y - 15

lemma P6_continuous : Continuous P6 := by unfold P6; fun_prop

lemma exists_P6_roots :
    ∃ y1 y2 y3 : ℝ,
      (36 / 100 : ℝ) < y1 ∧ y1 < 40 / 100 ∧ P6 y1 = 0 ∧
      (350 / 100 : ℝ) < y2 ∧ y2 < 360 / 100 ∧ P6 y2 = 0 ∧
      (1104 / 100 : ℝ) < y3 ∧ y3 < 1106 / 100 ∧ P6 y3 = 0 := by
  have h1a : P6 (36 / 100) < 0 := by unfold P6; norm_num
  have h1b : 0 < P6 (40 / 100) := by unfold P6; norm_num
  obtain ⟨y1, hy1_mem, hy1_zero⟩ := intermediate_value_Icc (by norm_num : (36 / 100 : ℝ) ≤ 40 / 100)
    P6_continuous.continuousOn ⟨h1a.le, h1b.le⟩
  have h2a : 0 < P6 (350 / 100) := by unfold P6; norm_num
  have h2b : P6 (360 / 100) < 0 := by unfold P6; norm_num
  obtain ⟨y2, hy2_mem, hy2_zero⟩ := intermediate_value_Icc' (by norm_num : (350 / 100 : ℝ) ≤ 360 / 100)
    P6_continuous.continuousOn ⟨h2b.le, h2a.le⟩
  have h3a : P6 (1104 / 100) < 0 := by unfold P6; norm_num
  have h3b : 0 < P6 (1106 / 100) := by unfold P6; norm_num
  obtain ⟨y3, hy3_mem, hy3_zero⟩ := intermediate_value_Icc (by norm_num : (1104 / 100 : ℝ) ≤ 1106 / 100)
    P6_continuous.continuousOn ⟨h3a.le, h3b.le⟩
  refine ⟨y1, y2, y3, ?_, ?_, hy1_zero, ?_, ?_, hy2_zero, ?_, ?_, hy3_zero⟩
  · exact lt_of_le_of_ne hy1_mem.1 (fun h => by rw [← h] at hy1_zero; linarith)
  · exact lt_of_le_of_ne hy1_mem.2 (fun h => by rw [h] at hy1_zero; linarith)
  · exact lt_of_le_of_ne hy2_mem.1 (fun h => by rw [← h] at hy2_zero; linarith)
  · exact lt_of_le_of_ne hy2_mem.2 (fun h => by rw [h] at hy2_zero; linarith)
  · exact lt_of_le_of_ne hy3_mem.1 (fun h => by rw [← h] at hy3_zero; linarith)
  · exact lt_of_le_of_ne hy3_mem.2 (fun h => by rw [h] at hy3_zero; linarith)

noncomputable def y1 : ℝ := exists_P6_roots.choose
noncomputable def y2 : ℝ := exists_P6_roots.choose_spec.choose
noncomputable def y3 : ℝ := exists_P6_roots.choose_spec.choose_spec.choose

lemma y_roots_spec :
    (36 / 100 : ℝ) < y1 ∧ y1 < 40 / 100 ∧ P6 y1 = 0 ∧
    (350 / 100 : ℝ) < y2 ∧ y2 < 360 / 100 ∧ P6 y2 = 0 ∧
    (1104 / 100 : ℝ) < y3 ∧ y3 < 1106 / 100 ∧ P6 y3 = 0 :=
  exists_P6_roots.choose_spec.choose_spec.choose_spec

noncomputable def r1 : ℝ := Real.sqrt y1
noncomputable def r2 : ℝ := Real.sqrt y2
noncomputable def r3 : ℝ := Real.sqrt y3

lemma r1_sq : r1 ^ 2 = y1 := Real.sq_sqrt (by linarith [y_roots_spec.1])
lemma r2_sq : r2 ^ 2 = y2 := Real.sq_sqrt (by linarith [y_roots_spec.2.2.2.1])
lemma r3_sq : r3 ^ 2 = y3 := Real.sq_sqrt (by linarith [y_roots_spec.2.2.2.2.2.2.1])

lemma r1_bounds : (60 / 100 : ℝ) < r1 ∧ r1 < 64 / 100 := by
  have hy := y_roots_spec
  have hr : 0 ≤ r1 := Real.sqrt_nonneg _
  constructor <;> nlinarith [r1_sq]

lemma r2_bounds : (187 / 100 : ℝ) < r2 ∧ r2 < 190 / 100 := by
  have hy := y_roots_spec
  have hr : 0 ≤ r2 := Real.sqrt_nonneg _
  constructor <;> nlinarith [r2_sq]

lemma r3_bounds : (332 / 100 : ℝ) < r3 ∧ r3 < 333 / 100 := by
  have hy := y_roots_spec
  have hr : 0 ≤ r3 := Real.sqrt_nonneg _
  constructor <;> nlinarith [r3_sq]

lemma P6_vieta :
    y1 + y2 + y3 = 15 ∧ y1 * y2 + y2 * y3 + y3 * y1 = 45 ∧ y1 * y2 * y3 = 15 := by
  have hy := y_roots_spec
  have h1 : y1 ^ 3 - 15 * y1 ^ 2 + 45 * y1 - 15 = 0 := hy.2.2.1
  have h2 : y2 ^ 3 - 15 * y2 ^ 2 + 45 * y2 - 15 = 0 := hy.2.2.2.2.2.1
  have h3 : y3 ^ 3 - 15 * y3 ^ 2 + 45 * y3 - 15 = 0 := hy.2.2.2.2.2.2.2.2
  have hd12 : y2 - y1 ≠ 0 := by linarith [hy.2.1, hy.2.2.2.1]
  have hd13 : y3 - y1 ≠ 0 := by linarith [hy.2.1, hy.2.2.2.2.2.2.1]
  have hd23 : y3 - y2 ≠ 0 := by linarith [hy.2.2.2.2.1, hy.2.2.2.2.2.2.1]
  set a : ℝ := y1 + y2 + y3 - 15
  set b : ℝ := 45 - (y1 * y2 + y2 * y3 + y3 * y1)
  set c : ℝ := y1 * y2 * y3 - 15
  have eq1 : a * y1 ^ 2 + b * y1 + c = 0 := by
    dsimp [a, b, c]; linear_combination h1
  have eq2 : a * y2 ^ 2 + b * y2 + c = 0 := by
    dsimp [a, b, c]; linear_combination h2
  have eq3 : a * y3 ^ 2 + b * y3 + c = 0 := by
    dsimp [a, b, c]; linear_combination h3
  have e12 : a * (y2 + y1) + b = 0 :=
    mul_left_cancel₀ hd12 (by linear_combination eq2 - eq1)
  have e13 : a * (y3 + y1) + b = 0 :=
    mul_left_cancel₀ hd13 (by linear_combination eq3 - eq1)
  have ha : a = 0 := mul_left_cancel₀ hd23 (by linear_combination e13 - e12)
  have hb : b = 0 := by linear_combination e12 - ha * (y2 + y1)
  have hc : c = 0 := by linear_combination eq1 - ha * y1 ^ 2 - hb * y1
  exact ⟨by linarith, by linarith, by linarith⟩

lemma He6_factor_C (z : ℂ) :
    z ^ 6 - 15 * z ^ 4 + 45 * z ^ 2 - 15 =
      (z - (r3 : ℂ)) * (z + (r3 : ℂ)) * (z - (r2 : ℂ)) * (z + (r2 : ℂ)) *
        (z - (r1 : ℂ)) * (z + (r1 : ℂ)) := by
  obtain ⟨hv1, hv2, hv3⟩ := P6_vieta
  have hv1C : (y1 : ℂ) + (y2 : ℂ) + (y3 : ℂ) = 15 := by exact_mod_cast hv1
  have hv2C : (y1 : ℂ) * (y2 : ℂ) + (y2 : ℂ) * (y3 : ℂ) + (y3 : ℂ) * (y1 : ℂ) = 45 := by
    exact_mod_cast hv2
  have hv3C : (y1 : ℂ) * (y2 : ℂ) * (y3 : ℂ) = 15 := by exact_mod_cast hv3
  have hr1C : (r1 : ℂ) ^ 2 = (y1 : ℂ) := by exact_mod_cast r1_sq
  have hr2C : (r2 : ℂ) ^ 2 = (y2 : ℂ) := by exact_mod_cast r2_sq
  have hr3C : (r3 : ℂ) ^ 2 = (y3 : ℂ) := by exact_mod_cast r3_sq
  have h1 : (z - (r3 : ℂ)) * (z + (r3 : ℂ)) * (z - (r2 : ℂ)) * (z + (r2 : ℂ)) *
      (z - (r1 : ℂ)) * (z + (r1 : ℂ)) =
      (z ^ 2 - (r3 : ℂ) ^ 2) * (z ^ 2 - (r2 : ℂ) ^ 2) * (z ^ 2 - (r1 : ℂ) ^ 2) := by ring
  rw [h1, hr1C, hr2C, hr3C]
  linear_combination (z ^ 4) * hv1C - (z ^ 2) * hv2C + hv3C

lemma He6_factor_R (x : ℝ) :
    x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15 =
      (x ^ 2 - y3) * (x ^ 2 - y2) * (x ^ 2 - y1) := by
  obtain ⟨hv1, hv2, hv3⟩ := P6_vieta
  linear_combination (x ^ 4) * hv1 - (x ^ 2) * hv2 + hv3

lemma sqrt720_bounds : (26 : ℝ) < Real.sqrt 720 ∧ Real.sqrt 720 < 2684 / 100 := by
  have hs : 0 ≤ Real.sqrt 720 := Real.sqrt_nonneg _
  have hsq : Real.sqrt 720 ^ 2 = 720 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

lemma H6_le_one {x : ℝ} (hx : |x| ≤ r3) : OMA.S_mo_507347.H 6 x ≤ 1 := by
  rw [H6_eq]
  have hs : 0 < Real.sqrt 720 := by linarith [sqrt720_bounds.1]
  rw [div_le_one hs]
  have hx2 : x ^ 2 ≤ y3 := by
    have h1 : x ^ 2 ≤ r3 ^ 2 := by nlinarith [abs_le.mp hx]
    rwa [r3_sq] at h1
  have hy := y_roots_spec
  by_cases hle : x ^ 2 ≤ 4
  · set u : ℝ := x ^ 2 - 2
    have hu : u ≤ 2 := by linarith
    have hid : 26 - (x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15) =
        (2 - u) * (u ^ 2 + 1) + 7 * (u + 2 / 7) ^ 2 + 3 / 7 := by dsimp [u]; ring
    have hpos : 0 < 26 - (x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15) := by
      rw [hid]; nlinarith [sq_nonneg u, sq_nonneg (u + 2 / 7)]
    linarith [sqrt720_bounds.1]
  · push Not at hle
    have hneg : x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15 ≤ 0 := by
      rw [He6_factor_R]
      have h1 : x ^ 2 - y3 ≤ 0 := by linarith
      have h2 : 0 ≤ x ^ 2 - y2 := by linarith [hy.2.2.2.2.1]
      have h3 : 0 ≤ x ^ 2 - y1 := by linarith [hy.2.1]
      nlinarith [mul_nonneg h2 h3]
    linarith [sqrt720_bounds.1]

lemma H6_nonpos_lobe0 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ r1) : OMA.S_mo_507347.H 6 x ≤ 0 := by
  rw [H6_eq, He6_factor_R]
  have hs : 0 < Real.sqrt 720 := by linarith [sqrt720_bounds.1]
  refine div_nonpos_of_nonpos_of_nonneg ?_ hs.le
  have hx2 : x ^ 2 ≤ y1 := by rw [← r1_sq]; nlinarith
  have hy := y_roots_spec
  have h1 : x ^ 2 - y1 ≤ 0 := by linarith
  have h2 : x ^ 2 - y2 ≤ 0 := by linarith [hy.2.1, hy.2.2.2.1]
  have h3 : x ^ 2 - y3 ≤ 0 := by linarith [hy.2.1, hy.2.2.2.2.2.2.1]
  nlinarith [mul_nonneg_of_nonpos_of_nonpos h3 h2]

lemma H6_nonneg_lobe1 {x : ℝ} (hx1 : r1 ≤ x) (hx2 : x ≤ r2) : 0 ≤ OMA.S_mo_507347.H 6 x := by
  rw [H6_eq, He6_factor_R]
  have hs : 0 < Real.sqrt 720 := by linarith [sqrt720_bounds.1]
  refine div_nonneg ?_ hs.le
  have hr1 : 0 ≤ r1 := Real.sqrt_nonneg _
  have hlo : y1 ≤ x ^ 2 := by rw [← r1_sq]; nlinarith
  have hhi : x ^ 2 ≤ y2 := by rw [← r2_sq]; nlinarith
  have hy := y_roots_spec
  have h1 : 0 ≤ x ^ 2 - y1 := by linarith
  have h2 : x ^ 2 - y2 ≤ 0 := by linarith
  have h3 : x ^ 2 - y3 ≤ 0 := by linarith [hy.2.2.2.2.1, hy.2.2.2.2.2.2.1]
  nlinarith [mul_nonneg_of_nonpos_of_nonpos h3 h2]

lemma H6_nonpos_lobe2 {x : ℝ} (hx2 : r2 ≤ x) (hx3 : x ≤ r3) : OMA.S_mo_507347.H 6 x ≤ 0 := by
  rw [H6_eq, He6_factor_R]
  have hs : 0 < Real.sqrt 720 := by linarith [sqrt720_bounds.1]
  refine div_nonpos_of_nonpos_of_nonneg ?_ hs.le
  have hr2 : 0 ≤ r2 := Real.sqrt_nonneg _
  have hlo : y2 ≤ x ^ 2 := by rw [← r2_sq]; nlinarith
  have hhi : x ^ 2 ≤ y3 := by rw [← r3_sq]; nlinarith
  have hy := y_roots_spec
  have h1 : 0 ≤ x ^ 2 - y1 := by linarith [hy.2.1, hy.2.2.2.1]
  have h2 : 0 ≤ x ^ 2 - y2 := by linarith
  have h3 : x ^ 2 - y3 ≤ 0 := by linarith
  nlinarith [mul_nonneg h2 h1]

lemma H6_nonneg_ext {x : ℝ} (hx3 : r3 ≤ x) : 0 ≤ OMA.S_mo_507347.H 6 x := by
  rw [H6_eq, He6_factor_R]
  have hs : 0 < Real.sqrt 720 := by linarith [sqrt720_bounds.1]
  refine div_nonneg ?_ hs.le
  have hr3 : 0 ≤ r3 := Real.sqrt_nonneg _
  have hlo : y3 ≤ x ^ 2 := by rw [← r3_sq]; nlinarith
  have hy := y_roots_spec
  have h1 : 0 ≤ x ^ 2 - y1 := by linarith [hy.2.1, hy.2.2.2.2.2.2.1]
  have h2 : 0 ≤ x ^ 2 - y2 := by linarith [hy.2.2.2.2.1, hy.2.2.2.2.2.2.1]
  have h3 : 0 ≤ x ^ 2 - y3 := by linarith
  exact mul_nonneg (mul_nonneg h3 h2) h1

lemma H6_neg_peak {x : ℝ} (hlo : (27 / 10 : ℝ) ≤ x) (hhi : x ≤ 3) :
    (27 / 8 : ℝ) ≤ -OMA.S_mo_507347.H 6 x := by
  rw [H6_eq]
  have hs : 0 < Real.sqrt 720 := by linarith [sqrt720_bounds.1]
  have hs27 : Real.sqrt 720 < 27 := by linarith [sqrt720_bounds.2]
  rw [← neg_div, le_div_iff₀ hs]
  set u : ℝ := x ^ 2 - 8
  have hulo : -(75 / 100 : ℝ) ≤ u := by dsimp [u]; nlinarith
  have huhi : u ≤ 1 := by dsimp [u]; nlinarith
  have hid : x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15 + 92 =
      -11 - 3 * u + 9 * u ^ 2 + u ^ 3 := by dsimp [u]; ring
  have hle : x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15 ≤ -92 := by
    have hneg : -11 - 3 * u + 9 * u ^ 2 + u ^ 3 ≤ 0 := by
      rcases le_or_gt u 0 with hu0 | hu0
      · have hu2 : u ^ 2 ≤ (75 / 100 : ℝ) ^ 2 := by nlinarith
        have hu3 : u ^ 3 ≤ 0 := by nlinarith [sq_nonneg u]
        nlinarith
      · have hu2 : u ^ 2 ≤ 1 := by nlinarith
        have hu3 : u ^ 3 ≤ 1 := by nlinarith
        nlinarith
    linarith
  nlinarith

lemma He5_r3_lb : (8791 / 100 : ℝ) ≤ r3 ^ 5 - 10 * r3 ^ 3 + 15 * r3 := by
  have hr3 := r3_bounds.1
  have hy3 := y_roots_spec.2.2.2.2.2.2.1
  have h1 : r3 ^ 5 - 10 * r3 ^ 3 + 15 * r3 = r3 * (y3 ^ 2 - 10 * y3 + 15) := by
    rw [← r3_sq]; ring
  rw [h1]
  have h2 : (2648 / 100 : ℝ) ≤ y3 ^ 2 - 10 * y3 + 15 := by nlinarith
  nlinarith

/-! ### Section 2: Gaussian IBP, W_upper, and Regime 1 (t in [0, 2]) -/

lemma derivative_hermite_succ : ∀ n : ℕ,
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      ((n + 1 : ℕ) : ℤ[X]) * Polynomial.hermite n
  | 0 => by simp [Polynomial.hermite_zero]
  | n + 1 => by
    rw [Polynomial.hermite_succ (n + 1)]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
      one_mul, derivative_hermite_succ n, Polynomial.derivative_natCast, zero_mul, zero_add]
    rw [Polynomial.hermite_succ n]
    push_cast
    ring

lemma Q_zero : (Polynomial.hermite 0).map (Int.castRingHom ℝ) = 1 := by
  simp [Polynomial.hermite_zero]

lemma Q_succ (a : ℕ) : (Polynomial.hermite (a + 1)).map (Int.castRingHom ℝ) =
    Polynomial.X * (Polynomial.hermite a).map (Int.castRingHom ℝ) -
      Polynomial.derivative ((Polynomial.hermite a).map (Int.castRingHom ℝ)) := by
  simp [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.derivative_map]

lemma derivative_Q (e : ℕ) :
    Polynomial.derivative ((Polynomial.hermite e).map (Int.castRingHom ℝ)) =
      (e : ℝ[X]) * (Polynomial.hermite (e - 1)).map (Int.castRingHom ℝ) := by
  rcases e with _ | e
  · simp
  · rw [Polynomial.derivative_map, derivative_hermite_succ, Polynomial.map_mul,
      Polynomial.map_natCast, Nat.add_sub_cancel]

lemma integrable_eval (f : ℝ[X]) : Integrable (fun x => f.eval x) (gaussianReal 0 1) := by
  have hpow : ∀ i : ℕ, Integrable (fun x : ℝ => x ^ i) (gaussianReal 0 1) := by
    intro i
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (i : ENNReal)
      (ENNReal.natCast_ne_top i)).integrable_norm_pow'
    refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simp [norm_pow]
  have hf : (fun x => f.eval x) =
      fun x => ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i := by
    funext x
    exact Polynomial.eval_eq_sum_range x
  rw [hf]
  exact integrable_finsetSum _ fun i _ => (hpow i).const_mul _

lemma exists_L : ∃ L : ℝ[X] →ₗ[ℝ] ℝ, ∀ f : ℝ[X], L f = ∫ x, f.eval x ∂(gaussianReal 0 1) :=
  ⟨{ toFun := fun f => ∫ x, f.eval x ∂(gaussianReal 0 1)
     map_add' := fun f g => by
       simp only [Polynomial.eval_add]
       exact integral_add (integrable_eval f) (integrable_eval g)
     map_smul' := fun c f => by
       simp only [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply]
       exact integral_const_mul c _ }, fun _ => rfl⟩

lemma L_X_mul (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : ∀ f : ℝ[X], L f = ∫ x, f.eval x ∂(gaussianReal 0 1))
    (f : ℝ[X]) : L (Polynomial.X * f) = L (Polynomial.derivative f) := by
  set φ : ℝ → ℝ := fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) with hφ
  have hpdf : gaussianPDFReal 0 1 = φ := by
    funext x; simp [gaussianPDFReal, hφ]
  have key : ∀ g : ℝ[X], L g = ∫ x, φ x * g.eval x := by
    intro g
    rw [hL, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0), hpdf]
    rfl
  have hint : ∀ g : ℝ[X], Integrable (fun x => g.eval x * φ x) := by
    intro g
    have h := integrable_eval g
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [toReal_gaussianPDF, hpdf, smul_eq_mul]
    ring
  have hder : ∀ x : ℝ, HasDerivAt φ (-x * φ x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x :=
      (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by norm_num; ring)
    have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    rw [hφ]
    exact h2.congr_deriv (by beta_reduce; ring)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => f.eval x) (v := φ) (u' := fun x => (Polynomial.derivative f).eval x)
    (v' := fun x => -x * φ x)
    (fun x _ => Polynomial.hasDerivAt f x) (fun x _ => hder x)
    ((hint (-(Polynomial.X * f))).congr (ae_of_all _ fun x => by simp [Polynomial.eval_mul]; ring))
    ((hint (Polynomial.derivative f)).congr (ae_of_all _ fun x => by simp))
    ((hint f).congr (ae_of_all _ fun x => by simp))
  rw [key, key]
  calc ∫ x, φ x * (Polynomial.X * f).eval x = -∫ x, f.eval x * (-x * φ x) := by
        rw [← integral_neg]; congr 1; funext x; simp [Polynomial.eval_mul]; ring
    _ = ∫ x, (Polynomial.derivative f).eval x * φ x := by rw [hibp, neg_neg]
    _ = ∫ x, φ x * (Polynomial.derivative f).eval x := by congr 1; funext x; ring

lemma L_natCast_mul (L : ℝ[X] →ₗ[ℝ] ℝ) (n : ℕ) (f : ℝ[X]) :
    L ((n : ℝ[X]) * f) = (n : ℝ) * L f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

lemma L_shift (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hLX : ∀ f : ℝ[X], L (Polynomial.X * f) = L (Polynomial.derivative f))
    (a : ℕ) (G : ℝ[X]) :
    L ((Polynomial.hermite (a + 1)).map (Int.castRingHom ℝ) * G) =
      L ((Polynomial.hermite a).map (Int.castRingHom ℝ) * Polynomial.derivative G) := by
  have h1 : (Polynomial.hermite (a + 1)).map (Int.castRingHom ℝ) * G =
      Polynomial.X * ((Polynomial.hermite a).map (Int.castRingHom ℝ) * G) -
        Polynomial.derivative ((Polynomial.hermite a).map (Int.castRingHom ℝ)) * G := by
    rw [Q_succ]; ring
  rw [h1, map_sub, hLX, Polynomial.derivative_mul, map_add]
  ring

lemma expand_W (Q : ℕ → ℝ[X]) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hQd : ∀ e : ℕ, Polynomial.derivative (Q e) = (e : ℝ[X]) * Q (e - 1))
    (hshift : ∀ (a : ℕ) (G : ℝ[X]), L (Q (a + 1) * G) = L (Q a * Polynomial.derivative G))
    (a : ℕ) (E : Multiset ℕ) :
    L ((((a + 1) ::ₘ E).map Q).prod) =
      (E.map fun e : ℕ => (e : ℝ) * L (((a ::ₘ (e - 1) ::ₘ E.erase e)).map Q).prod).sum := by
  rw [Multiset.map_cons, Multiset.prod_cons, hshift, Polynomial.derivative_prod,
    ← Multiset.sum_map_mul_left, map_multiset_sum, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro e _
  simp only [Function.comp_apply, hQd, Multiset.map_cons, Multiset.prod_cons]
  rw [← L_natCast_mul L]
  exact congrArg L (by ring)

lemma W_nonneg (Q : ℕ → ℝ[X]) (L : ℝ[X] →ₗ[ℝ] ℝ) (hQ0 : Q 0 = 1)
    (hQd : ∀ e : ℕ, Polynomial.derivative (Q e) = (e : ℝ[X]) * Q (e - 1)) (hL1 : L 1 = 1)
    (hshift : ∀ (a : ℕ) (G : ℝ[X]), L (Q (a + 1) * G) = L (Q a * Polynomial.derivative G)) :
    ∀ N : ℕ, ∀ D : Multiset ℕ, D.sum = N → 0 ≤ L (D.map Q).prod := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro D hDN
  classical
  by_cases hz : ∀ z ∈ D, z = 0
  · have hD1 : D.map Q = D.map fun _ => (1 : ℝ[X]) :=
      Multiset.map_congr rfl fun z hz' => by rw [hz z hz', hQ0]
    rw [hD1]; simp [hL1]
  have hex : ∃ z ∈ D, z ≠ 0 := by
    by_contra hcon; exact hz fun z hz' => by by_contra hne; exact hcon ⟨z, hz', hne⟩
  obtain ⟨z0, hz0, hz0ne⟩ := hex
  obtain ⟨a, rfl⟩ : ∃ a, z0 = a + 1 := ⟨z0 - 1, by omega⟩
  set E := D.erase (a + 1)
  have hDE : D = (a + 1) ::ₘ E := (Multiset.cons_erase hz0).symm
  have hN : N = a + 1 + E.sum := by rw [← hDN, hDE, Multiset.sum_cons]
  rw [hDE, expand_W Q L hQd hshift]
  apply Multiset.sum_nonneg
  intro y hy
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hy
  rcases Nat.eq_zero_or_pos e with he0 | he0
  · simp [he0]
  apply mul_nonneg (Nat.cast_nonneg _)
  refine ih _ ?_ _ rfl
  have h1 := Multiset.sum_erase he
  rw [Multiset.sum_cons, Multiset.sum_cons]; omega

lemma W_upper (Q : ℕ → ℝ[X]) (L : ℝ[X] →ₗ[ℝ] ℝ) (hQ0 : Q 0 = 1)
    (hQd : ∀ e : ℕ, Polynomial.derivative (Q e) = (e : ℝ[X]) * Q (e - 1)) (hL1 : L 1 = 1)
    (hshift : ∀ (a : ℕ) (G : ℝ[X]), L (Q (a + 1) * G) = L (Q a * Polynomial.derivative G))
    (j : ℕ) (g : ℕ → ℝ) (hg0 : 1 ≤ g 0)
    (hg : ∀ n M : ℕ, 1 ≤ M → 2 * (n + 1) ≤ j * M → M ≤ 2 * (n + 1) →
      (2 * ((n : ℝ) + 1) - (M : ℝ)) * g n ≤ g (n + 1)) :
    ∀ n : ℕ, ∀ D : Multiset ℕ, Multiset.card D ≤ j → D.sum = 2 * n →
      L (D.map Q).prod ≤ g n := by
  intro n
  induction n with
  | zero =>
    intro D _ hD
    have hz : ∀ z ∈ D, z = 0 := fun z hz => by have := Multiset.le_sum_of_mem hz; omega
    have hD1 : D.map Q = D.map fun _ => (1 : ℝ[X]) :=
      Multiset.map_congr rfl fun z hz' => by rw [hz z hz', hQ0]
    rw [hD1]; simpa [hL1] using hg0
  | succ n ih =>
    intro D hcard hD
    classical
    have hex : ∃ z ∈ D, z ≠ 0 := by
      by_contra hcon
      have hall : ∀ z ∈ D, z = 0 := fun z hz => by by_contra hne; exact hcon ⟨z, hz, hne⟩
      have := Multiset.sum_eq_zero hall; omega
    obtain ⟨z0, hz0, hz0ne⟩ := hex
    have hne : D.toFinset.Nonempty := ⟨z0, Multiset.mem_toFinset.mpr hz0⟩
    obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image D.toFinset id hne
    rw [Multiset.mem_toFinset] at hM
    have hMmax' : ∀ z ∈ D, z ≤ M := fun z hz => hMmax z (Multiset.mem_toFinset.mpr hz)
    obtain ⟨a, rfl⟩ : ∃ a, M = a + 1 := ⟨M - 1, by have := hMmax' z0 hz0; omega⟩
    set E := D.erase (a + 1)
    have hDE : D = (a + 1) ::ₘ E := (Multiset.cons_erase hM).symm
    have hsumE : a + 1 + E.sum = 2 * (n + 1) := by rw [← hD, hDE, Multiset.sum_cons]
    have hcardD : Multiset.card D = Multiset.card E + 1 := by rw [hDE, Multiset.card_cons]
    have hcardM : 2 * (n + 1) ≤ j * (a + 1) := by
      have h1 : D.sum ≤ Multiset.card D • (a + 1) :=
        Multiset.sum_le_card_nsmul D (a + 1) hMmax'
      rw [hD, smul_eq_mul] at h1
      exact le_trans h1 (Nat.mul_le_mul_right _ hcard)
    rw [hDE, expand_W Q L hQd hshift]
    have hterm : ∀ e ∈ E, (e : ℝ) * L (((a ::ₘ (e - 1) ::ₘ E.erase e)).map Q).prod ≤
        (e : ℝ) * g n := by
      intro e he
      rcases Nat.eq_zero_or_pos e with he0 | he0
      · rw [he0]; simp
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply ih
      · have h1 : 1 ≤ Multiset.card E := Multiset.card_pos_iff_exists_mem.mpr ⟨e, he⟩
        simp only [Multiset.card_cons, Multiset.card_erase_of_mem he, Nat.pred_eq_sub_one]; omega
      · rw [Multiset.sum_cons, Multiset.sum_cons]
        have := Multiset.sum_erase he; omega
    have hcast : ((E.sum : ℕ) : ℝ) = 2 * ((n : ℝ) + 1) - ((a + 1 : ℕ) : ℝ) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) hsumE
      push_cast at h ⊢; linarith
    calc (E.map fun e : ℕ => (e : ℝ) * L (((a ::ₘ (e - 1) ::ₘ E.erase e)).map Q).prod).sum
        ≤ (E.map fun e : ℕ => (e : ℝ) * g n).sum := Multiset.sum_map_le_sum_map _ _ hterm
      _ = ((E.sum : ℕ) : ℝ) * g n := by
          rw [Multiset.sum_map_mul_right, Nat.cast_multiset_sum]
      _ = (2 * ((n : ℝ) + 1) - ((a + 1 : ℕ) : ℝ)) * g n := by rw [hcast]
      _ ≤ g (n + 1) := hg n (a + 1) (by omega) hcardM (by omega)

noncomputable def wfac (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, ((2 * (i : ℝ) + 1) / (2 * (i : ℝ) + 2))

lemma wfac_zero : wfac 0 = 1 := by simp [wfac]

lemma wfac_succ (n : ℕ) : wfac (n + 1) = wfac n * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) := by
  unfold wfac; rw [Finset.prod_range_succ]

lemma wfac_pos (n : ℕ) : 0 < wfac n := Finset.prod_pos fun i _ => by positivity

lemma wfac_antitone : Antitone wfac := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [wfac_succ]
  have hle : (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  exact mul_le_of_le_one_right (wfac_pos n).le hle

lemma wfac_two : wfac 2 = 3 / 8 := by
  rw [wfac_succ, wfac_succ, wfac_zero]; norm_num

lemma wfac_four : wfac 4 = 35 / 128 := by
  rw [wfac_succ, wfac_succ, wfac_two]; norm_num

noncomputable def gU (j m : ℕ) : ℝ :=
  2 ^ m * (m.factorial : ℝ) * wfac (min m (j - 1)) * (1 - 1 / (j : ℝ)) ^ (m - (j - 1))

lemma gU_step (j : ℕ) (hj : 2 ≤ j) (n M : ℕ) (hM1 : 1 ≤ M) (hM : 2 * (n + 1) ≤ j * M)
    (_h : M ≤ 2 * (n + 1)) :
    (2 * ((n : ℝ) + 1) - (M : ℝ)) * gU j n ≤ gU j (n + 1) := by
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMr : 2 * ((n : ℝ) + 1) ≤ (j : ℝ) * M := by exact_mod_cast hM
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h1j : (0 : ℝ) ≤ 1 - 1 / (j : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  by_cases h : n + 1 ≤ j - 1
  · have e0 : gU j n = 2 ^ n * (n.factorial : ℝ) * wfac n := by
      unfold gU
      rw [min_eq_left (by omega : n ≤ j - 1), Nat.sub_eq_zero_of_le (by omega : n ≤ j - 1),
        pow_zero, mul_one]
    have hfrac : 2 * ((n : ℝ) + 1) * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) =
        2 * (n : ℝ) + 1 := by
      rw [mul_div_assoc', div_eq_iff (by positivity)]; ring
    have e1 : gU j (n + 1) = (2 * (n : ℝ) + 1) * (2 ^ n * (n.factorial : ℝ) * wfac n) := by
      unfold gU
      rw [min_eq_left h, Nat.sub_eq_zero_of_le h, pow_zero, mul_one, wfac_succ, hfac, pow_succ]
      linear_combination (2 ^ n * (n.factorial : ℝ) * wfac n) * hfrac
    rw [e0, e1]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) (wfac_pos n).le)
  · have h' : j - 1 ≤ n := by omega
    have e0 : gU j n = 2 ^ n * (n.factorial : ℝ) * wfac (j - 1) *
        (1 - 1 / (j : ℝ)) ^ (n - (j - 1)) := by
      unfold gU; rw [min_eq_right h']
    have e1 : gU j (n + 1) = (2 * ((n : ℝ) + 1) * (1 - 1 / (j : ℝ))) *
        (2 ^ n * (n.factorial : ℝ) * wfac (j - 1) * (1 - 1 / (j : ℝ)) ^ (n - (j - 1))) := by
      unfold gU
      rw [min_eq_right (by omega : j - 1 ≤ n + 1),
        show n + 1 - (j - 1) = (n - (j - 1)) + 1 by omega, hfac, pow_succ, pow_succ]
      ring
    rw [e0, e1]
    have hX : 0 ≤ 2 ^ n * (n.factorial : ℝ) * wfac (j - 1) *
        (1 - 1 / (j : ℝ)) ^ (n - (j - 1)) :=
      mul_nonneg (mul_nonneg (by positivity) (wfac_pos _).le) (pow_nonneg h1j _)
    apply mul_le_mul_of_nonneg_right _ hX
    have h2 : 2 * ((n : ℝ) + 1) / (j : ℝ) ≤ M := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have e2 : 2 * ((n : ℝ) + 1) * (1 - 1 / (j : ℝ)) =
        2 * ((n : ℝ) + 1) - 2 * ((n : ℝ) + 1) / (j : ℝ) := by ring
    rw [e2]; linarith

lemma moment_H6_nonneg_and_upper (m : ℕ) (hm : 2 ≤ m) :
    0 ≤ ∫ x, (OMA.S_mo_507347.H 6 x) ^ m ∂(gaussianReal 0 1) ∧
    ∫ x, (OMA.S_mo_507347.H 6 x) ^ m ∂(gaussianReal 0 1) ≤
      (8 / Real.sqrt 720) ^ m * ((3 * m).factorial : ℝ) * wfac (m - 1) *
        (1 - 1 / (m : ℝ)) ^ (2 * m + 1) := by
  obtain ⟨L, hL⟩ := exists_L
  set Q : ℕ → ℝ[X] := fun a => (Polynomial.hermite a).map (Int.castRingHom ℝ)
  have hL1 : L 1 = 1 := by simp [hL]
  have hsh : ∀ a G, L (Q (a + 1) * G) = L (Q a * Polynomial.derivative G) :=
    L_shift L (L_X_mul L hL)
  have hfac6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  have hint : ∫ x, (OMA.S_mo_507347.H 6 x) ^ m ∂(gaussianReal 0 1) =
      L (Q 6 ^ m) / Real.sqrt 720 ^ m := by
    rw [hL, ← integral_div]
    congr 1; funext x
    simp only [OMA.S_mo_507347.H, hfac6, Q, Polynomial.eval_pow, div_pow,
      Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq]
  rw [hint]
  have hD : ((Multiset.replicate m 6).map Q).prod = Q 6 ^ m := by
    simp [Multiset.map_replicate, Multiset.prod_replicate]
  have hW0 : 0 ≤ L (Q 6 ^ m) := by
    rw [← hD]
    exact W_nonneg Q L Q_zero derivative_Q hL1 hsh (6 * m) (Multiset.replicate m 6)
      (by simp [Multiset.sum_replicate]; ring)
  have hWub : L (Q 6 ^ m) ≤ gU m (3 * m) := by
    rw [← hD]
    refine W_upper Q L Q_zero derivative_Q hL1 hsh m (gU m) (by simp [gU, wfac_zero])
      (gU_step m hm) (3 * m) (Multiset.replicate m 6) (by simp)
      (by simp [Multiset.sum_replicate]; ring)
  have hspos : 0 < Real.sqrt 720 := by linarith [sqrt720_bounds.1]
  refine ⟨div_nonneg hW0 (by positivity), ?_⟩
  have hgU : gU m (3 * m) =
      8 ^ m * ((3 * m).factorial : ℝ) * wfac (m - 1) * (1 - 1 / (m : ℝ)) ^ (2 * m + 1) := by
    unfold gU
    rw [min_eq_right (by omega : m - 1 ≤ 3 * m), show 3 * m - (m - 1) = 2 * m + 1 by omega]
    have h28 : (2 : ℝ) ^ (3 * m) = 8 ^ m := by rw [pow_mul]; norm_num
    rw [h28]
  rw [hgU] at hWub
  calc L (Q 6 ^ m) / Real.sqrt 720 ^ m
      ≤ (8 ^ m * ((3 * m).factorial : ℝ) * wfac (m - 1) *
          (1 - 1 / (m : ℝ)) ^ (2 * m + 1)) / Real.sqrt 720 ^ m :=
        div_le_div_of_nonneg_right hWub (by positivity)
    _ = (8 / Real.sqrt 720) ^ m * ((3 * m).factorial : ℝ) * wfac (m - 1) *
          (1 - 1 / (m : ℝ)) ^ (2 * m + 1) := by rw [div_pow]; ring

lemma moment_H6_two : ∫ x, (OMA.S_mo_507347.H 6 x) ^ 2 ∂(gaussianReal 0 1) = 1 := by
  obtain ⟨L, hL⟩ := exists_L
  set Q : ℕ → ℝ[X] := fun a => (Polynomial.hermite a).map (Int.castRingHom ℝ)
  have hsh : ∀ a G, L (Q (a + 1) * G) = L (Q a * Polynomial.derivative G) :=
    L_shift L (L_X_mul L hL)
  have hQsq : ∀ a : ℕ, L (Q a * Q a) = (a.factorial : ℝ) := by
    intro a
    induction a with
    | zero => simp [Q, Q_zero, hL]
    | succ a ih =>
      rw [hsh, derivative_Q, Nat.add_sub_cancel]
      have hcomm : Q a * (((a + 1 : ℕ) : ℝ[X]) * Q a) = ((a + 1 : ℕ) : ℝ[X]) * (Q a * Q a) := by
        ring
      rw [hcomm, L_natCast_mul, ih, Nat.factorial_succ]; push_cast; ring
  have hfac6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  have hint : ∫ x, (OMA.S_mo_507347.H 6 x) ^ 2 ∂(gaussianReal 0 1) =
      L (Q 6 * Q 6) / Real.sqrt 720 ^ 2 := by
    rw [hL, ← integral_div]
    congr 1; funext x
    simp only [OMA.S_mo_507347.H, hfac6, Q, Polynomial.eval_mul, sq, div_mul_div_comm,
      Polynomial.eval_map, Polynomial.aeval_def, algebraMap_int_eq]
  rw [hint, hQsq 6, hfac6, Real.sq_sqrt (by norm_num)]
  norm_num

lemma one_sub_inv_pow_le_exp_neg_two {m : ℕ} (hm : 2 ≤ m) :
    (1 - 1 / (m : ℝ)) ^ (2 * m + 1) ≤ Real.exp (-2) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have h1 : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm0]; exact_mod_cast (by omega : 1 ≤ m)
  have h2 : 1 - 1 / (m : ℝ) ≤ 1 := by linarith [div_pos one_pos hm0]
  have h3 : (1 - 1 / (m : ℝ)) ^ (2 * m + 1) ≤ (1 - 1 / (m : ℝ)) ^ (2 * m) := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg h1 _) h2
  have hexp : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (m : ℝ))); linarith
  have h4 : (1 - 1 / (m : ℝ)) ^ (2 * m) ≤ Real.exp (-(1 / (m : ℝ))) ^ (2 * m) :=
    pow_le_pow_left₀ h1 hexp _
  rw [← Real.exp_nat_mul] at h4
  have harg : ((2 * m : ℕ) : ℝ) * -(1 / (m : ℝ)) = -2 := by
    push_cast; field_simp [hm0.ne']
  rw [harg] at h4
  exact h3.trans h4

lemma exp_neg_two_le : Real.exp (-2) ≤ 4 / 25 := by
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have he2 : (25 / 4 : ℝ) ≤ Real.exp 2 := by
    have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]; nlinarith
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 2)]
  linarith

noncomputable def R3 : ℝ := Real.sqrt 720 / 8

lemma R3_pos : 0 < R3 := by unfold R3; linarith [sqrt720_bounds.1]

lemma div_R3_le_three_fifths {t : ℝ} (ht : t ≤ 2) : t / R3 ≤ 3 / 5 := by
  unfold R3
  have hs : 0 < Real.sqrt 720 := by linarith [sqrt720_bounds.1]
  rw [div_div_eq_mul_div, div_le_iff₀ hs]
  have h80 : (80 : ℝ) ≤ 3 * Real.sqrt 720 := by
    have hsq : Real.sqrt 720 ^ 2 = 720 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith

lemma term3_abs_bound {t : ℝ} (ht0 : 0 ≤ t) (n : ℕ) :
    |OMA.S_mo_507347.term 3 n t| ≤ (t / R3) ^ (n + 2) := by
  have hm := moment_H6_nonneg_and_upper (n + 2) (by omega)
  have hfac_eq : 3 * n + 2 * 3 = 3 * (n + 2) := by ring
  unfold OMA.S_mo_507347.term OMA.S_mo_507347.c
  rw [hfac_eq, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)), abs_of_nonneg hm.1,
    abs_of_nonneg (pow_nonneg ht0 _), abs_of_pos (by positivity : (0 : ℝ) < ((3 * (n + 2)).factorial : ℝ))]
  have h1n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw1 : wfac (n + 2 - 1) ≤ 1 := by
    calc wfac (n + 2 - 1) ≤ wfac 0 := wfac_antitone (Nat.zero_le _)
      _ = 1 := wfac_zero
  have h1m : (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (2 * (n + 2) + 1) ≤ 1 := by
    exact (one_sub_inv_pow_le_exp_neg_two (by omega)).trans (exp_neg_two_le.trans (by norm_num))
  have hm_simple : ∫ x, (OMA.S_mo_507347.H 6 x) ^ (n + 2) ∂(gaussianReal 0 1) ≤
      (8 / Real.sqrt 720) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) := by
    calc _ ≤ (8 / Real.sqrt 720) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) * wfac (n + 2 - 1) *
            (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (2 * (n + 2) + 1) := hm.2
      _ ≤ (8 / Real.sqrt 720) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) * 1 * 1 := by
            have hA : 0 ≤ (8 / Real.sqrt 720) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) := by
              have : 0 < Real.sqrt 720 := by linarith [sqrt720_bounds.1]
              positivity
            have hB : 0 ≤ (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (2 * (n + 2) + 1) := by
              apply pow_nonneg; rw [sub_nonneg, div_le_one (by positivity)]
              exact_mod_cast (by omega : 1 ≤ n + 2)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hw1 hA) h1m hB (by positivity)
      _ = _ := by ring
  have hfac_pos : (0 : ℝ) < ((3 * (n + 2)).factorial : ℝ) := by positivity
  have hstep : 1 / ((n : ℝ) + 1) *
      (∫ x, (OMA.S_mo_507347.H 6 x) ^ (n + 2) ∂(gaussianReal 0 1)) * t ^ (n + 2) /
      ((3 * (n + 2)).factorial : ℝ) ≤
      (8 / Real.sqrt 720) ^ (n + 2) * t ^ (n + 2) := by
    rw [div_le_iff₀ hfac_pos]
    calc 1 / ((n : ℝ) + 1) *
          (∫ x, (OMA.S_mo_507347.H 6 x) ^ (n + 2) ∂(gaussianReal 0 1)) * t ^ (n + 2)
        ≤ 1 * ((8 / Real.sqrt 720) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ)) * t ^ (n + 2) := by
          have := hm.1; gcongr
      _ = (8 / Real.sqrt 720) ^ (n + 2) * t ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) := by ring
  refine hstep.trans (le_of_eq ?_)
  rw [← mul_pow]; congr 1; unfold R3; field_simp [(by linarith [sqrt720_bounds.1] : Real.sqrt 720 ≠ 0)]

lemma summable_term3_of_lt_R3 {t : ℝ} (ht0 : 0 ≤ t) (htR : t < R3) :
    Summable (fun n => OMA.S_mo_507347.term 3 n t) := by
  have hz0 : 0 ≤ t / R3 := div_nonneg ht0 R3_pos.le
  have hz1 : t / R3 < 1 := (div_lt_one R3_pos).mpr htR
  have hg : Summable (fun n : ℕ => (t / R3) ^ (n + 2)) := by
    simp_rw [pow_add]; exact (summable_geometric_of_lt_one hz0 hz1).mul_right _
  exact hg.of_norm_bounded fun n => by rw [Real.norm_eq_abs]; exact term3_abs_bound ht0 n

lemma regime1_ge_one {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    Summable (fun n => OMA.S_mo_507347.term 3 n t) ∧
    1 ≤ 1 + 2 * (3 : ℝ) * ∑' n, OMA.S_mo_507347.term 3 n t := by
  set z : ℝ := t / R3 with hzdef
  have hz0 : 0 ≤ z := div_nonneg ht0 R3_pos.le
  have hz35 : z ≤ 3 / 5 := div_R3_le_three_fifths ht2
  have hz1 : z < 1 := by linarith
  have htR : t < R3 := (div_lt_one R3_pos).mp hz1
  have hsum : Summable (fun n => OMA.S_mo_507347.term 3 n t) := summable_term3_of_lt_R3 ht0 htR
  refine ⟨hsum, ?_⟩
  suffices hts : 0 ≤ ∑' n, OMA.S_mo_507347.term 3 n t by linarith
  -- Bound each term from below:
  -- n = 0: + (1/64) z^2
  -- n = 1: >= - (8/729) z^3
  -- even n >= 2: >= 0
  -- odd n >= 3: >= - (35/128) * (4/25) * (1/4) * z^(n+2)
  let lb : ℕ → ℝ := fun n =>
    if n = 0 then (1 / 64 : ℝ) * z ^ 2
    else if n = 1 then -(8 / 729 : ℝ) * z ^ 3
    else if Even n then 0
    else -(7 / 640 : ℝ) * z ^ (n + 2)
  have hlb_le : ∀ n, lb n ≤ OMA.S_mo_507347.term 3 n t := by
    intro n
    have hz_eq : (8 / Real.sqrt 720) * t = z := by
      rw [hzdef]; unfold R3
      field_simp [(by linarith [sqrt720_bounds.1] : Real.sqrt 720 ≠ 0)]
    have hm := moment_H6_nonneg_and_upper (n + 2) (by omega)
    by_cases h0 : n = 0
    · subst h0
      simp only [lb, ↓reduceIte, OMA.S_mo_507347.term, OMA.S_mo_507347.c, moment_H6_two]
      have hfac : ((3 * 0 + 2 * 3 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [hfac]
      have hz2 : z ^ 2 = 64 * t ^ 2 / 720 := by
        rw [← hz_eq, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [hz2]; norm_num; ring_nf; rfl
    · by_cases h1 : n = 1
      · subst h1
        simp only [lb, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
        unfold OMA.S_mo_507347.term OMA.S_mo_507347.c
        have hfac9 : ((3 * 1 + 2 * 3 : ℕ).factorial : ℝ) = ((3 * 3).factorial : ℝ) := by rfl
        have hfac_pos : (0 : ℝ) < ((3 * 3).factorial : ℝ) := by positivity
        have hm3 := hm.2
        rw [show 1 + 2 = 3 by rfl, show 3 - 1 = 2 by rfl, wfac_two] at hm3
        have h13 : (1 - 1 / ((3 : ℕ) : ℝ)) ^ (2 * 3 + 1) = 128 / 2187 := by norm_num
        rw [h13] at hm3
        have hterm3 : (1 / ((1 : ℝ) + 1)) *
            (∫ x, (OMA.S_mo_507347.H 6 x) ^ 3 ∂(gaussianReal 0 1)) * t ^ 3 /
            ((3 * 3).factorial : ℝ) ≤ (8 / 729 : ℝ) * z ^ 3 := by
          rw [div_le_iff₀ hfac_pos]
          have hstep : (1 / ((1 : ℝ) + 1)) *
              (∫ x, (OMA.S_mo_507347.H 6 x) ^ 3 ∂(gaussianReal 0 1)) * t ^ 3 ≤
              (1 / 2) * ((8 / Real.sqrt 720) ^ 3 * ((3 * 3).factorial : ℝ) * (3 / 8) *
                (128 / 2187)) * t ^ 3 := by
            have h2eq : (1 : ℝ) / ((1 : ℝ) + 1) = 1 / 2 := by norm_num
            rw [h2eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm3 (by norm_num)) (pow_nonneg ht0 3)
          have heq : (1 / 2 : ℝ) * ((8 / Real.sqrt 720) ^ 3 * ((3 * 3).factorial : ℝ) * (3 / 8) *
              (128 / 2187)) * t ^ 3 = (8 / 729 : ℝ) * z ^ 3 * ((3 * 3).factorial : ℝ) := by
            rw [← hz_eq, mul_pow]; ring
          linarith
        rw [hfac9, show 2 * 3 = 6 by rfl]
        simp only [pow_one, Nat.cast_one, neg_one_mul]
        linarith
      · simp only [lb, h0, h1, ↓reduceIte]
        by_cases hev : Even n
        · simp only [hev, ↓reduceIte]
          unfold OMA.S_mo_507347.term OMA.S_mo_507347.c
          rw [hev.neg_one_pow, one_mul, show 2 * 3 = 6 by rfl]
          exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hm.1) (pow_nonneg ht0 _))
            (by positivity)
        · simp only [hev, ↓reduceIte]
          have hodd : Odd n := Nat.not_even_iff_odd.mp hev
          have hn3 : 3 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
          unfold OMA.S_mo_507347.term OMA.S_mo_507347.c
          rw [hodd.neg_one_pow, show 3 * n + 2 * 3 = 3 * (n + 2) by ring, show 2 * 3 = 6 by rfl]
          have hfac_pos : (0 : ℝ) < ((3 * (n + 2)).factorial : ℝ) := by positivity
          have hw4 : wfac (n + 2 - 1) ≤ 35 / 128 := by
            rw [← wfac_four]; exact wfac_antitone (by omega)
          have hexp : (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (2 * (n + 2) + 1) ≤ 4 / 25 :=
            (one_sub_inv_pow_le_exp_neg_two (by omega)).trans exp_neg_two_le
          have h1n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
            linarith
          have hub : (1 / ((n : ℝ) + 1)) *
              (∫ x, (OMA.S_mo_507347.H 6 x) ^ (n + 2) ∂(gaussianReal 0 1)) * t ^ (n + 2) /
              ((3 * (n + 2)).factorial : ℝ) ≤ (7 / 640 : ℝ) * z ^ (n + 2) := by
            rw [div_le_iff₀ hfac_pos]
            have hA : 0 ≤ (8 / Real.sqrt 720) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) := by
              have : 0 < Real.sqrt 720 := by linarith [sqrt720_bounds.1]
              positivity
            have hB : 0 ≤ (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (2 * (n + 2) + 1) := by
              apply pow_nonneg; rw [sub_nonneg, div_le_one (by positivity)]
              exact_mod_cast (by omega : 1 ≤ n + 2)
            have hm_ub : ∫ x, (OMA.S_mo_507347.H 6 x) ^ (n + 2) ∂(gaussianReal 0 1) ≤
                (8 / Real.sqrt 720) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) *
                  (35 / 128) * (4 / 25) := by
              calc _ ≤ (8 / Real.sqrt 720) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) *
                      wfac (n + 2 - 1) * (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (2 * (n + 2) + 1) := hm.2
                _ ≤ (8 / Real.sqrt 720) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) *
                      (35 / 128) * (4 / 25) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hw4 hA) hexp hB (by positivity)
            calc (1 / ((n : ℝ) + 1)) *
                  (∫ x, (OMA.S_mo_507347.H 6 x) ^ (n + 2) ∂(gaussianReal 0 1)) * t ^ (n + 2)
                ≤ (1 / 4) * ((8 / Real.sqrt 720) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) *
                    (35 / 128) * (4 / 25)) * t ^ (n + 2) := by
                  have := hm.1; gcongr
              _ = (7 / 640 : ℝ) * ((8 / Real.sqrt 720) * t) ^ (n + 2) *
                    ((3 * (n + 2)).factorial : ℝ) := by rw [mul_pow]; ring
              _ = (7 / 640 : ℝ) * z ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) := by rw [hz_eq]
          simp only [neg_mul, neg_div, one_mul]
          linarith
  -- Compute exact sum of lb!
  let tail : ℕ → ℝ := fun n =>
    if n = 0 ∨ n = 1 ∨ Even n then 0 else -(7 / 640 : ℝ) * z ^ (n + 2)
  have htail_sum : Summable tail := by
    have hg : Summable (fun n : ℕ => (7 / 640 : ℝ) * z ^ (n + 2)) := by
      simp_rw [pow_add]
      exact ((summable_geometric_of_lt_one hz0 hz1).mul_right _).mul_left _
    refine hg.of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs]
    dsimp [tail]
    split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 640),
        abs_of_nonneg (pow_nonneg hz0 _)]
  have hlb_eq : lb = fun n =>
      (if n = 0 then (1 / 64 : ℝ) * z ^ 2 else 0) +
      (if n = 1 then -(8 / 729 : ℝ) * z ^ 3 else 0) + tail n := by
    funext n; dsimp [lb, tail]
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h1 : n = 1
      · simp [h1]
      · by_cases hev : Even n <;> simp [h0, h1, hev]
  have hs0 : Summable (fun n : ℕ => if n = 0 then (1 / 64 : ℝ) * z ^ 2 else 0) :=
    (hasSum_ite_eq 0 ((1 / 64 : ℝ) * z ^ 2)).summable
  have hs1 : Summable (fun n : ℕ => if n = 1 then -(8 / 729 : ℝ) * z ^ 3 else 0) :=
    (hasSum_ite_eq 1 (-(8 / 729 : ℝ) * z ^ 3)).summable
  have hlb_sum : Summable lb := by
    rw [hlb_eq]
    exact (hs0.add hs1).add htail_sum
  have hts_ge : ∑' n, lb n ≤ ∑' n, OMA.S_mo_507347.term 3 n t :=
    hlb_sum.tsum_le_tsum hlb_le hsum
  -- Evaluate ∑' n, lb n by pairing odd indices n = 2*j + 3!
  have htail_val : ∑' n, tail n = -(7 / 640 : ℝ) * z ^ 5 * (1 - z ^ 2)⁻¹ := by
    have hts_odd : ∑' j : ℕ, -(7 / 640 : ℝ) * z ^ (2 * j + 5) =
        -(7 / 640 : ℝ) * z ^ 5 * (1 - z ^ 2)⁻¹ := by
      have heq : (fun j : ℕ => -(7 / 640 : ℝ) * z ^ (2 * j + 5)) =
          fun j => (-(7 / 640 : ℝ) * z ^ 5) * (z ^ 2) ^ j := by
        funext j; rw [pow_add, pow_mul]; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg z) (by nlinarith)]
    rw [← hts_odd]
    have hinj : Function.Injective (fun j : ℕ => 2 * j + 3) := by
      intro a b h; dsimp at h; omega
    have hts : ∑' j : ℕ, tail (2 * j + 3) = ∑' n : ℕ, tail n :=
      hinj.tsum_eq fun n hn => by
        rw [Function.mem_support] at hn
        by_contra hnot
        apply hn
        dsimp [tail]
        split_ifs with hc
        · rfl
        · exfalso
          push Not at hc
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hc.2.2
          have hk1 : 1 ≤ k := by omega
          exact hnot ⟨k - 1, by dsimp; omega⟩
    rw [← hts]
    congr 1; funext j
    dsimp [tail]
    have hne1 : 2 * j + 3 ≠ 1 := by omega
    have hnev : ¬ Even (2 * j + 3) := by
      rw [Nat.not_even_iff_odd]; exact ⟨j + 1, by omega⟩
    simp [hne1, hnev, show 2 * j + 3 + 2 = 2 * j + 5 by omega]
  have hlb_val : ∑' n, lb n =
      (1 / 64 : ℝ) * z ^ 2 - (8 / 729 : ℝ) * z ^ 3 -
        (7 / 640 : ℝ) * z ^ 5 * (1 - z ^ 2)⁻¹ := by
    rw [hlb_eq, Summable.tsum_add (hs0.add hs1) htail_sum,
      Summable.tsum_add hs0 hs1, tsum_ite_eq, tsum_ite_eq, htail_val]
    ring
  rw [hlb_val] at hts_ge
  have h1z2 : (16 / 25 : ℝ) ≤ 1 - z ^ 2 := by nlinarith
  have hinv : (1 - z ^ 2)⁻¹ ≤ 25 / 16 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  have hz3 : z ^ 3 ≤ (3 / 5 : ℝ) * z ^ 2 := by nlinarith [sq_nonneg z]
  have hz5 : z ^ 5 ≤ (27 / 125 : ℝ) * z ^ 2 := by
    have h1 : z ^ 3 ≤ 27 / 125 := by nlinarith [sq_nonneg z]
    calc z ^ 5 = z ^ 3 * z ^ 2 := by ring
      _ ≤ (27 / 125 : ℝ) * z ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg z)
  have hfinal : 0 ≤ (1 / 64 : ℝ) * z ^ 2 - (8 / 729 : ℝ) * z ^ 3 -
      (7 / 640 : ℝ) * z ^ 5 * (1 - z ^ 2)⁻¹ := by
    have htail_le : (7 / 640 : ℝ) * z ^ 5 * (1 - z ^ 2)⁻¹ ≤
        (7 / 640 : ℝ) * ((27 / 125 : ℝ) * z ^ 2) * (25 / 16) := by
      have h1 : (7 / 640 : ℝ) * z ^ 5 ≤ (7 / 640 : ℝ) * ((27 / 125 : ℝ) * z ^ 2) := by gcongr
      exact mul_le_mul h1 hinv (inv_nonneg.mpr (by linarith)) (by positivity)
    nlinarith [sq_nonneg z]
  exact hfinal.trans hts_ge

/-! ### Section 3: Mittag-Leffler E_3 and its real bounds -/

noncomputable def E3 (z : ℂ) : ℂ :=
  ∑' m : ℕ, z ^ m / ((3 * m).factorial : ℂ)

noncomputable def E3_R (u : ℝ) : ℝ :=
  ∑' m : ℕ, u ^ m / ((3 * m).factorial : ℝ)

lemma E3_R_summable (u : ℝ) : Summable (fun m : ℕ => u ^ m / ((3 * m).factorial : ℝ)) := by
  refine (Real.summable_pow_div_factorial |u|).of_norm_bounded fun m => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((3 * m).factorial : ℝ))]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg u) m) (by positivity)
    (by exact_mod_cast Nat.factorial_le (by omega : m ≤ 3 * m))

lemma E3_summable (z : ℂ) : Summable (fun m : ℕ => z ^ m / ((3 * m).factorial : ℂ)) := by
  refine (Real.summable_pow_div_factorial ‖z‖).of_norm_bounded fun m => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) m) (by positivity)
    (by exact_mod_cast Nat.factorial_le (by omega : m ≤ 3 * m))

lemma E3_ofReal (u : ℝ) : E3 (u : ℂ) = (E3_R u : ℂ) := by
  unfold E3 E3_R
  rw [Complex.ofReal_tsum]
  congr 1; funext m; simp

lemma E3_differentiable : Differentiable ℂ E3 := by
  intro z0
  have hunif : TendstoUniformlyOn
      (fun N : ℕ => fun z : ℂ => ∑ m ∈ Finset.range N, z ^ m / ((3 * m).factorial : ℂ))
      E3 atTop (Metric.ball (0 : ℂ) (‖z0‖ + 1)) := by
    refine tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial (‖z0‖ + 1)) fun m z hz => ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_div, norm_pow, Complex.norm_natCast]
    calc ‖z‖ ^ m / ((3 * m).factorial : ℝ)
        ≤ (‖z0‖ + 1) ^ m / ((3 * m).factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz.le m) (by positivity)
      _ ≤ (‖z0‖ + 1) ^ m / (m.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by exact_mod_cast Nat.factorial_le (by omega : m ≤ 3 * m))
  have hdiff : DifferentiableOn ℂ E3 (Metric.ball (0 : ℂ) (‖z0‖ + 1)) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N => (Differentiable.fun_sum fun m _ =>
        (differentiable_pow m).div_const _).differentiableOn)
      Metric.isOpen_ball
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

noncomputable def α0 : ℂ := (1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I
noncomputable def α2 : ℂ := (1 / 2 : ℝ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I

lemma α0_conj : starRingEnd ℂ α0 = α2 := by
  dsimp [α0, α2]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma α0_pow3 : α0 ^ 3 = -1 := by
  dsimp [α0]
  have hs : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  calc ((1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I) ^ 3
      = (1 / 8 : ℂ) + (3 / 8 : ℂ) * Real.sqrt 3 * Complex.I +
          (3 / 8 : ℂ) * ((Real.sqrt 3 : ℂ) ^ 2) * Complex.I ^ 2 +
          (1 / 8 : ℂ) * ((Real.sqrt 3 : ℂ) ^ 2) * Real.sqrt 3 * (Complex.I ^ 2) * Complex.I := by
        push_cast; ring
    _ = -1 := by rw [hs, hi]; ring

lemma α2_pow3 : α2 ^ 3 = -1 := by
  have := congrArg (starRingEnd ℂ) α0_pow3
  simpa [map_pow, α0_conj] using this

lemma α_sum_pow : ∀ r : ℕ,
    α0 ^ r + (-1 : ℂ) ^ r + α2 ^ r = if 3 ∣ r then 3 * (-1 : ℂ) ^ (r / 3) else 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  match r with
  | 0 => norm_num
  | 1 =>
    simp only [pow_one, show ¬ 3 ∣ 1 by omega, ↓reduceIte]
    dsimp [α0, α2]; push_cast; ring
  | 2 =>
    simp only [show ¬ 3 ∣ 2 by omega, ↓reduceIte]
    dsimp [α0, α2]
    have hs : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    calc ((1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I) ^ 2 + (-1 : ℂ) ^ 2 +
          ((1 / 2 : ℝ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I) ^ 2
        = (3 / 2 : ℂ) + (1 / 2 : ℂ) * ((Real.sqrt 3 : ℂ) ^ 2) * Complex.I ^ 2 := by
          push_cast; ring
      _ = 0 := by rw [hs, hi]; ring
  | m + 3 =>
    have hpow : α0 ^ (m + 3) + (-1 : ℂ) ^ (m + 3) + α2 ^ (m + 3) =
        -(α0 ^ m + (-1 : ℂ) ^ m + α2 ^ m) := by
      rw [pow_add, pow_add, pow_add, α0_pow3, α2_pow3]; ring
    rw [hpow, ih m (by omega)]
    have hdiv : 3 ∣ m + 3 ↔ 3 ∣ m := ⟨fun ⟨c, hc⟩ => ⟨c - 1, by omega⟩, fun ⟨c, hc⟩ => ⟨c + 1, by omega⟩⟩
    by_cases hm : 3 ∣ m
    · rw [if_pos hm, if_pos (hdiv.mpr hm), show (m + 3) / 3 = m / 3 + 1 by omega, pow_succ]
      ring
    · rw [if_neg hm, if_neg (mt hdiv.mp hm), neg_zero]

lemma E3_neg_cube (w : ℂ) :
    E3 (-(w ^ 3)) = (1 / 3 : ℂ) * (Complex.exp (α0 * w) + Complex.exp (-w) + Complex.exp (α2 * w)) := by
  have hexp : ∀ a : ℂ, Complex.exp (a * w) = ∑' r : ℕ, (a * w) ^ r / (r.factorial : ℂ) := fun a => by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hs : ∀ a : ℂ, Summable (fun r : ℕ => (a * w) ^ r / (r.factorial : ℂ)) := fun a =>
    (Real.summable_pow_div_factorial ‖a * w‖).of_norm_bounded fun r => by
      rw [norm_div, norm_pow, Complex.norm_natCast]
  have hneg : -w = (-1 : ℂ) * w := by ring
  rw [hneg, hexp α0, hexp (-1), hexp α2,
    ← Summable.tsum_add (hs α0) (hs (-1)),
    ← Summable.tsum_add ((hs α0).add (hs (-1))) (hs α2), ← tsum_mul_left]
  have hcomb : ∀ r : ℕ,
      (1 / 3 : ℂ) * (((α0 * w) ^ r / (r.factorial : ℂ) +
        ((-1 : ℂ) * w) ^ r / (r.factorial : ℂ)) + (α2 * w) ^ r / (r.factorial : ℂ)) =
      if 3 ∣ r then (-(w ^ 3)) ^ (r / 3) / (r.factorial : ℂ) else 0 := by
    intro r
    have h1 : ((α0 * w) ^ r / (r.factorial : ℂ) + ((-1 : ℂ) * w) ^ r / (r.factorial : ℂ)) +
        (α2 * w) ^ r / (r.factorial : ℂ) =
        (α0 ^ r + (-1 : ℂ) ^ r + α2 ^ r) * w ^ r / (r.factorial : ℂ) := by
      simp_rw [mul_pow]; ring
    rw [h1, α_sum_pow r]
    split_ifs with h3
    · obtain ⟨m, rfl⟩ := h3
      rw [Nat.mul_div_cancel_left m (by omega : 0 < 3), pow_mul, neg_eq_neg_one_mul, mul_pow]
      ring
    · ring
  simp_rw [hcomb]
  unfold E3
  have hinj : Function.Injective (fun m : ℕ => 3 * m) := by intro a b h; dsimp at h; omega
  let F3 : ℕ → ℂ := fun r => if 3 ∣ r then (-(w ^ 3)) ^ (r / 3) / (r.factorial : ℂ) else 0
  have hts : ∑' m : ℕ, F3 (3 * m) = ∑' r : ℕ, F3 r :=
    hinj.tsum_eq fun r hr => by
      rw [Function.mem_support] at hr
      by_contra hnot
      apply hr
      dsimp [F3]
      split_ifs with h3
      · exfalso; obtain ⟨m, rfl⟩ := h3; exact hnot ⟨m, rfl⟩
      · rfl
  change ∑' m : ℕ, (-(w ^ 3)) ^ m / ((3 * m).factorial : ℂ) = ∑' r : ℕ, F3 r
  rw [← hts]
  congr 1; funext m
  simp [F3, Nat.mul_div_cancel_left m (by omega : 0 < 3)]

lemma E3_R_ge_linear {u : ℝ} (hu : -504 ≤ u) : 1 + u / 6 ≤ E3_R u := by
  unfold E3_R
  have hsum := E3_R_summable u
  -- Separate m = 0, 1 from m >= 2
  have hsplit : ∑' m : ℕ, u ^ m / ((3 * m).factorial : ℝ) =
      1 + u / 6 + ∑' k : ℕ, u ^ (k + 2) / ((3 * (k + 2)).factorial : ℝ) := by
    have hsum1 : Summable (fun b : ℕ => u ^ (b + 1) / ((3 * (b + 1)).factorial : ℝ)) :=
      hsum.comp_injective Nat.succ_injective
    rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    have h0 : u ^ 0 / ((3 * 0).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
    have h1 : u ^ (0 + 1) / ((3 * (0 + 1)).factorial : ℝ) = u / 6 := by
      have hf : ((3 * (0 + 1)).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hf]; ring
    rw [h0, h1]
    have htail_eq : (∑' b : ℕ, u ^ (b + 1 + 1) / ((3 * (b + 1 + 1)).factorial : ℝ)) =
        ∑' k : ℕ, u ^ (k + 2) / ((3 * (k + 2)).factorial : ℝ) := by
      congr 1
    rw [htail_eq]; ring
  rw [hsplit]
  suffices htail : 0 ≤ ∑' k : ℕ, u ^ (k + 2) / ((3 * (k + 2)).factorial : ℝ) by linarith
  let f : ℕ → ℝ := fun k => u ^ (k + 2) / ((3 * (k + 2)).factorial : ℝ)
  have hsum2 : Summable f := hsum.comp_injective (fun a b h => by omega)
  rcases le_or_gt 0 u with hu0 | hu0
  · exact tsum_nonneg fun k => div_nonneg (pow_nonneg hu0 _) (by positivity)
  · have hpair : ∑' k : ℕ, f k = ∑' j : ℕ, (f (2 * j) + f (2 * j + 1)) := by
      have hev : Summable (fun j : ℕ => f (2 * j)) :=
        hsum2.comp_injective (fun a b h => by omega)
      have hodd : Summable (fun j : ℕ => f (2 * j + 1)) :=
        hsum2.comp_injective (fun a b h => by omega)
      rw [Summable.tsum_add hev hodd]
      exact (tsum_even_add_odd hev hodd).symm
    change 0 ≤ ∑' k : ℕ, f k
    rw [hpair]
    refine tsum_nonneg fun j => ?_
    dsimp only [f]
    set m : ℕ := 3 * (2 * j + 2)
    have hm6 : 6 ≤ m := by omega
    have hfac3 : ((3 * (2 * j + 3)).factorial : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      have h3 : 3 * (2 * j + 3) = m + 3 := by omega
      rw [h3, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have h504 : (504 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) := by
      have h1 : (7 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 ≤ m + 1)
      have h2 : (8 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ m + 2)
      have h3 : (9 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 9 ≤ m + 3)
      have h12 : (56 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by nlinarith
      nlinarith
    have hu_even : 0 ≤ u ^ (2 * j + 2) := by
      rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul]; positivity
    have hpow : u ^ (2 * j + 3) = u ^ (2 * j + 2) * u := by rw [pow_succ]
    rw [hpow, hfac3]
    have hdenom_pos : 0 < ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) *
        (m.factorial : ℝ) := by positivity
    have hsum_eq : u ^ (2 * j + 2) / (m.factorial : ℝ) +
        u ^ (2 * j + 2) * u /
          (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * (m.factorial : ℝ)) =
        u ^ (2 * j + 2) * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) + u) /
          (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * (m.factorial : ℝ)) := by
      field_simp [hdenom_pos.ne']
    rw [hsum_eq]
    exact div_nonneg (mul_nonneg hu_even (by linarith)) hdenom_pos.le

lemma E3_R_nonneg_and_exp_lb {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ E3_R u ∧ (Real.exp (u ^ (1 / 3 : ℝ)) - 2) / 3 ≤ E3_R u := by
  refine ⟨tsum_nonneg fun m => div_nonneg (pow_nonneg hu m) (by positivity), ?_⟩
  set a : ℝ := u ^ (1 / 3 : ℝ)
  have ha0 : 0 ≤ a := Real.rpow_nonneg hu _
  have ha3 : a ^ 3 = u := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
  have h1 := E3_neg_cube (-(a : ℂ))
  have harg : -((-(a : ℂ)) ^ 3) = (u : ℂ) := by
    rw [← ha3]; push_cast; ring
  rw [harg, E3_ofReal] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.ofReal_re, neg_neg] at hre
  have hre_rhs : ((1 / 3 : ℂ) * (Complex.exp (α0 * -(a : ℂ)) + Complex.exp (a : ℂ) +
      Complex.exp (α2 * -(a : ℂ)))).re =
      (Real.exp a + (Complex.exp (α0 * -(a : ℂ))).re + (Complex.exp (α2 * -(a : ℂ))).re) / 3 := by
    have h13 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [h13, Complex.re_ofReal_mul]
    simp only [Complex.add_re, ← Complex.ofReal_exp, Complex.ofReal_re]
    ring
  rw [hre_rhs] at hre
  have hnorm0 : ‖Complex.exp (α0 * -(a : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre0 : (α0 * -(a : ℂ)).re = -a / 2 := by
      dsimp [α0]; simp [Complex.mul_re]; ring
    rw [hre0]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hnorm2 : ‖Complex.exp (α2 * -(a : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre2 : (α2 * -(a : ℂ)).re = -a / 2 := by
      dsimp [α2]; simp [Complex.mul_re]; ring
    rw [hre2]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hb0 : -1 ≤ (Complex.exp (α0 * -(a : ℂ))).re := by
    have := neg_abs_le (Complex.exp (α0 * -(a : ℂ))).re
    linarith [Complex.abs_re_le_norm (Complex.exp (α0 * -(a : ℂ)))]
  have hb2 : -1 ≤ (Complex.exp (α2 * -(a : ℂ))).re := by
    have := neg_abs_le (Complex.exp (α2 * -(a : ℂ))).re
    linarith [Complex.abs_re_le_norm (Complex.exp (α2 * -(a : ℂ)))]
  linarith

lemma E3_R_neg_ge {v : ℝ} (hv : 0 ≤ v) :
    -(2 / 3 : ℝ) * Real.exp (v ^ (1 / 3 : ℝ) / 2) ≤ E3_R (-v) := by
  set a : ℝ := v ^ (1 / 3 : ℝ)
  have ha0 : 0 ≤ a := Real.rpow_nonneg hv _
  have ha3 : a ^ 3 = v := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hv]; norm_num
  have h1 := E3_neg_cube (a : ℂ)
  have harg : -((a : ℂ) ^ 3) = ((-v : ℝ) : ℂ) := by
    rw [← ha3]; push_cast; ring
  rw [harg, E3_ofReal] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.ofReal_re] at hre
  have hre_rhs : ((1 / 3 : ℂ) * (Complex.exp (α0 * (a : ℂ)) + Complex.exp (-(a : ℂ)) +
      Complex.exp (α2 * (a : ℂ)))).re =
      (Real.exp (-a) + (Complex.exp (α0 * (a : ℂ))).re + (Complex.exp (α2 * (a : ℂ))).re) / 3 := by
    have h13 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [h13, Complex.re_ofReal_mul]
    simp only [Complex.add_re, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
    ring
  rw [hre_rhs] at hre
  have hnorm0 : ‖Complex.exp (α0 * (a : ℂ))‖ = Real.exp (a / 2) := by
    rw [Complex.norm_exp]
    have hre0 : (α0 * (a : ℂ)).re = a / 2 := by
      dsimp [α0]; simp [Complex.mul_re]; ring
    rw [hre0]
  have hnorm2 : ‖Complex.exp (α2 * (a : ℂ))‖ = Real.exp (a / 2) := by
    rw [Complex.norm_exp]
    have hre2 : (α2 * (a : ℂ)).re = a / 2 := by
      dsimp [α2]; simp [Complex.mul_re]; ring
    rw [hre2]
  have hb0 : -Real.exp (a / 2) ≤ (Complex.exp (α0 * (a : ℂ))).re := by
    have := neg_abs_le (Complex.exp (α0 * (a : ℂ))).re
    linarith [Complex.abs_re_le_norm (Complex.exp (α0 * (a : ℂ))), hnorm0]
  have hb2 : -Real.exp (a / 2) ≤ (Complex.exp (α2 * (a : ℂ))).re := by
    have := neg_abs_le (Complex.exp (α2 * (a : ℂ))).re
    linarith [Complex.abs_re_le_norm (Complex.exp (α2 * (a : ℂ))), hnorm2]
  linarith [Real.exp_pos (-a)]

/-! ### Section 4: Branch w(z), sector angle bound, and holomorphic A_C on sectorS -/

noncomputable def w (z : ℂ) : ℂ :=
  (((720 : ℝ) ^ (-(1 / 6 : ℝ)) : ℝ) : ℂ) *
    Complex.exp ((1 / 3 : ℂ) *
      (Complex.log (z - (r3 : ℂ)) + Complex.log (z + (r3 : ℂ)) +
       Complex.log (z - (r2 : ℂ)) + Complex.log (z + (r2 : ℂ)) +
       Complex.log (z - (r1 : ℂ)) + Complex.log (z + (r1 : ℂ))))

noncomputable def root3 (t : ℂ) : ℂ :=
  Complex.exp ((1 / 3 : ℂ) * Complex.log t)

def sectorS : Set ℂ :=
  {t : ℂ | 0 < t.re ∧ |t.im| < (1 / 8 : ℝ) * t.re}

lemma isOpen_sectorS : IsOpen sectorS :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im)
      (continuous_const.mul Complex.continuous_re))

lemma sectorS_mem_slitPlane {t : ℂ} (ht : t ∈ sectorS) : t ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl ht.1)

lemma sectorS_ne_zero {t : ℂ} (ht : t ∈ sectorS) : t ≠ 0 :=
  Complex.slitPlane_ne_zero (sectorS_mem_slitPlane ht)

lemma sectorS_conj {t : ℂ} (ht : t ∈ sectorS) : starRingEnd ℂ t ∈ sectorS := by
  refine ⟨?_, ?_⟩
  · simpa using ht.1
  · simpa [abs_neg] using ht.2

lemma ofReal_mem_sectorS {t : ℝ} (ht : 0 < t) : (t : ℂ) ∈ sectorS := by
  refine ⟨by simpa using ht, ?_⟩
  simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
  exact mul_pos (by norm_num) ht

lemma α0_eq_exp : α0 = Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  dsimp [α0]

lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hcos : 0 < Real.cos z.arg := by
    have := Complex.cos_arg hz0
    rw [this]; exact div_pos hz hnorm
  have harg_lo : -(Real.pi / 2) < z.arg := by
    by_contra hle; push Not at hle
    have hgt := Complex.neg_pi_lt_arg z
    have hle0 : Real.cos z.arg ≤ 0 := by
      have h1 : Real.pi / 2 ≤ -z.arg := by linarith
      have h2 : -z.arg ≤ Real.pi := by linarith
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)
    linarith
  have harg_hi : z.arg < Real.pi / 2 := by
    by_contra hle; push Not at hle
    have hlepi := Complex.arg_le_pi z
    have hle0 : Real.cos z.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith)
    linarith
  have htan : Real.tan z.arg = z.im / z.re := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz0]
    field_simp [hnorm.ne', hz.ne']
  rw [← htan, Real.arctan_tan harg_lo harg_hi]

lemma arg_of_re_eq_zero_im_pos {y : ℝ} (hy : 0 < y) :
    ((y : ℂ) * Complex.I).arg = Real.pi / 2 := by
  rw [mul_comm, Complex.arg_mul_real hy, Complex.arg_I]

lemma one_add_I_mul_eq_exp (q : ℝ) :
    (1 : ℂ) + (q : ℂ) * Complex.I =
      ((Real.sqrt (1 + q ^ 2) : ℝ) : ℂ) * Complex.exp ((Real.arctan q : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]
  have hs : (0 : ℝ) < Real.sqrt (1 + q ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsC : ((Real.sqrt (1 + q ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp [hsC]

lemma sum_three_arctan_lt_pi_div_two {q1 q2 q3 : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2) (hq3 : 0 < q3)
    (hre : 0 < (((1 : ℂ) + (q1 : ℂ) * Complex.I) * ((1 : ℂ) + (q2 : ℂ) * Complex.I) *
      ((1 : ℂ) + (q3 : ℂ) * Complex.I)).re)
    (him : 0 < (((1 : ℂ) + (q1 : ℂ) * Complex.I) * ((1 : ℂ) + (q2 : ℂ) * Complex.I) *
      ((1 : ℂ) + (q3 : ℂ) * Complex.I)).im) :
    Real.arctan q1 + Real.arctan q2 + Real.arctan q3 < Real.pi / 2 := by
  set θ : ℝ := Real.arctan q1 + Real.arctan q2 + Real.arctan q3
  have h1 := one_add_I_mul_eq_exp q1
  have h2 := one_add_I_mul_eq_exp q2
  have h3 := one_add_I_mul_eq_exp q3
  set R : ℝ := Real.sqrt (1 + q1 ^ 2) * Real.sqrt (1 + q2 ^ 2) * Real.sqrt (1 + q3 ^ 2)
  have hR : 0 < R := by positivity
  have hprod : ((1 : ℂ) + (q1 : ℂ) * Complex.I) * ((1 : ℂ) + (q2 : ℂ) * Complex.I) *
      ((1 : ℂ) + (q3 : ℂ) * Complex.I) = (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [h1, h2, h3]
    have hexp : Complex.exp ((Real.arctan q1 : ℂ) * Complex.I) *
        Complex.exp ((Real.arctan q2 : ℂ) * Complex.I) *
        Complex.exp ((Real.arctan q3 : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp [θ]; push_cast; ring
    rw [← hexp]; dsimp [R]; push_cast; ring
  rw [hprod, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre him
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    Complex.add_im, mul_one] at hre him
  have hcos : 0 < Real.cos θ := by nlinarith
  have hsin : 0 < Real.sin θ := by nlinarith
  have hθ_hi : θ < 3 * Real.pi / 2 := by
    have := Real.arctan_lt_pi_div_two q1
    have := Real.arctan_lt_pi_div_two q2
    have := Real.arctan_lt_pi_div_two q3
    linarith
  by_contra hge; push Not at hge
  rcases le_or_gt θ Real.pi with hlepi | hgtpi
  · have := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith)
    linarith
  · have hsin_le : Real.sin θ ≤ 0 := by
      have hsub : Real.sin θ = -Real.sin (θ - Real.pi) := by rw [Real.sin_sub_pi]; ring
      rw [hsub]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ θ - Real.pi)
        (by linarith : θ - Real.pi ≤ Real.pi)
      linarith
    linarith

lemma sum_six_arctan_gt_pi_div_two_add {q1 q2 q3 q4 q5 q6 : ℝ}
    (hq1 : 0 < q1) (hq2 : 0 < q2) (hq3 : 0 < q3)
    (hq4 : 0 < q4) (hq5 : 0 < q5) (hq6 : 0 < q6)
    (hA_re : 0 < (((1 : ℂ) + (q1 : ℂ) * Complex.I) * ((1 : ℂ) + (q5 : ℂ) * Complex.I) *
      ((1 : ℂ) + (q6 : ℂ) * Complex.I)).re)
    (hA_im : 0 < (((1 : ℂ) + (q1 : ℂ) * Complex.I) * ((1 : ℂ) + (q5 : ℂ) * Complex.I) *
      ((1 : ℂ) + (q6 : ℂ) * Complex.I)).im)
    (hB_re : 0 < (((1 : ℂ) + (q2 : ℂ) * Complex.I) * ((1 : ℂ) + (q3 : ℂ) * Complex.I) *
      ((1 : ℂ) + (q4 : ℂ) * Complex.I)).re)
    (hB_im : 0 < (((1 : ℂ) + (q2 : ℂ) * Complex.I) * ((1 : ℂ) + (q3 : ℂ) * Complex.I) *
      ((1 : ℂ) + (q4 : ℂ) * Complex.I)).im)
    (hAB : ((((1 : ℂ) + (q1 : ℂ) * Complex.I) * ((1 : ℂ) + (q5 : ℂ) * Complex.I) *
      ((1 : ℂ) + (q6 : ℂ) * Complex.I)) *
      (((1 : ℂ) + (q2 : ℂ) * Complex.I) * ((1 : ℂ) + (q3 : ℂ) * Complex.I) *
      ((1 : ℂ) + (q4 : ℂ) * Complex.I)) * ((1 : ℂ) - ((1 / 8 : ℝ) : ℂ) * Complex.I)).re < 0) :
    Real.pi / 2 + Real.arctan (1 / 8) <
      Real.arctan q1 + Real.arctan q2 + Real.arctan q3 +
        Real.arctan q4 + Real.arctan q5 + Real.arctan q6 := by
  have hA := sum_three_arctan_lt_pi_div_two hq1 hq5 hq6 hA_re hA_im
  have hB := sum_three_arctan_lt_pi_div_two hq2 hq3 hq4 hB_re hB_im
  set ψ : ℝ := Real.arctan q1 + Real.arctan q2 + Real.arctan q3 +
      Real.arctan q4 + Real.arctan q5 + Real.arctan q6 - Real.arctan (1 / 8)
  have hψ_hi : ψ < Real.pi := by
    have hδ : 0 < Real.arctan (1 / 8) := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono (by norm_num)
    linarith
  have hψ_lo : -(Real.pi / 2) < ψ := by
    have hδ := Real.arctan_lt_pi_div_two (1 / 8)
    have hp : ∀ q : ℝ, 0 < q → 0 < Real.arctan q := fun q hq => by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono hq
    linarith [hp q1 hq1, hp q2 hq2, hp q3 hq3, hp q4 hq4, hp q5 hq5, hp q6 hq6]
  have hneg : (1 : ℂ) - ((1 / 8 : ℝ) : ℂ) * Complex.I =
      ((Real.sqrt (1 + (-(1 / 8 : ℝ)) ^ 2) : ℝ) : ℂ) *
        Complex.exp ((Real.arctan (-(1 / 8 : ℝ)) : ℂ) * Complex.I) := by
    have := one_add_I_mul_eq_exp (-(1 / 8 : ℝ))
    simpa [sub_eq_add_neg] using this
  set R : ℝ := Real.sqrt (1 + q1 ^ 2) * Real.sqrt (1 + q5 ^ 2) * Real.sqrt (1 + q6 ^ 2) *
      Real.sqrt (1 + q2 ^ 2) * Real.sqrt (1 + q3 ^ 2) * Real.sqrt (1 + q4 ^ 2) *
      Real.sqrt (1 + (-(1 / 8 : ℝ)) ^ 2)
  have hR : 0 < R := by positivity
  have hprod : ((((1 : ℂ) + (q1 : ℂ) * Complex.I) * ((1 : ℂ) + (q5 : ℂ) * Complex.I) *
      ((1 : ℂ) + (q6 : ℂ) * Complex.I)) *
      (((1 : ℂ) + (q2 : ℂ) * Complex.I) * ((1 : ℂ) + (q3 : ℂ) * Complex.I) *
      ((1 : ℂ) + (q4 : ℂ) * Complex.I)) * ((1 : ℂ) - ((1 / 8 : ℝ) : ℂ) * Complex.I)) =
      (R : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
    rw [one_add_I_mul_eq_exp q1, one_add_I_mul_eq_exp q5, one_add_I_mul_eq_exp q6,
      one_add_I_mul_eq_exp q2, one_add_I_mul_eq_exp q3, one_add_I_mul_eq_exp q4, hneg]
    have hexp :
        Complex.exp ((Real.arctan q1 : ℂ) * Complex.I) *
        Complex.exp ((Real.arctan q5 : ℂ) * Complex.I) *
        Complex.exp ((Real.arctan q6 : ℂ) * Complex.I) *
        Complex.exp ((Real.arctan q2 : ℂ) * Complex.I) *
        Complex.exp ((Real.arctan q3 : ℂ) * Complex.I) *
        Complex.exp ((Real.arctan q4 : ℂ) * Complex.I) *
        Complex.exp ((Real.arctan (-(1 / 8 : ℝ)) : ℂ) * Complex.I) =
        Complex.exp ((ψ : ℂ) * Complex.I) := by
      simp only [← Complex.exp_add]
      congr 1; dsimp [ψ]; rw [Real.arctan_neg]; push_cast; ring
    rw [← hexp]; dsimp [R]; push_cast; ring
  rw [hprod, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hAB
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hAB
  have hcos : Real.cos ψ < 0 := by nlinarith
  by_contra hle; push Not at hle
  have hψ_le : ψ ≤ Real.pi / 2 := by dsimp [ψ]; linarith
  have hcos_nn : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨hψ_lo.le, hψ_le⟩
  linarith

noncomputable def zUp (s : ℝ) : ℂ :=
  ((r3 + s : ℝ) : ℂ) + ((1 / 2 + 3 / 4 * s : ℝ) : ℂ) * Complex.I

noncomputable def zDown (s : ℝ) : ℂ :=
  ((r3 + s : ℝ) : ℂ) - ((1 / 2 + 3 / 4 * s : ℝ) : ℂ) * Complex.I

lemma zUp_conj (s : ℝ) : starRingEnd ℂ (zUp s) = zDown s := by
  dsimp [zUp, zDown]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma zUp_sub_mem_slitPlane (s : ℝ) (hs : 0 ≤ s) (ρ : ℝ) :
    zUp s - (ρ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  right
  dsimp [zUp]
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, sub_zero]
  linarith

lemma w_re_im_formula {z : ℂ} (t : ℂ) :
    (α0 * root3 t * w z).re =
      ‖root3 t‖ * ‖w z‖ *
        Real.cos (Real.pi / 3 + t.arg / 3 +
          ((z - (r3 : ℂ)).arg + (z + (r3 : ℂ)).arg + (z - (r2 : ℂ)).arg +
           (z + (r2 : ℂ)).arg + (z - (r1 : ℂ)).arg + (z + (r1 : ℂ)).arg) / 3) := by
  set Φ : ℝ := (z - (r3 : ℂ)).arg + (z + (r3 : ℂ)).arg + (z - (r2 : ℂ)).arg +
      (z + (r2 : ℂ)).arg + (z - (r1 : ℂ)).arg + (z + (r1 : ℂ)).arg
  have hlog : ∀ u : ℂ, Complex.log u = (Real.log ‖u‖ : ℂ) + (u.arg : ℂ) * Complex.I :=
    fun u => Complex.log_re u ▸ Complex.log_im u ▸ (Complex.re_add_im (Complex.log u)).symm
  have hroot : root3 t = (‖root3 t‖ : ℂ) * Complex.exp ((t.arg / 3 : ℝ) * Complex.I) := by
    unfold root3
    rw [Complex.norm_exp, hlog t]
    have hre : ((1 / 3 : ℂ) * ((Real.log ‖t‖ : ℂ) + (t.arg : ℂ) * Complex.I)).re =
        Real.log ‖t‖ / 3 := by
      have h13 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; ring
      rw [h13, Complex.re_ofReal_mul]; simp; ring
    rw [hre, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hw_eq : w z = (‖w z‖ : ℂ) * Complex.exp ((Φ / 3 : ℝ) * Complex.I) := by
    unfold w
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _),
      Complex.norm_exp]
    set Slog : ℂ := Complex.log (z - (r3 : ℂ)) + Complex.log (z + (r3 : ℂ)) +
      Complex.log (z - (r2 : ℂ)) + Complex.log (z + (r2 : ℂ)) +
      Complex.log (z - (r1 : ℂ)) + Complex.log (z + (r1 : ℂ))
    have hS_im : Slog.im = Φ := by
      dsimp [Slog, Φ]; simp [Complex.log_im]
    have hre : ((1 / 3 : ℂ) * Slog).re = Slog.re / 3 := by
      have h13 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; ring
      rw [h13, Complex.re_ofReal_mul]; ring
    rw [hre, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    have hS : Slog = (Slog.re : ℂ) + (Φ : ℂ) * Complex.I := by
      rw [← hS_im]; exact (Complex.re_add_im Slog).symm
    conv_lhs => rw [hS]
    push_cast; ring
  conv_lhs => rw [α0_eq_exp, hroot, hw_eq]
  have hprod : Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) *
      ((‖root3 t‖ : ℂ) * Complex.exp (((t.arg / 3 : ℝ) : ℂ) * Complex.I)) *
      ((‖w z‖ : ℂ) * Complex.exp (((Φ / 3 : ℝ) : ℂ) * Complex.I)) =
      (((‖root3 t‖ * ‖w z‖ : ℝ) : ℂ)) *
        Complex.exp (((Real.pi / 3 + t.arg / 3 + Φ / 3 : ℝ) : ℂ) * Complex.I) := by
    have hexp : Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) *
        Complex.exp (((t.arg / 3 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((Φ / 3 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((Real.pi / 3 + t.arg / 3 + Φ / 3 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; push_cast; ring
  rw [hprod, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

lemma zUp_arg_sum_bounds {s : ℝ} (hs : 0 ≤ s) :
    Real.pi / 2 + Real.arctan (1 / 8) ≤
      (zUp s - (r3 : ℂ)).arg + (zUp s + (r3 : ℂ)).arg + (zUp s - (r2 : ℂ)).arg +
      (zUp s + (r2 : ℂ)).arg + (zUp s - (r1 : ℂ)).arg + (zUp s + (r1 : ℂ)).arg ∧
    (zUp s - (r3 : ℂ)).arg + (zUp s + (r3 : ℂ)).arg + (zUp s - (r2 : ℂ)).arg +
      (zUp s + (r2 : ℂ)).arg + (zUp s - (r1 : ℂ)).arg + (zUp s + (r1 : ℂ)).arg ≤
      3 * Real.pi := by
  have hr1 := r1_bounds
  have hr2 := r2_bounds
  have hr3 := r3_bounds
  have harg_of : ∀ ρ : ℝ, ρ < r3 →
      (zUp s - (ρ : ℂ)).arg = Real.arctan ((1 / 2 + 3 / 4 * s) / (r3 - ρ + s)) := by
    intro ρ hρ
    have hre : 0 < (zUp s - (ρ : ℂ)).re := by
      dsimp [zUp]; simp; linarith
    rw [arg_eq_arctan_of_re_pos hre]
    dsimp [zUp]; simp; ring_nf
  have harg_r3 : (zUp s - (r3 : ℂ)).arg =
      if s = 0 then Real.pi / 2 else Real.arctan ((1 / 2 + 3 / 4 * s) / s) := by
    by_cases hs0 : s = 0
    · subst hs0
      simp only [↓reduceIte]
      have hz : zUp 0 - (r3 : ℂ) = ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp [zUp]; push_cast; ring
      rw [hz, arg_of_re_eq_zero_im_pos (by norm_num)]
    · simp only [hs0, ↓reduceIte]
      have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have hre : 0 < (zUp s - (r3 : ℂ)).re := by dsimp [zUp]; simp; linarith
      rw [arg_eq_arctan_of_re_pos hre]
      dsimp [zUp]; simp
  have h_r2 : (zUp s - (r2 : ℂ)).arg = Real.arctan ((1 / 2 + 3 / 4 * s) / (r3 - r2 + s)) :=
    harg_of r2 (by linarith)
  have h_r1 : (zUp s - (r1 : ℂ)).arg = Real.arctan ((1 / 2 + 3 / 4 * s) / (r3 - r1 + s)) :=
    harg_of r1 (by linarith)
  have h_mr1 : (zUp s + (r1 : ℂ)).arg = Real.arctan ((1 / 2 + 3 / 4 * s) / (r3 + r1 + s)) := by
    have := harg_of (-r1) (by linarith)
    simpa [sub_neg_eq_add] using this
  have h_mr2 : (zUp s + (r2 : ℂ)).arg = Real.arctan ((1 / 2 + 3 / 4 * s) / (r3 + r2 + s)) := by
    have := harg_of (-r2) (by linarith)
    simpa [sub_neg_eq_add] using this
  have h_mr3 : (zUp s + (r3 : ℂ)).arg = Real.arctan ((1 / 2 + 3 / 4 * s) / (r3 + r3 + s)) := by
    have := harg_of (-r3) (by linarith)
    simpa [sub_neg_eq_add] using this
  -- Upper bound: each arg <= pi / 2
  have hub : (zUp s - (r3 : ℂ)).arg + (zUp s + (r3 : ℂ)).arg + (zUp s - (r2 : ℂ)).arg +
      (zUp s + (r2 : ℂ)).arg + (zUp s - (r1 : ℂ)).arg + (zUp s + (r1 : ℂ)).arg ≤ 3 * Real.pi := by
    have hle1 : (zUp s - (r3 : ℂ)).arg ≤ Real.pi / 2 := by
      rw [harg_r3]; split_ifs
      · exact le_rfl
      · exact (Real.arctan_lt_pi_div_two _).le
    rw [h_mr3, h_r2, h_mr2, h_r1, h_mr1]
    linarith [Real.arctan_lt_pi_div_two ((1 / 2 + 3 / 4 * s) / (r3 + r3 + s)),
      Real.arctan_lt_pi_div_two ((1 / 2 + 3 / 4 * s) / (r3 - r2 + s)),
      Real.arctan_lt_pi_div_two ((1 / 2 + 3 / 4 * s) / (r3 + r2 + s)),
      Real.arctan_lt_pi_div_two ((1 / 2 + 3 / 4 * s) / (r3 - r1 + s)),
      Real.arctan_lt_pi_div_two ((1 / 2 + 3 / 4 * s) / (r3 + r1 + s))]
  refine ⟨?_, hub⟩
  -- Lower bound via 2-case split at s = 3/4
  have hd_r2 : r3 - r2 ≤ 8 / 5 := by linarith
  have hd_r1 : r3 - r1 ≤ 14 / 5 := by linarith
  have hd_mr1 : r3 + r1 ≤ 4 := by linarith
  have hd_mr2 : r3 + r2 ≤ 11 / 2 := by linarith
  have hd_mr3 : r3 + r3 ≤ 7 := by linarith
  rcases le_or_gt s (3 / 5 : ℝ) with hs_le | hs_gt
  · -- Case 1: 0 <= s <= 3/5
    have h1 : Real.arctan (19 / 12) ≤ (zUp s - (r3 : ℂ)).arg := by
      rw [harg_r3]
      split_ifs with hs0
      · exact (Real.arctan_lt_pi_div_two _).le
      · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        refine Real.arctan_mono ?_
        rw [le_div_iff₀ hspos]; linarith
    have hstep : ∀ d D q : ℝ, 0 < d → d ≤ D → q = (1 / 2 : ℝ) / D → q ≤ 3 / 4 →
        Real.arctan q ≤ Real.arctan ((1 / 2 + 3 / 4 * s) / (d + s)) := by
      intro d D q hd hle hq hratio
      refine Real.arctan_mono ?_
      rw [hq, div_le_div_iff₀ (by linarith) (by linarith)]
      have hD : 0 < D := by linarith
      rw [hq, div_le_iff₀ hD] at hratio
      nlinarith
    have h2 := hstep (r3 - r2) (8 / 5) (5 / 16) (by linarith) hd_r2 (by norm_num) (by norm_num)
    have h3 := hstep (r3 - r1) (14 / 5) (5 / 28) (by linarith) hd_r1 (by norm_num) (by norm_num)
    have h4 := hstep (r3 + r1) 4 (1 / 8) (by linarith) hd_mr1 (by norm_num) (by norm_num)
    have h5 := hstep (r3 + r2) (11 / 2) (1 / 11) (by linarith) hd_mr2 (by norm_num) (by norm_num)
    have h6 := hstep (r3 + r3) 7 (1 / 14) (by linarith) hd_mr3 (by norm_num) (by norm_num)
    have hsum_gt := sum_six_arctan_gt_pi_div_two_add
      (q1 := 19 / 12) (q2 := 5 / 16) (q3 := 5 / 28) (q4 := 1 / 8) (q5 := 1 / 11) (q6 := 1 / 14)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [Complex.mul_re, Complex.mul_im]; norm_num)
      (by simp [Complex.mul_re, Complex.mul_im]; norm_num)
      (by simp [Complex.mul_re, Complex.mul_im]; norm_num)
      (by simp [Complex.mul_re, Complex.mul_im]; norm_num)
      (by simp [Complex.mul_re, Complex.mul_im]; norm_num)
    rw [h_r2, h_r1, h_mr1, h_mr2, h_mr3]
    linarith
  · -- Case 2: s > 3/5
    have hspos : 0 < s := by linarith
    have h1 : Real.arctan (3 / 4) ≤ (zUp s - (r3 : ℂ)).arg := by
      rw [harg_r3, if_neg hspos.ne']
      refine Real.arctan_mono ?_
      rw [le_div_iff₀ hspos]; linarith
    have hstep : ∀ d D q : ℝ, 0 < d → d ≤ D →
        q = (1 / 2 + 3 / 4 * (3 / 5)) / (D + 3 / 5) → (1 / 2 : ℝ) / D ≤ 3 / 4 →
        Real.arctan q ≤ Real.arctan ((1 / 2 + 3 / 4 * s) / (d + s)) := by
      intro d D q hd hle hq hratio
      refine Real.arctan_mono ?_
      rw [hq, div_le_div_iff₀ (by linarith) (by linarith)]
      have hD : 0 < D := by linarith
      rw [div_le_iff₀ hD] at hratio
      nlinarith
    have h2 := hstep (r3 - r2) (8 / 5) (19 / 44) (by linarith) hd_r2 (by norm_num) (by norm_num)
    have h3 := hstep (r3 - r1) (14 / 5) (19 / 68) (by linarith) hd_r1 (by norm_num) (by norm_num)
    have h4 := hstep (r3 + r1) 4 (19 / 92) (by linarith) hd_mr1 (by norm_num) (by norm_num)
    have h5 := hstep (r3 + r2) (11 / 2) (19 / 122) (by linarith) hd_mr2 (by norm_num) (by norm_num)
    have h6 := hstep (r3 + r3) 7 (1 / 8) (by linarith) hd_mr3 (by norm_num) (by norm_num)
    have hsum_gt := sum_six_arctan_gt_pi_div_two_add
      (q1 := 3 / 4) (q2 := 19 / 44) (q3 := 19 / 68) (q4 := 19 / 92) (q5 := 19 / 122) (q6 := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [Complex.mul_re, Complex.mul_im]; norm_num)
      (by simp [Complex.mul_re, Complex.mul_im]; norm_num)
      (by simp [Complex.mul_re, Complex.mul_im]; norm_num)
      (by simp [Complex.mul_re, Complex.mul_im]; norm_num)
      (by simp [Complex.mul_re, Complex.mul_im]; norm_num)
    rw [h_r2, h_r1, h_mr1, h_mr2, h_mr3]
    linarith

lemma ray_up_re_le_zero {t : ℂ} (ht : t ∈ sectorS) {s : ℝ} (hs : 0 ≤ s) :
    (α0 * root3 t * w (zUp s)).re ≤ 0 := by
  have hne : ∀ ρ : ℝ, zUp s - (ρ : ℂ) ≠ 0 := fun ρ =>
    Complex.slitPlane_ne_zero (zUp_sub_mem_slitPlane s hs ρ)
  have hne_add : ∀ ρ : ℝ, zUp s + (ρ : ℂ) ≠ 0 := fun ρ => by
    have := hne (-ρ); simpa [sub_neg_eq_add] using this
  rw [w_re_im_formula t]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have ht_arg : |t.arg| < Real.arctan (1 / 8) := by
    rw [arg_eq_arctan_of_re_pos ht.1]
    have habs : |t.im / t.re| < 1 / 8 := by
      rw [abs_div, abs_of_pos ht.1, div_lt_iff₀ ht.1]; exact ht.2
    rw [abs_lt] at habs ⊢
    refine ⟨?_, Real.arctan_strictMono habs.2⟩
    have := Real.arctan_strictMono habs.1
    rwa [Real.arctan_neg] at this
  have hδ : Real.arctan (1 / 8) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hΦ := zUp_arg_sum_bounds hs
  have ht_lo : -Real.arctan (1 / 8) < t.arg := (abs_lt.mp ht_arg).1
  have ht_hi : t.arg < Real.arctan (1 / 8) := (abs_lt.mp ht_arg).2
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

lemma w_conj {z : ℂ}
    (h1 : z - (r3 : ℂ) ∈ Complex.slitPlane) (h2 : z + (r3 : ℂ) ∈ Complex.slitPlane)
    (h3 : z - (r2 : ℂ) ∈ Complex.slitPlane) (h4 : z + (r2 : ℂ) ∈ Complex.slitPlane)
    (h5 : z - (r1 : ℂ) ∈ Complex.slitPlane) (h6 : z + (r1 : ℂ) ∈ Complex.slitPlane) :
    starRingEnd ℂ (w z) = w (starRingEnd ℂ z) := by
  have hlog : ∀ u : ℂ, u ∈ Complex.slitPlane →
      starRingEnd ℂ (Complex.log u) = Complex.log (starRingEnd ℂ u) := fun u hu => by
    have hne : u.arg ≠ Real.pi := by
      intro hpi
      rw [Complex.mem_slitPlane_iff] at hu
      have hre : u.re = ‖u‖ * Real.cos u.arg := by
        by_cases h0 : u = 0
        · simp [h0]
        · rw [Complex.cos_arg h0]; field_simp [norm_ne_zero_iff.mpr h0]
      have him : u.im = ‖u‖ * Real.sin u.arg := by
        by_cases h0 : u = 0
        · simp [h0]
        · rw [Complex.sin_arg]; field_simp [norm_ne_zero_iff.mpr h0]
      rw [hpi, Real.cos_pi] at hre
      rw [hpi, Real.sin_pi] at him
      rcases hu with hre' | him'
      · nlinarith [norm_nonneg u]
      · exact him' (by linarith)
    exact (Complex.log_conj u hne).symm
  unfold w
  have h13 : starRingEnd ℂ (1 / 3 : ℂ) = 1 / 3 := by
    simp only [map_div₀, map_one, map_ofNat]
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, h13]
  simp only [map_add, hlog _ h1, hlog _ h2, hlog _ h3, hlog _ h4, hlog _ h5, hlog _ h6,
    map_sub, Complex.conj_ofReal]

lemma root3_conj {t : ℂ} (ht : t ∈ Complex.slitPlane) :
    starRingEnd ℂ (root3 t) = root3 (starRingEnd ℂ t) := by
  have hne : t.arg ≠ Real.pi := by
    intro hpi
    rw [Complex.mem_slitPlane_iff] at ht
    have h0 : t ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr ht)
    have hre : t.re = ‖t‖ * Real.cos t.arg := by
      rw [Complex.cos_arg h0]; field_simp [norm_ne_zero_iff.mpr h0]
    have him : t.im = ‖t‖ * Real.sin t.arg := by
      rw [Complex.sin_arg]; field_simp [norm_ne_zero_iff.mpr h0]
    rw [hpi, Real.cos_pi] at hre
    rw [hpi, Real.sin_pi] at him
    rcases ht with hre' | him'
    · nlinarith [norm_nonneg t]
    · exact him' (by linarith)
  unfold root3
  rw [← Complex.exp_conj, map_mul]
  simp only [map_div₀, map_one, map_ofNat, Complex.log_conj t hne]

lemma ray_down_re_le_zero {t : ℂ} (ht : t ∈ sectorS) {s : ℝ} (hs : 0 ≤ s) :
    (α2 * root3 t * w (zDown s)).re ≤ 0 := by
  have hne : ∀ ρ : ℝ, zUp s - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => zUp_sub_mem_slitPlane s hs ρ
  have hne_add : ∀ ρ : ℝ, zUp s + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => by
    have := hne (-ρ); simpa [sub_neg_eq_add] using this
  have hconj : starRingEnd ℂ (α0 * root3 (starRingEnd ℂ t) * w (zUp s)) =
      α2 * root3 t * w (zDown s) := by
    rw [map_mul, map_mul, α0_conj, root3_conj (sectorS_mem_slitPlane (sectorS_conj ht)),
      starRingEnd_self_apply, w_conj (hne r3) (hne_add r3) (hne r2) (hne_add r2)
      (hne r1) (hne_add r1), zUp_conj]
  rw [← hconj, Complex.conj_re]
  exact ray_up_re_le_zero (sectorS_conj ht) hs

lemma vert_up_re_le_zero {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : 0 < y) :
    (α0 * root3 (t : ℂ) * w ((r3 : ℂ) + (y : ℂ) * Complex.I)).re ≤ 0 := by
  set z : ℂ := (r3 : ℂ) + (y : ℂ) * Complex.I
  have hr1 := r1_bounds
  have hr2 := r2_bounds
  have hr3 := r3_bounds
  have hsub_ne : ∀ ρ : ℝ, z - (ρ : ℂ) ≠ 0 := fun ρ h => by
    have := congrArg Complex.im h
    dsimp [z] at this; simp at this; linarith
  have hadd_ne : ∀ ρ : ℝ, z + (ρ : ℂ) ≠ 0 := fun ρ => by
    have := hsub_ne (-ρ); simpa [sub_neg_eq_add] using this
  rw [w_re_im_formula (t : ℂ)]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have ht_arg : ((t : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg ht.le
  have h_r3 : (z - (r3 : ℂ)).arg = Real.pi / 2 := by
    have hz : z - (r3 : ℂ) = (y : ℂ) * Complex.I := by dsimp [z]; ring
    rw [hz, arg_of_re_eq_zero_im_pos hy]
  have h_other : ∀ ρ : ℝ, ρ < r3 →
      0 < (z - (ρ : ℂ)).arg ∧ (z - (ρ : ℂ)).arg < Real.pi / 2 := by
    intro ρ hρ
    have hre : 0 < (z - (ρ : ℂ)).re := by dsimp [z]; simp; linarith
    rw [arg_eq_arctan_of_re_pos hre]
    refine ⟨?_, Real.arctan_lt_pi_div_two _⟩
    rw [← Real.arctan_zero]; apply Real.arctan_strictMono
    dsimp [z]; simp; exact div_pos hy (by linarith)
  have h2 := h_other r2 (by linarith)
  have h1 := h_other r1 (by linarith)
  have hm1 : 0 < (z + (r1 : ℂ)).arg ∧ (z + (r1 : ℂ)).arg < Real.pi / 2 := by
    simpa [sub_neg_eq_add] using h_other (-r1) (by linarith)
  have hm2 : 0 < (z + (r2 : ℂ)).arg ∧ (z + (r2 : ℂ)).arg < Real.pi / 2 := by
    simpa [sub_neg_eq_add] using h_other (-r2) (by linarith)
  have hm3 : 0 < (z + (r3 : ℂ)).arg ∧ (z + (r3 : ℂ)).arg < Real.pi / 2 := by
    simpa [sub_neg_eq_add] using h_other (-r3) (by linarith)
  rw [ht_arg, h_r3]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

lemma w_real_of_gt_r3 {x : ℝ} (hx : r3 < x) :
    w (x : ℂ) = ((OMA.S_mo_507347.H 6 x ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
  have hr1 := r1_bounds
  have hr2 := r2_bounds
  have hr3 := r3_bounds
  have hpos : ∀ ρ : ℝ, ρ ≤ r3 → 0 < x - ρ := fun ρ hρ => by linarith
  have hlog : ∀ ρ : ℝ, ρ ≤ r3 →
      Complex.log ((x : ℂ) - (ρ : ℂ)) = (Real.log (x - ρ) : ℂ) := fun ρ hρ => by
    rw [← Complex.ofReal_sub, Complex.ofReal_log (hpos ρ hρ).le]
  have hlog_add : ∀ ρ : ℝ, -ρ ≤ r3 →
      Complex.log ((x : ℂ) + (ρ : ℂ)) = (Real.log (x + ρ) : ℂ) := fun ρ hρ => by
    have := hlog (-ρ) hρ; simpa [sub_neg_eq_add] using this
  unfold w
  rw [hlog r3 le_rfl, hlog_add r3 (by linarith), hlog r2 (by linarith),
    hlog_add r2 (by linarith), hlog r1 (by linarith), hlog_add r1 (by linarith)]
  have h13 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; ring
  rw [h13]
  simp only [← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  have hp1 : 0 < x - r3 := hpos r3 le_rfl
  have hp2 : 0 < x + r3 := by linarith
  have hp3 : 0 < x - r2 := by linarith
  have hp4 : 0 < x + r2 := by linarith
  have hp5 : 0 < x - r1 := by linarith
  have hp6 : 0 < x + r1 := by linarith
  have hsum_log : Real.log (x - r3) + Real.log (x + r3) + Real.log (x - r2) +
      Real.log (x + r2) + Real.log (x - r1) + Real.log (x + r1) =
      Real.log ((x - r3) * (x + r3) * (x - r2) * (x + r2) * (x - r1) * (x + r1)) := by
    rw [← Real.log_mul hp1.ne' hp2.ne', ← Real.log_mul (by positivity) hp3.ne',
      ← Real.log_mul (by positivity) hp4.ne', ← Real.log_mul (by positivity) hp5.ne',
      ← Real.log_mul (by positivity) hp6.ne']
  rw [hsum_log]
  have hfac : (x - r3) * (x + r3) * (x - r2) * (x + r2) * (x - r1) * (x + r1) =
      x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15 := by
    rw [He6_factor_R, ← r1_sq, ← r2_sq, ← r3_sq]; ring
  rw [hfac, mul_comm (1 / 3 : ℝ), Real.exp_mul, Real.exp_log (by rw [← hfac]; positivity)]
  rw [H6_eq, Real.div_rpow (by rw [← hfac]; positivity) (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 720),
    show (1 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 6 by norm_num,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 720), mul_comm, ← div_eq_mul_inv]

lemma root3_real {t : ℝ} (ht : 0 < t) : root3 (t : ℂ) = ((t ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
  unfold root3
  rw [← Complex.ofReal_log ht.le]
  have h13 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; ring
  rw [h13, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  rw [mul_comm, Real.rpow_def_of_pos ht]

lemma neg_ray_re_le_zero {t : ℂ} (ht : t ∈ sectorS) {x : ℝ} (hx : r3 < x) :
    (-root3 t * w (x : ℂ)).re ≤ 0 := by
  rw [w_real_of_gt_r3 hx]
  have hH0 : 0 ≤ OMA.S_mo_507347.H 6 x ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (H6_nonneg_ext hx.le) _
  have hre : (-root3 t * ((OMA.S_mo_507347.H 6 x ^ (1 / 3 : ℝ) : ℝ) : ℂ)).re =
      -(root3 t).re * OMA.S_mo_507347.H 6 x ^ (1 / 3 : ℝ) := by
    simp [Complex.mul_re]
  rw [hre]
  suffices hrt : 0 ≤ (root3 t).re by nlinarith
  have hlog : Complex.log t = (Real.log ‖t‖ : ℂ) + (t.arg : ℂ) * Complex.I :=
    Complex.log_re t ▸ Complex.log_im t ▸ (Complex.re_add_im (Complex.log t)).symm
  unfold root3
  rw [hlog]
  have hsplit : (1 / 3 : ℂ) * ((Real.log ‖t‖ : ℂ) + (t.arg : ℂ) * Complex.I) =
      ((Real.log ‖t‖ / 3 : ℝ) : ℂ) + ((t.arg / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have harg := arg_eq_arctan_of_re_pos ht.1
  have h1 := Real.arctan_lt_pi_div_two (t.im / t.re)
  have h2 := Real.neg_pi_div_two_lt_arctan (t.im / t.re)
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

lemma w_norm_le {z : ℂ}
    (h1 : z - (r3 : ℂ) ≠ 0) (h2 : z + (r3 : ℂ) ≠ 0)
    (h3 : z - (r2 : ℂ) ≠ 0) (h4 : z + (r2 : ℂ) ≠ 0)
    (h5 : z - (r1 : ℂ) ≠ 0) (h6 : z + (r1 : ℂ) ≠ 0) :
    ‖w z‖ ≤ (‖z‖ + 4) ^ 2 := by
  unfold w
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _),
    Complex.norm_exp]
  have h720 : (720 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by norm_num))
  have hre : ((1 / 3 : ℂ) *
      (Complex.log (z - (r3 : ℂ)) + Complex.log (z + (r3 : ℂ)) +
       Complex.log (z - (r2 : ℂ)) + Complex.log (z + (r2 : ℂ)) +
       Complex.log (z - (r1 : ℂ)) + Complex.log (z + (r1 : ℂ)))).re =
      (1 / 3 : ℝ) * (Real.log ‖z - (r3 : ℂ)‖ + Real.log ‖z + (r3 : ℂ)‖ +
        Real.log ‖z - (r2 : ℂ)‖ + Real.log ‖z + (r2 : ℂ)‖ +
        Real.log ‖z - (r1 : ℂ)‖ + Real.log ‖z + (r1 : ℂ)‖) := by
    have h13 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [h13, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.log_re]
  rw [hre]
  have hr1 := r1_bounds
  have hr2 := r2_bounds
  have hr3 := r3_bounds
  have hle : ∀ ρ : ℝ, |ρ| ≤ 4 → z - (ρ : ℂ) ≠ 0 → Real.log ‖z - (ρ : ℂ)‖ ≤ Real.log (‖z‖ + 4) := by
    intro ρ hρ hne
    refine Real.log_le_log (norm_pos_iff.mpr hne) ?_
    calc ‖z - (ρ : ℂ)‖ ≤ ‖z‖ + ‖(ρ : ℂ)‖ := norm_sub_le z (ρ : ℂ)
      _ = ‖z‖ + |ρ| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖z‖ + 4 := by linarith
  have hle_add : ∀ ρ : ℝ, |ρ| ≤ 4 → z + (ρ : ℂ) ≠ 0 →
      Real.log ‖z + (ρ : ℂ)‖ ≤ Real.log (‖z‖ + 4) := by
    intro ρ hρ hne
    have := hle (-ρ) (by rwa [abs_neg]) (by simpa [sub_neg_eq_add] using hne)
    simpa [sub_neg_eq_add] using this
  have hsum_le : (1 / 3 : ℝ) * (Real.log ‖z - (r3 : ℂ)‖ + Real.log ‖z + (r3 : ℂ)‖ +
      Real.log ‖z - (r2 : ℂ)‖ + Real.log ‖z + (r2 : ℂ)‖ +
      Real.log ‖z - (r1 : ℂ)‖ + Real.log ‖z + (r1 : ℂ)‖) ≤ 2 * Real.log (‖z‖ + 4) := by
    have b1 := hle r3 (by rw [abs_of_pos (by linarith)]; linarith) h1
    have b2 := hle_add r3 (by rw [abs_of_pos (by linarith)]; linarith) h2
    have b3 := hle r2 (by rw [abs_of_pos (by linarith)]; linarith) h3
    have b4 := hle_add r2 (by rw [abs_of_pos (by linarith)]; linarith) h4
    have b5 := hle r1 (by rw [abs_of_pos (by linarith)]; linarith) h5
    have b6 := hle_add r1 (by rw [abs_of_pos (by linarith)]; linarith) h6
    linarith
  have hexp_le : Real.exp ((1 / 3 : ℝ) * (Real.log ‖z - (r3 : ℂ)‖ + Real.log ‖z + (r3 : ℂ)‖ +
      Real.log ‖z - (r2 : ℂ)‖ + Real.log ‖z + (r2 : ℂ)‖ +
      Real.log ‖z - (r1 : ℂ)‖ + Real.log ‖z + (r1 : ℂ)‖)) ≤ (‖z‖ + 4) ^ 2 := by
    calc _ ≤ Real.exp (2 * Real.log (‖z‖ + 4)) := Real.exp_le_exp.mpr hsum_le
      _ = Real.exp (Real.log (‖z‖ + 4)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ = (‖z‖ + 4) ^ 2 := by rw [Real.exp_log (by positivity)]
  calc (720 : ℝ) ^ (-(1 / 6 : ℝ)) * _ ≤ 1 * (‖z‖ + 4) ^ 2 :=
        mul_le_mul h720 hexp_le (Real.exp_pos _).le (by norm_num)
    _ = (‖z‖ + 4) ^ 2 := one_mul _

lemma w_pow3 {z : ℂ}
    (h1 : z - (r3 : ℂ) ≠ 0) (h2 : z + (r3 : ℂ) ≠ 0)
    (h3 : z - (r2 : ℂ) ≠ 0) (h4 : z + (r2 : ℂ) ≠ 0)
    (h5 : z - (r1 : ℂ) ≠ 0) (h6 : z + (r1 : ℂ) ≠ 0) :
    w z ^ 3 = (z ^ 6 - 15 * z ^ 4 + 45 * z ^ 2 - 15) / (Real.sqrt 720 : ℂ) := by
  unfold w
  rw [mul_pow, ← Complex.exp_nat_mul]
  have harg : (3 : ℕ) * ((1 / 3 : ℂ) *
      (Complex.log (z - (r3 : ℂ)) + Complex.log (z + (r3 : ℂ)) +
       Complex.log (z - (r2 : ℂ)) + Complex.log (z + (r2 : ℂ)) +
       Complex.log (z - (r1 : ℂ)) + Complex.log (z + (r1 : ℂ)))) =
      Complex.log (z - (r3 : ℂ)) + Complex.log (z + (r3 : ℂ)) +
      Complex.log (z - (r2 : ℂ)) + Complex.log (z + (r2 : ℂ)) +
      Complex.log (z - (r1 : ℂ)) + Complex.log (z + (r1 : ℂ)) := by
    push_cast; ring
  rw [harg]
  simp only [Complex.exp_add, Complex.exp_log h1, Complex.exp_log h2, Complex.exp_log h3,
    Complex.exp_log h4, Complex.exp_log h5, Complex.exp_log h6]
  rw [← He6_factor_C]
  have hc : ((((720 : ℝ) ^ (-(1 / 6 : ℝ)) : ℝ) : ℂ)) ^ 3 = ((Real.sqrt 720 : ℂ))⁻¹ := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_inv]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 720),
      show -(1 / 6 : ℝ) * (3 : ℕ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  rw [hc, div_eq_inv_mul]

lemma root3_pow3 {t : ℂ} (ht : t ≠ 0) : root3 t ^ 3 = t := by
  unfold root3
  rw [← Complex.exp_nat_mul]
  have harg : (3 : ℕ) * ((1 / 3 : ℂ) * Complex.log t) = Complex.log t := by push_cast; ring
  rw [harg, Complex.exp_log ht]

lemma hasDerivAt_root3 {t : ℂ} (ht : t ∈ Complex.slitPlane) :
    HasDerivAt root3 (root3 t * ((1 / 3 : ℂ) * t⁻¹)) t := by
  unfold root3
  have h1 := ((Complex.hasDerivAt_log ht).const_mul (1 / 3 : ℂ)).cexp
  simpa [mul_comm] using h1

lemma hasDerivAt_w {z : ℂ}
    (h1 : z - (r3 : ℂ) ∈ Complex.slitPlane) (h2 : z + (r3 : ℂ) ∈ Complex.slitPlane)
    (h3 : z - (r2 : ℂ) ∈ Complex.slitPlane) (h4 : z + (r2 : ℂ) ∈ Complex.slitPlane)
    (h5 : z - (r1 : ℂ) ∈ Complex.slitPlane) (h6 : z + (r1 : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt w
      (w z * ((1 / 3 : ℂ) *
        ((z - (r3 : ℂ))⁻¹ + (z + (r3 : ℂ))⁻¹ + (z - (r2 : ℂ))⁻¹ +
         (z + (r2 : ℂ))⁻¹ + (z - (r1 : ℂ))⁻¹ + (z + (r1 : ℂ))⁻¹))) z := by
  unfold w
  have hd_sub : ∀ ρ : ℝ, z - (ρ : ℂ) ∈ Complex.slitPlane →
      HasDerivAt (fun u : ℂ => Complex.log (u - (ρ : ℂ))) ((z - (ρ : ℂ))⁻¹) z := fun ρ hρ => by
    have h := (Complex.hasDerivAt_log hρ).comp z ((hasDerivAt_id z).sub_const (ρ : ℂ))
    simpa [Function.comp_def, mul_one] using h
  have hd_add : ∀ ρ : ℝ, z + (ρ : ℂ) ∈ Complex.slitPlane →
      HasDerivAt (fun u : ℂ => Complex.log (u + (ρ : ℂ))) ((z + (ρ : ℂ))⁻¹) z := fun ρ hρ => by
    have h := (Complex.hasDerivAt_log hρ).comp z ((hasDerivAt_id z).add_const (ρ : ℂ))
    simpa [Function.comp_def, mul_one] using h
  have hsum := (((((hd_sub r3 h1).add (hd_add r3 h2)).add (hd_sub r2 h3)).add
    (hd_add r2 h4)).add (hd_sub r1 h5)).add (hd_add r1 h6)
  have hexp := (hsum.const_mul (1 / 3 : ℂ)).cexp.const_mul (((720 : ℝ) ^ (-(1 / 6 : ℝ)) : ℝ) : ℂ)
  exact hexp.congr_deriv (by simp only [Pi.add_apply]; ring)

/-! ### Definition and holomorphicity of A_C on sectorS -/

noncomputable def g0 (t z : ℂ) : ℂ :=
  Complex.exp (α0 * root3 t * w z - z ^ 2 / 2)

noncomputable def g1 (t z : ℂ) : ℂ :=
  Complex.exp (-root3 t * w z - z ^ 2 / 2)

noncomputable def g2 (t z : ℂ) : ℂ :=
  Complex.exp (α2 * root3 t * w z - z ^ 2 / 2)

noncomputable def I_mid (t : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..r3, E3 (-t * (OMA.S_mo_507347.H 6 x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2))

noncomputable def I_neg (t : ℂ) : ℂ :=
  ∫ x in Set.Ioi r3, g1 t (x : ℂ)

noncomputable def I_vert_up (t : ℂ) : ℂ :=
  ∫ y in (0 : ℝ)..(1 / 2 : ℝ), g0 t ((r3 : ℂ) + (y : ℂ) * Complex.I) * Complex.I

noncomputable def I_ray_up (t : ℂ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ), g0 t (zUp s) * ((1 : ℂ) + ((3 / 4 : ℝ) : ℂ) * Complex.I)

noncomputable def I_vert_down (t : ℂ) : ℂ :=
  ∫ y in (0 : ℝ)..(1 / 2 : ℝ), g2 t ((r3 : ℂ) - (y : ℂ) * Complex.I) * (-Complex.I)

noncomputable def I_ray_down (t : ℂ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ), g2 t (zDown s) * ((1 : ℂ) - ((3 / 4 : ℝ) : ℂ) * Complex.I)

noncomputable def A_C (t : ℂ) : ℂ :=
  (Real.sqrt (2 / Real.pi) : ℂ) *
    (I_mid t + (1 / 3 : ℂ) * (I_neg t + I_vert_up t + I_ray_up t + I_vert_down t + I_ray_down t))

noncomputable def A_R (t : ℝ) : ℝ := (A_C (t : ℂ)).re

lemma integrable_pow_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n * Real.exp (-a * x ^ 2)) volume := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hle : ∀ x : ℝ, |x| ^ n * Real.exp (-a * x ^ 2) ≤
      (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ)) * Real.exp (-(a / 2) * x ^ 2) := by
    intro x
    have h1 : |x| ^ n ≤ 1 + (x ^ 2) ^ n := by
      by_cases hx : |x| ≤ 1
      · linarith [pow_le_one₀ (abs_nonneg x) hx (n := n), pow_nonneg (sq_nonneg x) n]
      · push Not at hx
        have hsq : |x| ^ n ≤ (|x| ^ 2) ^ n := by
          rw [← pow_mul]; exact pow_le_pow_right₀ hx.le (by omega)
        rw [sq_abs] at hsq; linarith
    have h2 : (x ^ 2) ^ n ≤ (a / 2)⁻¹ ^ n * (n.factorial : ℝ) * Real.exp ((a / 2) * x ^ 2) := by
      have hexp := Real.pow_div_factorial_le_exp ((a / 2) * x ^ 2) (by positivity) n
      have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      rw [div_le_iff₀ hfac, mul_comm (Real.exp _)] at hexp
      rw [mul_pow] at hexp
      calc (x ^ 2) ^ n = (a / 2)⁻¹ ^ n * ((a / 2) ^ n * (x ^ 2) ^ n) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha2.ne', one_pow, one_mul]
        _ ≤ (a / 2)⁻¹ ^ n * ((n.factorial : ℝ) * Real.exp ((a / 2) * x ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (a / 2)⁻¹ ^ n * (n.factorial : ℝ) * Real.exp ((a / 2) * x ^ 2) := by ring
    have he1 : (1 : ℝ) ≤ Real.exp ((a / 2) * x ^ 2) := Real.one_le_exp (by positivity)
    have h3 : |x| ^ n ≤ (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ)) * Real.exp ((a / 2) * x ^ 2) := by
      nlinarith
    calc |x| ^ n * Real.exp (-a * x ^ 2)
        ≤ ((1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ)) * Real.exp ((a / 2) * x ^ 2)) *
            Real.exp (-a * x ^ 2) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ)) * Real.exp (-(a / 2) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  refine ((integrable_exp_neg_mul_sq ha2).const_mul
      (1 + (a / 2)⁻¹ ^ n * (n.factorial : ℝ))).mono' ?_ ?_
  · exact (continuous_abs.pow n |>.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) n) (Real.exp_pos _).le)]
    exact hle x

lemma zUp_sq_re (s : ℝ) :
    ((zUp s) ^ 2).re = r3 ^ 2 - 1 / 4 + 2 * (r3 - 3 / 8) * s + (7 / 16 : ℝ) * s ^ 2 := by
  dsimp [zUp]
  simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one,
    add_zero, zero_add, sub_zero]
  ring

lemma zDown_sq_re (s : ℝ) :
    ((zDown s) ^ 2).re = r3 ^ 2 - 1 / 4 + 2 * (r3 - 3 / 8) * s + (7 / 16 : ℝ) * s ^ 2 := by
  rw [← zUp_conj, ← map_pow, Complex.conj_re, zUp_sq_re]

lemma differentiableOn_I_mid : DifferentiableOn ℂ I_mid sectorS := by
  intro t0 _
  refine DifferentiableAt.differentiableWithinAt ?_
  let F : ℂ → ℝ → ℂ := fun t x =>
    E3 (-t * (OMA.S_mo_507347.H 6 x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2))
  let F' : ℂ → ℝ → ℂ := fun t x =>
    (deriv E3 (-t * (OMA.S_mo_507347.H 6 x : ℂ)) * -(OMA.S_mo_507347.H 6 x : ℂ)) *
      Complex.exp (-((x : ℂ) ^ 2 / 2))
  have hH_cont : Continuous (fun x : ℝ => (OMA.S_mo_507347.H 6 x : ℂ)) := by
    have hR : Continuous (OMA.S_mo_507347.H 6) := by
      have : OMA.S_mo_507347.H 6 = fun x => (x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15) / Real.sqrt 720 :=
        funext H6_eq
      rw [this]; fun_prop
    exact Complex.continuous_ofReal.comp hR
  have hdE3_cont : Continuous (deriv E3) :=
    continuousOn_univ.mp (E3_differentiable.differentiableOn.deriv isOpen_univ).continuousOn
  have hF_cont : Continuous (fun p : ℂ × ℝ => F p.1 p.2) := by
    dsimp [F]
    exact (E3_differentiable.continuous.comp ((continuous_fst.neg).mul (hH_cont.comp continuous_snd))).mul
      (Complex.continuous_exp.comp
        ((((Complex.continuous_ofReal.comp continuous_snd).pow 2).div_const 2).neg))
  have hF'_cont : Continuous (fun p : ℂ × ℝ => F' p.1 p.2) := by
    dsimp [F']
    exact ((hdE3_cont.comp ((continuous_fst.neg).mul (hH_cont.comp continuous_snd))).mul
      (hH_cont.comp continuous_snd).neg).mul
      (Complex.continuous_exp.comp
        ((((Complex.continuous_ofReal.comp continuous_snd).pow 2).div_const 2).neg))
  have hcomp : IsCompact (Metric.closedBall t0 1 ×ˢ Set.uIcc (0 : ℝ) r3) :=
    (isCompact_closedBall t0 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := r3) (s := Metric.ball t0 1) (x₀ := t0)
    (F := F) (F' := F') (bound := fun _ => max M 0)
    (Metric.ball_mem_nhds t0 zero_lt_one)
    (Eventually.of_forall fun t =>
      (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.aestronglyMeasurable
        measurableSet_uIoc)
    ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 r3)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.aestronglyMeasurable
      measurableSet_uIoc)
    (Eventually.of_forall fun x hx t ht =>
      le_trans (hM (t, x) ⟨Metric.ball_subset_closedBall ht, Set.uIoc_subset_uIcc hx⟩) (le_max_left _ _))
    intervalIntegrable_const
    (Eventually.of_forall fun x _ t _ => by
      dsimp [F, F']
      have h1 : HasDerivAt (fun u : ℂ => -u * (OMA.S_mo_507347.H 6 x : ℂ))
          (-(OMA.S_mo_507347.H 6 x : ℂ)) t := by
        simpa using ((hasDerivAt_id t).neg.mul_const (OMA.S_mo_507347.H 6 x : ℂ))
      exact ((E3_differentiable _).hasDerivAt.comp t h1).mul_const _)
  exact hdiff.2.differentiableAt

lemma differentiableOn_I_neg : DifferentiableOn ℂ I_neg sectorS := by
  intro t0 ht0
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_sectorS t0 ht0
  set δ' : ℝ := min (δ / 2) (‖t0‖ / 2)
  have ht0_ne : t0 ≠ 0 := sectorS_ne_zero ht0
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos (norm_pos_iff.mpr ht0_ne))
  have hball_sub : Metric.ball t0 δ' ⊆ sectorS :=
    Subset.trans (Metric.ball_subset_ball (by dsimp [δ']; linarith [min_le_left (δ / 2) (‖t0‖ / 2)])) hδ_sub
  have hcb_sub : Metric.closedBall t0 (δ' / 2) ⊆ sectorS :=
    Subset.trans (Metric.closedBall_subset_ball (by linarith)) hball_sub
  let F : ℂ → ℝ → ℂ := fun t x => g1 t (x : ℂ)
  let F' : ℂ → ℝ → ℂ := fun t x =>
    g1 t (x : ℂ) * (-(root3 t * ((1 / 3 : ℂ) * t⁻¹)) * w (x : ℂ))
  have hrt_cont : ContinuousOn (fun t : ℂ => root3 t * ((1 / 3 : ℂ) * t⁻¹))
      (Metric.closedBall t0 (δ' / 2)) := by
    have hdiff_rt : DifferentiableOn ℂ root3 sectorS :=
      fun t ht => (hasDerivAt_root3 (sectorS_mem_slitPlane ht)).differentiableAt.differentiableWithinAt
    refine (hdiff_rt.continuousOn.mono hcb_sub).mul (continuousOn_const.mul ?_)
    exact continuousOn_inv₀.mono fun t ht => sectorS_ne_zero (hcb_sub ht)
  obtain ⟨C, hC⟩ := (isCompact_closedBall t0 (δ' / 2)).exists_bound_of_continuousOn hrt_cont
  let bound : ℝ → ℝ := fun x => max C 0 * ((|x| + 4) ^ 2 * Real.exp (-x ^ 2 / 2))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi r3)) := by
    have h1 : Integrable (fun x : ℝ =>
        (|x| ^ 2 + 8 * |x| + 16) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
      have i2 := integrable_pow_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 2
      have i1 := (integrable_pow_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 1).const_mul 8
      have i0 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 16
      exact ((i2.add i1).add i0).congr (ae_of_all _ fun x => by simp only [Pi.add_apply, pow_one]; ring)
    exact (h1.const_mul (max C 0)).restrict.congr (ae_of_all _ fun x => by
      dsimp [bound]; congr 1; ring_nf)
  have hw_cont : ContinuousOn (fun x : ℝ => w (x : ℂ)) (Set.Ioi r3) := by
    intro x hx
    have hx' : r3 < x := Set.mem_Ioi.mp hx
    have hr1 := r1_bounds
    have hr2 := r2_bounds
    have hr3 := r3_bounds
    have hsp : ∀ ρ : ℝ, ρ ≤ r3 → (x : ℂ) - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ hρ =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    have hsp_add : ∀ ρ : ℝ, -ρ ≤ r3 → (x : ℂ) + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ hρ => by
      simpa [sub_neg_eq_add] using hsp (-ρ) hρ
    exact ((hasDerivAt_w (hsp r3 le_rfl) (hsp_add r3 (by linarith)) (hsp r2 (by linarith))
      (hsp_add r2 (by linarith)) (hsp r1 (by linarith)) (hsp_add r1 (by linarith))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hF_meas : ∀ t : ℂ, AEStronglyMeasurable (F t) (volume.restrict (Set.Ioi r3)) := fun t => by
    have hcont : ContinuousOn (F t) (Set.Ioi r3) := by
      dsimp [F, g1]
      exact Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          (((Complex.continuous_ofReal.pow 2).div_const 2).continuousOn))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' t0) (volume.restrict (Set.Ioi r3)) := by
    have hcont : ContinuousOn (F' t0) (Set.Ioi r3) := by
      dsimp [F', g1]
      exact (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          (((Complex.continuous_ofReal.pow 2).div_const 2).continuousOn))).mul
        (continuousOn_const.mul hw_cont)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F t0) (volume.restrict (Set.Ioi r3)) := by
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).restrict).mono'
      (hF_meas t0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp [F, g1]
    rw [Complex.norm_exp, Complex.sub_re]
    have hre1 : (-root3 t0 * w (x : ℂ)).re ≤ 0 := neg_ray_re_le_zero ht0 hx
    have hre2 : (((x : ℂ) ^ 2 / 2)).re = (1 / 2 : ℝ) * x ^ 2 := by
      rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, ← Complex.ofReal_div,
        Complex.ofReal_re]; ring
    rw [hre2]
    exact Real.exp_le_exp.mpr (by linarith)
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi r3)) (s := Metric.ball t0 (δ' / 2)) (x₀ := t0)
    (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds t0 (half_pos hδ'_pos))
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      intro t ht
      have htx : t ∈ sectorS := hcb_sub (Metric.ball_subset_closedBall ht)
      have hx' : r3 < x := hx
      have hr1 := r1_bounds; have hr2 := r2_bounds; have hr3 := r3_bounds
      have hne_sub : ∀ ρ : ℝ, ρ ≤ r3 → (x : ℂ) - (ρ : ℂ) ≠ 0 := fun ρ hρ h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hne_add : ∀ ρ : ℝ, -ρ ≤ r3 → (x : ℂ) + (ρ : ℂ) ≠ 0 := fun ρ hρ => by
        simpa [sub_neg_eq_add] using hne_sub (-ρ) hρ
      dsimp [F', g1, bound]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp, Complex.sub_re]
      have hre1 := neg_ray_re_le_zero htx hx'
      have hre2 : (((x : ℂ) ^ 2 / 2)).re = x ^ 2 / 2 := by
        rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, ← Complex.ofReal_div,
          Complex.ofReal_re]
      have hg1 : Real.exp ((-root3 t * w (x : ℂ)).re - (((x : ℂ) ^ 2 / 2)).re) ≤
          Real.exp (-x ^ 2 / 2) := by rw [hre2]; exact Real.exp_le_exp.mpr (by linarith)
      have hC' : ‖root3 t * ((1 / 3 : ℂ) * t⁻¹)‖ ≤ max C 0 :=
        (hC t (Metric.ball_subset_closedBall ht)).trans (le_max_left _ _)
      have hw' : ‖w (x : ℂ)‖ ≤ (|x| + 4) ^ 2 := by
        have := w_norm_le (hne_sub r3 le_rfl) (hne_add r3 (by linarith)) (hne_sub r2 (by linarith))
          (hne_add r2 (by linarith)) (hne_sub r1 (by linarith)) (hne_add r1 (by linarith))
        simpa [Complex.norm_real, Real.norm_eq_abs] using this
      calc Real.exp ((-root3 t * w (x : ℂ)).re - (((x : ℂ) ^ 2 / 2)).re) *
            (‖root3 t * ((1 / 3 : ℂ) * t⁻¹)‖ * ‖w (x : ℂ)‖)
          ≤ Real.exp (-x ^ 2 / 2) * (max C 0 * (|x| + 4) ^ 2) :=
            mul_le_mul hg1 (mul_le_mul hC' hw' (norm_nonneg _) (le_max_right _ _))
              (by positivity) (Real.exp_pos _).le
        _ = max C 0 * ((|x| + 4) ^ 2 * Real.exp (-x ^ 2 / 2)) := by ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      intro t ht
      have htx : t ∈ sectorS := hcb_sub (Metric.ball_subset_closedBall ht)
      dsimp [F, F', g1]
      have h1 := ((hasDerivAt_root3 (sectorS_mem_slitPlane htx)).neg.mul_const (w (x : ℂ))).sub_const
        ((x : ℂ) ^ 2 / 2)
      exact h1.cexp.congr_deriv (by simp only [Pi.neg_apply]))
  exact hdiff.2.differentiableAt

lemma differentiableOn_I_ray_up : DifferentiableOn ℂ I_ray_up sectorS := by
  intro t0 ht0
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_sectorS t0 ht0
  set δ' : ℝ := min (δ / 2) (‖t0‖ / 2)
  have ht0_ne : t0 ≠ 0 := sectorS_ne_zero ht0
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos (norm_pos_iff.mpr ht0_ne))
  have hcb_sub : Metric.closedBall t0 (δ' / 2) ⊆ sectorS :=
    Subset.trans (Metric.closedBall_subset_ball
      (by dsimp [δ']; linarith [min_le_left (δ / 2) (‖t0‖ / 2)])) hδ_sub
  set v : ℂ := (1 : ℂ) + ((3 / 4 : ℝ) : ℂ) * Complex.I
  let F : ℂ → ℝ → ℂ := fun t s => g0 t (zUp s) * v
  let F' : ℂ → ℝ → ℂ := fun t s =>
    (g0 t (zUp s) * (α0 * (root3 t * ((1 / 3 : ℂ) * t⁻¹)) * w (zUp s))) * v
  have hrt_cont : ContinuousOn (fun t : ℂ => α0 * (root3 t * ((1 / 3 : ℂ) * t⁻¹)))
      (Metric.closedBall t0 (δ' / 2)) := by
    have hdiff_rt : DifferentiableOn ℂ root3 sectorS :=
      fun t ht => (hasDerivAt_root3 (sectorS_mem_slitPlane ht)).differentiableAt.differentiableWithinAt
    refine continuousOn_const.mul ((hdiff_rt.continuousOn.mono hcb_sub).mul (continuousOn_const.mul ?_))
    exact continuousOn_inv₀.mono fun t ht => sectorS_ne_zero (hcb_sub ht)
  obtain ⟨C, hC⟩ := (isCompact_closedBall t0 (δ' / 2)).exists_bound_of_continuousOn hrt_cont
  have hzUp_cont : Continuous zUp := by unfold zUp; fun_prop
  have hw_cont : ContinuousOn (fun s : ℝ => w (zUp s)) (Set.Ioi 0) := by
    intro s hs
    have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
    have hsp : ∀ ρ : ℝ, zUp s - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => zUp_sub_mem_slitPlane s hs0 ρ
    have hsp_add : ∀ ρ : ℝ, zUp s + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => by
      simpa [sub_neg_eq_add] using hsp (-ρ)
    exact ((hasDerivAt_w (hsp r3) (hsp_add r3) (hsp r2) (hsp_add r2) (hsp r1)
      (hsp_add r1)).continuousAt.comp hzUp_cont.continuousAt).continuousWithinAt
  have hzUp_norm : ∀ s : ℝ, 0 ≤ s → ‖zUp s‖ ≤ 2 * |s| + 4 := by
    intro s hs
    have hr3 := r3_bounds
    have habs : |s| = s := abs_of_nonneg hs
    calc ‖zUp s‖ ≤ ‖((r3 + s : ℝ) : ℂ)‖ + ‖((1 / 2 + 3 / 4 * s : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |r3 + s| + |1 / 2 + 3 / 4 * s| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ = (r3 + s) + (1 / 2 + 3 / 4 * s) := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      _ ≤ 2 * |s| + 4 := by rw [habs]; linarith
  have hexp_decay : ∀ s : ℝ, 0 ≤ s →
      Real.exp (-((zUp s) ^ 2 / 2).re) ≤ Real.exp (-(7 / 32 : ℝ) * s ^ 2) := by
    intro s hs
    have hr3 := r3_bounds
    have hre : ((zUp s) ^ 2 / 2).re = ((zUp s) ^ 2).re / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, Complex.div_ofReal_re]
    rw [hre, zUp_sq_re]
    apply Real.exp_le_exp.mpr
    nlinarith
  let bound : ℝ → ℝ := fun s => max C 0 * ‖v‖ * ((2 * |s| + 8) ^ 2 * Real.exp (-(7 / 32 : ℝ) * s ^ 2))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    have h1 : Integrable (fun s : ℝ =>
        (4 * |s| ^ 2 + 32 * |s| + 64) * Real.exp (-(7 / 32 : ℝ) * s ^ 2)) volume := by
      have i2 := (integrable_pow_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 7 / 32) 2).const_mul 4
      have i1 := (integrable_pow_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 7 / 32) 1).const_mul 32
      have i0 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 7 / 32)).const_mul 64
      exact ((i2.add i1).add i0).congr (ae_of_all _ fun s => by simp only [Pi.add_apply, pow_one]; ring)
    exact (h1.const_mul (max C 0 * ‖v‖)).restrict.congr (ae_of_all _ fun s => by
      dsimp [bound]; ring_nf)
  have hF_meas : ∀ t : ℂ, AEStronglyMeasurable (F t) (volume.restrict (Set.Ioi 0)) := fun t => by
    have hcont : ContinuousOn (F t) (Set.Ioi 0) := by
      dsimp [F, g0]
      exact (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          (((hzUp_cont.pow 2).div_const 2).continuousOn))).mul continuousOn_const
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' t0) (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (F' t0) (Set.Ioi 0) := by
      dsimp [F', g0]
      exact ((Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          (((hzUp_cont.pow 2).div_const 2).continuousOn))).mul
        (continuousOn_const.mul hw_cont)).mul continuousOn_const
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F t0) (volume.restrict (Set.Ioi 0)) := by
    refine (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 7 / 32)).const_mul ‖v‖).restrict).mono'
      (hF_meas t0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
    dsimp [F, g0]
    rw [norm_mul, Complex.norm_exp, Complex.sub_re]
    have h1 := ray_up_re_le_zero ht0 hs0
    have h2 : Real.exp ((α0 * root3 t0 * w (zUp s)).re - ((zUp s) ^ 2 / 2).re) ≤
        Real.exp (-(7 / 32 : ℝ) * s ^ 2) :=
      (Real.exp_le_exp.mpr (by linarith)).trans (hexp_decay s hs0)
    calc _ ≤ Real.exp (-(7 / 32 : ℝ) * s ^ 2) * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖v‖ * Real.exp (-(7 / 32 : ℝ) * s ^ 2) := mul_comm _ _
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 0)) (s := Metric.ball t0 (δ' / 2)) (x₀ := t0)
    (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds t0 (half_pos hδ'_pos))
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      intro t ht
      have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
      have htx : t ∈ sectorS := hcb_sub (Metric.ball_subset_closedBall ht)
      have hne : ∀ ρ : ℝ, zUp s - (ρ : ℂ) ≠ 0 := fun ρ =>
        Complex.slitPlane_ne_zero (zUp_sub_mem_slitPlane s hs0 ρ)
      have hne_add : ∀ ρ : ℝ, zUp s + (ρ : ℂ) ≠ 0 := fun ρ => by
        simpa [sub_neg_eq_add] using hne (-ρ)
      dsimp [F', g0, bound]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.sub_re]
      have hre := ray_up_re_le_zero htx hs0
      have hg0 : Real.exp ((α0 * root3 t * w (zUp s)).re - ((zUp s) ^ 2 / 2).re) ≤
          Real.exp (-(7 / 32 : ℝ) * s ^ 2) :=
        (Real.exp_le_exp.mpr (by linarith)).trans (hexp_decay s hs0)
      have hC' : ‖α0 * (root3 t * ((1 / 3 : ℂ) * t⁻¹))‖ ≤ max C 0 :=
        (hC t (Metric.ball_subset_closedBall ht)).trans (le_max_left _ _)
      have hw' : ‖w (zUp s)‖ ≤ (2 * |s| + 8) ^ 2 := by
        calc ‖w (zUp s)‖ ≤ (‖zUp s‖ + 4) ^ 2 :=
              w_norm_le (hne r3) (hne_add r3) (hne r2) (hne_add r2) (hne r1) (hne_add r1)
          _ ≤ (2 * |s| + 8) ^ 2 := by
              have := hzUp_norm s hs0; nlinarith [norm_nonneg (zUp s), abs_nonneg s]
      calc Real.exp ((α0 * root3 t * w (zUp s)).re - ((zUp s) ^ 2 / 2).re) *
            (‖α0 * (root3 t * ((1 / 3 : ℂ) * t⁻¹))‖ * ‖w (zUp s)‖) * ‖v‖
          ≤ Real.exp (-(7 / 32 : ℝ) * s ^ 2) * (max C 0 * (2 * |s| + 8) ^ 2) * ‖v‖ := by
            have h1 := mul_le_mul hC' hw' (norm_nonneg _) (le_max_right _ _)
            have h2 := mul_le_mul hg0 h1 (by positivity) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = max C 0 * ‖v‖ * ((2 * |s| + 8) ^ 2 * Real.exp (-(7 / 32 : ℝ) * s ^ 2)) := by ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      intro t ht
      have htx : t ∈ sectorS := hcb_sub (Metric.ball_subset_closedBall ht)
      dsimp [F, F', g0]
      have h1 := (((hasDerivAt_root3 (sectorS_mem_slitPlane htx)).const_mul α0).mul_const
        (w (zUp s))).sub_const ((zUp s) ^ 2 / 2)
      exact (h1.cexp.mul_const v).congr_deriv (by ring))
  exact hdiff.2.differentiableAt

lemma differentiableOn_I_ray_down : DifferentiableOn ℂ I_ray_down sectorS := by
  intro t0 ht0
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_sectorS t0 ht0
  set δ' : ℝ := min (δ / 2) (‖t0‖ / 2)
  have ht0_ne : t0 ≠ 0 := sectorS_ne_zero ht0
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos (norm_pos_iff.mpr ht0_ne))
  have hcb_sub : Metric.closedBall t0 (δ' / 2) ⊆ sectorS :=
    Subset.trans (Metric.closedBall_subset_ball
      (by dsimp [δ']; linarith [min_le_left (δ / 2) (‖t0‖ / 2)])) hδ_sub
  set v : ℂ := (1 : ℂ) - ((3 / 4 : ℝ) : ℂ) * Complex.I
  let F : ℂ → ℝ → ℂ := fun t s => g2 t (zDown s) * v
  let F' : ℂ → ℝ → ℂ := fun t s =>
    (g2 t (zDown s) * (α2 * (root3 t * ((1 / 3 : ℂ) * t⁻¹)) * w (zDown s))) * v
  have hrt_cont : ContinuousOn (fun t : ℂ => α2 * (root3 t * ((1 / 3 : ℂ) * t⁻¹)))
      (Metric.closedBall t0 (δ' / 2)) := by
    have hdiff_rt : DifferentiableOn ℂ root3 sectorS :=
      fun t ht => (hasDerivAt_root3 (sectorS_mem_slitPlane ht)).differentiableAt.differentiableWithinAt
    refine continuousOn_const.mul ((hdiff_rt.continuousOn.mono hcb_sub).mul (continuousOn_const.mul ?_))
    exact continuousOn_inv₀.mono fun t ht => sectorS_ne_zero (hcb_sub ht)
  obtain ⟨C, hC⟩ := (isCompact_closedBall t0 (δ' / 2)).exists_bound_of_continuousOn hrt_cont
  have hzDown_cont : Continuous zDown := by unfold zDown; fun_prop
  have hzDown_sp : ∀ s : ℝ, 0 ≤ s → ∀ ρ : ℝ, zDown s - (ρ : ℂ) ∈ Complex.slitPlane := by
    intro s hs ρ
    rw [Complex.mem_slitPlane_iff]; right
    dsimp [zDown]
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_sub, sub_zero]
    linarith
  have hw_cont : ContinuousOn (fun s : ℝ => w (zDown s)) (Set.Ioi 0) := by
    intro s hs
    have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
    have hsp := hzDown_sp s hs0
    have hsp_add : ∀ ρ : ℝ, zDown s + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => by
      simpa [sub_neg_eq_add] using hsp (-ρ)
    exact ((hasDerivAt_w (hsp r3) (hsp_add r3) (hsp r2) (hsp_add r2) (hsp r1)
      (hsp_add r1)).continuousAt.comp hzDown_cont.continuousAt).continuousWithinAt
  have hzDown_norm : ∀ s : ℝ, 0 ≤ s → ‖zDown s‖ ≤ 2 * |s| + 4 := by
    intro s hs
    have hr3 := r3_bounds
    have habs : |s| = s := abs_of_nonneg hs
    calc ‖zDown s‖ ≤ ‖((r3 + s : ℝ) : ℂ)‖ + ‖((1 / 2 + 3 / 4 * s : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ = |r3 + s| + |1 / 2 + 3 / 4 * s| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ = (r3 + s) + (1 / 2 + 3 / 4 * s) := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      _ ≤ 2 * |s| + 4 := by rw [habs]; linarith
  have hexp_decay : ∀ s : ℝ, 0 ≤ s →
      Real.exp (-((zDown s) ^ 2 / 2).re) ≤ Real.exp (-(7 / 32 : ℝ) * s ^ 2) := by
    intro s hs
    have hr3 := r3_bounds
    have hre : ((zDown s) ^ 2 / 2).re = ((zDown s) ^ 2).re / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, Complex.div_ofReal_re]
    rw [hre, zDown_sq_re]
    apply Real.exp_le_exp.mpr
    nlinarith
  let bound : ℝ → ℝ := fun s => max C 0 * ‖v‖ * ((2 * |s| + 8) ^ 2 * Real.exp (-(7 / 32 : ℝ) * s ^ 2))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    have h1 : Integrable (fun s : ℝ =>
        (4 * |s| ^ 2 + 32 * |s| + 64) * Real.exp (-(7 / 32 : ℝ) * s ^ 2)) volume := by
      have i2 := (integrable_pow_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 7 / 32) 2).const_mul 4
      have i1 := (integrable_pow_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 7 / 32) 1).const_mul 32
      have i0 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 7 / 32)).const_mul 64
      exact ((i2.add i1).add i0).congr (ae_of_all _ fun s => by simp only [Pi.add_apply, pow_one]; ring)
    exact (h1.const_mul (max C 0 * ‖v‖)).restrict.congr (ae_of_all _ fun s => by
      dsimp [bound]; ring_nf)
  have hF_meas : ∀ t : ℂ, AEStronglyMeasurable (F t) (volume.restrict (Set.Ioi 0)) := fun t => by
    have hcont : ContinuousOn (F t) (Set.Ioi 0) := by
      dsimp [F, g2]
      exact (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          (((hzDown_cont.pow 2).div_const 2).continuousOn))).mul continuousOn_const
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' t0) (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (F' t0) (Set.Ioi 0) := by
      dsimp [F', g2]
      exact ((Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          (((hzDown_cont.pow 2).div_const 2).continuousOn))).mul
        (continuousOn_const.mul hw_cont)).mul continuousOn_const
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (F t0) (volume.restrict (Set.Ioi 0)) := by
    refine (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 7 / 32)).const_mul ‖v‖).restrict).mono'
      (hF_meas t0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
    dsimp [F, g2]
    rw [norm_mul, Complex.norm_exp, Complex.sub_re]
    have h1 := ray_down_re_le_zero ht0 hs0
    have h2 : Real.exp ((α2 * root3 t0 * w (zDown s)).re - ((zDown s) ^ 2 / 2).re) ≤
        Real.exp (-(7 / 32 : ℝ) * s ^ 2) :=
      (Real.exp_le_exp.mpr (by linarith)).trans (hexp_decay s hs0)
    calc _ ≤ Real.exp (-(7 / 32 : ℝ) * s ^ 2) * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖v‖ * Real.exp (-(7 / 32 : ℝ) * s ^ 2) := mul_comm _ _
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi 0)) (s := Metric.ball t0 (δ' / 2)) (x₀ := t0)
    (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds t0 (half_pos hδ'_pos))
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      intro t ht
      have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
      have htx : t ∈ sectorS := hcb_sub (Metric.ball_subset_closedBall ht)
      have hne : ∀ ρ : ℝ, zDown s - (ρ : ℂ) ≠ 0 := fun ρ =>
        Complex.slitPlane_ne_zero (hzDown_sp s hs0 ρ)
      have hne_add : ∀ ρ : ℝ, zDown s + (ρ : ℂ) ≠ 0 := fun ρ => by
        simpa [sub_neg_eq_add] using hne (-ρ)
      dsimp [F', g2, bound]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.sub_re]
      have hre := ray_down_re_le_zero htx hs0
      have hg2 : Real.exp ((α2 * root3 t * w (zDown s)).re - ((zDown s) ^ 2 / 2).re) ≤
          Real.exp (-(7 / 32 : ℝ) * s ^ 2) :=
        (Real.exp_le_exp.mpr (by linarith)).trans (hexp_decay s hs0)
      have hC' : ‖α2 * (root3 t * ((1 / 3 : ℂ) * t⁻¹))‖ ≤ max C 0 :=
        (hC t (Metric.ball_subset_closedBall ht)).trans (le_max_left _ _)
      have hw' : ‖w (zDown s)‖ ≤ (2 * |s| + 8) ^ 2 := by
        calc ‖w (zDown s)‖ ≤ (‖zDown s‖ + 4) ^ 2 :=
              w_norm_le (hne r3) (hne_add r3) (hne r2) (hne_add r2) (hne r1) (hne_add r1)
          _ ≤ (2 * |s| + 8) ^ 2 := by
              have := hzDown_norm s hs0; nlinarith [norm_nonneg (zDown s), abs_nonneg s]
      calc Real.exp ((α2 * root3 t * w (zDown s)).re - ((zDown s) ^ 2 / 2).re) *
            (‖α2 * (root3 t * ((1 / 3 : ℂ) * t⁻¹))‖ * ‖w (zDown s)‖) * ‖v‖
          ≤ Real.exp (-(7 / 32 : ℝ) * s ^ 2) * (max C 0 * (2 * |s| + 8) ^ 2) * ‖v‖ := by
            have h1 := mul_le_mul hC' hw' (norm_nonneg _) (le_max_right _ _)
            have h2 := mul_le_mul hg2 h1 (by positivity) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = max C 0 * ‖v‖ * ((2 * |s| + 8) ^ 2 * Real.exp (-(7 / 32 : ℝ) * s ^ 2)) := by ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      intro t ht
      have htx : t ∈ sectorS := hcb_sub (Metric.ball_subset_closedBall ht)
      dsimp [F, F', g2]
      have h1 := (((hasDerivAt_root3 (sectorS_mem_slitPlane htx)).const_mul α2).mul_const
        (w (zDown s))).sub_const ((zDown s) ^ 2 / 2)
      exact (h1.cexp.mul_const v).congr_deriv (by ring))
  exact hdiff.2.differentiableAt

lemma differentiableOn_I_vert_up : DifferentiableOn ℂ I_vert_up sectorS := by
  intro t0 ht0
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_sectorS t0 ht0
  set δ' : ℝ := min (δ / 2) (‖t0‖ / 2)
  have ht0_ne : t0 ≠ 0 := sectorS_ne_zero ht0
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos (norm_pos_iff.mpr ht0_ne))
  have hcb_sub : Metric.closedBall t0 (δ' / 2) ⊆ sectorS :=
    Subset.trans (Metric.closedBall_subset_ball
      (by dsimp [δ']; linarith [min_le_left (δ / 2) (‖t0‖ / 2)])) hδ_sub
  let F : ℂ → ℝ → ℂ := fun t y => g0 t ((r3 : ℂ) + (y : ℂ) * Complex.I) * Complex.I
  let F' : ℂ → ℝ → ℂ := fun t y =>
    (g0 t ((r3 : ℂ) + (y : ℂ) * Complex.I) *
      (α0 * (root3 t * ((1 / 3 : ℂ) * t⁻¹)) * w ((r3 : ℂ) + (y : ℂ) * Complex.I))) * Complex.I
  have hrt_diff : DifferentiableOn ℂ root3 sectorS :=
    fun t ht => (hasDerivAt_root3 (sectorS_mem_slitPlane ht)).differentiableAt.differentiableWithinAt
  have hrt_cont : ContinuousOn root3 (Metric.closedBall t0 (δ' / 2)) :=
    hrt_diff.continuousOn.mono hcb_sub
  have hdrt_cont : ContinuousOn (fun t : ℂ => α0 * (root3 t * ((1 / 3 : ℂ) * t⁻¹)))
      (Metric.closedBall t0 (δ' / 2)) := by
    refine continuousOn_const.mul (hrt_cont.mul (continuousOn_const.mul ?_))
    exact continuousOn_inv₀.mono fun t ht => sectorS_ne_zero (hcb_sub ht)
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall t0 (δ' / 2)).exists_bound_of_continuousOn hrt_cont
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall t0 (δ' / 2)).exists_bound_of_continuousOn hdrt_cont
  have hw_cont : ContinuousOn (fun y : ℝ => w ((r3 : ℂ) + (y : ℂ) * Complex.I)) (Set.Ioc 0 (1 / 2)) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hsp : ∀ ρ : ℝ, (r3 : ℂ) + (y : ℂ) * Complex.I - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => by
      rw [Complex.mem_slitPlane_iff]; right; simp; linarith
    have hsp_add : ∀ ρ : ℝ, (r3 : ℂ) + (y : ℂ) * Complex.I + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => by
      simpa [sub_neg_eq_add] using hsp (-ρ)
    exact ((hasDerivAt_w (hsp r3) (hsp_add r3) (hsp r2) (hsp_add r2) (hsp r1)
      (hsp_add r1)).continuousAt.comp (f := fun u : ℝ => (r3 : ℂ) + (u : ℂ) * Complex.I)
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt)).continuousWithinAt
  have hw_ub : ∀ y ∈ Set.Ioc (0 : ℝ) (1 / 2), ‖w ((r3 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 64 := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hy1 : y ≤ 1 / 2 := hy.2
    have hr3 := r3_bounds
    have hne : ∀ ρ : ℝ, (r3 : ℂ) + (y : ℂ) * Complex.I - (ρ : ℂ) ≠ 0 := fun ρ h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hne_add : ∀ ρ : ℝ, (r3 : ℂ) + (y : ℂ) * Complex.I + (ρ : ℂ) ≠ 0 := fun ρ => by
      simpa [sub_neg_eq_add] using hne (-ρ)
    have hzn : ‖(r3 : ℂ) + (y : ℂ) * Complex.I‖ ≤ 4 := by
      calc ‖(r3 : ℂ) + (y : ℂ) * Complex.I‖ ≤ ‖(r3 : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |r3| + |y| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 4 := by rw [abs_of_pos (by linarith), abs_of_pos hy0]; linarith
    calc ‖w ((r3 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (‖(r3 : ℂ) + (y : ℂ) * Complex.I‖ + 4) ^ 2 :=
          w_norm_le (hne r3) (hne_add r3) (hne r2) (hne_add r2) (hne r1) (hne_add r1)
      _ ≤ (4 + 4) ^ 2 := by nlinarith [norm_nonneg ((r3 : ℂ) + (y : ℂ) * Complex.I)]
      _ = 64 := by norm_num
  have hg0_ub : ∀ t ∈ Metric.closedBall t0 (δ' / 2), ∀ y ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ‖g0 t ((r3 : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.exp (max M1 0 * 64 + 1) := by
    intro t ht y hy
    dsimp [g0]
    rw [Complex.norm_exp, Complex.sub_re]
    have hα0 : ‖α0‖ = 1 := by rw [α0_eq_exp, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have h1 : (α0 * root3 t * w ((r3 : ℂ) + (y : ℂ) * Complex.I)).re ≤ max M1 0 * 64 := by
      calc _ ≤ ‖α0 * root3 t * w ((r3 : ℂ) + (y : ℂ) * Complex.I)‖ := Complex.re_le_norm _
        _ = ‖root3 t‖ * ‖w ((r3 : ℂ) + (y : ℂ) * Complex.I)‖ := by
            rw [norm_mul, norm_mul, hα0, one_mul]
        _ ≤ max M1 0 * 64 :=
            mul_le_mul ((hM1 t ht).trans (le_max_left _ _)) (hw_ub y hy) (norm_nonneg _)
              (le_max_right _ _)
    have h2 : -((((r3 : ℂ) + (y : ℂ) * Complex.I) ^ 2 / 2)).re ≤ 1 := by
      have hre : (((r3 : ℂ) + (y : ℂ) * Complex.I) ^ 2 / 2).re = (r3 ^ 2 - y ^ 2) / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, Complex.div_ofReal_re]
        simp [sq, Complex.mul_re]
      rw [hre]; have hr3 := r3_bounds; nlinarith [hy.1, hy.2]
    exact Real.exp_le_exp.mpr (by linarith)
  have huIoc : Set.uIoc (0 : ℝ) (1 / 2) = Set.Ioc 0 (1 / 2) := Set.uIoc_of_le (by norm_num)
  have hF_meas : ∀ t : ℂ, AEStronglyMeasurable (F t) (volume.restrict (Set.uIoc 0 (1 / 2))) := fun t => by
    rw [huIoc]
    have hcont : ContinuousOn (F t) (Set.Ioc 0 (1 / 2)) := by
      dsimp [F, g0]
      exact (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          ((((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2).div_const 2).continuousOn))).mul
        continuousOn_const
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hF'_meas : AEStronglyMeasurable (F' t0) (volume.restrict (Set.uIoc 0 (1 / 2))) := by
    rw [huIoc]
    have hcont : ContinuousOn (F' t0) (Set.Ioc 0 (1 / 2)) := by
      dsimp [F', g0]
      exact ((Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          ((((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2).div_const 2).continuousOn))).mul
        (continuousOn_const.mul hw_cont)).mul continuousOn_const
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F t0) volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (C := Real.exp (max M1 0 * 64 + 1))
      (hs := by rw [huIoc]; exact measure_Ioc_lt_top.ne)).mono' (hF_meas t0) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [huIoc] at hy
    dsimp [F]
    rw [norm_mul, Complex.norm_I, mul_one]
    exact hg0_ub t0 (Metric.mem_closedBall_self (half_pos hδ'_pos).le) y hy
  let B : ℝ := Real.exp (max M1 0 * 64 + 1) * (max M2 0 * 64)
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1 / 2) (s := Metric.ball t0 (δ' / 2)) (x₀ := t0)
    (F := F) (F' := F') (bound := fun _ => B)
    (Metric.ball_mem_nhds t0 (half_pos hδ'_pos))
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (Eventually.of_forall fun y hy t ht => by
      rw [huIoc] at hy
      have hcb := Metric.ball_subset_closedBall ht
      dsimp [F', B]
      rw [norm_mul, Complex.norm_I, mul_one, norm_mul, norm_mul]
      exact mul_le_mul (hg0_ub t hcb y hy)
        (mul_le_mul ((hM2 t hcb).trans (le_max_left _ _)) (hw_ub y hy) (norm_nonneg _) (le_max_right _ _))
        (by positivity) (Real.exp_pos _).le)
    intervalIntegrable_const
    (Eventually.of_forall fun y _ t ht => by
      have htx : t ∈ sectorS := hcb_sub (Metric.ball_subset_closedBall ht)
      dsimp [F, F', g0]
      have h1 := (((hasDerivAt_root3 (sectorS_mem_slitPlane htx)).const_mul α0).mul_const
        (w ((r3 : ℂ) + (y : ℂ) * Complex.I))).sub_const (((r3 : ℂ) + (y : ℂ) * Complex.I) ^ 2 / 2)
      exact (h1.cexp.mul_const Complex.I).congr_deriv (by ring))
  exact hdiff.2.differentiableAt

lemma differentiableOn_I_vert_down : DifferentiableOn ℂ I_vert_down sectorS := by
  intro t0 ht0
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_sectorS t0 ht0
  set δ' : ℝ := min (δ / 2) (‖t0‖ / 2)
  have ht0_ne : t0 ≠ 0 := sectorS_ne_zero ht0
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos (norm_pos_iff.mpr ht0_ne))
  have hcb_sub : Metric.closedBall t0 (δ' / 2) ⊆ sectorS :=
    Subset.trans (Metric.closedBall_subset_ball
      (by dsimp [δ']; linarith [min_le_left (δ / 2) (‖t0‖ / 2)])) hδ_sub
  let F : ℂ → ℝ → ℂ := fun t y => g2 t ((r3 : ℂ) - (y : ℂ) * Complex.I) * (-Complex.I)
  let F' : ℂ → ℝ → ℂ := fun t y =>
    (g2 t ((r3 : ℂ) - (y : ℂ) * Complex.I) *
      (α2 * (root3 t * ((1 / 3 : ℂ) * t⁻¹)) * w ((r3 : ℂ) - (y : ℂ) * Complex.I))) * (-Complex.I)
  have hrt_diff : DifferentiableOn ℂ root3 sectorS :=
    fun t ht => (hasDerivAt_root3 (sectorS_mem_slitPlane ht)).differentiableAt.differentiableWithinAt
  have hrt_cont : ContinuousOn root3 (Metric.closedBall t0 (δ' / 2)) :=
    hrt_diff.continuousOn.mono hcb_sub
  have hdrt_cont : ContinuousOn (fun t : ℂ => α2 * (root3 t * ((1 / 3 : ℂ) * t⁻¹)))
      (Metric.closedBall t0 (δ' / 2)) := by
    refine continuousOn_const.mul (hrt_cont.mul (continuousOn_const.mul ?_))
    exact continuousOn_inv₀.mono fun t ht => sectorS_ne_zero (hcb_sub ht)
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall t0 (δ' / 2)).exists_bound_of_continuousOn hrt_cont
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall t0 (δ' / 2)).exists_bound_of_continuousOn hdrt_cont
  have hw_cont : ContinuousOn (fun y : ℝ => w ((r3 : ℂ) - (y : ℂ) * Complex.I)) (Set.Ioc 0 (1 / 2)) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hsp : ∀ ρ : ℝ, (r3 : ℂ) - (y : ℂ) * Complex.I - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => by
      rw [Complex.mem_slitPlane_iff]; right; simp; linarith
    have hsp_add : ∀ ρ : ℝ, (r3 : ℂ) - (y : ℂ) * Complex.I + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => by
      simpa [sub_neg_eq_add] using hsp (-ρ)
    exact ((hasDerivAt_w (hsp r3) (hsp_add r3) (hsp r2) (hsp_add r2) (hsp r1)
      (hsp_add r1)).continuousAt.comp (f := fun u : ℝ => (r3 : ℂ) - (u : ℂ) * Complex.I)
      ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt)).continuousWithinAt
  have hw_ub : ∀ y ∈ Set.Ioc (0 : ℝ) (1 / 2), ‖w ((r3 : ℂ) - (y : ℂ) * Complex.I)‖ ≤ 64 := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hy1 : y ≤ 1 / 2 := hy.2
    have hr3 := r3_bounds
    have hne : ∀ ρ : ℝ, (r3 : ℂ) - (y : ℂ) * Complex.I - (ρ : ℂ) ≠ 0 := fun ρ h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hne_add : ∀ ρ : ℝ, (r3 : ℂ) - (y : ℂ) * Complex.I + (ρ : ℂ) ≠ 0 := fun ρ => by
      simpa [sub_neg_eq_add] using hne (-ρ)
    have hzn : ‖(r3 : ℂ) - (y : ℂ) * Complex.I‖ ≤ 4 := by
      calc ‖(r3 : ℂ) - (y : ℂ) * Complex.I‖ ≤ ‖(r3 : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ = |r3| + |y| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 4 := by rw [abs_of_pos (by linarith), abs_of_pos hy0]; linarith
    calc ‖w ((r3 : ℂ) - (y : ℂ) * Complex.I)‖ ≤ (‖(r3 : ℂ) - (y : ℂ) * Complex.I‖ + 4) ^ 2 :=
          w_norm_le (hne r3) (hne_add r3) (hne r2) (hne_add r2) (hne r1) (hne_add r1)
      _ ≤ (4 + 4) ^ 2 := by nlinarith [norm_nonneg ((r3 : ℂ) - (y : ℂ) * Complex.I)]
      _ = 64 := by norm_num
  have hg2_ub : ∀ t ∈ Metric.closedBall t0 (δ' / 2), ∀ y ∈ Set.Ioc (0 : ℝ) (1 / 2),
      ‖g2 t ((r3 : ℂ) - (y : ℂ) * Complex.I)‖ ≤ Real.exp (max M1 0 * 64 + 1) := by
    intro t ht y hy
    dsimp [g2]
    rw [Complex.norm_exp, Complex.sub_re]
    have hα2 : ‖α2‖ = 1 := by
      rw [← α0_conj, Complex.norm_conj, α0_eq_exp, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have h1 : (α2 * root3 t * w ((r3 : ℂ) - (y : ℂ) * Complex.I)).re ≤ max M1 0 * 64 := by
      calc _ ≤ ‖α2 * root3 t * w ((r3 : ℂ) - (y : ℂ) * Complex.I)‖ := Complex.re_le_norm _
        _ = ‖root3 t‖ * ‖w ((r3 : ℂ) - (y : ℂ) * Complex.I)‖ := by
            rw [norm_mul, norm_mul, hα2, one_mul]
        _ ≤ max M1 0 * 64 :=
            mul_le_mul ((hM1 t ht).trans (le_max_left _ _)) (hw_ub y hy) (norm_nonneg _)
              (le_max_right _ _)
    have h2 : -((((r3 : ℂ) - (y : ℂ) * Complex.I) ^ 2 / 2)).re ≤ 1 := by
      have hre : (((r3 : ℂ) - (y : ℂ) * Complex.I) ^ 2 / 2).re = (r3 ^ 2 - y ^ 2) / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, Complex.div_ofReal_re]
        simp [sq, Complex.mul_re]
      rw [hre]; have hr3 := r3_bounds; nlinarith [hy.1, hy.2]
    exact Real.exp_le_exp.mpr (by linarith)
  have huIoc : Set.uIoc (0 : ℝ) (1 / 2) = Set.Ioc 0 (1 / 2) := Set.uIoc_of_le (by norm_num)
  have hF_meas : ∀ t : ℂ, AEStronglyMeasurable (F t) (volume.restrict (Set.uIoc 0 (1 / 2))) := fun t => by
    rw [huIoc]
    have hcont : ContinuousOn (F t) (Set.Ioc 0 (1 / 2)) := by
      dsimp [F, g2]
      exact (Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          ((((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).pow 2).div_const 2).continuousOn))).mul
        continuousOn_const
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hF'_meas : AEStronglyMeasurable (F' t0) (volume.restrict (Set.uIoc 0 (1 / 2))) := by
    rw [huIoc]
    have hcont : ContinuousOn (F' t0) (Set.Ioc 0 (1 / 2)) := by
      dsimp [F', g2]
      exact ((Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul hw_cont).sub
          ((((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).pow 2).div_const 2).continuousOn))).mul
        (continuousOn_const.mul hw_cont)).mul continuousOn_const
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F t0) volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff]
    refine (integrableOn_const (C := Real.exp (max M1 0 * 64 + 1))
      (hs := by rw [huIoc]; exact measure_Ioc_lt_top.ne)).mono' (hF_meas t0) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [huIoc] at hy
    dsimp [F]
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
    exact hg2_ub t0 (Metric.mem_closedBall_self (half_pos hδ'_pos).le) y hy
  let B : ℝ := Real.exp (max M1 0 * 64 + 1) * (max M2 0 * 64)
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1 / 2) (s := Metric.ball t0 (δ' / 2)) (x₀ := t0)
    (F := F) (F' := F') (bound := fun _ => B)
    (Metric.ball_mem_nhds t0 (half_pos hδ'_pos))
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (Eventually.of_forall fun y hy t ht => by
      rw [huIoc] at hy
      have hcb := Metric.ball_subset_closedBall ht
      dsimp [F', B]
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one, norm_mul, norm_mul]
      exact mul_le_mul (hg2_ub t hcb y hy)
        (mul_le_mul ((hM2 t hcb).trans (le_max_left _ _)) (hw_ub y hy) (norm_nonneg _) (le_max_right _ _))
        (by positivity) (Real.exp_pos _).le)
    intervalIntegrable_const
    (Eventually.of_forall fun y _ t ht => by
      have htx : t ∈ sectorS := hcb_sub (Metric.ball_subset_closedBall ht)
      dsimp [F, F', g2]
      have h1 := (((hasDerivAt_root3 (sectorS_mem_slitPlane htx)).const_mul α2).mul_const
        (w ((r3 : ℂ) - (y : ℂ) * Complex.I))).sub_const (((r3 : ℂ) - (y : ℂ) * Complex.I) ^ 2 / 2)
      exact (h1.cexp.mul_const (-Complex.I)).congr_deriv (by ring))
  exact hdiff.2.differentiableAt

lemma A_C_analyticOnNhd : AnalyticOnNhd ℂ A_C sectorS := by
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_sectorS
  unfold A_C
  exact differentiableOn_const _ |>.mul
    (differentiableOn_I_mid.add
      (differentiableOn_const _ |>.mul
        ((((differentiableOn_I_neg.add differentiableOn_I_vert_up).add
          differentiableOn_I_ray_up).add differentiableOn_I_vert_down).add
          differentiableOn_I_ray_down)))

lemma A_R_analyticOnNhd : AnalyticOnNhd ℝ A_R (Set.Ioi 0) := by
  intro t ht
  have h1 : AnalyticAt ℂ A_C (t : ℂ) := A_C_analyticOnNhd (t : ℂ) (ofReal_mem_sectorS ht)
  have h2 : AnalyticAt ℝ A_C (t : ℂ) := h1.restrictScalars
  have h3 : AnalyticAt ℝ (fun x : ℝ => A_C (x : ℂ)) t := h2.comp (Complex.ofRealCLM.analyticAt t)
  exact (Complex.reCLM.analyticAt _).comp h3

/-! ### Section 5: Contour deformation and series agreement on (0, 10^(-6)) -/

lemma rpow_one_third_lt_of_lt_cube {t c : ℝ} (ht0 : 0 ≤ t) (hc0 : 0 ≤ c) (hlt : t < c ^ 3) :
    t ^ (1 / 3 : ℝ) < c := by
  set a : ℝ := t ^ (1 / 3 : ℝ)
  have ha0 : 0 ≤ a := Real.rpow_nonneg ht0 _
  have ha3 : a ^ 3 = t := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
  by_contra hge; push Not at hge
  have : c ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hc0 hge 3
  linarith

lemma tiny_g0_bound {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 1000000)
    {s y : ℝ} (hs : 0 ≤ s) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2 + 3 / 4 * s) (hne : 0 < s ∨ 0 < y) :
    ‖g0 (t : ℂ) (((r3 + s : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.exp (-(1 / 8 : ℝ) * s ^ 2) := by
  set z : ℂ := ((r3 + s : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hr1 := r1_bounds; have hr2 := r2_bounds; have hr3 := r3_bounds
  have hne_sub : ∀ ρ : ℝ, ρ ≤ r3 → z - (ρ : ℂ) ≠ 0 := by
    intro ρ hρ h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    dsimp [z] at hre him; simp at hre him
    rcases hne with hs' | hy' <;> linarith
  have hne_add : ∀ ρ : ℝ, -ρ ≤ r3 → z + (ρ : ℂ) ≠ 0 := fun ρ hρ => by
    simpa [sub_neg_eq_add] using hne_sub (-ρ) hρ
  have hzn : ‖z‖ ≤ 2 * s + 4 := by
    calc ‖z‖ ≤ ‖((r3 + s : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |r3 + s| + |y| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ = (r3 + s) + y := by rw [abs_of_nonneg (by linarith), abs_of_nonneg hy0]
      _ ≤ 2 * s + 4 := by linarith
  have hwn : ‖w z‖ ≤ (2 * s + 8) ^ 2 := by
    have := w_norm_le (hne_sub r3 le_rfl) (hne_add r3 (by linarith)) (hne_sub r2 (by linarith))
      (hne_add r2 (by linarith)) (hne_sub r1 (by linarith)) (hne_add r1 (by linarith))
    nlinarith [norm_nonneg z]
  have ht13 : t ^ (1 / 3 : ℝ) < 1 / 100 :=
    rpow_one_third_lt_of_lt_cube ht0.le (by norm_num) (by norm_num; linarith)
  have hα0 : ‖α0‖ = 1 := by rw [α0_eq_exp, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hrt : ‖root3 (t : ℂ)‖ = t ^ (1 / 3 : ℝ) := by
    rw [root3_real ht0, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  have hre1 : (α0 * root3 (t : ℂ) * w z).re ≤ (1 / 100 : ℝ) * (2 * s + 8) ^ 2 := by
    calc (α0 * root3 (t : ℂ) * w z).re ≤ ‖α0 * root3 (t : ℂ) * w z‖ := Complex.re_le_norm _
      _ = t ^ (1 / 3 : ℝ) * ‖w z‖ := by rw [norm_mul, norm_mul, hα0, one_mul, hrt]
      _ ≤ (1 / 100 : ℝ) * (2 * s + 8) ^ 2 :=
          mul_le_mul ht13.le hwn (norm_nonneg _) (by norm_num)
  have hz2 : (z ^ 2 / 2).re = ((r3 + s) ^ 2 - y ^ 2) / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, Complex.div_ofReal_re]
    dsimp [z]; simp [sq, Complex.mul_re]
  have hy2 : y ^ 2 ≤ (1 / 2 + 3 / 4 * s) ^ 2 := by nlinarith
  have hr3s2 : (3 + s) ^ 2 ≤ (r3 + s) ^ 2 := by nlinarith
  dsimp [g0]
  rw [Complex.norm_exp, Complex.sub_re, hz2]
  exact Real.exp_le_exp.mpr (by nlinarith)

lemma g0_differentiableAt_of_re_gt {t : ℝ} {z : ℂ} (hz : r3 < z.re) :
    DifferentiableAt ℂ (g0 (t : ℂ)) z := by
  have hr1 := r1_bounds; have hr2 := r2_bounds; have hr3 := r3_bounds
  have hsp : ∀ ρ : ℝ, ρ ≤ r3 → z - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ hρ =>
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hsp_add : ∀ ρ : ℝ, -ρ ≤ r3 → z + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ hρ => by
    simpa [sub_neg_eq_add] using hsp (-ρ) hρ
  have hw := (hasDerivAt_w (hsp r3 le_rfl) (hsp_add r3 (by linarith)) (hsp r2 (by linarith))
    (hsp_add r2 (by linarith)) (hsp r1 (by linarith)) (hsp_add r1 (by linarith))).differentiableAt
  unfold g0
  exact (((differentiableAt_const _).mul hw).sub ((differentiableAt_id.pow 2).div_const 2)).cexp

lemma g0_differentiableAt_of_im_pos {t : ℝ} {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ (g0 (t : ℂ)) z := by
  have hsp : ∀ ρ : ℝ, z - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ =>
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
  have hsp_add : ∀ ρ : ℝ, z + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => by
    simpa [sub_neg_eq_add] using hsp (-ρ)
  have hw := (hasDerivAt_w (hsp r3) (hsp_add r3) (hsp r2) (hsp_add r2) (hsp r1)
    (hsp_add r1)).differentiableAt
  unfold g0
  exact (((differentiableAt_const _).mul hw).sub ((differentiableAt_id.pow 2).div_const 2)).cexp

lemma rect_shift_g0 {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 1000000) :
    ∫ x in Set.Ioi r3, g0 (t : ℂ) (x : ℂ) =
      I_vert_up (t : ℂ) + ∫ s in Set.Ioi (0 : ℝ), g0 (t : ℂ) (((r3 + s : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) := by
  -- Integrability of g0 on Ioi r3 and on horizontal ray
  have hint_real : IntegrableOn (fun x : ℝ => g0 (t : ℂ) (x : ℂ)) (Set.Ioi r3) volume := by
    have hcont : ContinuousOn (fun x : ℝ => g0 (t : ℂ) (x : ℂ)) (Set.Ioi r3) := fun x hx =>
      ((g0_differentiableAt_of_re_gt (t := t) (by simpa using hx)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    have hdom : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 8 : ℝ) * (x - r3) ^ 2)) (Set.Ioi r3) volume := by
      have h1 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right r3
      exact h1.integrableOn
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxs : 0 < x - r3 := sub_pos.mpr hx
    have h := tiny_g0_bound ht0 ht hxs.le le_rfl (by linarith) (Or.inl hxs)
    have hzx : (((r3 + (x - r3) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = (x : ℂ) := by
      push_cast; ring
    simpa [hzx] using h
  have hint_horiz : IntegrableOn (fun x : ℝ => g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I))
      (Set.Ioi r3) volume := by
    have hcont : Continuous (fun x : ℝ => g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      exact (g0_differentiableAt_of_im_pos (t := t) (by simp)).continuousAt.comp
        (Complex.continuous_ofReal.add continuous_const).continuousAt
    have hdom : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 8 : ℝ) * (x - r3) ^ 2)) (Set.Ioi r3) volume :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right r3).integrableOn
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxs : 0 < x - r3 := sub_pos.mpr hx
    have h := tiny_g0_bound ht0 ht (s := x - r3) (y := 1 / 2) hxs.le (by norm_num) (by linarith) (Or.inl hxs)
    have hzx : (((r3 + (x - r3) : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) =
        (x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simpa [hzx] using h
  -- Step 1: For every eps > 0, rectangle [r3 + eps, r3 + R] x [0, 1/2] and R -> infinity
  have h_eps : ∀ ε : ℝ, 0 < ε →
      ∫ x in Set.Ioi (r3 + ε), g0 (t : ℂ) (x : ℂ) =
        (∫ y in (0 : ℝ)..(1 / 2 : ℝ), g0 (t : ℂ) (((r3 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) * Complex.I) +
        ∫ x in Set.Ioi (r3 + ε), g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) := by
    intro ε hε
    have hrect : ∀ R : ℝ, ε < R →
        (∫ x in (r3 + ε)..(r3 + R), g0 (t : ℂ) (x : ℂ)) -
        (∫ x in (r3 + ε)..(r3 + R), g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), g0 (t : ℂ) (((r3 + R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), g0 (t : ℂ) (((r3 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
      intro R hR
      have hdiff : DifferentiableOn ℂ (g0 (t : ℂ))
          (Set.uIcc (((r3 + ε : ℝ) : ℂ)).re ((((r3 + R : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)).re ×ℂ
           Set.uIcc (((r3 + ε : ℝ) : ℂ)).im ((((r3 + R : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)).im) := by
        intro z hz
        have hre : r3 < z.re := by
          have hmem := hz.1
          simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero] at hmem
          rw [Set.uIcc_of_le (by linarith)] at hmem
          linarith [hmem.1]
        exact (g0_differentiableAt_of_re_gt (t := t) hre).differentiableWithinAt
      have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (g0 (t : ℂ)) ((r3 + ε : ℝ) : ℂ) (((r3 + R : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) hdiff
      simpa only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, zero_mul, add_zero, zero_add, smul_eq_mul, Complex.ofReal_zero] using hc
    have hT1 : Tendsto (fun R : ℝ => ∫ x in (r3 + ε)..(r3 + R), g0 (t : ℂ) (x : ℂ)) atTop
        (nhds (∫ x in Set.Ioi (r3 + ε), g0 (t : ℂ) (x : ℂ))) :=
      intervalIntegral_tendsto_integral_Ioi (r3 + ε)
        (hint_real.mono_set (Set.Ioi_subset_Ioi (by linarith)))
        (tendsto_atTop_add_const_left atTop r3 tendsto_id)
    have hT2 : Tendsto (fun R : ℝ => ∫ x in (r3 + ε)..(r3 + R),
          g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) atTop
        (nhds (∫ x in Set.Ioi (r3 + ε), g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I))) :=
      intervalIntegral_tendsto_integral_Ioi (r3 + ε)
        (hint_horiz.mono_set (Set.Ioi_subset_Ioi (by linarith)))
        (tendsto_atTop_add_const_left atTop r3 tendsto_id)
    have hT3 : Tendsto (fun R : ℝ => Complex.I *
          ∫ y in (0 : ℝ)..(1 / 2 : ℝ), g0 (t : ℂ) (((r3 + R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdecay : Tendsto (fun R : ℝ => Real.exp (-(1 / 8 : ℝ) * R ^ 2) * (1 / 2 : ℝ))
          atTop (nhds 0) := by
        have h1 : Tendsto (fun R : ℝ => -(1 / 8 : ℝ) * R ^ 2) atTop atBot := by
          have hp : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
          simpa only [Function.comp_def, neg_mul] using
            tendsto_neg_atTop_atBot.comp (hp.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8))
        simpa using (Real.tendsto_exp_atBot.comp h1).mul_const (1 / 2 : ℝ)
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdecay
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      rw [norm_mul, Complex.norm_I, one_mul]
      have hb : ∀ y ∈ Set.uIoc (0 : ℝ) (1 / 2),
          ‖g0 (t : ℂ) (((r3 + R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.exp (-(1 / 8 : ℝ) * R ^ 2) := by
        intro y hy
        rw [Set.uIoc_of_le (by norm_num)] at hy
        exact tiny_g0_bound ht0 ht hR.le hy.1.le (by linarith [hy.2]) (Or.inl hR)
      calc ‖∫ y in (0 : ℝ)..(1 / 2 : ℝ), g0 (t : ℂ) (((r3 + R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ Real.exp (-(1 / 8 : ℝ) * R ^ 2) * |(1 / 2 : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hb
        _ = Real.exp (-(1 / 8 : ℝ) * R ^ 2) * (1 / 2 : ℝ) := by norm_num
    have hlim : Tendsto (fun R : ℝ =>
        (∫ x in (r3 + ε)..(r3 + R), g0 (t : ℂ) (x : ℂ)) -
        (∫ x in (r3 + ε)..(r3 + R), g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), g0 (t : ℂ) (((r3 + R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), g0 (t : ℂ) (((r3 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
        atTop
        (nhds ((∫ x in Set.Ioi (r3 + ε), g0 (t : ℂ) (x : ℂ)) -
          (∫ x in Set.Ioi (r3 + ε), g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) + 0 -
          Complex.I * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), g0 (t : ℂ) (((r3 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)))) :=
      (((hT1.sub hT2).add hT3).sub tendsto_const_nhds)
    have hzero : (∫ x in Set.Ioi (r3 + ε), g0 (t : ℂ) (x : ℂ)) -
        (∫ x in Set.Ioi (r3 + ε), g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) + 0 -
        Complex.I * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), g0 (t : ℂ) (((r3 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
      refine tendsto_nhds_unique hlim ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop ε] with R hR
      exact (hrect R hR).symm
    have hmul : Complex.I * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), g0 (t : ℂ) (((r3 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y in (0 : ℝ)..(1 / 2 : ℝ), g0 (t : ℂ) (((r3 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I) * Complex.I := by
      rw [intervalIntegral.integral_mul_const, mul_comm]
    rw [hmul] at hzero
    linear_combination hzero
  -- Step 2: Let eps_n = 1 / (n + 1) -> 0+!
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hL_lim : Tendsto (fun n => ∫ x in Set.Ioi (r3 + ε n), g0 (t : ℂ) (x : ℂ)) atTop
      (nhds (∫ x in Set.Ioi r3, g0 (t : ℂ) (x : ℂ))) := by
    have hrew : ∀ n, ∫ x in Set.Ioi (r3 + ε n), g0 (t : ℂ) (x : ℂ) =
        ∫ x in Set.Ioi r3, Set.indicator (Set.Ioi (r3 + ε n)) (fun x => g0 (t : ℂ) (x : ℂ)) x := by
      intro n
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by linarith [hε_pos n]))]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g0 (t : ℂ) (x : ℂ)‖)
      (fun n => (hint_real.aestronglyMeasurable).indicator measurableSet_Ioi)
      hint_real.norm
      (fun n => ae_of_all _ fun x => by
        by_cases hx : x ∈ Set.Ioi (r3 + ε n)
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx])
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hlt : r3 < x := hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp hε_lim).2 (x - r3) (sub_pos.mpr hlt)] with n hn
    symm
    exact Set.indicator_of_mem (show r3 + ε n < x by linarith) _
  have hR2_lim : Tendsto (fun n => ∫ x in Set.Ioi (r3 + ε n),
        g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) atTop
      (nhds (∫ x in Set.Ioi r3, g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I))) := by
    have hrew : ∀ n, ∫ x in Set.Ioi (r3 + ε n), g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) =
        ∫ x in Set.Ioi r3, Set.indicator (Set.Ioi (r3 + ε n))
          (fun x => g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)) x := by
      intro n
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by linarith [hε_pos n]))]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)‖)
      (fun n => (hint_horiz.aestronglyMeasurable).indicator measurableSet_Ioi)
      hint_horiz.norm
      (fun n => ae_of_all _ fun x => by
        by_cases hx : x ∈ Set.Ioi (r3 + ε n)
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx])
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hlt : r3 < x := hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp hε_lim).2 (x - r3) (sub_pos.mpr hlt)] with n hn
    symm
    exact Set.indicator_of_mem (show r3 + ε n < x by linarith) _
  have hR1_lim : Tendsto (fun n => ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
        g0 (t : ℂ) (((r3 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) * Complex.I) atTop
      (nhds (I_vert_up (t : ℂ))) := by
    unfold I_vert_up
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => by
        have hcont : ContinuousOn (fun y : ℝ =>
            g0 (t : ℂ) (((r3 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) * Complex.I) (Set.Ioc 0 (1 / 2)) := by
          intro y hy
          have hre : r3 < (((r3 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I).re := by
            simp; linarith [hε_pos n]
          exact (((g0_differentiableAt_of_re_gt (t := t) hre).continuousAt.comp
            (f := fun u : ℝ => ((r3 + ε n : ℝ) : ℂ) + (u : ℂ) * Complex.I)
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).mul
            continuousAt_const).continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioc)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [norm_mul, Complex.norm_I, mul_one]
        have hb := tiny_g0_bound ht0 ht (hε_pos n).le hy.1.le (by linarith [hy.2, hε_pos n])
          (Or.inl (hε_pos n))
        exact hb.trans (Real.exp_le_one_iff.mpr (by nlinarith)))
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hz_tend : Tendsto (fun n => ((r3 + ε n : ℝ) : ℂ) + (y : ℂ) * Complex.I) atTop
        (nhds ((r3 : ℂ) + (y : ℂ) * Complex.I)) := by
      have h1 : Tendsto (fun n => ((r3 + ε n : ℝ) : ℂ)) atTop (nhds (r3 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto r3).comp (by simpa only [add_zero] using hε_lim.const_add r3)
      exact h1.add tendsto_const_nhds
    have hcont : ContinuousAt (g0 (t : ℂ)) ((r3 : ℂ) + (y : ℂ) * Complex.I) :=
      (g0_differentiableAt_of_im_pos (t := t) (by simp; exact hy.1)).continuousAt
    exact (hcont.tendsto.comp hz_tend).mul tendsto_const_nhds
  have hshift : ∫ x in Set.Ioi r3, g0 (t : ℂ) ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) =
      ∫ s in Set.Ioi (0 : ℝ), g0 (t : ℂ) (((r3 + s : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self _ r3]
    congr 1; funext s
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem (show r3 + s ∈ Set.Ioi r3 from by simp; linarith),
        Set.indicator_of_mem (show s ∈ Set.Ioi (0 : ℝ) from hs)]
    · rw [Set.indicator_of_notMem (show r3 + s ∉ Set.Ioi r3 from by simp; linarith),
        Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from hs)]
  rw [← hshift]
  refine tendsto_nhds_unique hL_lim ((hR1_lim.add hR2_lim).congr fun n => (h_eps (ε n) (hε_pos n)).symm)

lemma homotopy_rotate_g0 {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 1000000) :
    ∫ s in Set.Ioi (0 : ℝ), g0 (t : ℂ) (((r3 + s : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I) =
      I_ray_up (t : ℂ) := by
  let zH : ℝ → ℝ → ℂ := fun u s => ((r3 + s : ℝ) : ℂ) + ((1 / 2 + u * s : ℝ) : ℂ) * Complex.I
  let vH : ℝ → ℂ := fun u => (1 : ℂ) + (u : ℂ) * Complex.I
  let f : ℝ → ℝ → ℂ := fun u s => g0 (t : ℂ) (zH u s) * vH u
  let I : ℝ → ℂ := fun u => ∫ s in Set.Ioi (0 : ℝ), f u s
  have hzH_im : ∀ u s : ℝ, 0 ≤ u → 0 ≤ s → (1 / 2 : ℝ) ≤ (zH u s).im := by
    intro u s hu hs; dsimp [zH]; simp; nlinarith
  have hzH_sp : ∀ u s : ℝ, 0 ≤ u → 0 ≤ s → ∀ ρ : ℝ, zH u s - (ρ : ℂ) ∈ Complex.slitPlane := by
    intro u s hu hs ρ
    rw [Complex.mem_slitPlane_iff]; right
    have := hzH_im u s hu hs; simp at this ⊢; linarith
  have hzH_sp_add : ∀ u s : ℝ, 0 ≤ u → 0 ≤ s → ∀ ρ : ℝ, zH u s + (ρ : ℂ) ∈ Complex.slitPlane := by
    intro u s hu hs ρ; simpa [sub_neg_eq_add] using hzH_sp u s hu hs (-ρ)
  have hf_bound : ∀ u ∈ Set.Icc (0 : ℝ) (3 / 4), ∀ s : ℝ, 0 ≤ s →
      ‖f u s‖ ≤ 2 * Real.exp (-(1 / 8 : ℝ) * s ^ 2) := by
    intro u hu s hs
    have hg := tiny_g0_bound ht0 ht (s := s) (y := 1 / 2 + u * s) hs (by nlinarith [hu.1])
      (by nlinarith [hu.2]) (Or.inr (by nlinarith [hu.1]))
    have hv : ‖vH u‖ ≤ 2 := by
      dsimp [vH]
      calc ‖(1 : ℂ) + (u : ℂ) * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖(u : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = 1 + |u| := by rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 := by rw [abs_of_nonneg hu.1]; linarith [hu.2]
    dsimp [f]
    rw [norm_mul]
    calc ‖g0 (t : ℂ) (zH u s)‖ * ‖vH u‖ ≤ Real.exp (-(1 / 8 : ℝ) * s ^ 2) * 2 :=
          mul_le_mul hg hv (norm_nonneg _) (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 / 8 : ℝ) * s ^ 2) := mul_comm _ _
  have hI_cont : ContinuousOn I (Set.Icc 0 (3 / 4)) := by
    refine continuousOn_of_dominated (bound := fun s => 2 * Real.exp (-(1 / 8 : ℝ) * s ^ 2))
      ?_ ?_ ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul 2).restrict ?_
    · intro u hu
      have hcont : ContinuousOn (f u) (Set.Ioi 0) := by
        intro s hs
        have him : 0 < (zH u s).im := by linarith [hzH_im u s hu.1 (Set.mem_Ioi.mp hs).le]
        have hz_cont : Continuous (fun s' : ℝ => zH u s') := by dsimp [zH]; fun_prop
        exact (((g0_differentiableAt_of_im_pos (t := t) him).continuousAt.comp
          hz_cont.continuousAt).mul continuousAt_const).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · intro u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hf_bound u hu s (Set.mem_Ioi.mp hs).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      intro u hu
      have him : 0 < (zH u s).im := by linarith [hzH_im u s hu.1 (Set.mem_Ioi.mp hs).le]
      have hz_cont : Continuous (fun u' : ℝ => zH u' s) := by dsimp [zH]; fun_prop
      have hv_cont : Continuous vH := by dsimp [vH]; fun_prop
      exact (((g0_differentiableAt_of_im_pos (t := t) him).continuousAt.comp
        (f := fun u' : ℝ => zH u' s) hz_cont.continuousAt).mul hv_cont.continuousAt).continuousWithinAt
  -- Derivative of g0 with respect to z
  let g0' : ℂ → ℂ := fun z =>
    g0 (t : ℂ) z * (α0 * root3 (t : ℂ) *
      (w z * ((1 / 3 : ℂ) *
        ((z - (r3 : ℂ))⁻¹ + (z + (r3 : ℂ))⁻¹ + (z - (r2 : ℂ))⁻¹ +
         (z + (r2 : ℂ))⁻¹ + (z - (r1 : ℂ))⁻¹ + (z + (r1 : ℂ))⁻¹))) - z)
  have hg0_deriv : ∀ z : ℂ, 0 < z.im → HasDerivAt (g0 (t : ℂ)) (g0' z) z := by
    intro z hz
    have hsp : ∀ ρ : ℝ, z - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ =>
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
    have hsp_add : ∀ ρ : ℝ, z + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => by
      simpa [sub_neg_eq_add] using hsp (-ρ)
    have hw := hasDerivAt_w (hsp r3) (hsp_add r3) (hsp r2) (hsp_add r2) (hsp r1) (hsp_add r1)
    have hsq : HasDerivAt (fun u : ℂ => u ^ 2 / 2) z z := by
      simpa using ((hasDerivAt_pow 2 z).div_const (2 : ℂ))
    exact ((hw.const_mul (α0 * root3 (t : ℂ))).sub hsq).cexp.congr_deriv (by dsimp [g0, g0'])
  -- For every u0 in (0, 3/4), HasDerivAt I 0 u0!
  have hI_deriv : ∀ u0 ∈ Set.Ioo (0 : ℝ) (3 / 4), HasDerivAt I 0 u0 := by
    intro u0 hu0
    set δ : ℝ := min u0 (3 / 4 - u0)
    have hδ_pos : 0 < δ := lt_min hu0.1 (by linarith [hu0.2])
    have hball_sub : Metric.ball u0 δ ⊆ Set.Icc (0 : ℝ) (3 / 4) := by
      intro u hu
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
      exact ⟨by linarith [min_le_left u0 (3 / 4 - u0)], by linarith [min_le_right u0 (3 / 4 - u0)]⟩
    let f' : ℝ → ℝ → ℂ := fun u s =>
      g0' (zH u s) * (Complex.I * (s : ℂ)) * vH u + g0 (t : ℂ) (zH u s) * Complex.I
    let bound : ℝ → ℝ := fun s => (100 * (|s| ^ 3 + |s| ^ 2 + |s| + 1)) * Real.exp (-(1 / 8 : ℝ) * s ^ 2)
    have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
      have i3 := integrable_pow_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 8) 3
      have i2 := integrable_pow_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 8) 2
      have i1 := integrable_pow_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 8) 1
      have i0 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)
      have hall : Integrable (fun s : ℝ =>
          (|s| ^ 3 + |s| ^ 2 + |s| + 1) * Real.exp (-(1 / 8 : ℝ) * s ^ 2)) volume :=
        (((i3.add i2).add i1).add i0).congr (ae_of_all _ fun s => by simp only [Pi.add_apply, pow_one]; ring)
      exact (hall.const_mul 100).restrict.congr (ae_of_all _ fun s => by dsimp [bound]; ring)
    have hf'_le : ∀ u ∈ Set.Icc (0 : ℝ) (3 / 4), ∀ s : ℝ, 0 ≤ s → ‖f' u s‖ ≤ bound s := by
      intro u hu s hs
      have hzs : ‖zH u s‖ ≤ 2 * s + 4 := by
        have hr3 := r3_bounds
        calc ‖zH u s‖ ≤ ‖((r3 + s : ℝ) : ℂ)‖ + ‖((1 / 2 + u * s : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = (r3 + s) + (1 / 2 + u * s) := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
                abs_of_nonneg (by nlinarith [hu.1])]
          _ ≤ 2 * s + 4 := by nlinarith [hu.2]
      have hne_sub : ∀ ρ : ℝ, zH u s - (ρ : ℂ) ≠ 0 := fun ρ =>
        Complex.slitPlane_ne_zero (hzH_sp u s hu.1 hs ρ)
      have hne_add : ∀ ρ : ℝ, zH u s + (ρ : ℂ) ≠ 0 := fun ρ =>
        Complex.slitPlane_ne_zero (hzH_sp_add u s hu.1 hs ρ)
      have hwn : ‖w (zH u s)‖ ≤ (2 * s + 8) ^ 2 := by
        have := w_norm_le (hne_sub r3) (hne_add r3) (hne_sub r2) (hne_add r2) (hne_sub r1) (hne_add r1)
        nlinarith [norm_nonneg (zH u s)]
      have hinv_le : ∀ ρ : ℝ, ‖(zH u s - (ρ : ℂ))⁻¹‖ ≤ 2 := by
        intro ρ
        rw [norm_inv]
        have him : (1 / 2 : ℝ) ≤ ‖zH u s - (ρ : ℂ)‖ := by
          calc (1 / 2 : ℝ) ≤ (zH u s - (ρ : ℂ)).im := by
                have := hzH_im u s hu.1 hs; simp; linarith
            _ ≤ |(zH u s - (ρ : ℂ)).im| := le_abs_self _
            _ ≤ ‖zH u s - (ρ : ℂ)‖ := Complex.abs_im_le_norm _
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      have hinv_add : ∀ ρ : ℝ, ‖(zH u s + (ρ : ℂ))⁻¹‖ ≤ 2 := fun ρ => by
        simpa [sub_neg_eq_add] using hinv_le (-ρ)
      have hsum_inv : ‖((1 / 3 : ℂ) *
          ((zH u s - (r3 : ℂ))⁻¹ + (zH u s + (r3 : ℂ))⁻¹ + (zH u s - (r2 : ℂ))⁻¹ +
           (zH u s + (r2 : ℂ))⁻¹ + (zH u s - (r1 : ℂ))⁻¹ + (zH u s + (r1 : ℂ))⁻¹))‖ ≤ 4 := by
        rw [norm_mul]
        have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
        rw [h13]
        have htri : ‖(zH u s - (r3 : ℂ))⁻¹ + (zH u s + (r3 : ℂ))⁻¹ + (zH u s - (r2 : ℂ))⁻¹ +
            (zH u s + (r2 : ℂ))⁻¹ + (zH u s - (r1 : ℂ))⁻¹ + (zH u s + (r1 : ℂ))⁻¹‖ ≤ 12 := by
          have := norm_add_le ((zH u s - (r3 : ℂ))⁻¹ + (zH u s + (r3 : ℂ))⁻¹ + (zH u s - (r2 : ℂ))⁻¹ +
            (zH u s + (r2 : ℂ))⁻¹ + (zH u s - (r1 : ℂ))⁻¹) (zH u s + (r1 : ℂ))⁻¹
          have := norm_add_le ((zH u s - (r3 : ℂ))⁻¹ + (zH u s + (r3 : ℂ))⁻¹ + (zH u s - (r2 : ℂ))⁻¹ +
            (zH u s + (r2 : ℂ))⁻¹) (zH u s - (r1 : ℂ))⁻¹
          have := norm_add_le ((zH u s - (r3 : ℂ))⁻¹ + (zH u s + (r3 : ℂ))⁻¹ + (zH u s - (r2 : ℂ))⁻¹)
            (zH u s + (r2 : ℂ))⁻¹
          have := norm_add_le ((zH u s - (r3 : ℂ))⁻¹ + (zH u s + (r3 : ℂ))⁻¹) (zH u s - (r2 : ℂ))⁻¹
          have := norm_add_le (zH u s - (r3 : ℂ))⁻¹ (zH u s + (r3 : ℂ))⁻¹
          linarith [hinv_le r3, hinv_add r3, hinv_le r2, hinv_add r2, hinv_le r1, hinv_add r1]
        linarith
      have hα0 : ‖α0‖ = 1 := by rw [α0_eq_exp, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      have hrt : ‖root3 (t : ℂ)‖ ≤ 1 / 100 := by
        rw [root3_real ht0, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
        exact (rpow_one_third_lt_of_lt_cube ht0.le (by norm_num) (by norm_num; linarith)).le
      have hg0_le : ‖g0 (t : ℂ) (zH u s)‖ ≤ Real.exp (-(1 / 8 : ℝ) * s ^ 2) :=
        tiny_g0_bound ht0 ht (s := s) (y := 1 / 2 + u * s) hs (by nlinarith [hu.1])
          (by nlinarith [hu.2]) (Or.inr (by nlinarith [hu.1]))
      have hg0'_le : ‖g0' (zH u s)‖ ≤
          Real.exp (-(1 / 8 : ℝ) * s ^ 2) * (4 * (1 / 100) * (2 * s + 8) ^ 2 + (2 * s + 4)) := by
        dsimp [g0']
        rw [norm_mul]
        refine mul_le_mul hg0_le ?_ (norm_nonneg _) (Real.exp_pos _).le
        refine (norm_sub_le _ _).trans ?_
        have hmul_le : ‖α0 * root3 (t : ℂ) * (w (zH u s) * ((1 / 3 : ℂ) *
            ((zH u s - (r3 : ℂ))⁻¹ + (zH u s + (r3 : ℂ))⁻¹ + (zH u s - (r2 : ℂ))⁻¹ +
             (zH u s + (r2 : ℂ))⁻¹ + (zH u s - (r1 : ℂ))⁻¹ + (zH u s + (r1 : ℂ))⁻¹)))‖ ≤
            4 * (1 / 100) * (2 * s + 8) ^ 2 := by
          rw [norm_mul, norm_mul, norm_mul, hα0, one_mul]
          have h1 := mul_le_mul hwn hsum_inv (norm_nonneg _) (by positivity)
          have h2 := mul_le_mul hrt h1 (by positivity) (by norm_num)
          linarith
        linarith
      have hv_le : ‖vH u‖ ≤ 2 := by
        dsimp [vH]
        calc ‖(1 : ℂ) + (u : ℂ) * Complex.I‖ ≤ ‖(1 : ℂ)‖ + ‖(u : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 1 + |u| := by rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 2 := by rw [abs_of_nonneg hu.1]; linarith [hu.2]
      have habs : |s| = s := abs_of_nonneg hs
      dsimp only [f', bound]
      calc ‖g0' (zH u s) * (Complex.I * (s : ℂ)) * vH u + g0 (t : ℂ) (zH u s) * Complex.I‖
          ≤ ‖g0' (zH u s) * (Complex.I * (s : ℂ)) * vH u‖ + ‖g0 (t : ℂ) (zH u s) * Complex.I‖ :=
            norm_add_le _ _
        _ = ‖g0' (zH u s)‖ * s * ‖vH u‖ + ‖g0 (t : ℂ) (zH u s)‖ := by
            have h1 : ‖g0' (zH u s) * (Complex.I * (s : ℂ)) * vH u‖ = ‖g0' (zH u s)‖ * s * ‖vH u‖ := by
              rw [norm_mul, norm_mul, norm_mul (Complex.I : ℂ), Complex.norm_I, one_mul,
                Complex.norm_real, Real.norm_eq_abs, habs]
            have h2 : ‖g0 (t : ℂ) (zH u s) * Complex.I‖ = ‖g0 (t : ℂ) (zH u s)‖ := by
              rw [norm_mul, Complex.norm_I, mul_one]
            rw [h1, h2]
        _ ≤ Real.exp (-(1 / 8 : ℝ) * s ^ 2) * (4 * (1 / 100) * (2 * s + 8) ^ 2 + (2 * s + 4)) * s * 2 +
            Real.exp (-(1 / 8 : ℝ) * s ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_right hg0'_le hs
            have h2 := mul_le_mul h1 hv_le (norm_nonneg _) (by positivity)
            linarith
        _ ≤ 100 * (|s| ^ 3 + |s| ^ 2 + |s| + 1) * Real.exp (-(1 / 8 : ℝ) * s ^ 2) := by
            rw [habs]
            have hexp_pos : 0 < Real.exp (-(1 / 8 : ℝ) * s ^ 2) := Real.exp_pos _
            have hpoly : (4 * (1 / 100 : ℝ) * (2 * s + 8) ^ 2 + (2 * s + 4)) * s * 2 + 1 ≤
                100 * (s ^ 3 + s ^ 2 + s + 1) := by nlinarith [sq_nonneg s]
            nlinarith
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi 0)) (s := Metric.ball u0 δ) (x₀ := u0)
      (F := f) (F' := f') (bound := bound)
      (Metric.ball_mem_nhds u0 hδ_pos)
      (by
        filter_upwards [Metric.ball_mem_nhds u0 hδ_pos] with u hu
        have hu' := hball_sub hu
        have hcont : ContinuousOn (f u) (Set.Ioi 0) := fun s hs => by
          have him : 0 < (zH u s).im := by linarith [hzH_im u s hu'.1 (Set.mem_Ioi.mp hs).le]
          have hz_cont : Continuous (fun s' : ℝ => zH u s') := by dsimp [zH]; fun_prop
          exact (((g0_differentiableAt_of_im_pos (t := t) him).continuousAt.comp
            hz_cont.continuousAt).mul continuousAt_const).continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioi)
      (by
        refine (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul 2).restrict).mono' ?_ ?_
        · have hcont : ContinuousOn (f u0) (Set.Ioi 0) := fun s hs => by
            have him : 0 < (zH u0 s).im := by linarith [hzH_im u0 s hu0.1.le (Set.mem_Ioi.mp hs).le]
            have hz_cont : Continuous (fun s' : ℝ => zH u0 s') := by dsimp [zH]; fun_prop
            exact (((g0_differentiableAt_of_im_pos (t := t) him).continuousAt.comp
              hz_cont.continuousAt).mul continuousAt_const).continuousWithinAt
          exact hcont.aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact hf_bound u0 ⟨hu0.1.le, hu0.2.le⟩ s (Set.mem_Ioi.mp hs).le)
      (by
        have hcont : ContinuousOn (f' u0) (Set.Ioi 0) := fun s hs => by
          have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
          have him : 0 < (zH u0 s).im := by linarith [hzH_im u0 s hu0.1.le hs0]
          have hz_cont : Continuous (fun s' : ℝ => zH u0 s') := by dsimp [zH]; fun_prop
          have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
          have hg0_diff : DifferentiableOn ℂ (g0 (t : ℂ)) {z : ℂ | 0 < z.im} :=
            fun z hz => (g0_differentiableAt_of_im_pos (t := t) hz).differentiableWithinAt
          have hg0'_eq : ∀ s' ∈ Set.Ioi (0 : ℝ), g0' (zH u0 s') = deriv (g0 (t : ℂ)) (zH u0 s') :=
            fun s' hs' => ((hg0_deriv (zH u0 s') (by linarith [hzH_im u0 s' hu0.1.le (Set.mem_Ioi.mp hs').le])).deriv).symm
          have hg0'_cont : ContinuousAt (fun s' : ℝ => g0' (zH u0 s')) s := by
            have hev : (fun s' : ℝ => g0' (zH u0 s')) =ᶠ[nhds s] fun s' => deriv (g0 (t : ℂ)) (zH u0 s') := by
              filter_upwards [isOpen_Ioi.mem_nhds hs] with s' hs'
              exact hg0'_eq s' hs'
            exact (((hg0_diff.deriv hopen).continuousOn.continuousAt (hopen.mem_nhds him)).comp
              hz_cont.continuousAt).congr hev.symm
          have h1 : ContinuousAt (f' u0) s :=
            ((hg0'_cont.mul (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).mul
              continuousAt_const).add
              (((g0_differentiableAt_of_im_pos (t := t) him).continuousAt.comp
                hz_cont.continuousAt).mul continuousAt_const)
          exact h1.continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioi)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        intro u hu
        exact hf'_le u (hball_sub hu) s (Set.mem_Ioi.mp hs).le)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        intro u hu
        have hu' := hball_sub hu
        have him : 0 < (zH u s).im := by linarith [hzH_im u s hu'.1 (Set.mem_Ioi.mp hs).le]
        have hz_d : HasDerivAt (fun u' : ℝ => zH u' s) (Complex.I * (s : ℂ)) u := by
          have heq : (fun u' : ℝ => zH u' s) =
              fun u' : ℝ => ((r3 + s : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I +
                (u' : ℂ) * (Complex.I * (s : ℂ)) := by
            funext u'; dsimp [zH]; push_cast; ring
          rw [heq]
          simpa using (((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (Complex.I * (s : ℂ))).const_add
            (((r3 + s : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I))
        have hv_d : HasDerivAt vH Complex.I u := by
          dsimp [vH]
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I).const_add (1 : ℂ)
        have hcomp : HasDerivAt (fun u' : ℝ => g0 (t : ℂ) (zH u' s))
            (g0' (zH u s) * (Complex.I * (s : ℂ))) u := by
          have h := (hg0_deriv (zH u s) him).scomp u hz_d
          simpa [Function.comp_def, smul_eq_mul, mul_comm] using h
        exact (hcomp.mul hv_d).congr_deriv (by dsimp [f']))
    -- Now show ∫ s in Ioi 0, f' u0 s = 0 by 1D FTC on F_s(s) = I * s * g0(zH u0 s)!
    have hzero : ∫ s in Set.Ioi (0 : ℝ), f' u0 s = 0 := by
      let F_s : ℝ → ℂ := fun s => Complex.I * (s : ℂ) * g0 (t : ℂ) (zH u0 s)
      have hF_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt F_s (f' u0 s) s := by
        intro s hs
        have him : 0 < (zH u0 s).im := by linarith [hzH_im u0 s hu0.1.le hs]
        have hz_d : HasDerivAt (fun s' : ℝ => zH u0 s') (vH u0) s := by
          have heq : (fun s' : ℝ => zH u0 s') =
              fun s' : ℝ => (r3 : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I + (s' : ℂ) * vH u0 := by
            funext s'; dsimp [zH, vH]; push_cast; ring
          rw [heq]
          simpa using (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (vH u0)).const_add
            ((r3 : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I))
        have hcomp : HasDerivAt (fun s' : ℝ => g0 (t : ℂ) (zH u0 s')) (g0' (zH u0 s) * vH u0) s := by
          have h := (hg0_deriv (zH u0 s) him).scomp s hz_d
          simpa [Function.comp_def, smul_eq_mul, mul_comm] using h
        have hmul := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).mul hcomp
        exact hmul.congr_deriv (by dsimp [f']; ring)
      have hF_lim : Tendsto F_s atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdecay : Tendsto (fun s : ℝ => s * Real.exp (-(1 / 8 : ℝ) * s ^ 2)) atTop (nhds 0) := by
          have h1 : Tendsto (fun s : ℝ => |s| * Real.exp (-(1 / 8 : ℝ) * s ^ 2)) atTop (nhds 0) := by
            have hle : ∀ s : ℝ, |s| * Real.exp (-(1 / 8 : ℝ) * s ^ 2) ≤
                (1 + 16) * Real.exp (-(1 / 16 : ℝ) * s ^ 2) := by
              intro s
              have h1' : |s| ≤ 1 + s ^ 2 := by nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
              have h2' : s ^ 2 ≤ 16 * Real.exp ((1 / 16 : ℝ) * s ^ 2) := by
                have := Real.add_one_le_exp ((1 / 16 : ℝ) * s ^ 2); linarith
              have he1 : (1 : ℝ) ≤ Real.exp ((1 / 16 : ℝ) * s ^ 2) := Real.one_le_exp (by positivity)
              have h3' : |s| ≤ 17 * Real.exp ((1 / 16 : ℝ) * s ^ 2) := by nlinarith
              calc |s| * Real.exp (-(1 / 8 : ℝ) * s ^ 2)
                  ≤ (17 * Real.exp ((1 / 16 : ℝ) * s ^ 2)) * Real.exp (-(1 / 8 : ℝ) * s ^ 2) :=
                    mul_le_mul_of_nonneg_right h3' (Real.exp_pos _).le
                _ = (1 + 16) * Real.exp (-(1 / 16 : ℝ) * s ^ 2) := by
                    have h17 : (17 : ℝ) = 1 + 16 := by norm_num
                    rw [h17, mul_assoc, ← Real.exp_add]; congr 2; ring
            refine squeeze_zero (fun s => mul_nonneg (abs_nonneg s) (Real.exp_pos _).le) hle ?_
            have hp : Tendsto (fun s : ℝ => s ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
            have hexp : Tendsto (fun s : ℝ => Real.exp (-(1 / 16 : ℝ) * s ^ 2)) atTop (nhds 0) := by
              have hneg : Tendsto (fun s : ℝ => -(1 / 16 : ℝ) * s ^ 2) atTop atBot := by
                simpa only [Function.comp_def, neg_mul] using
                  tendsto_neg_atTop_atBot.comp (hp.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 16))
              exact Real.tendsto_exp_atBot.comp hneg
            simpa using hexp.const_mul (1 + 16 : ℝ)
          refine h1.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
          rw [abs_of_nonneg hs]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdecay
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
        dsimp [F_s]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs]
        exact mul_le_mul_of_nonneg_left
          (tiny_g0_bound ht0 ht (s := s) (y := 1 / 2 + u0 * s) hs (by nlinarith [hu0.1])
            (by nlinarith [hu0.2]) (Or.inr (by nlinarith [hu0.1]))) hs
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hdiff.1 hF_lim
      rw [hftc]; dsimp [F_s]; simp
    rw [hzero] at hdiff
    exact hdiff.2
  -- Conclude I 0 = I (3/4) by MVT on re and im!
  have hre_eq : (I 0).re = (I (3 / 4)).re := by
    by_contra hne
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => (I u).re) (fun _ => 0)
      (by norm_num : (0 : ℝ) < 3 / 4)
      (Complex.continuous_re.comp_continuousOn hI_cont)
      (fun u hu => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u ((hI_deriv u hu).restrictScalars ℝ)).congr_deriv (by simp))
    have h0 : (I (3 / 4)).re - (I 0).re = 0 := by
      rw [eq_comm, div_eq_zero_iff] at hslope
      rcases hslope with h | h
      · exact h
      · norm_num at h
    exact hne (by linarith)
  have him_eq : (I 0).im = (I (3 / 4)).im := by
    by_contra hne
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => (I u).im) (fun _ => 0)
      (by norm_num : (0 : ℝ) < 3 / 4)
      (Complex.continuous_im.comp_continuousOn hI_cont)
      (fun u hu => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u ((hI_deriv u hu).restrictScalars ℝ)).congr_deriv (by simp))
    have h0 : (I (3 / 4)).im - (I 0).im = 0 := by
      rw [eq_comm, div_eq_zero_iff] at hslope
      rcases hslope with h | h
      · exact h
      · norm_num at h
    exact hne (by linarith)
  have hIeq : I 0 = I (3 / 4) := Complex.ext hre_eq him_eq
  convert hIeq using 1
  · dsimp [I, f, zH, vH]
    congr 1; funext s; simp
  · dsimp [I, I_ray_up, f, zH, vH, zUp]

lemma vert_up_conj {t : ℝ} (ht : 0 < t) :
    starRingEnd ℂ (I_vert_up (t : ℂ)) = I_vert_down (t : ℂ) := by
  unfold I_vert_up I_vert_down
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
  have hy0 : 0 < y := hy.1
  have hsp : ∀ ρ : ℝ, (r3 : ℂ) + (y : ℂ) * Complex.I - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => by
    rw [Complex.mem_slitPlane_iff]; right; simp; linarith
  have hsp_add : ∀ ρ : ℝ, (r3 : ℂ) + (y : ℂ) * Complex.I + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => by
    simpa [sub_neg_eq_add] using hsp (-ρ)
  have hz_conj : starRingEnd ℂ ((r3 : ℂ) + (y : ℂ) * Complex.I) = (r3 : ℂ) - (y : ℂ) * Complex.I := by
    simp [Complex.conj_ofReal]; ring
  dsimp [g0, g2]
  rw [map_mul, Complex.conj_I, ← Complex.exp_conj, map_sub, map_mul, map_mul, α0_conj,
    root3_conj (sectorS_mem_slitPlane (ofReal_mem_sectorS ht)), Complex.conj_ofReal,
    w_conj (hsp r3) (hsp_add r3) (hsp r2) (hsp_add r2) (hsp r1) (hsp_add r1), hz_conj,
    map_div₀, map_pow, hz_conj, map_ofNat]

lemma ray_up_conj {t : ℝ} (ht : 0 < t) :
    starRingEnd ℂ (I_ray_up (t : ℂ)) = I_ray_down (t : ℂ) := by
  unfold I_ray_up I_ray_down
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
  have hsp : ∀ ρ : ℝ, zUp s - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => zUp_sub_mem_slitPlane s hs0 ρ
  have hsp_add : ∀ ρ : ℝ, zUp s + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ => by
    simpa [sub_neg_eq_add] using hsp (-ρ)
  dsimp [g0, g2]
  rw [map_mul, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj,
    map_sub, map_mul, map_mul, α0_conj,
    root3_conj (sectorS_mem_slitPlane (ofReal_mem_sectorS ht)), Complex.conj_ofReal,
    w_conj (hsp r3) (hsp_add r3) (hsp r2) (hsp_add r2) (hsp r1) (hsp_add r1), zUp_conj,
    map_div₀, map_pow, zUp_conj, map_ofNat]
  ring_nf

lemma E3_R_le_exp_cbrt {u : ℝ} (hu : 0 ≤ u) : E3_R u ≤ Real.exp (u ^ (1 / 3 : ℝ)) := by
  set a : ℝ := u ^ (1 / 3 : ℝ)
  have ha0 : 0 ≤ a := Real.rpow_nonneg hu _
  have ha3 : a ^ 3 = u := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
  have h1 := E3_neg_cube (-(a : ℂ))
  have harg : -((-(a : ℂ)) ^ 3) = (u : ℂ) := by rw [← ha3]; push_cast; ring
  rw [harg, E3_ofReal] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.ofReal_re, neg_neg] at hre
  have hre_rhs : ((1 / 3 : ℂ) * (Complex.exp (α0 * -(a : ℂ)) + Complex.exp (a : ℂ) +
      Complex.exp (α2 * -(a : ℂ)))).re =
      (Real.exp a + (Complex.exp (α0 * -(a : ℂ))).re + (Complex.exp (α2 * -(a : ℂ))).re) / 3 := by
    have h13 : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [h13, Complex.re_ofReal_mul]
    simp only [Complex.add_re, ← Complex.ofReal_exp, Complex.ofReal_re]
    ring
  rw [hre_rhs] at hre
  have hnorm0 : (Complex.exp (α0 * -(a : ℂ))).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [Complex.norm_exp]
    have hre0 : (α0 * -(a : ℂ)).re = -a / 2 := by dsimp [α0]; simp [Complex.mul_re]; ring
    rw [hre0]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hnorm2 : (Complex.exp (α2 * -(a : ℂ))).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [Complex.norm_exp]
    have hre2 : (α2 * -(a : ℂ)).re = -a / 2 := by dsimp [α2]; simp [Complex.mul_re]; ring
    rw [hre2]; exact Real.exp_le_one_iff.mpr (by linarith)
  have he1 : (1 : ℝ) ≤ Real.exp a := Real.one_le_exp ha0
  linarith

lemma abs_H6_le (x : ℝ) : |OMA.S_mo_507347.H 6 x| ≤ x ^ 6 + 1 := by
  rw [H6_eq, abs_div, abs_of_pos (by linarith [sqrt720_bounds.1] : 0 < Real.sqrt 720)]
  rw [div_le_iff₀ (by linarith [sqrt720_bounds.1] : 0 < Real.sqrt 720)]
  have hs : (26 : ℝ) < Real.sqrt 720 := sqrt720_bounds.1
  have habs : |x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15| ≤ x ^ 6 + 19 := by
    rw [abs_le]
    set y : ℝ := x ^ 2
    have hy0 : 0 ≤ y := sq_nonneg x
    have h1 : y ^ 3 = x ^ 6 := by dsimp [y]; ring
    have h2 : y ^ 2 = x ^ 4 := by dsimp [y]; ring
    rw [← h1, ← h2]
    constructor
    · -- -(y^3 + 19) <= y^3 - 15 y^2 + 45 y - 15, i.e. 0 <= 2 y^3 - 15 y^2 + 45 y + 4
      have hid : 2 * y ^ 3 - 15 * y ^ 2 + 45 * y + 4 =
          2 * y * (y - 15 / 4) ^ 2 + (135 / 8) * y + 4 := by ring
      nlinarith [sq_nonneg (y - 15 / 4)]
    · -- y^3 - 15 y^2 + 45 y - 15 <= y^3 + 19, i.e. 0 <= 15 y^2 - 45 y + 34
      have hid : 15 * y ^ 2 - 45 * y + 34 = 15 * (y - 3 / 2) ^ 2 + 1 / 4 := by ring
      nlinarith [sq_nonneg (y - 3 / 2)]
  have hx6 : 0 ≤ x ^ 6 := by positivity
  nlinarith

lemma moment_H6_one : ∫ x, OMA.S_mo_507347.H 6 x ∂(gaussianReal 0 1) = 0 := by
  obtain ⟨L, hL⟩ := exists_L
  set Q : ℕ → ℝ[X] := fun a => (Polynomial.hermite a).map (Int.castRingHom ℝ)
  have hsh : ∀ a G, L (Q (a + 1) * G) = L (Q a * Polynomial.derivative G) :=
    L_shift L (L_X_mul L hL)
  have hQ6 : L (Q 6) = 0 := by
    have := hsh 5 1
    simp only [mul_one, Polynomial.derivative_one, mul_zero, map_zero] at this
    exact this
  have hfac6 : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  have hint : ∫ x, OMA.S_mo_507347.H 6 x ∂(gaussianReal 0 1) = L (Q 6) / Real.sqrt 720 := by
    rw [hL, ← integral_div]
    congr 1; funext x
    simp only [OMA.S_mo_507347.H, hfac6, Q, Polynomial.eval_map, Polynomial.aeval_def,
      algebraMap_int_eq]
  rw [hint, hQ6, zero_div]

lemma contour_eq_real_integral_tiny {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 1000000) :
    A_R t = ∫ x, E3_R (-t * OMA.S_mo_507347.H 6 x) ∂(gaussianReal 0 1) := by
  have hg0_eq : ∫ x in Set.Ioi r3, g0 (t : ℂ) (x : ℂ) = I_vert_up (t : ℂ) + I_ray_up (t : ℂ) := by
    rw [rect_shift_g0 ht0 ht, homotopy_rotate_g0 ht0 ht]
  have hg2_eq : ∫ x in Set.Ioi r3, g2 (t : ℂ) (x : ℂ) = I_vert_down (t : ℂ) + I_ray_down (t : ℂ) := by
    have hconj := congrArg (starRingEnd ℂ) hg0_eq
    rw [map_add, vert_up_conj ht0, ray_up_conj ht0, ← integral_conj] at hconj
    rw [← hconj]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hr1 := r1_bounds; have hr2 := r2_bounds; have hr3 := r3_bounds
    have hsp : ∀ ρ : ℝ, ρ ≤ r3 → (x : ℂ) - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ hρ =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [Set.mem_Ioi.mp hx]))
    have hsp_add : ∀ ρ : ℝ, -ρ ≤ r3 → (x : ℂ) + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ hρ => by
      simpa [sub_neg_eq_add] using hsp (-ρ) hρ
    dsimp [g0, g2]
    rw [← Complex.exp_conj, map_sub, map_mul, map_mul, α0_conj,
      root3_conj (sectorS_mem_slitPlane (ofReal_mem_sectorS ht0)), Complex.conj_ofReal,
      w_conj (hsp r3 le_rfl) (hsp_add r3 (by linarith)) (hsp r2 (by linarith))
      (hsp_add r2 (by linarith)) (hsp r1 (by linarith)) (hsp_add r1 (by linarith)),
      Complex.conj_ofReal, map_div₀, map_pow, Complex.conj_ofReal, map_ofNat]
  -- Integrability of g0, g1, g2 on Ioi r3
  have hint_g0 : IntegrableOn (fun x : ℝ => g0 (t : ℂ) (x : ℂ)) (Set.Ioi r3) volume := by
    have hcont : ContinuousOn (fun x : ℝ => g0 (t : ℂ) (x : ℂ)) (Set.Ioi r3) := fun x hx =>
      ((g0_differentiableAt_of_re_gt (t := t) (by simpa using hx)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    have hdom : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 8 : ℝ) * (x - r3) ^ 2)) (Set.Ioi r3) volume :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).comp_sub_right r3).integrableOn
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxs : 0 < x - r3 := sub_pos.mpr hx
    have h := tiny_g0_bound ht0 ht hxs.le le_rfl (by linarith) (Or.inl hxs)
    have hzx : (((r3 + (x - r3) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = (x : ℂ) := by push_cast; ring
    simpa [hzx] using h
  have hint_g2 : IntegrableOn (fun x : ℝ => g2 (t : ℂ) (x : ℂ)) (Set.Ioi r3) volume := by
    have hconj : IntegrableOn (fun x : ℝ => starRingEnd ℂ (g0 (t : ℂ) (x : ℂ))) (Set.Ioi r3) volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_g0
    refine hconj.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hr1 := r1_bounds; have hr2 := r2_bounds; have hr3 := r3_bounds
    have hsp : ∀ ρ : ℝ, ρ ≤ r3 → (x : ℂ) - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ hρ =>
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [Set.mem_Ioi.mp hx]))
    have hsp_add : ∀ ρ : ℝ, -ρ ≤ r3 → (x : ℂ) + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ hρ => by
      simpa [sub_neg_eq_add] using hsp (-ρ) hρ
    dsimp [g0, g2]
    rw [← Complex.exp_conj, map_sub, map_mul, map_mul, α0_conj,
      root3_conj (sectorS_mem_slitPlane (ofReal_mem_sectorS ht0)), Complex.conj_ofReal,
      w_conj (hsp r3 le_rfl) (hsp_add r3 (by linarith)) (hsp r2 (by linarith))
      (hsp_add r2 (by linarith)) (hsp r1 (by linarith)) (hsp_add r1 (by linarith)),
      Complex.conj_ofReal, map_div₀, map_pow, Complex.conj_ofReal, map_ofNat]
  have hint_g1 : IntegrableOn (fun x : ℝ => g1 (t : ℂ) (x : ℂ)) (Set.Ioi r3) volume := by
    have hcont : ContinuousOn (fun x : ℝ => g1 (t : ℂ) (x : ℂ)) (Set.Ioi r3) := fun x hx => by
      have hr1 := r1_bounds; have hr2 := r2_bounds; have hr3 := r3_bounds
      have hsp : ∀ ρ : ℝ, ρ ≤ r3 → (x : ℂ) - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ hρ =>
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [Set.mem_Ioi.mp hx]))
      have hsp_add : ∀ ρ : ℝ, -ρ ≤ r3 → (x : ℂ) + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ hρ => by
        simpa [sub_neg_eq_add] using hsp (-ρ) hρ
      have hw := (hasDerivAt_w (hsp r3 le_rfl) (hsp_add r3 (by linarith)) (hsp r2 (by linarith))
        (hsp_add r2 (by linarith)) (hsp r1 (by linarith)) (hsp_add r1 (by linarith))).continuousAt
      dsimp [g1]
      exact (Complex.continuous_exp.continuousAt.comp
        ((continuousAt_const.mul (hw.comp Complex.continuous_ofReal.continuousAt)).sub
          (((Complex.continuous_ofReal.pow 2).div_const 2).continuousAt))).continuousWithinAt
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).restrict).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp [g1]
    rw [Complex.norm_exp, Complex.sub_re]
    have h1 := neg_ray_re_le_zero (ofReal_mem_sectorS ht0) hx
    have h2 : (((x : ℂ) ^ 2 / 2)).re = (1 / 2 : ℝ) * x ^ 2 := by
      rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, ← Complex.ofReal_div,
        Complex.ofReal_re]; ring
    rw [h2]; exact Real.exp_le_exp.mpr (by linarith)
  -- Combine g0 + g1 + g2 on Ioi r3 into E3(-t H6(x)) * exp(-x^2/2)
  have htail_eq : (1 / 3 : ℂ) * (I_neg (t : ℂ) + I_vert_up (t : ℂ) + I_ray_up (t : ℂ) +
      I_vert_down (t : ℂ) + I_ray_down (t : ℂ)) =
      ∫ x in Set.Ioi r3, E3 (-(t : ℂ) * (OMA.S_mo_507347.H 6 x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2)) := by
    have hsum_eq : I_neg (t : ℂ) + I_vert_up (t : ℂ) + I_ray_up (t : ℂ) +
        I_vert_down (t : ℂ) + I_ray_down (t : ℂ) =
        (∫ x in Set.Ioi r3, g0 (t : ℂ) (x : ℂ)) + (∫ x in Set.Ioi r3, g1 (t : ℂ) (x : ℂ)) +
        (∫ x in Set.Ioi r3, g2 (t : ℂ) (x : ℂ)) := by
      unfold I_neg; rw [hg0_eq, hg2_eq]; ring
    have h01 : (∫ x in Set.Ioi r3, g0 (t : ℂ) (x : ℂ)) + (∫ x in Set.Ioi r3, g1 (t : ℂ) (x : ℂ)) =
        ∫ x in Set.Ioi r3, (g0 (t : ℂ) (x : ℂ) + g1 (t : ℂ) (x : ℂ)) :=
      (integral_add hint_g0 hint_g1).symm
    have h012 : (∫ x in Set.Ioi r3, (g0 (t : ℂ) (x : ℂ) + g1 (t : ℂ) (x : ℂ))) +
        (∫ x in Set.Ioi r3, g2 (t : ℂ) (x : ℂ)) =
        ∫ x in Set.Ioi r3, ((g0 (t : ℂ) (x : ℂ) + g1 (t : ℂ) (x : ℂ)) + g2 (t : ℂ) (x : ℂ)) :=
      (integral_add (hint_g0.add hint_g1) hint_g2).symm
    rw [hsum_eq, h01, h012, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hr1 := r1_bounds; have hr2 := r2_bounds; have hr3 := r3_bounds
    have hne : ∀ ρ : ℝ, ρ ≤ r3 → (x : ℂ) - (ρ : ℂ) ≠ 0 := fun ρ hρ h => by
      have := congrArg Complex.re h; simp at this; linarith [Set.mem_Ioi.mp hx]
    have hne_add : ∀ ρ : ℝ, -ρ ≤ r3 → (x : ℂ) + (ρ : ℂ) ≠ 0 := fun ρ hρ => by
      simpa [sub_neg_eq_add] using hne (-ρ) hρ
    have hcube : -((root3 (t : ℂ) * w (x : ℂ)) ^ 3) = -(t : ℂ) * (OMA.S_mo_507347.H 6 x : ℂ) := by
      rw [mul_pow, root3_pow3 (by exact_mod_cast ht0.ne'),
        w_pow3 (hne r3 le_rfl) (hne_add r3 (by linarith)) (hne r2 (by linarith))
        (hne_add r2 (by linarith)) (hne r1 (by linarith)) (hne_add r1 (by linarith)), H6_eq]
      push_cast; ring
    have hE3 := E3_neg_cube (root3 (t : ℂ) * w (x : ℂ))
    rw [hcube] at hE3
    rw [hE3]
    dsimp [g0, g1, g2]
    simp only [sub_eq_add_neg, Complex.exp_add]
    have hneg_arg : -(root3 (t : ℂ) * w (x : ℂ)) = -root3 (t : ℂ) * w (x : ℂ) := by ring
    rw [hneg_arg]
    ring
  -- Now merge I_mid + tail into ∫ x in Ioi 0, E3_R(-t H6 x) * exp(-x^2/2)!
  have hfull_int : Integrable (fun x : ℝ => E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2)) volume := by
    have hH_cont : Continuous (OMA.S_mo_507347.H 6) := by
      have : OMA.S_mo_507347.H 6 = fun x => (x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15) / Real.sqrt 720 :=
        funext H6_eq
      rw [this]; fun_prop
    have hE3R_cont : Continuous E3_R := by
      have heq : E3_R = fun u : ℝ => (E3 (u : ℂ)).re := funext fun u => by rw [E3_ofReal]; simp
      rw [heq]
      exact Complex.continuous_re.comp (E3_differentiable.continuous.comp Complex.continuous_ofReal)
    have hdom : Integrable (fun x : ℝ => Real.exp (1 / 100) * Real.exp (-(49 / 100 : ℝ) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 49 / 100)).const_mul _
    refine hdom.mono' ((hE3R_cont.comp (continuous_const.mul hH_cont)).mul
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habsE : |E3_R (-t * OMA.S_mo_507347.H 6 x)| ≤ E3_R (t * |OMA.S_mo_507347.H 6 x|) := by
      unfold E3_R
      have hs1 := E3_R_summable (-t * OMA.S_mo_507347.H 6 x)
      have hs2 := E3_R_summable (t * |OMA.S_mo_507347.H 6 x|)
      have hnorm := norm_tsum_le_tsum_norm hs1.norm
      rw [Real.norm_eq_abs] at hnorm
      refine hnorm.trans (hs1.norm.tsum_le_tsum (fun m => ?_) hs2)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_neg, abs_of_pos ht0,
        abs_of_pos (by positivity : (0 : ℝ) < ((3 * m).factorial : ℝ))]
    have hE_le : E3_R (t * |OMA.S_mo_507347.H 6 x|) ≤ Real.exp ((1 / 100 : ℝ) * (x ^ 2 + 1)) := by
      refine (E3_R_le_exp_cbrt (by positivity)).trans (Real.exp_le_exp.mpr ?_)
      have hlt : t * |OMA.S_mo_507347.H 6 x| ≤ ((1 / 100 : ℝ) * (x ^ 2 + 1)) ^ 3 := by
        have h1 : |OMA.S_mo_507347.H 6 x| ≤ (x ^ 2 + 1) ^ 3 := by
          have := abs_H6_le x
          have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
          nlinarith [sq_nonneg (x ^ 2)]
        calc t * |OMA.S_mo_507347.H 6 x| ≤ (1 / 1000000 : ℝ) * (x ^ 2 + 1) ^ 3 :=
              mul_le_mul ht.le h1 (abs_nonneg _) (by norm_num)
          _ = ((1 / 100 : ℝ) * (x ^ 2 + 1)) ^ 3 := by ring
      by_contra hgt; push Not at hgt
      have h3 : ((1 / 100 : ℝ) * (x ^ 2 + 1)) ^ 3 < ((t * |OMA.S_mo_507347.H 6 x|) ^ (1 / 3 : ℝ)) ^ 3 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      have ha3 : ((t * |OMA.S_mo_507347.H 6 x|) ^ (1 / 3 : ℝ)) ^ 3 = t * |OMA.S_mo_507347.H 6 x| := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      linarith
    calc |E3_R (-t * OMA.S_mo_507347.H 6 x)| * Real.exp (-x ^ 2 / 2)
        ≤ Real.exp ((1 / 100 : ℝ) * (x ^ 2 + 1)) * Real.exp (-x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (habsE.trans hE_le) (Real.exp_pos _).le
      _ = Real.exp (1 / 100) * Real.exp (-(49 / 100 : ℝ) * x ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hAC_eq : A_C (t : ℂ) = (Real.sqrt (2 / Real.pi) : ℂ) *
      ∫ x in Set.Ioi (0 : ℝ), ((E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
    unfold A_C
    rw [htail_eq]
    congr 1
    have hcongr : ∀ x : ℝ, E3 (-(t : ℂ) * (OMA.S_mo_507347.H 6 x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2)) =
        ((E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
      intro x
      have h1 : -(t : ℂ) * (OMA.S_mo_507347.H 6 x : ℂ) = ((-t * OMA.S_mo_507347.H 6 x : ℝ) : ℂ) := by
        push_cast; ring
      have h2 : -((x : ℂ) ^ 2 / 2) = ((-x ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, E3_ofReal, h2, ← Complex.ofReal_exp, Complex.ofReal_mul]
    simp_rw [hcongr]
    unfold I_mid
    simp_rw [hcongr]
    rw [intervalIntegral.integral_of_le (by linarith [r3_bounds.1] : (0 : ℝ) ≤ r3)]
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) r3) (Set.Ioi r3) := Set.Ioc_disjoint_Ioi le_rfl
    have hunion : Set.Ioc (0 : ℝ) r3 ∪ Set.Ioi r3 = Set.Ioi 0 :=
      Set.Ioc_union_Ioi_eq_Ioi (by linarith [r3_bounds.1])
    have hintC : Integrable (fun x : ℝ => ((E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)) volume :=
      hfull_int.ofReal
    rw [← setIntegral_union hdisj measurableSet_Ioi hintC.integrableOn hintC.integrableOn, hunion]
  unfold A_R
  have hofR : (∫ x in Set.Ioi (0 : ℝ),
      ((E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)) =
      ((∫ x in Set.Ioi (0 : ℝ), E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hfull_int.integrableOn
  rw [hAC_eq, hofR, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- Now relate √(2/π) ∫_{Ioi 0} f(x) dx to ∫_ℝ f(x) ∂(gaussianReal 0 1) by evenness!
  have heven : ∀ x : ℝ, E3_R (-t * OMA.S_mo_507347.H 6 (-x)) * Real.exp (-(-x) ^ 2 / 2) =
      E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) := fun x => by
    rw [H6_even]; ring_nf
  have hhalf : 2 * ∫ x in Set.Ioi (0 : ℝ), E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) =
      ∫ x : ℝ, E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) := by
    have hneg : ∫ x in Set.Iic (0 : ℝ), E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) =
        ∫ x in Set.Ioi (0 : ℝ), E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) := by
      have h1 := integral_comp_neg_Ioi (0 : ℝ) (fun x => E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2))
      rw [neg_zero] at h1
      simp_rw [heven] at h1
      exact h1.symm
    have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hfull_int
    rw [Set.compl_Iic, hneg] at hsplit
    linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x • E3_R (-t * OMA.S_mo_507347.H 6 x) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2)) := by
    intro x; simp [gaussianPDFReal, smul_eq_mul]; ring
  simp_rw [hpdf]
  rw [integral_const_mul, ← hhalf]
  have hsqrt : Real.sqrt (2 / Real.pi) = (Real.sqrt (2 * Real.pi))⁻¹ * 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), mul_inv]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    field_simp [hs2, hspi]
    linarith [h2]
  rw [hsqrt]; ring

lemma A_R_eq_series_tiny {t : ℝ} (ht0 : 0 < t) (ht : t < 1 / 1000000) :
    A_R t = 1 + ∑' n : ℕ, (-1 : ℝ) ^ n *
      (∫ x, (OMA.S_mo_507347.H 6 x) ^ (n + 2) ∂(gaussianReal 0 1)) *
      t ^ (n + 2) / ((3 * (n + 2)).factorial : ℝ) := by
  rw [contour_eq_real_integral_tiny ht0 ht]
  let F : ℕ → ℝ → ℝ := fun m x => (-t * OMA.S_mo_507347.H 6 x) ^ m / ((3 * m).factorial : ℝ)
  let B : ℕ → ℝ → ℝ := fun m x => (t * |OMA.S_mo_507347.H 6 x|) ^ m / ((3 * m).factorial : ℝ)
  have hH_cont : Continuous (OMA.S_mo_507347.H 6) := by
    have : OMA.S_mo_507347.H 6 = fun x => (x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15) / Real.sqrt 720 :=
      funext H6_eq
    rw [this]; fun_prop
  have hB_int : Integrable (fun x : ℝ => ∑' m, B m x) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    have hE3R_cont : Continuous E3_R := by
      have heq : E3_R = fun u : ℝ => (E3 (u : ℂ)).re := funext fun u => by rw [E3_ofReal]; simp
      rw [heq]
      exact Complex.continuous_re.comp (E3_differentiable.continuous.comp Complex.continuous_ofReal)
    have hmeas : AEStronglyMeasurable (fun x : ℝ => (gaussianPDF 0 1 x).toReal • ∑' m, B m x) volume := by
      have heq : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • ∑' m, B m x) =
          fun x => gaussianPDFReal 0 1 x * E3_R (t * |OMA.S_mo_507347.H 6 x|) := by
        funext x; simp [toReal_gaussianPDF, smul_eq_mul, E3_R, B]
      rw [heq]
      have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
        have : gaussianPDFReal 0 1 = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
          funext x; simp [gaussianPDFReal]
        rw [this]; fun_prop
      exact (hpdf_cont.mul (hE3R_cont.comp (continuous_const.mul hH_cont.abs))).aestronglyMeasurable
    have hdom : Integrable (fun x : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 / 100)) *
        Real.exp (-(49 / 100 : ℝ) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 49 / 100)).const_mul _
    refine hdom.mono' hmeas ?_
    filter_upwards with x
    rw [toReal_gaussianPDF, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    have hts : ∑' m, B m x = E3_R (t * |OMA.S_mo_507347.H 6 x|) := rfl
    rw [hts, abs_of_nonneg (E3_R_nonneg_and_exp_lb (by positivity)).1]
    have hE_le : E3_R (t * |OMA.S_mo_507347.H 6 x|) ≤ Real.exp ((1 / 100 : ℝ) * (x ^ 2 + 1)) := by
      refine (E3_R_le_exp_cbrt (by positivity)).trans (Real.exp_le_exp.mpr ?_)
      have hlt : t * |OMA.S_mo_507347.H 6 x| ≤ ((1 / 100 : ℝ) * (x ^ 2 + 1)) ^ 3 := by
        have h1 : |OMA.S_mo_507347.H 6 x| ≤ (x ^ 2 + 1) ^ 3 := by
          have := abs_H6_le x; have hx2 : 0 ≤ x ^ 2 := sq_nonneg x; nlinarith [sq_nonneg (x ^ 2)]
        calc t * |OMA.S_mo_507347.H 6 x| ≤ (1 / 1000000 : ℝ) * (x ^ 2 + 1) ^ 3 :=
              mul_le_mul ht.le h1 (abs_nonneg _) (by norm_num)
          _ = ((1 / 100 : ℝ) * (x ^ 2 + 1)) ^ 3 := by ring
      by_contra hgt; push Not at hgt
      have h3 : ((1 / 100 : ℝ) * (x ^ 2 + 1)) ^ 3 < ((t * |OMA.S_mo_507347.H 6 x|) ^ (1 / 3 : ℝ)) ^ 3 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      have ha3 : ((t * |OMA.S_mo_507347.H 6 x|) ^ (1 / 3 : ℝ)) ^ 3 = t * |OMA.S_mo_507347.H 6 x| := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      linarith
    have hpdf : gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
      simp [gaussianPDFReal]
    rw [hpdf]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * E3_R (t * |OMA.S_mo_507347.H 6 x|)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * Real.exp ((1 / 100 : ℝ) * (x ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hE_le (by positivity)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 / 100) * Real.exp (-(49 / 100 : ℝ) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hHasSum : HasSum (fun m : ℕ => ∫ x, F m x ∂(gaussianReal 0 1))
      (∫ x, E3_R (-t * OMA.S_mo_507347.H 6 x) ∂(gaussianReal 0 1)) :=
    hasSum_integral_of_dominated_convergence B
      (fun m => (((continuous_const.mul hH_cont).pow m).div_const _).aestronglyMeasurable)
      (fun m => ae_of_all _ fun x => by
        dsimp [F, B]
        rw [abs_div, abs_pow, abs_mul, abs_neg, abs_of_pos ht0,
          abs_of_pos (by positivity : (0 : ℝ) < ((3 * m).factorial : ℝ))])
      (ae_of_all _ fun x => E3_R_summable (t * |OMA.S_mo_507347.H 6 x|))
      hB_int
      (ae_of_all _ fun x => (E3_R_summable (-t * OMA.S_mo_507347.H 6 x)).hasSum)
  rw [← hHasSum.tsum_eq]
  have hsum := hHasSum.summable
  have hsum1 : Summable (fun b : ℕ => ∫ x, F (b + 1) x ∂(gaussianReal 0 1)) :=
    hsum.comp_injective Nat.succ_injective
  rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  have h0 : ∫ x, F 0 x ∂(gaussianReal 0 1) = 1 := by
    simp [F, Nat.factorial]
  have h1 : ∫ x, F (0 + 1) x ∂(gaussianReal 0 1) = 0 := by
    dsimp [F]
    simp only [pow_one]
    rw [integral_div, integral_const_mul, moment_H6_one, mul_zero, zero_div]
  rw [h0, h1, zero_add]
  congr 1
  congr 1
  funext n
  dsimp [F]
  have heq : (fun x : ℝ => (-t * OMA.S_mo_507347.H 6 x) ^ (n + 1 + 1) / ((3 * (n + 1 + 1)).factorial : ℝ)) =
      fun x => ((-1 : ℝ) ^ n * t ^ (n + 2) / ((3 * (n + 2)).factorial : ℝ)) * (OMA.S_mo_507347.H 6 x) ^ (n + 2) := by
    funext x
    have hpow : (-t * OMA.S_mo_507347.H 6 x) ^ (n + 1 + 1) =
        (-1 : ℝ) ^ n * t ^ (n + 2) * (OMA.S_mo_507347.H 6 x) ^ (n + 2) := by
      rw [show n + 1 + 1 = n + 2 by omega, show -t * OMA.S_mo_507347.H 6 x = (-1) * t * OMA.S_mo_507347.H 6 x by ring,
        mul_pow, mul_pow, pow_add]
      norm_num
    rw [hpow, show n + 1 + 1 = n + 2 by omega]; ring
  rw [heq, integral_const_mul]; ring

/-! ### Section 6: Uniform exterior bound, Regimes 2 and 3 (t >= 2), and final assembly -/

lemma exp_le_linear_of_le_one_eighth {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 8) :
    Real.exp u ≤ 1 + (8 / 7 : ℝ) * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u); linarith
  have hpos : 0 < 1 - u := by linarith
  have hexp_inv : Real.exp u = (Real.exp (-u))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have h2 : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [hexp_inv]; exact inv_anti₀ hpos h1
  have h3 : (1 - u)⁻¹ ≤ 1 + (8 / 7 : ℝ) * u := by
    rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
  exact h2.trans h3

lemma exp_one_eighth_le : Real.exp (1 / 8) ≤ 8 / 7 := by
  have := exp_le_linear_of_le_one_eighth (by norm_num : (0 : ℝ) ≤ 1 / 8) le_rfl
  linarith

lemma integral_x_mul_exp_neg_sq_Ioi (a : ℝ) :
    ∫ x in Set.Ioi a, x * Real.exp (-x ^ 2 / 2) = Real.exp (-a ^ 2 / 2) := by
  let F : ℝ → ℝ := fun x => -Real.exp (-x ^ 2 / 2)
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt F (x * Real.exp (-x ^ 2 / 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-x) x :=
      (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by norm_num; ring)
    exact (h1.exp.neg).congr_deriv (by ring)
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-x ^ 2 / 2)) (Set.Ioi a) volume := by
    have h1 := integrable_pow_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 1
    refine h1.integrableOn.mono' ((continuous_id.mul (Real.continuous_exp.comp
      ((continuous_pow 2).neg.div_const 2))).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one]
    have heq : -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 := by ring
    rw [heq]
  have hlim : Tendsto F atTop (nhds 0) := by
    have hp : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hneg : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
      have h1 : Tendsto (fun x : ℝ => -(1 / 2 : ℝ) * x ^ 2) atTop atBot := by
        simpa only [Function.comp_def, neg_mul] using
          tendsto_neg_atTop_atBot.comp (hp.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      exact h1.congr fun x => by ring
    simpa [F] using (Real.tendsto_exp_atBot.comp hneg).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [hftc]; dsimp [F]; ring

lemma integral_exp_neg_sq_Ioi_le {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi a, Real.exp (-x ^ 2 / 2) ≤ (1 / a) * Real.exp (-a ^ 2 / 2) := by
  have hint1 : IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2 / 2)) (Set.Ioi a) volume := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn (s := Set.Ioi a)
    exact h.congr (ae_of_all _ fun x => by ring_nf)
  have hint2 : IntegrableOn (fun x : ℝ => (1 / a) * (x * Real.exp (-x ^ 2 / 2))) (Set.Ioi a) volume := by
    have h1 := integrable_pow_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 1
    refine (h1.const_mul (1 / a)).integrableOn.mono' ((continuous_const.mul (continuous_id.mul
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)))).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / a), abs_mul,
      abs_of_pos (Real.exp_pos _), pow_one]
    have heq : -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 := by ring
    rw [heq]
  calc ∫ x in Set.Ioi a, Real.exp (-x ^ 2 / 2)
      ≤ ∫ x in Set.Ioi a, (1 / a) * (x * Real.exp (-x ^ 2 / 2)) := by
        refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun x hx => ?_
        have hxa : 1 ≤ (1 / a) * x := by rw [one_div_mul_eq_div, one_le_div ha]; exact (Set.mem_Ioi.mp hx).le
        have := mul_le_mul_of_nonneg_right hxa (Real.exp_pos (-x ^ 2 / 2)).le
        linarith
    _ = (1 / a) * ∫ x in Set.Ioi a, x * Real.exp (-x ^ 2 / 2) := integral_const_mul _ _
    _ = (1 / a) * Real.exp (-a ^ 2 / 2) := by rw [integral_x_mul_exp_neg_sq_Ioi]

lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-c * s) = 1 / c := by
  let F : ℝ → ℝ := fun s => -(1 / c) * Real.exp (-c * s)
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt F (Real.exp (-c * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ => -c * u) (-c) s := by
      simpa using (hasDerivAt_id s).const_mul (-c)
    exact (h1.exp.const_mul (-(1 / c))).congr_deriv (by field_simp [hc.ne'])
  have hint : IntegrableOn (fun s : ℝ => Real.exp (-c * s)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hlim : Tendsto F atTop (nhds 0) := by
    have hneg : Tendsto (fun s : ℝ => -c * s) atTop atBot := by
      simpa only [Function.comp_def, id_eq, neg_mul] using
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
    simpa [F] using (Real.tendsto_exp_atBot.comp hneg).const_mul (-(1 / c))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [hftc]; dsimp [F]; simp

noncomputable def extC (t : ℝ) : ℂ :=
  (1 / 3 : ℂ) * (I_neg (t : ℂ) + I_vert_up (t : ℂ) + I_ray_up (t : ℂ) +
    I_vert_down (t : ℂ) + I_ray_down (t : ℂ))

noncomputable def C_ext : ℝ :=
  (1 / 3 : ℝ) * (1 / (332 / 100) +
    2 * ((1 / 2 + (1 / 48) * (8 / 7)) + (5 / 4) * (8 / 7) / (332 / 100 - 3 / 8)))

lemma ext_norm_le {t : ℝ} (ht : 0 < t) :
    ‖extC t‖ ≤ C_ext * Real.exp (-r3 ^ 2 / 2) := by
  have hr3 := r3_bounds
  -- 1) ‖I_neg t‖ <= (1 / r3) * exp(-r3^2 / 2)
  have h_neg : ‖I_neg (t : ℂ)‖ ≤ (1 / r3) * Real.exp (-r3 ^ 2 / 2) := by
    unfold I_neg
    have hint_dom : IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2 / 2)) (Set.Ioi r3) volume := by
      have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn (s := Set.Ioi r3)
      exact h.congr (ae_of_all _ fun x => by dsimp only; rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring])
    calc ‖∫ x in Set.Ioi r3, g1 (t : ℂ) (x : ℂ)‖
        ≤ ∫ x in Set.Ioi r3, ‖g1 (t : ℂ) (x : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioi r3, Real.exp (-x ^ 2 / 2) := by
          refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun x hx => ?_
          · refine hint_dom.mono' ?_ ?_
            · have hcont : ContinuousOn (fun x : ℝ => ‖g1 (t : ℂ) (x : ℂ)‖) (Set.Ioi r3) := fun x hx => by
                have hr1 := r1_bounds; have hr2 := r2_bounds
                have hsp : ∀ ρ : ℝ, ρ ≤ r3 → (x : ℂ) - (ρ : ℂ) ∈ Complex.slitPlane := fun ρ hρ =>
                  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [Set.mem_Ioi.mp hx]))
                have hsp_add : ∀ ρ : ℝ, -ρ ≤ r3 → (x : ℂ) + (ρ : ℂ) ∈ Complex.slitPlane := fun ρ hρ => by
                  simpa [sub_neg_eq_add] using hsp (-ρ) hρ
                have hw := (hasDerivAt_w (hsp r3 le_rfl) (hsp_add r3 (by linarith)) (hsp r2 (by linarith))
                  (hsp_add r2 (by linarith)) (hsp r1 (by linarith)) (hsp_add r1 (by linarith))).continuousAt
                dsimp [g1]
                exact (continuous_norm.continuousAt.comp (Complex.continuous_exp.continuousAt.comp
                  ((continuousAt_const.mul (hw.comp Complex.continuous_ofReal.continuousAt)).sub
                    (((Complex.continuous_ofReal.pow 2).div_const 2).continuousAt)))).continuousWithinAt
              exact hcont.aestronglyMeasurable measurableSet_Ioi
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              dsimp [g1]; rw [Complex.norm_exp, Complex.sub_re]
              have h1 := neg_ray_re_le_zero (ofReal_mem_sectorS ht) hx
              have h2 : (((x : ℂ) ^ 2 / 2)).re = x ^ 2 / 2 := by
                rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, ← Complex.ofReal_div,
                  Complex.ofReal_re]
              rw [h2]; exact Real.exp_le_exp.mpr (by linarith)
          · dsimp [g1]; rw [Complex.norm_exp, Complex.sub_re]
            have h1 := neg_ray_re_le_zero (ofReal_mem_sectorS ht) hx
            have h2 : (((x : ℂ) ^ 2 / 2)).re = x ^ 2 / 2 := by
              rw [← Complex.ofReal_pow, show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, ← Complex.ofReal_div,
                Complex.ofReal_re]
            rw [h2]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ (1 / r3) * Real.exp (-r3 ^ 2 / 2) := integral_exp_neg_sq_Ioi_le (by linarith)
  -- 2) ‖I_vert_up t‖ <= (1/2 + (1/48)*(8/7)) * exp(-r3^2 / 2)
  have h_vert : ‖I_vert_up (t : ℂ)‖ ≤ (1 / 2 + (1 / 48) * (8 / 7)) * Real.exp (-r3 ^ 2 / 2) := by
    unfold I_vert_up
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hpoly_int : IntegrableOn (fun y : ℝ => Real.exp (-r3 ^ 2 / 2) * (1 + (4 / 7 : ℝ) * y ^ 2))
        (Set.Ioc 0 (1 / 2)) volume :=
      (continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_pow 2)))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hpt : ∀ y ∈ Set.Ioc (0 : ℝ) (1 / 2),
        ‖g0 (t : ℂ) ((r3 : ℂ) + (y : ℂ) * Complex.I) * Complex.I‖ ≤
          Real.exp (-r3 ^ 2 / 2) * (1 + (4 / 7 : ℝ) * y ^ 2) := by
      intro y hy
      rw [norm_mul, Complex.norm_I, mul_one]
      dsimp [g0]; rw [Complex.norm_exp, Complex.sub_re]
      have h1 := vert_up_re_le_zero ht hy.1
      have h2 : (((r3 : ℂ) + (y : ℂ) * Complex.I) ^ 2 / 2).re = (r3 ^ 2 - y ^ 2) / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, Complex.div_ofReal_re]
        simp [sq, Complex.mul_re]
      have h3 : Real.exp ((α0 * root3 (t : ℂ) * w ((r3 : ℂ) + (y : ℂ) * Complex.I)).re -
          (((r3 : ℂ) + (y : ℂ) * Complex.I) ^ 2 / 2).re) ≤
          Real.exp (-r3 ^ 2 / 2) * Real.exp (y ^ 2 / 2) := by
        rw [← Real.exp_add, h2]; exact Real.exp_le_exp.mpr (by linarith)
      have h4 : Real.exp (y ^ 2 / 2) ≤ 1 + (4 / 7 : ℝ) * y ^ 2 := by
        have := exp_le_linear_of_le_one_eighth (by positivity : (0 : ℝ) ≤ y ^ 2 / 2)
          (by nlinarith [hy.1, hy.2])
        linarith
      exact h3.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)
    have hnorm_int : IntegrableOn (fun y : ℝ => ‖g0 (t : ℂ) ((r3 : ℂ) + (y : ℂ) * Complex.I) * Complex.I‖)
        (Set.Ioc 0 (1 / 2)) volume := by
      refine hpoly_int.mono' ?_ ?_
      · have hcont : ContinuousOn (fun y : ℝ => ‖g0 (t : ℂ) ((r3 : ℂ) + (y : ℂ) * Complex.I) * Complex.I‖)
            (Set.Ioc 0 (1 / 2)) := fun y hy => by
          have him : 0 < ((r3 : ℂ) + (y : ℂ) * Complex.I).im := by simp; exact hy.1
          exact (continuous_norm.continuousAt.comp
            (((g0_differentiableAt_of_im_pos (t := t) him).continuousAt.comp
              (f := fun u : ℝ => (r3 : ℂ) + (u : ℂ) * Complex.I)
              (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt).mul
              continuousAt_const)).continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt y hy
    have hval : ∫ y in Set.Ioc (0 : ℝ) (1 / 2), Real.exp (-r3 ^ 2 / 2) * (1 + (4 / 7 : ℝ) * y ^ 2) =
        (1 / 2 + (1 / 48) * (8 / 7)) * Real.exp (-r3 ^ 2 / 2) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (f := fun _ => (1 : ℝ)) (g := fun y => (4 / 7 : ℝ) * y ^ 2)
          intervalIntegrable_const ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
      norm_num; ring
    calc ‖∫ y in Set.Ioc (0 : ℝ) (1 / 2), g0 (t : ℂ) ((r3 : ℂ) + (y : ℂ) * Complex.I) * Complex.I‖
        ≤ ∫ y in Set.Ioc (0 : ℝ) (1 / 2), ‖g0 (t : ℂ) ((r3 : ℂ) + (y : ℂ) * Complex.I) * Complex.I‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in Set.Ioc (0 : ℝ) (1 / 2), Real.exp (-r3 ^ 2 / 2) * (1 + (4 / 7 : ℝ) * y ^ 2) :=
          setIntegral_mono_on hnorm_int hpoly_int measurableSet_Ioc hpt
      _ = (1 / 2 + (1 / 48) * (8 / 7)) * Real.exp (-r3 ^ 2 / 2) := hval
  -- 3) ‖I_ray_up t‖ <= ((5/4)*(8/7)/(r3 - 3/8)) * exp(-r3^2 / 2)
  have h_ray : ‖I_ray_up (t : ℂ)‖ ≤ ((5 / 4) * (8 / 7) / (r3 - 3 / 8)) * Real.exp (-r3 ^ 2 / 2) := by
    unfold I_ray_up
    have hv_norm : ‖(1 : ℂ) + ((3 / 4 : ℝ) : ℂ) * Complex.I‖ = 5 / 4 := by
      have hsq : ‖(1 : ℂ) + ((3 / 4 : ℝ) : ℂ) * Complex.I‖ ^ 2 = (5 / 4 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; norm_num
      nlinarith [norm_nonneg ((1 : ℂ) + ((3 / 4 : ℝ) : ℂ) * Complex.I)]
    have hc_pos : 0 < r3 - 3 / 8 := by linarith
    let K : ℝ := (5 / 4 : ℝ) * (8 / 7) * Real.exp (-r3 ^ 2 / 2)
    have hdom_int : IntegrableOn (fun s : ℝ => K * Real.exp (-(r3 - 3 / 8) * s)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul K
    have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
        ‖g0 (t : ℂ) (zUp s) * ((1 : ℂ) + ((3 / 4 : ℝ) : ℂ) * Complex.I)‖ ≤
          K * Real.exp (-(r3 - 3 / 8) * s) := by
      intro s hs
      have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
      rw [norm_mul, hv_norm]
      dsimp [g0]; rw [Complex.norm_exp, Complex.sub_re]
      have h1 := ray_up_re_le_zero (ofReal_mem_sectorS ht) hs0
      have h2 : ((zUp s) ^ 2 / 2).re =
          (r3 ^ 2 - 1 / 4) / 2 + (r3 - 3 / 8) * s + (7 / 32 : ℝ) * s ^ 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, Complex.div_ofReal_re, zUp_sq_re]; ring
      have h3 : Real.exp ((α0 * root3 (t : ℂ) * w (zUp s)).re - ((zUp s) ^ 2 / 2).re) ≤
          Real.exp (1 / 8) * Real.exp (-r3 ^ 2 / 2) * Real.exp (-(r3 - 3 / 8) * s) := by
        rw [← Real.exp_add, ← Real.exp_add, h2]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])
      have h4 : Real.exp (1 / 8) * Real.exp (-r3 ^ 2 / 2) * Real.exp (-(r3 - 3 / 8) * s) ≤
          (8 / 7 : ℝ) * Real.exp (-r3 ^ 2 / 2) * Real.exp (-(r3 - 3 / 8) * s) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right exp_one_eighth_le (Real.exp_pos _).le) (Real.exp_pos _).le
      dsimp [K]; linarith [mul_le_mul_of_nonneg_right (h3.trans h4) (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    have hnorm_int : IntegrableOn (fun s : ℝ =>
        ‖g0 (t : ℂ) (zUp s) * ((1 : ℂ) + ((3 / 4 : ℝ) : ℂ) * Complex.I)‖) (Set.Ioi 0) volume := by
      refine hdom_int.mono' ?_ ?_
      · have hcont : ContinuousOn (fun s : ℝ =>
            ‖g0 (t : ℂ) (zUp s) * ((1 : ℂ) + ((3 / 4 : ℝ) : ℂ) * Complex.I)‖) (Set.Ioi 0) := fun s hs => by
          have him : 0 < (zUp s).im := by dsimp [zUp]; simp; linarith [Set.mem_Ioi.mp hs]
          have hz_cont : Continuous zUp := by unfold zUp; fun_prop
          exact (continuous_norm.continuousAt.comp
            (((g0_differentiableAt_of_im_pos (t := t) him).continuousAt.comp
              hz_cont.continuousAt).mul continuousAt_const)).continuousWithinAt
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt s hs
    calc ‖∫ s in Set.Ioi (0 : ℝ), g0 (t : ℂ) (zUp s) * ((1 : ℂ) + ((3 / 4 : ℝ) : ℂ) * Complex.I)‖
        ≤ ∫ s in Set.Ioi (0 : ℝ), ‖g0 (t : ℂ) (zUp s) * ((1 : ℂ) + ((3 / 4 : ℝ) : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioi (0 : ℝ), K * Real.exp (-(r3 - 3 / 8) * s) :=
          setIntegral_mono_on hnorm_int hdom_int measurableSet_Ioi hpt
      _ = K * (1 / (r3 - 3 / 8)) := by rw [integral_const_mul, integral_exp_neg_mul_Ioi hc_pos]
      _ = ((5 / 4) * (8 / 7) / (r3 - 3 / 8)) * Real.exp (-r3 ^ 2 / 2) := by dsimp [K]; ring
  -- 4) Combine all 5 pieces using vert_up_conj and ray_up_conj
  have h_vert_down : ‖I_vert_down (t : ℂ)‖ = ‖I_vert_up (t : ℂ)‖ := by
    rw [← vert_up_conj ht, Complex.norm_conj]
  have h_ray_down : ‖I_ray_down (t : ℂ)‖ = ‖I_ray_up (t : ℂ)‖ := by
    rw [← ray_up_conj ht, Complex.norm_conj]
  have h_r3_inv : 1 / r3 ≤ 1 / (332 / 100 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hr3.1.le
  have h_lin_inv : (5 / 4 : ℝ) * (8 / 7) / (r3 - 3 / 8) ≤
      (5 / 4 : ℝ) * (8 / 7) / (332 / 100 - 3 / 8) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  unfold extC C_ext
  rw [norm_mul, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num]
  have htri : ‖I_neg (t : ℂ) + I_vert_up (t : ℂ) + I_ray_up (t : ℂ) +
      I_vert_down (t : ℂ) + I_ray_down (t : ℂ)‖ ≤
      ‖I_neg (t : ℂ)‖ + 2 * ‖I_vert_up (t : ℂ)‖ + 2 * ‖I_ray_up (t : ℂ)‖ := by
    have t1 := norm_add_le (I_neg (t : ℂ) + I_vert_up (t : ℂ) + I_ray_up (t : ℂ) + I_vert_down (t : ℂ))
      (I_ray_down (t : ℂ))
    have t2 := norm_add_le (I_neg (t : ℂ) + I_vert_up (t : ℂ) + I_ray_up (t : ℂ)) (I_vert_down (t : ℂ))
    have t3 := norm_add_le (I_neg (t : ℂ) + I_vert_up (t : ℂ)) (I_ray_up (t : ℂ))
    have t4 := norm_add_le (I_neg (t : ℂ)) (I_vert_up (t : ℂ))
    linarith [h_vert_down, h_ray_down]
  have hexp_pos : 0 < Real.exp (-r3 ^ 2 / 2) := Real.exp_pos _
  nlinarith

lemma integral_H6_Ioi_r3 :
    ∫ x in Set.Ioi r3, OMA.S_mo_507347.H 6 x * Real.exp (-x ^ 2 / 2) =
      ((r3 ^ 5 - 10 * r3 ^ 3 + 15 * r3) / Real.sqrt 720) * Real.exp (-r3 ^ 2 / 2) := by
  let F : ℝ → ℝ := fun x => -((x ^ 5 - 10 * x ^ 3 + 15 * x) / Real.sqrt 720) * Real.exp (-x ^ 2 / 2)
  have hderiv : ∀ x ∈ Set.Ici r3,
      HasDerivAt F (OMA.S_mo_507347.H 6 x * Real.exp (-x ^ 2 / 2)) x := by
    intro x _
    have hp : HasDerivAt (fun u : ℝ => -((u ^ 5 - 10 * u ^ 3 + 15 * u) / Real.sqrt 720))
        (-((5 * x ^ 4 - 30 * x ^ 2 + 15) / Real.sqrt 720)) x := by
      have h5 := hasDerivAt_pow 5 x
      have h3 := (hasDerivAt_pow 3 x).const_mul (10 : ℝ)
      have h1 := (hasDerivAt_id x).const_mul (15 : ℝ)
      exact ((((h5.sub h3).add h1).div_const (Real.sqrt 720)).neg).congr_deriv (by ring)
    have he1 : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-x) x :=
      (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by norm_num; ring)
    have he : HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x :=
      he1.exp.congr_deriv (by ring)
    refine (hp.mul he).congr_deriv ?_
    rw [H6_eq]; ring
  have hint : IntegrableOn (fun x : ℝ => OMA.S_mo_507347.H 6 x * Real.exp (-x ^ 2 / 2))
      (Set.Ioi r3) volume := by
    have h6 := integrable_pow_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 6
    have h0 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have hdom : Integrable (fun x : ℝ => (|x| ^ 6 + 1) * Real.exp (-x ^ 2 / 2)) volume :=
      (h6.add h0).congr (ae_of_all _ fun x => by
        simp only [Pi.add_apply]; rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]; ring)
    refine hdom.integrableOn.mono' ?_ ?_
    · have hH : Continuous (OMA.S_mo_507347.H 6) := by
        have : OMA.S_mo_507347.H 6 = fun x => (x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15) / Real.sqrt 720 :=
          funext H6_eq
        rw [this]; fun_prop
      exact (hH.mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have habs := abs_H6_le x
      have hx6 : x ^ 6 = |x| ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
      rw [hx6] at habs
      exact mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
  have hlim : Tendsto F atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ x : ℝ, 0 ≤ x → ‖F x‖ ≤ (1 + 26 * (1 + 4 ^ 5 * (5 : ℕ).factorial)) *
        Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      intro x hx
      dsimp [F]
      rw [abs_mul, abs_neg, abs_div,
        abs_of_pos (by linarith [sqrt720_bounds.1] : 0 < Real.sqrt 720),
        abs_of_pos (Real.exp_pos _)]
      have hpoly : |x ^ 5 - 10 * x ^ 3 + 15 * x| ≤ 26 * (1 + (x ^ 2) ^ 5) := by
        have h1 : |x ^ 5 - 10 * x ^ 3 + 15 * x| ≤ x ^ 5 + 10 * x ^ 3 + 15 * x := by
          have t1 := abs_add_le (x ^ 5 - 10 * x ^ 3) (15 * x)
          have t2 := abs_sub (x ^ 5) (10 * x ^ 3)
          rw [abs_of_nonneg (by positivity : 0 ≤ 15 * x)] at t1
          rw [abs_of_nonneg (pow_nonneg hx 5), abs_of_nonneg (by positivity : 0 ≤ 10 * x ^ 3)] at t2
          linarith
        have hxp : ∀ k : ℕ, k ≤ 10 → x ^ k ≤ 1 + (x ^ 2) ^ 5 := by
          intro k hk
          by_cases hx1 : x ≤ 1
          · linarith [pow_le_one₀ hx hx1 (n := k), pow_nonneg (sq_nonneg x) 5]
          · push Not at hx1
            have : x ^ k ≤ x ^ 10 := pow_le_pow_right₀ hx1.le hk
            have : (x ^ 2) ^ 5 = x ^ 10 := by ring
            linarith
        linarith [hxp 5 (by omega), hxp 3 (by omega), hxp 1 (by omega)]
      have hexp5 : (x ^ 2) ^ 5 ≤ 4 ^ 5 * ((5 : ℕ).factorial : ℝ) * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
        have h := Real.pow_div_factorial_le_exp ((1 / 4 : ℝ) * x ^ 2) (by positivity) 5
        have hfac : (0 : ℝ) < ((5 : ℕ).factorial : ℝ) := by positivity
        rw [div_le_iff₀ hfac, mul_pow] at h
        have hinv : (x ^ 2) ^ 5 = 4 ^ 5 * ((1 / 4 : ℝ) ^ 5 * (x ^ 2) ^ 5) := by ring
        rw [hinv]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5]
      have hs1 : (1 : ℝ) ≤ Real.sqrt 720 := by linarith [sqrt720_bounds.1]
      have he1 : (1 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * x ^ 2) := Real.one_le_exp (by positivity)
      have hdiv : |x ^ 5 - 10 * x ^ 3 + 15 * x| / Real.sqrt 720 ≤
          (1 + 26 * (1 + 4 ^ 5 * ((5 : ℕ).factorial : ℝ))) * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
        calc _ ≤ |x ^ 5 - 10 * x ^ 3 + 15 * x| := div_le_self (abs_nonneg _) hs1
          _ ≤ 26 * (1 + (x ^ 2) ^ 5) := hpoly
          _ ≤ (1 + 26 * (1 + 4 ^ 5 * ((5 : ℕ).factorial : ℝ))) * Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
              nlinarith
      calc |x ^ 5 - 10 * x ^ 3 + 15 * x| / Real.sqrt 720 * Real.exp (-x ^ 2 / 2)
          ≤ ((1 + 26 * (1 + 4 ^ 5 * ((5 : ℕ).factorial : ℝ))) * Real.exp ((1 / 4 : ℝ) * x ^ 2)) *
              Real.exp (-x ^ 2 / 2) := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
        _ = (1 + 26 * (1 + 4 ^ 5 * ((5 : ℕ).factorial : ℝ))) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hdecay : Tendsto (fun x : ℝ => (1 + 26 * (1 + 4 ^ 5 * ((5 : ℕ).factorial : ℝ))) *
        Real.exp (-(1 / 4 : ℝ) * x ^ 2)) atTop (nhds 0) := by
      have hp : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hneg : Tendsto (fun x : ℝ => -(1 / 4 : ℝ) * x ^ 2) atTop atBot := by
        simpa only [Function.comp_def, neg_mul] using
          tendsto_neg_atTop_atBot.comp (hp.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4))
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul _
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdecay
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    exact hle x hx
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [hftc]; dsimp [F]; ring

lemma integral_H6_zero_r3 :
    ∫ x in (0 : ℝ)..r3, (-OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) =
      ((r3 ^ 5 - 10 * r3 ^ 3 + 15 * r3) / Real.sqrt 720) * Real.exp (-r3 ^ 2 / 2) := by
  have hint_full : Integrable (fun x : ℝ => OMA.S_mo_507347.H 6 x * Real.exp (-x ^ 2 / 2)) volume := by
    have h6 := integrable_pow_mul_exp_neg_sq (by norm_num : (0 : ℝ) < 1 / 2) 6
    have h0 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have hdom : Integrable (fun x : ℝ => (|x| ^ 6 + 1) * Real.exp (-x ^ 2 / 2)) volume :=
      (h6.add h0).congr (ae_of_all _ fun x => by
        simp only [Pi.add_apply]; rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]; ring)
    refine hdom.mono' ?_ ?_
    · have hH : Continuous (OMA.S_mo_507347.H 6) := by
        have : OMA.S_mo_507347.H 6 = fun x => (x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15) / Real.sqrt 720 :=
          funext H6_eq
        rw [this]; fun_prop
      exact (hH.mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have habs := abs_H6_le x
      have hx6 : x ^ 6 = |x| ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
      rw [hx6] at habs
      exact mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
  have hzero_full : ∫ x : ℝ, OMA.S_mo_507347.H 6 x * Real.exp (-x ^ 2 / 2) = 0 := by
    have hm1 := moment_H6_one
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hm1
    have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x • OMA.S_mo_507347.H 6 x =
        (Real.sqrt (2 * Real.pi))⁻¹ * (OMA.S_mo_507347.H 6 x * Real.exp (-x ^ 2 / 2)) := fun x => by
      simp [gaussianPDFReal, smul_eq_mul]; ring
    simp_rw [hpdf] at hm1
    rw [integral_const_mul] at hm1
    have hne : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (mul_eq_zero.mp hm1).resolve_left hne
  have hzero_pos : ∫ x in Set.Ioi (0 : ℝ), OMA.S_mo_507347.H 6 x * Real.exp (-x ^ 2 / 2) = 0 := by
    have heven : ∀ x : ℝ, OMA.S_mo_507347.H 6 (-x) * Real.exp (-(-x) ^ 2 / 2) =
        OMA.S_mo_507347.H 6 x * Real.exp (-x ^ 2 / 2) := fun x => by rw [H6_even]; ring_nf
    have hneg : ∫ x in Set.Iic (0 : ℝ), OMA.S_mo_507347.H 6 x * Real.exp (-x ^ 2 / 2) =
        ∫ x in Set.Ioi (0 : ℝ), OMA.S_mo_507347.H 6 x * Real.exp (-x ^ 2 / 2) := by
      have h1 := integral_comp_neg_Ioi (0 : ℝ) (fun x => OMA.S_mo_507347.H 6 x * Real.exp (-x ^ 2 / 2))
      rw [neg_zero] at h1; simp_rw [heven] at h1
      exact h1.symm
    have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint_full
    rw [Set.compl_Iic, hneg, hzero_full] at hsplit
    linarith
  have hunion : Set.Ioc (0 : ℝ) r3 ∪ Set.Ioi r3 = Set.Ioi 0 :=
    Set.Ioc_union_Ioi_eq_Ioi (by linarith [r3_bounds.1])
  have hsplit := setIntegral_union (s := Set.Ioc 0 r3) (t := Set.Ioi r3)
    (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hint_full.integrableOn hint_full.integrableOn
  rw [hunion, hzero_pos, integral_H6_Ioi_r3] at hsplit
  rw [intervalIntegral.integral_of_le (by linarith [r3_bounds.1] : (0 : ℝ) ≤ r3)]
  have hneg_eq : (fun x : ℝ => (-OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2)) =
      fun x => -(OMA.S_mo_507347.H 6 x * Real.exp (-x ^ 2 / 2)) := by funext x; ring
  rw [hneg_eq, integral_neg]
  linarith

lemma sqrt_two_div_pi_mul_integral_exp_Ioi_zero :
    Real.sqrt (2 / Real.pi) * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) = 1 := by
  have h1 : ∫ x : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) = 1 := by simp
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h1
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x • (1 : ℝ) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := fun x => by
    simp [gaussianPDFReal, smul_eq_mul]
  simp_rw [hpdf] at h1
  rw [integral_const_mul] at h1
  have hint : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (ae_of_all _ fun x => by dsimp only; rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring])
  have hhalf : 2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) = ∫ x : ℝ, Real.exp (-x ^ 2 / 2) := by
    have hneg : ∫ x in Set.Iic (0 : ℝ), Real.exp (-x ^ 2 / 2) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) := by
      have h := integral_comp_neg_Ioi (0 : ℝ) (fun x => Real.exp (-x ^ 2 / 2))
      rw [neg_zero] at h
      simp_rw [neg_sq] at h
      exact h.symm
    have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint
    rw [Set.compl_Iic, hneg] at hsplit; linarith
  have hsqrt : Real.sqrt (2 / Real.pi) = (Real.sqrt (2 * Real.pi))⁻¹ * 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), mul_inv]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    field_simp [hs2, hspi]; linarith [h2]
  rw [hsqrt, mul_assoc, hhalf, h1]

lemma A_R_eq_mid_add_ext (t : ℝ) :
    A_R t = Real.sqrt (2 / Real.pi) *
      ((∫ x in (0 : ℝ)..r3, E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2)) + (extC t).re) := by
  unfold A_R A_C extC
  have hmid : I_mid (t : ℂ) =
      ((∫ x in (0 : ℝ)..r3, E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
    unfold I_mid
    have hcongr : ∀ x : ℝ, E3 (-(t : ℂ) * (OMA.S_mo_507347.H 6 x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2)) =
        ((E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
      intro x
      have h1 : -(t : ℂ) * (OMA.S_mo_507347.H 6 x : ℂ) = ((-t * OMA.S_mo_507347.H 6 x : ℝ) : ℂ) := by
        push_cast; ring
      have h2 : -((x : ℂ) ^ 2 / 2) = ((-x ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, E3_ofReal, h2, ← Complex.ofReal_exp, Complex.ofReal_mul]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_of_le (by linarith [r3_bounds.1] : (0 : ℝ) ≤ r3),
      intervalIntegral.integral_of_le (by linarith [r3_bounds.1] : (0 : ℝ) ≤ r3)]
    have hE3R_cont : Continuous E3_R := by
      have heq : E3_R = fun u : ℝ => (E3 (u : ℂ)).re := funext fun u => by rw [E3_ofReal]; simp
      rw [heq]
      exact Complex.continuous_re.comp (E3_differentiable.continuous.comp Complex.continuous_ofReal)
    have hH_cont : Continuous (OMA.S_mo_507347.H 6) := by
      have : OMA.S_mo_507347.H 6 = fun x => (x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15) / Real.sqrt 720 :=
        funext H6_eq
      rw [this]; fun_prop
    have hint : IntegrableOn (fun x : ℝ => E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2))
        (Set.Ioc 0 r3) volume :=
      ((hE3R_cont.comp (continuous_const.mul hH_cont)).mul
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    exact Complex.ofRealCLM.integral_comp_comm hint
  rw [hmid, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]

lemma regime2_A_R_ge_one {t : ℝ} (ht2 : 2 ≤ t) (ht504 : t ≤ 504) : 1 ≤ A_R t := by
  have ht0 : 0 < t := by linarith
  have hr3 := r3_bounds
  have hE3R_cont : Continuous E3_R := by
    have heq : E3_R = fun u : ℝ => (E3 (u : ℂ)).re := funext fun u => by rw [E3_ofReal]; simp
    rw [heq]
    exact Complex.continuous_re.comp (E3_differentiable.continuous.comp Complex.continuous_ofReal)
  have hH_cont : Continuous (OMA.S_mo_507347.H 6) := by
    have : OMA.S_mo_507347.H 6 = fun x => (x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15) / Real.sqrt 720 :=
      funext H6_eq
    rw [this]; fun_prop
  have hmid_lb :
      (∫ x in (0 : ℝ)..r3, Real.exp (-x ^ 2 / 2)) +
      (t / 6) * ∫ x in (0 : ℝ)..r3, (-OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) ≤
      ∫ x in (0 : ℝ)..r3, E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2) := by
    have hi1 : IntervalIntegrable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) volume 0 r3 :=
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).intervalIntegrable 0 r3
    have hi2 : IntervalIntegrable (fun x : ℝ => (-OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2)) volume 0 r3 :=
      (hH_cont.neg.mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).intervalIntegrable 0 r3
    have hi3 : IntervalIntegrable (fun x : ℝ => E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2)) volume 0 r3 :=
      ((hE3R_cont.comp (continuous_const.mul hH_cont)).mul
        (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))).intervalIntegrable 0 r3
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 (hi2.const_mul (t / 6))]
    refine intervalIntegral.integral_mono_on (by linarith) (hi1.add (hi2.const_mul (t / 6))) hi3 fun x hx => ?_
    have hH1 : OMA.S_mo_507347.H 6 x ≤ 1 := H6_le_one (by rw [abs_of_nonneg hx.1]; exact hx.2)
    have hu : -504 ≤ -t * OMA.S_mo_507347.H 6 x := by nlinarith
    have hlin := E3_R_ge_linear hu
    have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-x ^ 2 / 2)).le
    linarith
  have hI0_lb : 1 - Real.sqrt (2 / Real.pi) * ((1 / r3) * Real.exp (-r3 ^ 2 / 2)) ≤
      Real.sqrt (2 / Real.pi) * ∫ x in (0 : ℝ)..r3, Real.exp (-x ^ 2 / 2) := by
    have hint : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
        (ae_of_all _ fun x => by dsimp only; rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring])
    have hunion : Set.Ioc (0 : ℝ) r3 ∪ Set.Ioi r3 = Set.Ioi 0 :=
      Set.Ioc_union_Ioi_eq_Ioi (by linarith)
    have hsplit := setIntegral_union (s := Set.Ioc 0 r3) (t := Set.Ioi r3)
      (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn
    rw [hunion, ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ r3)] at hsplit
    have htail := integral_exp_neg_sq_Ioi_le (by linarith : 0 < r3)
    have hs := sqrt_two_div_pi_mul_integral_exp_Ioi_zero
    have hsq0 : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
    nlinarith
  have hext_lb : -(C_ext * Real.exp (-r3 ^ 2 / 2)) ≤ (extC t).re := by
    have h1 := ext_norm_le ht0
    have h2 := neg_abs_le (extC t).re
    have h3 := Complex.abs_re_le_norm (extC t)
    linarith
  have hpos_coeff : (545 / 1000 : ℝ) ≤
      (r3 ^ 5 - 10 * r3 ^ 3 + 15 * r3) / Real.sqrt 720 / 6 := by
    have hs0 : 0 < Real.sqrt 720 := by linarith [sqrt720_bounds.1]
    have hs_ub := sqrt720_bounds.2
    have hHe5 := He5_r3_lb
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hbracket : 0 ≤ (t / 6) * ((r3 ^ 5 - 10 * r3 ^ 3 + 15 * r3) / Real.sqrt 720) - 1 / r3 - C_ext := by
    have h1 : 1 / r3 ≤ 1 / (332 / 100 : ℝ) := one_div_le_one_div_of_le (by norm_num) hr3.1.le
    have h2 : (t / 6) * ((r3 ^ 5 - 10 * r3 ^ 3 + 15 * r3) / Real.sqrt 720) =
        t * ((r3 ^ 5 - 10 * r3 ^ 3 + 15 * r3) / Real.sqrt 720 / 6) := by ring
    have h3 : (2 : ℝ) * (545 / 1000) ≤ t * ((r3 ^ 5 - 10 * r3 ^ 3 + 15 * r3) / Real.sqrt 720 / 6) := by
      nlinarith
    have hC : C_ext + 1 / (332 / 100 : ℝ) < 109 / 100 := by unfold C_ext; norm_num
    linarith
  rw [integral_H6_zero_r3] at hmid_lb
  rw [A_R_eq_mid_add_ext]
  have hsq_pos : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  have hexp_pos : 0 ≤ Real.exp (-r3 ^ 2 / 2) := (Real.exp_pos _).le
  have hmul_br : 0 ≤ Real.sqrt (2 / Real.pi) * Real.exp (-r3 ^ 2 / 2) *
      ((t / 6) * ((r3 ^ 5 - 10 * r3 ^ 3 + 15 * r3) / Real.sqrt 720) - 1 / r3 - C_ext) :=
    mul_nonneg (mul_nonneg hsq_pos hexp_pos) hbracket
  nlinarith [mul_le_mul_of_nonneg_left hmid_lb hsq_pos, mul_le_mul_of_nonneg_left hext_lb hsq_pos]

lemma exp_34_ge_22 : (22 : ℝ) ≤ Real.exp (34 / 10) := by
  have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 34 / 10) 5
  simp [Finset.sum_range_succ, Nat.factorial] at h1
  norm_num at h1; linarith

lemma exp_395_ge_33 : (33 : ℝ) ≤ Real.exp (395 / 100) := by
  have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 395 / 100) 5
  simp [Finset.sum_range_succ, Nat.factorial] at h1
  norm_num at h1; linarith

lemma regime3_A_R_ge_one {t : ℝ} (ht504 : 504 ≤ t) : 1 ≤ A_R t := by
  have ht0 : 0 < t := by linarith
  have hr1 := r1_bounds; have hr2 := r2_bounds; have hr3 := r3_bounds
  set s : ℝ := t ^ (1 / 3 : ℝ) with hsdef
  have hs0 : 0 ≤ s := Real.rpow_nonneg ht0.le _
  have hs3 : s ^ 3 = t := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hs_ge : (79 / 10 : ℝ) ≤ s := by
    by_contra hlt; push Not at hlt
    have : s ^ 3 < (79 / 10 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hs0 (by norm_num)
    norm_num at this; linarith
  have hE3R_cont : Continuous E3_R := by
    have heq : E3_R = fun u : ℝ => (E3 (u : ℂ)).re := funext fun u => by rw [E3_ofReal]; simp
    rw [heq]
    exact Complex.continuous_re.comp (E3_differentiable.continuous.comp Complex.continuous_ofReal)
  have hH_cont : Continuous (OMA.S_mo_507347.H 6) := by
    have : OMA.S_mo_507347.H 6 = fun x => (x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15) / Real.sqrt 720 :=
      funext H6_eq
    rw [this]; fun_prop
  let f : ℝ → ℝ := fun x => E3_R (-t * OMA.S_mo_507347.H 6 x) * Real.exp (-x ^ 2 / 2)
  have hf_cont : Continuous f :=
    (hE3R_cont.comp (continuous_const.mul hH_cont)).mul
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))
  -- Split 0..r3 = 0..r1 + r1..r2 + r2..r3
  have hsplit : ∫ x in (0 : ℝ)..r3, f x =
      (∫ x in (0 : ℝ)..r1, f x) + (∫ x in r1..r2, f x) + (∫ x in r2..r3, f x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 r1)
      (hf_cont.intervalIntegrable r1 r2),
      intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 r2)
      (hf_cont.intervalIntegrable r2 r3)]
  -- Lobe 0: >= 0
  have hL0 : 0 ≤ ∫ x in (0 : ℝ)..r1, f x := by
    refine intervalIntegral.integral_nonneg (by linarith) fun x hx => ?_
    have hH := H6_nonpos_lobe0 hx.1 hx.2
    exact mul_nonneg (E3_R_nonneg_and_exp_lb (by nlinarith)).1 (Real.exp_pos _).le
  -- Lobe 1: >= -(2/3) * exp(s/2) * ∫_{r1..r2} exp(-x^2/2)
  have hL1 : -(2 / 3 : ℝ) * Real.exp (s / 2) * ∫ x in r1..r2, Real.exp (-x ^ 2 / 2) ≤
      ∫ x in r1..r2, f x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).const_mul _ |>.intervalIntegrable r1 r2)
      (hf_cont.intervalIntegrable r1 r2) fun x hx => ?_
    have hH0 : 0 ≤ OMA.S_mo_507347.H 6 x := H6_nonneg_lobe1 hx.1 hx.2
    have hH1 : OMA.S_mo_507347.H 6 x ≤ 1 := H6_le_one (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
    have hv0 : 0 ≤ t * OMA.S_mo_507347.H 6 x := mul_nonneg ht0.le hH0
    have hneg := E3_R_neg_ge hv0
    have harg : -t * OMA.S_mo_507347.H 6 x = -(t * OMA.S_mo_507347.H 6 x) := by ring
    rw [show f x = E3_R (-(t * OMA.S_mo_507347.H 6 x)) * Real.exp (-x ^ 2 / 2) by dsimp [f]; rw [harg]]
    have hpow : (t * OMA.S_mo_507347.H 6 x) ^ (1 / 3 : ℝ) ≤ s := by
      rw [hsdef]
      exact Real.rpow_le_rpow hv0 (by nlinarith) (by norm_num)
    have hexp_le : Real.exp ((t * OMA.S_mo_507347.H 6 x) ^ (1 / 3 : ℝ) / 2) ≤ Real.exp (s / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hI_r1r2 : Real.sqrt (2 / Real.pi) * ∫ x in r1..r2, Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [← sqrt_two_div_pi_mul_integral_exp_Ioi_zero]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [intervalIntegral.integral_of_le (by linarith : r1 ≤ r2)]
    have hint : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
        (ae_of_all _ fun x => by dsimp only; rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring])
    exact setIntegral_mono_set hint.integrableOn (ae_of_all _ fun x => (Real.exp_pos _).le)
      (Eventually.of_forall fun x (hx : x ∈ Set.Ioc r1 r2) => show (0 : ℝ) < x by linarith [hx.1, hr1.1])
  -- Lobe 2: >= ∫_{27/10..3} f >= (3/10) * exp(-9/2) * (exp(3/2 * s) - 2) / 3
  have hL2 : (1 / 10 : ℝ) * Real.exp (-9 / 2) * (Real.exp (3 / 2 * s) - 2) ≤
      ∫ x in r2..r3, f x := by
    have hsub_split : ∫ x in r2..r3, f x =
        (∫ x in r2..(27 / 10 : ℝ), f x) + (∫ x in (27 / 10 : ℝ)..3, f x) + (∫ x in (3 : ℝ)..r3, f x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable r2 (27 / 10))
        (hf_cont.intervalIntegrable (27 / 10) 3),
        intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable r2 3)
        (hf_cont.intervalIntegrable 3 r3)]
    have ha_nn : 0 ≤ ∫ x in r2..(27 / 10 : ℝ), f x :=
      intervalIntegral.integral_nonneg (by linarith) fun x hx =>
        mul_nonneg (E3_R_nonneg_and_exp_lb (by nlinarith [H6_nonpos_lobe2 hx.1 (by linarith [hx.2])])).1
          (Real.exp_pos _).le
    have hc_nn : 0 ≤ ∫ x in (3 : ℝ)..r3, f x :=
      intervalIntegral.integral_nonneg (by linarith) fun x hx =>
        mul_nonneg (E3_R_nonneg_and_exp_lb (by nlinarith [H6_nonpos_lobe2 (by linarith [hx.1]) hx.2])).1
          (Real.exp_pos _).le
    have hpeak : (1 / 10 : ℝ) * Real.exp (-9 / 2) * (Real.exp (3 / 2 * s) - 2) ≤
        ∫ x in (27 / 10 : ℝ)..3, f x := by
      have hconst_int : ∫ _x in (27 / 10 : ℝ)..3,
          ((Real.exp (3 / 2 * s) - 2) / 3 * Real.exp (-9 / 2)) =
          (1 / 10 : ℝ) * Real.exp (-9 / 2) * (Real.exp (3 / 2 * s) - 2) := by
        rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
      rw [← hconst_int]
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hf_cont.intervalIntegrable (27 / 10) 3) fun x hx => ?_
      have hH := H6_neg_peak hx.1 hx.2
      have hu : (27 / 8 : ℝ) * t ≤ -t * OMA.S_mo_507347.H 6 x := by nlinarith
      have hu0 : 0 ≤ -t * OMA.S_mo_507347.H 6 x := by nlinarith
      have h32s : 3 / 2 * s ≤ (-t * OMA.S_mo_507347.H 6 x) ^ (1 / 3 : ℝ) := by
        have hcube : (3 / 2 * s) ^ 3 = (27 / 8 : ℝ) * t := by rw [mul_pow, hs3]; norm_num
        by_contra hlt; push Not at hlt
        have ha3 : ((-t * OMA.S_mo_507347.H 6 x) ^ (1 / 3 : ℝ)) ^ 3 = -t * OMA.S_mo_507347.H 6 x := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu0]; norm_num
        have hlt3 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hu0 _) (by norm_num : 3 ≠ 0)
        linarith
      have hE : (Real.exp (3 / 2 * s) - 2) / 3 ≤ E3_R (-t * OMA.S_mo_507347.H 6 x) := by
        have h1 := (E3_R_nonneg_and_exp_lb hu0).2
        have h2 := Real.exp_le_exp.mpr h32s
        linarith
      have hexp_x : Real.exp (-9 / 2) ≤ Real.exp (-x ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])
      have hEnn : 0 ≤ (Real.exp (3 / 2 * s) - 2) / 3 := by
        have : (1 : ℝ) + 3 / 2 * s ≤ Real.exp (3 / 2 * s) := by
          have := Real.add_one_le_exp (3 / 2 * s); linarith
        linarith
      exact mul_le_mul hE hexp_x (Real.exp_pos _).le (by linarith)
    linarith
  -- Bound sqrt(2/pi) in [1/2, 1] and |sqrt(2/pi) * (extC t).re| <= 1
  have hsq_lo : (1 / 2 : ℝ) ≤ Real.sqrt (2 / Real.pi) := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hdiv : (1 / 4 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    have h := Real.sqrt_le_sqrt hdiv
    have h12 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsq_hi : Real.sqrt (2 / Real.pi) ≤ 1 := by
    have hpi : 2 < Real.pi := by linarith [Real.pi_gt_three]
    exact Real.sqrt_le_one.mpr ((div_le_one Real.pi_pos).mpr hpi.le)
  have hext_bd : -1 ≤ Real.sqrt (2 / Real.pi) * (extC t).re := by
    have h1 := ext_norm_le ht0
    have hC : C_ext ≤ 1 := by unfold C_ext; norm_num
    have hexp1 : Real.exp (-r3 ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r3])
    have hnorm1 : ‖extC t‖ ≤ 1 := by
      have hmul := mul_le_mul hC hexp1 (Real.exp_pos (-r3 ^ 2 / 2)).le (by norm_num)
      linarith only [h1, hmul]
    have habs : |(extC t).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hnorm1
    have hlo : -1 ≤ (extC t).re := (abs_le.mp habs).1
    nlinarith only [hsq_hi, hlo, Real.sqrt_nonneg (2 / Real.pi)]
  -- Degree-4 Taylor lower bounds on exp(s - 9/2) >= 22 and exp(s/2) >= 33!
  have hexp_diff : (22 : ℝ) ≤ Real.exp (s - 9 / 2) :=
    exp_34_ge_22.trans (Real.exp_le_exp.mpr (by linarith only [hs_ge]))
  have hexp_half : (33 : ℝ) ≤ Real.exp (s / 2) :=
    exp_395_ge_33.trans (Real.exp_le_exp.mpr (by linarith only [hs_ge]))
  have hprod_exp : Real.exp (s / 2) * Real.exp (s - 9 / 2) =
      Real.exp (-9 / 2) * Real.exp (3 / 2 * s) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp_neg : Real.exp (-9 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hL2_mul : (1 / 20 : ℝ) * Real.exp (-9 / 2) * (Real.exp (3 / 2 * s) - 2) ≤
      Real.sqrt (2 / Real.pi) * ∫ x in r2..r3, f x := by
    have hnn : 0 ≤ (1 / 10 : ℝ) * Real.exp (-9 / 2) * (Real.exp (3 / 2 * s) - 2) := by
      have : 2 ≤ Real.exp (3 / 2 * s) := by linarith only [hs_ge, Real.add_one_le_exp (3 / 2 * s)]
      exact mul_nonneg (by positivity) (by linarith only [this])
    calc (1 / 20 : ℝ) * Real.exp (-9 / 2) * (Real.exp (3 / 2 * s) - 2)
        = (1 / 2 : ℝ) * ((1 / 10 : ℝ) * Real.exp (-9 / 2) * (Real.exp (3 / 2 * s) - 2)) := by ring
      _ ≤ Real.sqrt (2 / Real.pi) * ∫ x in r2..r3, f x := mul_le_mul hsq_lo hL2 hnn (Real.sqrt_nonneg _)
  have hL1_mul : -(2 / 3 : ℝ) * Real.exp (s / 2) ≤ Real.sqrt (2 / Real.pi) * ∫ x in r1..r2, f x := by
    have h1 := mul_le_mul_of_nonneg_left hL1 (Real.sqrt_nonneg (2 / Real.pi))
    have h2 : -(2 / 3 : ℝ) * Real.exp (s / 2) ≤
        -(2 / 3 : ℝ) * Real.exp (s / 2) * (Real.sqrt (2 / Real.pi) * ∫ x in r1..r2, Real.exp (-x ^ 2 / 2)) := by
      nlinarith only [hI_r1r2, Real.exp_pos (s / 2)]
    have h3 : Real.sqrt (2 / Real.pi) * (-(2 / 3 : ℝ) * Real.exp (s / 2) * ∫ x in r1..r2, Real.exp (-x ^ 2 / 2)) =
        -(2 / 3 : ℝ) * Real.exp (s / 2) * (Real.sqrt (2 / Real.pi) * ∫ x in r1..r2, Real.exp (-x ^ 2 / 2)) := by ring
    linarith only [h1, h2, h3]
  have hL0_mul : 0 ≤ Real.sqrt (2 / Real.pi) * ∫ x in (0 : ℝ)..r1, f x :=
    mul_nonneg (Real.sqrt_nonneg _) hL0
  rw [A_R_eq_mid_add_ext]
  change 1 ≤ Real.sqrt (2 / Real.pi) * ((∫ x in (0 : ℝ)..r3, f x) + (extC t).re)
  rw [hsplit]
  have hexp_ge : 22 * Real.exp (s / 2) ≤ Real.exp (-9 / 2) * Real.exp (3 / 2 * s) := by
    rw [← hprod_exp]; nlinarith only [hexp_diff, Real.exp_pos (s / 2)]
  have hL2_simp : (11 / 10 : ℝ) * Real.exp (s / 2) - 1 / 10 ≤
      Real.sqrt (2 / Real.pi) * ∫ x in r2..r3, f x := by
    have hdist : (1 / 20 : ℝ) * Real.exp (-9 / 2) * (Real.exp (3 / 2 * s) - 2) =
        (1 / 20 : ℝ) * (Real.exp (-9 / 2) * Real.exp (3 / 2 * s)) - (1 / 10 : ℝ) * Real.exp (-9 / 2) := by ring
    linarith only [hL2_mul, hdist, hexp_ge, hexp_neg]
  have hcomb : Real.sqrt (2 / Real.pi) *
      (((∫ x in (0 : ℝ)..r1, f x) + (∫ x in r1..r2, f x) + (∫ x in r2..r3, f x)) + (extC t).re) =
      Real.sqrt (2 / Real.pi) * (∫ x in (0 : ℝ)..r1, f x) +
      Real.sqrt (2 / Real.pi) * (∫ x in r1..r2, f x) +
      Real.sqrt (2 / Real.pi) * (∫ x in r2..r3, f x) +
      Real.sqrt (2 / Real.pi) * (extC t).re := by ring
  rw [hcomb]
  linarith only [hL0_mul, hL1_mul, hL2_simp, hext_bd, hexp_half]

lemma A_R_ge_one_of_ge_two {t : ℝ} (ht2 : 2 ≤ t) : 1 ≤ A_R t := by
  rcases le_or_gt t 504 with hle | hgt
  · exact regime2_A_R_ge_one ht2 hle
  · exact regime3_A_R_ge_one hgt.le

lemma deriv_series_eq_A_R_tiny {F : ℝ → ℝ}
    (hFeq : ∀ t : ℝ, 0 ≤ t → Summable (fun n => OMA.S_mo_507347.term 3 n t) →
      F t = 1 + 2 * (3 : ℝ) * ∑' n, OMA.S_mo_507347.term 3 n t)
    {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 1000000) :
    deriv (fun t : ℝ => (F t - 1) / t) u = 6 * (A_R u - 1) / u ^ 2 := by
  let g : ℕ → ℝ → ℝ := fun n t =>
    (-1 : ℝ) ^ n * OMA.S_mo_507347.c 3 n / ((3 * n + 6).factorial : ℝ) * t ^ (n + 1)
  let g' : ℕ → ℝ → ℝ := fun n t =>
    (-1 : ℝ) ^ n * (∫ x, (OMA.S_mo_507347.H 6 x) ^ (n + 2) ∂(gaussianReal 0 1)) /
      ((3 * (n + 2)).factorial : ℝ) * t ^ n
  let bd : ℕ → ℝ := fun n => (1 / R3) ^ 2 * (1 / R3) ^ n
  have h1R : 0 ≤ 1 / R3 := div_nonneg zero_le_one R3_pos.le
  have h1R_lt : 1 / R3 < 1 := by
    rw [div_lt_one R3_pos]; unfold R3; linarith [sqrt720_bounds.1]
  have hbd_sum : Summable bd := (summable_geometric_of_lt_one h1R h1R_lt).mul_left _
  have hD_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (F t - 1) / t = 6 * ∑' n, g n t := by
    intro t ht
    have hsum := (regime1_ge_one ht.1.le (by linarith [ht.2])).1
    rw [hFeq t ht.1.le hsum]
    have hterm : ∀ n, OMA.S_mo_507347.term 3 n t = t * g n t := by
      intro n; unfold OMA.S_mo_507347.term; dsimp [g]; rw [pow_succ]; ring
    simp_rw [hterm, tsum_mul_left]
    field_simp [ht.1.ne']
    ring
  have hg_deriv : ∀ n t, t ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt (g n) (g' n t) t := by
    intro n t _
    dsimp [g, g']
    have hpow := (hasDerivAt_pow (n + 1) t).const_mul
      ((-1 : ℝ) ^ n * OMA.S_mo_507347.c 3 n / ((3 * n + 6).factorial : ℝ))
    refine hpow.congr_deriv ?_
    unfold OMA.S_mo_507347.c
    rw [show 2 * 3 = 6 by rfl, show 3 * n + 6 = 3 * (n + 2) by ring]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hn1]
  have hg'_bound : ∀ n t, t ∈ Set.Ioo (0 : ℝ) 1 → ‖g' n t‖ ≤ bd n := by
    intro n t ht
    dsimp [g', bd]
    have hm := moment_H6_nonneg_and_upper (n + 2) (by omega)
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hm.1, abs_of_pos (by positivity : (0 : ℝ) < ((3 * (n + 2)).factorial : ℝ)),
      abs_of_nonneg (pow_nonneg ht.1.le n)]
    have hw1 : wfac (n + 2 - 1) ≤ 1 := (wfac_antitone (Nat.zero_le _)).trans (le_of_eq wfac_zero)
    have h1m : (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (2 * (n + 2) + 1) ≤ 1 :=
      (one_sub_inv_pow_le_exp_neg_two (by omega)).trans (exp_neg_two_le.trans (by norm_num))
    have hm_ub : ∫ x, (OMA.S_mo_507347.H 6 x) ^ (n + 2) ∂(gaussianReal 0 1) ≤
        (1 / R3) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) := by
      have h8R : 8 / Real.sqrt 720 = 1 / R3 := by
        unfold R3; field_simp [(by linarith [sqrt720_bounds.1] : Real.sqrt 720 ≠ 0)]
      rw [← h8R]
      have hA : 0 ≤ (8 / Real.sqrt 720) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) := by
        have : 0 < Real.sqrt 720 := by linarith [sqrt720_bounds.1]
        positivity
      have hB : 0 ≤ (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (2 * (n + 2) + 1) := by
        apply pow_nonneg; rw [sub_nonneg, div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ n + 2)
      calc _ ≤ (8 / Real.sqrt 720) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) * wfac (n + 2 - 1) *
              (1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (2 * (n + 2) + 1) := hm.2
        _ ≤ (8 / Real.sqrt 720) ^ (n + 2) * ((3 * (n + 2)).factorial : ℝ) * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hw1 hA) h1m hB (by positivity)
        _ = _ := by ring
    have hdiv : (∫ x, (OMA.S_mo_507347.H 6 x) ^ (n + 2) ∂(gaussianReal 0 1)) /
        ((3 * (n + 2)).factorial : ℝ) ≤ (1 / R3) ^ (n + 2) := by
      rw [div_le_iff₀ (by positivity)]; exact hm_ub
    have htn : t ^ n ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
    calc _ ≤ (1 / R3) ^ (n + 2) * 1 := mul_le_mul hdiv htn (pow_nonneg ht.1.le n) (by positivity)
      _ = (1 / R3) ^ 2 * (1 / R3) ^ n := by rw [mul_one, pow_add]; ring
  have hg_sum_half : Summable (fun n => g n (1 / 2)) := by
    have h1 := (regime1_ge_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).1
    have h2 : (fun n => g n (1 / 2)) = fun n => 2 * OMA.S_mo_507347.term 3 n (1 / 2) := by
      funext n; unfold OMA.S_mo_507347.term; dsimp [g]; rw [pow_succ]; ring
    rw [h2]; exact h1.mul_left 2
  have hts_deriv := hasDerivAt_tsum_of_isPreconnected hbd_sum isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bound (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by norm_num) hg_sum_half
    (show u ∈ Set.Ioo (0 : ℝ) 1 from ⟨hu0, by linarith⟩)
  have hD_deriv : HasDerivAt (fun t : ℝ => (F t - 1) / t) (6 * ∑' n, g' n u) u := by
    refine (hts_deriv.const_mul 6).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show u ∈ Set.Ioo (0 : ℝ) 1 from ⟨hu0, by linarith⟩)] with t ht
    exact hD_eq t ht
  rw [hD_deriv.deriv, A_R_eq_series_tiny hu0 hu]
  have hmul_u2 : u ^ 2 * ∑' n, g' n u =
      ∑' n : ℕ, (-1 : ℝ) ^ n *
        (∫ x, (OMA.S_mo_507347.H 6 x) ^ (n + 2) ∂(gaussianReal 0 1)) *
        u ^ (n + 2) / ((3 * (n + 2)).factorial : ℝ) := by
    rw [← tsum_mul_left]
    congr 1; funext n; dsimp [g']; rw [pow_add]; ring
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0.ne'
  rw [add_sub_cancel_left, ← hmul_u2]
  field_simp [hu2]

end OMA.P_mo_507347_R1_H2_R2_H1

theorem OMA.solution : OMA.R_mo_507347_R1_H2_R2.H1 := by
  intro F hFan hFeq t ht
  rcases le_or_gt t 2 with ht2 | ht2
  · obtain ⟨hs, hge⟩ := OMA.P_mo_507347_R1_H2_R2_H1.regime1_ge_one ht ht2
    rw [hFeq t ht hs]
    linarith
  · let D : ℝ → ℝ := fun u => (F u - 1) / u
    have hD_an : AnalyticOnNhd ℝ D (Set.Ioi 0) := by
      intro u hu
      have hFu : AnalyticAt ℝ F u := hFan u (Set.mem_Ioi.mp hu).le
      exact (hFu.sub analyticAt_const).div analyticAt_id (Set.mem_Ioi.mp hu).ne'
    have hdD_an : AnalyticOnNhd ℝ (deriv D) (Set.Ioi 0) := hD_an.deriv
    have hRHS_an : AnalyticOnNhd ℝ (fun u : ℝ => 6 * (OMA.P_mo_507347_R1_H2_R2_H1.A_R u - 1) / u ^ 2)
        (Set.Ioi 0) := by
      intro u hu
      have hAu := OMA.P_mo_507347_R1_H2_R2_H1.A_R_analyticOnNhd u hu
      exact (analyticAt_const.mul (hAu.sub analyticAt_const)).div (analyticAt_id.pow 2)
        (pow_ne_zero 2 (Set.mem_Ioi.mp hu).ne')
    have hev : deriv D =ᶠ[nhds (1 / 2000000 : ℝ)]
        fun u : ℝ => 6 * (OMA.P_mo_507347_R1_H2_R2_H1.A_R u - 1) / u ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show (1 / 2000000 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 1000000) by norm_num)] with u hu
      exact OMA.P_mo_507347_R1_H2_R2_H1.deriv_series_eq_A_R_tiny hFeq hu.1 hu.2
    have hderiv_eq : Set.EqOn (deriv D)
        (fun u : ℝ => 6 * (OMA.P_mo_507347_R1_H2_R2_H1.A_R u - 1) / u ^ 2) (Set.Ioi 0) :=
      hdD_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an isPreconnected_Ioi
        (show (1 / 2000000 : ℝ) ∈ Set.Ioi 0 by norm_num) hev
    have hD_mono : MonotoneOn D (Set.Ici 2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 2) ?_ ?_ ?_
      · exact (hD_an.mono fun u hu => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hu).continuousOn
      · exact (hD_an.mono fun u hu => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
          (interior_subset hu)).differentiableOn
      · intro u hu
        have hu2 : 2 ≤ u := interior_subset hu
        have hu0 : (0 : ℝ) < u := by linarith
        rw [hderiv_eq hu0]
        have hA := OMA.P_mo_507347_R1_H2_R2_H1.A_R_ge_one_of_ge_two hu2
        exact div_nonneg (by linarith) (sq_nonneg u)
    have hD2_le : D 2 ≤ D t := hD_mono Set.self_mem_Ici ht2.le ht2.le
    obtain ⟨hs2, hF2⟩ := OMA.P_mo_507347_R1_H2_R2_H1.regime1_ge_one (by norm_num : (0 : ℝ) ≤ 2) le_rfl
    rw [← hFeq 2 (by norm_num) hs2] at hF2
    have hD2_nn : 0 ≤ D 2 := div_nonneg (by linarith) (by norm_num)
    have hDt_nn : 0 ≤ (F t - 1) / t := hD2_nn.trans hD2_le
    have hFt_ge : 1 ≤ F t := by
      have := mul_nonneg hDt_nn (by linarith : (0 : ℝ) ≤ t)
      rw [div_mul_cancel₀ _ (by linarith : t ≠ 0)] at this
      linarith
    linarith
