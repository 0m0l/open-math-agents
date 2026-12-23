import OMAStatements.S_mo_347414
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_347414

theorem OMA.x212w4_d1 {X : Type*} (d : X → X → ℝ) (d_seq : ℕ → X → X → ℝ) (D : ℝ) (ε : ℕ → ℝ)
    (hD : 0 ≤ D) (hd0 : ∀ x y, 0 ≤ d x y) (hdD : ∀ x y, d x y ≤ D)
    (h : ∀ n x y, (1 - ε n) * d x y ≤ d_seq n x y ∧ d_seq n x y ≤ (1 + ε n) * d x y)
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x y : X, |d_seq n x y - d x y| < δ := by
  intro δ hδ
  have hpos : 0 < δ / (D + 1) := by positivity
  rw [Metric.tendsto_atTop] at hε
  obtain ⟨N, hN⟩ := hε _ hpos
  refine ⟨N, fun n hn x y => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero] at h1
  have h2 : |ε n| * (D + 1) < δ := by
    rw [lt_div_iff₀ (by linarith)] at h1
    exact h1
  have a1 := le_abs_self (ε n)
  have a2 := neg_abs_le (ε n)
  have hx := h n x y
  have b0 := hd0 x y
  have bD := hdD x y
  have c1 : |ε n| * d x y ≤ |ε n| * D := mul_le_mul_of_nonneg_left bD (abs_nonneg _)
  have c2 : |ε n| * D ≤ |ε n| * (D + 1) := by nlinarith [abs_nonneg (ε n)]
  rw [abs_lt]
  constructor <;> nlinarith

theorem OMA.x212w4_d_abs (n : ℕ) (x : ℝ) : |conformalLogFactor n x| ≤ 1 / ((n : ℝ) + 1) := by
  unfold conformalLogFactor
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / ((n : ℝ) + 1))]
  have := Real.abs_sin_le_one ((((n : ℝ) + 1) ^ 2) * x)
  have hp : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  nlinarith

theorem OMA.x212w4_d2 :
    ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ,
      |Real.exp (2 * conformalLogFactor n x) - 1| < δ := by
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / δ)
  refine ⟨N + 1, fun n hn x => ?_⟩
  have hn1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < (n : ℝ) + 1 := by positivity
  have hb := OMA.x212w4_d_abs n x
  have hb' : |2 * conformalLogFactor n x| ≤ 2 / ((n : ℝ) + 1) := by
    rw [abs_mul, abs_two]
    have : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    rw [this]
    linarith
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h21 : 2 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_iff₀ hpos]
    linarith
  have := Real.abs_exp_sub_one_le (le_trans hb' h21)
  have h4 : 4 / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hpos]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have : 2 * |2 * conformalLogFactor n x| ≤ 4 / ((n : ℝ) + 1) := by
    have : 4 / ((n : ℝ) + 1) = 2 * (2 / ((n : ℝ) + 1)) := by ring
    rw [this]
    linarith
  linarith

theorem OMA.x212w4_dd (n : ℕ) (x : ℝ) :
    deriv (deriv (conformalLogFactor n)) x =
      -(((n : ℝ) + 1) ^ 3) * Real.sin ((((n : ℝ) + 1) ^ 2) * x) := by
  set c : ℝ := ((n : ℝ) + 1) with hc
  have hc0 : c ≠ 0 := by positivity
  have h1 : deriv (conformalLogFactor n) = fun y => (1 / c) * (Real.cos (c ^ 2 * y) * c ^ 2) := by
    funext y
    have := ((((hasDerivAt_id y).const_mul (c ^ 2)).sin).const_mul (1 / c))
    unfold conformalLogFactor
    rw [← hc]
    simp only [mul_one] at this
    exact this.deriv
  rw [h1]
  have := ((((hasDerivAt_id x).const_mul (c ^ 2)).cos).mul_const (c ^ 2)).const_mul (1 / c)
  simp only [mul_one, id] at this
  rw [this.deriv]
  field_simp

theorem OMA.x212w4_dK (n : ℕ) (x : ℝ) :
    conformalGaussCurvature n x = Real.exp (-2 * conformalLogFactor n x) *
      (((n : ℝ) + 1) ^ 3 * Real.sin ((((n : ℝ) + 1) ^ 2) * x)) := by
  unfold conformalGaussCurvature
  rw [OMA.x212w4_dd]
  ring

theorem OMA.x212w4_d3 :
    ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N,
      (∃ x : ℝ, M < conformalGaussCurvature n x) ∧
      (∃ y : ℝ, conformalGaussCurvature n y < -M) := by
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (|M| * Real.exp 2)
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : (N : ℝ) ≤ n := by exact_mod_cast hn
  set c : ℝ := ((n : ℝ) + 1) with hc
  have hc1 : 1 ≤ c := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hc3 : c ≤ c ^ 3 := by nlinarith [mul_le_mul hc1 hc1 zero_le_one (by linarith : (0:ℝ) ≤ c)]
  have hcM : |M| * Real.exp 2 < c := by linarith
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hMc : |M| < c := by nlinarith [abs_nonneg M]
  have hc2 : c ^ 2 ≠ 0 := by positivity
  constructor
  · refine ⟨(Real.pi / 2) / c ^ 2, ?_⟩
    rw [OMA.x212w4_dK, ← hc]
    have hs : c ^ 2 * ((Real.pi / 2) / c ^ 2) = Real.pi / 2 := by field_simp
    rw [hs, Real.sin_pi_div_two, mul_one]
    have hu : conformalLogFactor n ((Real.pi / 2) / c ^ 2) = 1 / c := by
      unfold conformalLogFactor
      rw [← hc, hs, Real.sin_pi_div_two, mul_one]
    rw [hu]
    have hge : Real.exp (-2) ≤ Real.exp (-2 * (1 / c)) := by
      apply Real.exp_le_exp.mpr
      have : 1 / c ≤ 1 := by rw [div_le_one (by linarith)]; exact hc1
      linarith
    have hpos : 0 < Real.exp (-2) := Real.exp_pos _
    have hmul : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
    have hM : M ≤ |M| := le_abs_self M
    have : |M| < Real.exp (-2) * c := by
      have := mul_lt_mul_of_pos_left hcM hpos
      rw [← mul_assoc, mul_comm (Real.exp (-2)) |M|, mul_assoc, hmul, mul_one] at this
      exact this
    have : Real.exp (-2) * c ≤ Real.exp (-2 * (1 / c)) * c ^ 3 := by
      apply mul_le_mul hge hc3 (by linarith) (Real.exp_pos _).le
    linarith
  · refine ⟨(-(Real.pi / 2)) / c ^ 2, ?_⟩
    rw [OMA.x212w4_dK, ← hc]
    have hs : c ^ 2 * ((-(Real.pi / 2)) / c ^ 2) = -(Real.pi / 2) := by field_simp
    rw [hs, Real.sin_neg, Real.sin_pi_div_two]
    have hge : 1 ≤ Real.exp (-2 * conformalLogFactor n ((-(Real.pi / 2)) / c ^ 2)) := by
      apply Real.one_le_exp
      unfold conformalLogFactor
      rw [← hc, hs, Real.sin_neg, Real.sin_pi_div_two]
      have : 0 < 1 / c := by positivity
      nlinarith
    have hM : -M ≥ -|M| := by linarith [le_abs_self M]
    have hc3' : 0 ≤ c ^ 3 := by positivity
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_347414.main :=
  ⟨fun d d_seq D ε hD hd0 hdD h hε => OMA.x212w4_d1 d d_seq D ε hD hd0 hdD h hε,
    OMA.x212w4_d2, OMA.x212w4_d3⟩
