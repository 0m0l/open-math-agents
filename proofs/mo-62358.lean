import OMAStatements.S_mo_62358

namespace OMA.P62358

open OMA.S_mo_62358 Complex Filter Topology

lemma mul_inv_Gamma_add_one (s : ℂ) : s * (Complex.Gamma (s + 1))⁻¹ = (Complex.Gamma s)⁻¹ := by
  by_cases hs : s = 0
  · subst hs; simp [Complex.Gamma_zero]
  · rw [Complex.Gamma_add_one s hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

lemma hypCoeff_succ (a b c : ℂ) (n : ℕ) :
    (c + n) * ((n : ℂ) + 1) * hypCoeff a b c (n + 1) = (a + n) * (b + n) * hypCoeff a b c n := by
  unfold hypCoeff
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ]
  have h := mul_inv_Gamma_add_one (c + n)
  push_cast
  rw [show c + ((n : ℂ) + 1) = c + n + 1 by ring]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [← h]
  field_simp

lemma key_real (x : ℝ) (hx : 0 ≤ x) (M : ℕ) : x ^ M * (x + M) ≤ x * (x + 1) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    push_cast
    have h1 : x ^ M * (x + M) * (x + 1) ≤ x * (x + 1) ^ M * (x + 1) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ x ^ M := pow_nonneg hx M
    calc x ^ (M + 1) * (x + (M + 1)) = x ^ M * (x * (x + M + 1)) := by ring
      _ ≤ x ^ M * ((x + M) * (x + 1)) := by
          apply mul_le_mul_of_nonneg_left _ h2
          nlinarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]
      _ = x ^ M * (x + M) * (x + 1) := by ring
      _ ≤ x * (x + 1) ^ M * (x + 1) := h1
      _ = x * (x + 1) ^ (M + 1) := by ring

/-- polynomial growth of the coefficients, from index `N` on -/
lemma coeff_growth (a b c : ℂ) : ∃ N M : ℕ, ∀ n : ℕ,
    ‖hypCoeff a b c (N + n)‖ * ((N : ℝ) + 1) ^ M ≤
      ‖hypCoeff a b c N‖ * ((N : ℝ) + n + 1) ^ M := by
  set A := ‖a‖
  set B := ‖b‖
  set C := ‖c‖
  set M : ℕ := ⌈A + B + C⌉₊
  set N : ℕ := ⌈A * B + C * (1 + M)⌉₊ + 1
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hC : 0 ≤ C := norm_nonneg _
  have hM : A + B + C ≤ M := Nat.le_ceil _
  have hN : A * B + C * (1 + M) + 1 ≤ N := by
    have := Nat.le_ceil (A * B + C * (1 + M))
    simp only [N]; push_cast; linarith
  have step : ∀ m : ℕ, N ≤ m →
      ‖hypCoeff a b c (m + 1)‖ * ((m : ℝ) + 1) ^ M ≤ ‖hypCoeff a b c m‖ * ((m : ℝ) + 2) ^ M := by
    intro m hm
    have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
    have hMn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hrec := congrArg norm (hypCoeff_succ a b c m)
    simp only [norm_mul] at hrec
    have ha : ‖a + m‖ ≤ A + m := by
      calc ‖a + m‖ ≤ ‖a‖ + ‖(m : ℂ)‖ := norm_add_le _ _
        _ = A + m := by simp [A]
    have hb : ‖b + m‖ ≤ B + m := by
      calc ‖b + m‖ ≤ ‖b‖ + ‖(m : ℂ)‖ := norm_add_le _ _
        _ = B + m := by simp [B]
    have hc : (m : ℝ) - C ≤ ‖c + m‖ := by
      have : ‖(m : ℂ)‖ ≤ ‖c + m‖ + ‖c‖ := by
        calc ‖(m : ℂ)‖ = ‖(c + m) + (-c)‖ := by ring_nf
          _ ≤ ‖c + m‖ + ‖-c‖ := norm_add_le _ _
          _ = ‖c + m‖ + ‖c‖ := by rw [norm_neg]
      simp at this; simp [C]; linarith
    have hm1 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
      have : ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; ring
    rw [hm1] at hrec
    set F1 := ‖hypCoeff a b c (m + 1)‖
    set F0 := ‖hypCoeff a b c m‖
    have hF1 : 0 ≤ F1 := norm_nonneg _
    have hF0 : 0 ≤ F0 := norm_nonneg _
    have hCm : 0 < (m : ℝ) - C := by nlinarith [mul_nonneg hC hMn, mul_nonneg hA hB]
    have h1 : ((m : ℝ) - C) * (m + 1) * F1 ≤ (A + m) * (B + m) * F0 := by
      calc ((m : ℝ) - C) * (m + 1) * F1 ≤ ‖c + m‖ * (m + 1) * F1 := by
            apply mul_le_mul_of_nonneg_right _ hF1
            apply mul_le_mul_of_nonneg_right hc (by positivity)
        _ = ‖a + m‖ * ‖b + m‖ * F0 := hrec
        _ ≤ (A + m) * (B + m) * F0 := by
            apply mul_le_mul_of_nonneg_right _ hF0
            exact mul_le_mul ha hb (norm_nonneg _) (by linarith)
    have h2 : (A + m) * (B + m) ≤ ((m : ℝ) - C) * (m + 1 + M) := by
      nlinarith [mul_nonneg hC hMn, mul_nonneg hA hB]
    have h3 := key_real ((m : ℝ) + 1) (by positivity) M
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring] at h3
    set P := ((m : ℝ) + 1) ^ M
    set Q := ((m : ℝ) + 2) ^ M
    have hP : 0 ≤ P := by positivity
    have hD : 0 < ((m : ℝ) - C) * (m + 1) := by positivity
    refine le_of_mul_le_mul_left ?_ hD
    calc ((m : ℝ) - C) * (m + 1) * (F1 * P) = (((m : ℝ) - C) * (m + 1) * F1) * P := by ring
      _ ≤ ((A + m) * (B + m) * F0) * P := mul_le_mul_of_nonneg_right h1 hP
      _ ≤ (((m : ℝ) - C) * (m + 1 + M) * F0) * P := by
          apply mul_le_mul_of_nonneg_right _ hP
          exact mul_le_mul_of_nonneg_right h2 hF0
      _ = ((m : ℝ) - C) * F0 * (P * (m + 1 + M)) := by ring
      _ ≤ ((m : ℝ) - C) * F0 * ((m + 1) * Q) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCm.le hF0)
          linarith
      _ = ((m : ℝ) - C) * (m + 1) * (F0 * Q) := by ring
  refine ⟨N, M, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := step (N + n) (Nat.le_add_right _ _)
    push_cast at hs ⊢
    have hP : 0 < ((N : ℝ) + n + 1) ^ M := by positivity
    refine le_of_mul_le_mul_left ?_ hP
    rw [show N + (n + 1) = N + n + 1 from rfl]
    have hs' := hs
    calc ((N : ℝ) + n + 1) ^ M * (‖hypCoeff a b c (N + n + 1)‖ * ((N : ℝ) + 1) ^ M)
        = (‖hypCoeff a b c (N + n + 1)‖ * ((N : ℝ) + n + 1) ^ M) * ((N : ℝ) + 1) ^ M := by ring
      _ ≤ (‖hypCoeff a b c (N + n)‖ * ((N : ℝ) + n + 2) ^ M) * ((N : ℝ) + 1) ^ M :=
          mul_le_mul_of_nonneg_right hs' (by positivity)
      _ = (‖hypCoeff a b c (N + n)‖ * ((N : ℝ) + 1) ^ M) * ((N : ℝ) + n + 2) ^ M := by ring
      _ ≤ (‖hypCoeff a b c N‖ * ((N : ℝ) + n + 1) ^ M) * ((N : ℝ) + n + 2) ^ M :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = ((N : ℝ) + n + 1) ^ M * (‖hypCoeff a b c N‖ * ((N : ℝ) + (n + 1) + 1) ^ M) := by ring

lemma coeff_bound (a b c : ℂ) : ∃ N M : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ n : ℕ, ‖hypCoeff a b c (n + N)‖ ≤ K * ((n : ℝ) + N + 1) ^ M := by
  obtain ⟨N, M, hNM⟩ := coeff_growth a b c
  refine ⟨N, M, ‖hypCoeff a b c N‖ / ((N : ℝ) + 1) ^ M, by positivity, fun n => ?_⟩
  have h := hNM n
  rw [add_comm n N]
  have hpos : (0 : ℝ) < ((N : ℝ) + 1) ^ M := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, add_comm (n : ℝ) (N : ℝ)]
  exact h

lemma coeff_summable (a b c : ℂ) (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * ‖hypCoeff a b c n‖ * r ^ n) := by
  obtain ⟨N, M, K, hK, hb⟩ := coeff_bound a b c
  rw [← summable_nat_add_iff N]
  have hr' : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have hg : Summable (fun n : ℕ => ((n + (N + 1) : ℕ) : ℝ) ^ (k + M) * r ^ (n + (N + 1))) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (k + M) * r ^ n) (N + 1)).mpr
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (k + M) hr')
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hg.mul_left (K / r))
  · exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _))
      (pow_nonneg hr0.le _)
  have e : K / r * ((((n + (N + 1) : ℕ) : ℝ)) ^ (k + M) * r ^ (n + (N + 1))) =
      (((n + N : ℕ) : ℝ) + 1) ^ k * (K * ((n : ℝ) + N + 1) ^ M) * r ^ (n + N) := by
    have hr0' : r ≠ 0 := hr0.ne'
    push_cast
    rw [pow_add, pow_add, pow_add, pow_succ]
    field_simp
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0.le _)
  apply mul_le_mul_of_nonneg_left (hb n) (pow_nonneg (by positivity) _)

lemma summable_u0 (a b c : ℂ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ‖hypCoeff a b c n‖ * r ^ n) := by
  have := coeff_summable a b c 0 hr0 hr1
  simpa using this

lemma summable_u1 (a b c : ℂ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ‖hypCoeff a b c n‖ * ((n : ℝ) * r ^ (n - 1))) := by
  have := (coeff_summable a b c 1 hr0 hr1).mul_left (1 / r)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) this
  rcases n with _ | n
  · simp; positivity
  · simp only [Nat.add_sub_cancel, pow_one]
    push_cast
    rw [pow_succ]
    have : 0 ≤ ‖hypCoeff a b c (n + 1)‖ := norm_nonneg _
    have hrn : 0 ≤ r ^ n := by positivity
    field_simp
    nlinarith [mul_nonneg this hrn]

/-- the three series and differentiability, inside the unit disk -/
lemma hyp_series (a b c w : ℂ) (hw : ‖w‖ < 1) :
    HasSum (fun n => hypCoeff a b c n * w ^ n) (hyp2F1Reg a b c w) ∧
    HasSum (fun n => hypCoeff a b c n * ((n : ℂ) * w ^ (n - 1))) (deriv (hyp2F1Reg a b c) w) ∧
    HasSum (fun n => hypCoeff a b c n * ((n : ℂ) * (((n - 1 : ℕ) : ℂ) * w ^ (n - 1 - 1))))
      (deriv (deriv (hyp2F1Reg a b c)) w) ∧
    DifferentiableAt ℂ (hyp2F1Reg a b c) w ∧
    DifferentiableAt ℂ (deriv (hyp2F1Reg a b c)) w := by
  -- the first derivative series at any point of the open unit disk
  have D1 : ∀ v : ℂ, ‖v‖ < 1 →
      HasSum (fun n => hypCoeff a b c n * ((n : ℂ) * v ^ (n - 1))) (deriv (hyp2F1Reg a b c) v) ∧
      DifferentiableAt ℂ (hyp2F1Reg a b c) v := by
    intro v hv
    set r := (1 + ‖v‖) / 2 with hr
    have hr0 : 0 < r := by have := norm_nonneg v; rw [hr]; linarith
    have hr1 : r < 1 := by rw [hr]; linarith
    have hvU : v ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, hr]; linarith
    have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (fun v : ℂ => hypCoeff a b c n * v ^ n)
        (Metric.ball (0 : ℂ) r) := fun n => by fun_prop
    have hle : ∀ (n : ℕ) (u : ℂ), u ∈ Metric.ball (0 : ℂ) r →
        ‖hypCoeff a b c n * u ^ n‖ ≤ ‖hypCoeff a b c n‖ * r ^ n := by
      intro n u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu.le n) (norm_nonneg _)
    have hs := hasSum_deriv_of_summable_norm (summable_u0 a b c hr0 hr1) hdiff
      Metric.isOpen_ball hle hvU
    have hd := differentiableOn_tsum_of_summable_norm (summable_u0 a b c hr0 hr1) hdiff
      Metric.isOpen_ball hle
    refine ⟨?_, ?_⟩
    · have e : ∀ n : ℕ, deriv (fun v : ℂ => hypCoeff a b c n * v ^ n) v =
          hypCoeff a b c n * ((n : ℂ) * v ^ (n - 1)) := fun n =>
        ((hasDerivAt_pow n v).const_mul (hypCoeff a b c n)).deriv
      simp only [e] at hs
      exact hs
    · exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds hvU)
  set r := (1 + ‖w‖) / 2 with hr
  have hr0 : 0 < r := by have := norm_nonneg w; rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hwU : w ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, hr]; linarith
  -- deriv F agrees near w with the termwise-differentiated series
  set G1 : ℂ → ℂ := fun v => ∑' n : ℕ, hypCoeff a b c n * ((n : ℂ) * v ^ (n - 1)) with hG1
  have heq : deriv (hyp2F1Reg a b c) =ᶠ[𝓝 w] G1 := by
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 w :=
      Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hw)
    filter_upwards [hball] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    exact (D1 v hv).1.tsum_eq.symm
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (fun v : ℂ => hypCoeff a b c n * ((n : ℂ) * v ^ (n - 1)))
      (Metric.ball (0 : ℂ) r) := fun n => by fun_prop
  have hle : ∀ (n : ℕ) (u : ℂ), u ∈ Metric.ball (0 : ℂ) r →
      ‖hypCoeff a b c n * ((n : ℂ) * u ^ (n - 1))‖ ≤ ‖hypCoeff a b c n‖ * ((n : ℝ) * r ^ (n - 1)) := by
    intro n u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    exact pow_le_pow_left₀ (norm_nonneg _) hu.le _
  have hs := hasSum_deriv_of_summable_norm (summable_u1 a b c hr0 hr1) hdiff
    Metric.isOpen_ball hle hwU
  have hd := differentiableOn_tsum_of_summable_norm (summable_u1 a b c hr0 hr1) hdiff
    Metric.isOpen_ball hle
  have e : ∀ n : ℕ, deriv (fun v : ℂ => hypCoeff a b c n * ((n : ℂ) * v ^ (n - 1))) w =
      hypCoeff a b c n * ((n : ℂ) * (((n - 1 : ℕ) : ℂ) * w ^ (n - 1 - 1))) := fun n =>
    (((hasDerivAt_pow (n - 1) w).const_mul (n : ℂ)).const_mul (hypCoeff a b c n)).deriv
  simp only [e] at hs
  refine ⟨?_, (D1 w hw).1, ?_, (D1 w hw).2, ?_⟩
  · have hs0 : Summable (fun n => hypCoeff a b c n * w ^ n) := by
      refine Summable.of_norm_bounded (summable_u0 a b c hr0 hr1) (fun n => ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (by rw [Metric.mem_ball, dist_zero_right] at hwU; exact hwU.le) n) (norm_nonneg _)
    exact hs0.hasSum
  · rw [heq.deriv_eq]
    exact hs
  · exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hwU)).congr_of_eventuallyEq heq

lemma hyp_ode (a b c w : ℂ) (hw : ‖w‖ < 1) :
    w * (1 - w) * deriv (deriv (hyp2F1Reg a b c)) w +
      (c - (a + b + 1) * w) * deriv (hyp2F1Reg a b c) w - a * b * hyp2F1Reg a b c w = 0 := by
  obtain ⟨h0, h1, h2, -, -⟩ := hyp_series a b c w hw
  have e1 : ∀ n : ℕ, w * ((n : ℂ) * w ^ (n - 1)) = n * w ^ n := by
    intro n; rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; ring
  have e2 : ∀ n : ℕ, w ^ 2 * ((n : ℂ) * (((n - 1 : ℕ) : ℂ) * w ^ (n - 1 - 1))) =
      n * (n - 1) * w ^ n := by
    intro n; rcases n with _ | _ | n
    · simp
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  set L : ℕ → ℂ := fun n => w * (hypCoeff a b c n * ((n : ℂ) * (((n - 1 : ℕ) : ℂ) * w ^ (n - 1 - 1))))
      + c * (hypCoeff a b c n * ((n : ℂ) * w ^ (n - 1))) with hLdef
  set R : ℕ → ℂ := fun n => w ^ 2 * (hypCoeff a b c n * ((n : ℂ) * (((n - 1 : ℕ) : ℂ) * w ^ (n - 1 - 1))))
      + (a + b + 1) * w * (hypCoeff a b c n * ((n : ℂ) * w ^ (n - 1)))
      + a * b * (hypCoeff a b c n * w ^ n) with hRdef
  have hL : HasSum L (w * deriv (deriv (hyp2F1Reg a b c)) w + c * deriv (hyp2F1Reg a b c) w) :=
    (h2.mul_left w).add (h1.mul_left c)
  have hR : HasSum R (w ^ 2 * deriv (deriv (hyp2F1Reg a b c)) w +
      (a + b + 1) * w * deriv (hyp2F1Reg a b c) w + a * b * hyp2F1Reg a b c w) :=
    ((h2.mul_left (w ^ 2)).add (h1.mul_left ((a + b + 1) * w))).add (h0.mul_left (a * b))
  have hL' := (hasSum_nat_add_iff' (f := L) 1).mpr hL
  have key : (fun n => L (n + 1)) = R := by
    funext n
    have r := hypCoeff_succ a b c n
    have x1 := e1 n
    have x2 := e2 n
    simp only [hLdef, hRdef, Nat.add_sub_cancel]
    push_cast
    have x3 : w * (((n : ℂ) + 1) * ((n : ℂ) * w ^ (n - 1))) = ((n : ℂ) + 1) * (n * w ^ n) := by
      rw [← x1]; ring
    linear_combination (hypCoeff a b c (n + 1)) * x3 - (hypCoeff a b c n) * x2
      - ((a + b + 1) * hypCoeff a b c n) * x1 + w ^ n * r
  rw [key] at hL'
  have hL0 : L 0 = 0 := by simp [hLdef]
  have := hL'.unique hR
  simp only [Finset.range_one, Finset.sum_singleton, hL0, sub_zero] at this
  linear_combination this

lemma legendre_of_factor (ν μ z : ℂ) (g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hz : z ∈ U)
    (hg : ∀ v ∈ U, HasDerivAt g (μ * g v / (1 - v ^ 2)) v)
    (hU1 : ∀ v ∈ U, ‖(1 - v) / 2‖ < 1 ∧ 1 - v ^ 2 ≠ 0) :
    SolvesLegendreAt ν μ (fun v => g v * hyp2F1Reg (-ν) (ν + 1) (1 - μ) ((1 - v) / 2)) z := by
  set F := hyp2F1Reg (-ν) (ν + 1) (1 - μ) with hF
  have hlin : ∀ v : ℂ, HasDerivAt (fun v : ℂ => (1 - v) / 2) (-(1 / 2)) v := by
    intro v
    have h := ((hasDerivAt_id' v).const_sub 1).div_const 2
    simpa [neg_div] using h
  have hF1 : ∀ v ∈ U, HasDerivAt (fun v => F ((1 - v) / 2)) (deriv F ((1 - v) / 2) * (-(1 / 2))) v := by
    intro v hv
    obtain ⟨-, -, -, hd, -⟩ := hyp_series (-ν) (ν + 1) (1 - μ) ((1 - v) / 2) (hU1 v hv).1
    exact hd.hasDerivAt.comp v (hlin v)
  have hF2 : ∀ v ∈ U, HasDerivAt (fun v => deriv F ((1 - v) / 2))
      (deriv (deriv F) ((1 - v) / 2) * (-(1 / 2))) v := by
    intro v hv
    obtain ⟨-, -, -, -, hd⟩ := hyp_series (-ν) (ν + 1) (1 - μ) ((1 - v) / 2) (hU1 v hv).1
    exact hd.hasDerivAt.comp v (hlin v)
  set Y1 : ℂ → ℂ := fun v => μ * g v / (1 - v ^ 2) * F ((1 - v) / 2) +
      g v * (deriv F ((1 - v) / 2) * (-(1 / 2))) with hY1
  have hy : ∀ v ∈ U, HasDerivAt (fun v => g v * F ((1 - v) / 2)) (Y1 v) v := by
    intro v hv
    exact (hg v hv).mul (hF1 v hv)
  have hUz : U ∈ 𝓝 z := hU.mem_nhds hz
  have heq : deriv (fun v => g v * F ((1 - v) / 2)) =ᶠ[𝓝 z] Y1 := by
    filter_upwards [hUz] with v hv
    exact (hy v hv).deriv
  have hD : 1 - z ^ 2 ≠ 0 := (hU1 z hz).2
  have hdq : HasDerivAt (fun v : ℂ => μ * g v / (1 - v ^ 2))
      ((μ * (μ * g z / (1 - z ^ 2)) * (1 - z ^ 2) - μ * g z * (-(2 * z))) / (1 - z ^ 2) ^ 2) z := by
    have h1 := ((hg z hz).const_mul μ)
    have h2 : HasDerivAt (fun v : ℂ => 1 - v ^ 2) (-(2 * z)) z := by
      have := (hasDerivAt_pow 2 z).const_sub 1
      exact this.congr_deriv (by norm_num)
    exact h1.fun_div h2 hD
  have hY1d : HasDerivAt Y1
      (((μ * (μ * g z / (1 - z ^ 2)) * (1 - z ^ 2) - μ * g z * (-(2 * z))) / (1 - z ^ 2) ^ 2) *
          F ((1 - z) / 2) + μ * g z / (1 - z ^ 2) * (deriv F ((1 - z) / 2) * (-(1 / 2))) +
        ((μ * g z / (1 - z ^ 2)) * (deriv F ((1 - z) / 2) * (-(1 / 2))) +
          g z * (deriv (deriv F) ((1 - z) / 2) * (-(1 / 2)) * (-(1 / 2))))) z := by
    exact (hdq.fun_mul (hF1 z hz)).fun_add ((hg z hz).fun_mul ((hF2 z hz).mul_const (-(1 / 2))))
  refine ⟨(hy z hz).differentiableAt, ?_, ?_⟩
  · exact hY1d.differentiableAt.congr_of_eventuallyEq heq
  · rw [heq.deriv_eq, hY1d.deriv, (hy z hz).deriv]
    have hode := hyp_ode (-ν) (ν + 1) (1 - μ) ((1 - z) / 2) (hU1 z hz).1
    simp only [hY1]
    rw [← hF] at hode
    field_simp
    linear_combination (g z * (1 - z ^ 2) * 4) * hode

lemma factor_deriv (μ v : ℂ) (u : ℂ → ℂ) (u' : ℂ) (hu : HasDerivAt u u' v) (hs : u v ∈ slitPlane)
    (hD : 1 - v ^ 2 ≠ 0) (hrel : u' * (1 - v ^ 2) = 2 * u v) :
    HasDerivAt (fun v => u v ^ (μ / 2)) (μ * u v ^ (μ / 2) / (1 - v ^ 2)) v := by
  have h := hu.cpow_const (c := μ / 2) hs
  have hu0 : u v ≠ 0 := slitPlane_ne_zero hs
  refine h.congr_deriv ?_
  rw [Complex.cpow_sub _ _ hu0, Complex.cpow_one]
  field_simp
  linear_combination (μ * u v ^ (μ / 2)) * hrel

/-- real and imaginary parts of `(1+v)/(1-v)` -/
lemma ratio_re_im (v : ℂ) :
    ((1 + v) / (1 - v)).re = ((1 + v.re) * (1 - v.re) - v.im * v.im) / Complex.normSq (1 - v) ∧
    ((1 + v) / (1 - v)).im = 2 * v.im / Complex.normSq (1 - v) := by
  constructor
  · rw [Complex.div_re]; simp; ring
  · rw [Complex.div_im]; simp; ring

lemma normSq_pos_of (v : ℂ) (h : v ≠ 1) : 0 < Complex.normSq (1 - v) :=
  Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm h))

def U2 : Set ℂ := Metric.ball 1 2 ∩ {v : ℂ | v.im = 0 ∧ 1 ≤ v.re}ᶜ
def U3 : Set ℂ := Metric.ball 1 2 ∩ {v : ℂ | v.im = 0 ∧ v.re ≤ 1}ᶜ

lemma U2_open : IsOpen U2 :=
  Metric.isOpen_ball.inter ((isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)).isOpen_compl

lemma U3_open : IsOpen U3 :=
  Metric.isOpen_ball.inter ((isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le Complex.continuous_re continuous_const)).isOpen_compl

lemma mem_ball_iff' (v : ℂ) : v ∈ Metric.ball (1 : ℂ) 2 ↔ ‖v - 1‖ < 2 := by
  rw [Metric.mem_ball, Complex.dist_eq]

lemma disk_facts (v : ℂ) (h : ‖v - 1‖ < 2) :
    ‖(1 - v) / 2‖ < 1 ∧ v ≠ -1 ∧ -1 < v.re ∧ v.re < 3 := by
  have hre : |v.re - 1| ≤ ‖v - 1‖ := by
    have := Complex.abs_re_le_norm (v - 1); simpa using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_div, norm_sub_rev]; simp; linarith
  · rintro rfl; norm_num at h
  · have := (abs_lt.mp (lt_of_le_of_lt hre h)).1; linarith
  · have := (abs_lt.mp (lt_of_le_of_lt hre h)).2; linarith

lemma U2_facts (v : ℂ) (hv : v ∈ U2) :
    ‖(1 - v) / 2‖ < 1 ∧ 1 - v ^ 2 ≠ 0 ∧ 1 - v ≠ 0 ∧ (1 + v) / (1 - v) ∈ slitPlane := by
  obtain ⟨hb, hc⟩ := hv
  rw [mem_ball_iff'] at hb
  obtain ⟨h1, hm1, hre1, -⟩ := disk_facts v hb
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le] at hc
  have hv1 : v ≠ 1 := by rintro rfl; simp at hc
  have hsub : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
  have hadd : 1 + v ≠ 0 := by
    intro h; apply hm1; linear_combination h
  refine ⟨h1, ?_, hsub, ?_⟩
  · rw [show 1 - v ^ 2 = (1 - v) * (1 + v) by ring]; exact mul_ne_zero hsub hadd
  · rw [Complex.mem_slitPlane_iff]
    obtain ⟨hre, him⟩ := ratio_re_im v
    have hN := normSq_pos_of v hv1
    by_cases hi : v.im = 0
    · left
      have hlt := hc hi
      rw [hre, hi]
      apply div_pos _ hN
      nlinarith
    · right
      rw [him]
      exact div_ne_zero (mul_ne_zero two_ne_zero hi) hN.ne'

lemma U3_facts (v : ℂ) (hv : v ∈ U3) :
    ‖(1 - v) / 2‖ < 1 ∧ 1 - v ^ 2 ≠ 0 ∧ v - 1 ≠ 0 ∧ (v + 1) / (v - 1) ∈ slitPlane := by
  obtain ⟨hb, hc⟩ := hv
  rw [mem_ball_iff'] at hb
  obtain ⟨h1, hm1, hre1, hre3⟩ := disk_facts v hb
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le] at hc
  have hv1 : v ≠ 1 := by rintro rfl; simp at hc
  have hsub : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
  have hsub' : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  have hadd : 1 + v ≠ 0 := by
    intro h; apply hm1; linear_combination h
  refine ⟨h1, ?_, hsub', ?_⟩
  · rw [show 1 - v ^ 2 = (1 - v) * (1 + v) by ring]; exact mul_ne_zero hsub hadd
  · have he : (v + 1) / (v - 1) = -((1 + v) / (1 - v)) := by
      field_simp; ring
    rw [he, Complex.mem_slitPlane_iff]
    obtain ⟨hre, him⟩ := ratio_re_im v
    have hN := normSq_pos_of v hv1
    by_cases hi : v.im = 0
    · left
      have hlt := hc hi
      rw [Complex.neg_re, hre, hi, ← neg_div]
      apply div_pos _ hN
      nlinarith
    · right
      rw [Complex.neg_im, him, neg_ne_zero]
      exact div_ne_zero (mul_ne_zero two_ne_zero hi) hN.ne'

lemma solves_P2 (ν μ z : ℂ) (hz : z ∈ U2) : SolvesLegendreAt ν μ (legendreP2 ν μ) z := by
  refine legendre_of_factor ν μ z (fun v => ((1 + v) / (1 - v)) ^ (μ / 2)) U2 U2_open hz ?_
    (fun v hv => ⟨(U2_facts v hv).1, (U2_facts v hv).2.1⟩)
  intro v hv
  obtain ⟨-, hD, hsub, hs⟩ := U2_facts v hv
  have hu : HasDerivAt (fun v : ℂ => (1 + v) / (1 - v))
      ((1 * (1 - v) - (1 + v) * (-1)) / (1 - v) ^ 2) v :=
    ((hasDerivAt_id' v).const_add 1).fun_div ((hasDerivAt_id' v).const_sub 1) hsub
  refine factor_deriv μ v (fun v : ℂ => (1 + v) / (1 - v)) _ hu hs hD ?_
  field_simp
  ring

lemma solves_P3 (ν μ z : ℂ) (hz : z ∈ U3) : SolvesLegendreAt ν μ (legendreP3 ν μ) z := by
  refine legendre_of_factor ν μ z (fun v => ((v + 1) / (v - 1)) ^ (μ / 2)) U3 U3_open hz ?_
    (fun v hv => ⟨(U3_facts v hv).1, (U3_facts v hv).2.1⟩)
  intro v hv
  obtain ⟨-, hD, hsub, hs⟩ := U3_facts v hv
  have hu : HasDerivAt (fun v : ℂ => (v + 1) / (v - 1))
      ((1 * (v - 1) - (v + 1) * 1) / (v - 1) ^ 2) v :=
    ((hasDerivAt_id' v).add_const 1).fun_div ((hasDerivAt_id' v).sub_const 1) hsub
  refine factor_deriv μ v (fun v : ℂ => (v + 1) / (v - 1)) _ hu hs hD ?_
  have hsub2 : 1 - v ≠ 0 := by intro h; apply hsub; linear_combination -h
  field_simp
  ring

lemma cpow_neg_upper (u p : ℂ) (hu : 0 < u.im) :
    (-u) ^ p = exp (-(Real.pi * I * p)) * u ^ p := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hnu0 : -u ≠ 0 := neg_ne_zero.mpr hu0
  rw [Complex.cpow_def_of_ne_zero hnu0, Complex.cpow_def_of_ne_zero hu0, ← Complex.exp_add]
  congr 1
  have hlog : Complex.log (-u) = Complex.log u - Real.pi * I := by
    rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hu]
    push_cast; ring
  rw [hlog]; ring

lemma cpow_neg_lower (u p : ℂ) (hu : u.im < 0) :
    (-u) ^ p = exp (Real.pi * I * p) * u ^ p := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hnu0 : -u ≠ 0 := neg_ne_zero.mpr hu0
  rw [Complex.cpow_def_of_ne_zero hnu0, Complex.cpow_def_of_ne_zero hu0, ← Complex.exp_add]
  congr 1
  have hlog : Complex.log (-u) = Complex.log u + Real.pi * I := by
    rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg hu]
    push_cast; ring
  rw [hlog]; ring

lemma cpow_neg_real (r : ℝ) (hr : 0 < r) (p : ℂ) :
    (-(r : ℂ)) ^ p = exp (Real.pi * I * p) * (r : ℂ) ^ p := by
  have hu0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hnu0 : -(r : ℂ) ≠ 0 := neg_ne_zero.mpr hu0
  rw [Complex.cpow_def_of_ne_zero hnu0, Complex.cpow_def_of_ne_zero hu0, ← Complex.exp_add]
  congr 1
  have hlog : Complex.log (-(r : ℂ)) = Complex.log r + Real.pi * I := by
    rw [Complex.log, Complex.log, norm_neg, ← Complex.ofReal_neg,
      Complex.arg_ofReal_of_neg (by linarith), Complex.arg_ofReal_of_nonneg hr.le]
    push_cast; ring
  rw [hlog]; ring

lemma ratio_neg (z : ℂ) (h1 : z - 1 ≠ 0) : (z + 1) / (z - 1) = -((1 + z) / (1 - z)) := by
  have h2 : 1 - z ≠ 0 := by intro h; apply h1; linear_combination -h
  field_simp; ring

lemma rel_upper (ν μ z : ℂ) (hz : 0 < z.im) :
    legendreP3 ν μ z = exp (-(Real.pi * I * μ / 2)) * legendreP2 ν μ z := by
  have hz1 : z - 1 ≠ 0 := by
    intro h; have : (z - 1).im = 0 := by rw [h]; simp
    simp at this; linarith
  have hv1 : z ≠ 1 := fun h => hz1 (by rw [h]; ring)
  have him : 0 < ((1 + z) / (1 - z)).im := by
    rw [(ratio_re_im z).2]; exact div_pos (by linarith) (normSq_pos_of z hv1)
  unfold legendreP3 legendreP2
  rw [ratio_neg z hz1, cpow_neg_upper _ _ him]
  rw [show Real.pi * I * μ / 2 = Real.pi * I * (μ / 2) by ring]
  ring

lemma rel_lower (ν μ z : ℂ) (hz : z.im < 0) :
    legendreP3 ν μ z = exp (Real.pi * I * μ / 2) * legendreP2 ν μ z := by
  have hz1 : z - 1 ≠ 0 := by
    intro h; have : (z - 1).im = 0 := by rw [h]; simp
    simp at this; linarith
  have hv1 : z ≠ 1 := fun h => hz1 (by rw [h]; ring)
  have him : ((1 + z) / (1 - z)).im < 0 := by
    rw [(ratio_re_im z).2]; exact div_neg_of_neg_of_pos (by linarith) (normSq_pos_of z hv1)
  unfold legendreP3 legendreP2
  rw [ratio_neg z hz1, cpow_neg_lower _ _ him]
  rw [show Real.pi * I * μ / 2 = Real.pi * I * (μ / 2) by ring]
  ring

lemma rel_real (ν μ : ℂ) (x : ℝ) (h1 : -1 < x) (h2 : x < 1) :
    legendreP3 ν μ x = exp (Real.pi * I * μ / 2) * legendreP2 ν μ x := by
  have hz1 : (x : ℂ) - 1 ≠ 0 := by
    rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hr : (1 + (x : ℂ)) / (1 - x) = (((1 + x) / (1 - x) : ℝ) : ℂ) := by push_cast; ring
  have hpos : 0 < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
  unfold legendreP3 legendreP2
  rw [ratio_neg _ hz1, hr, cpow_neg_real _ hpos]
  rw [show Real.pi * I * μ / 2 = Real.pi * I * (μ / 2) by ring]
  ring

lemma real_mem_U2 (x : ℝ) (h1 : -1 < x) (h2 : x < 1) : (x : ℂ) ∈ U2 := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball_iff']
    rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le, Complex.ofReal_re]
    intro _; exact h2

lemma boundary (ν μ : ℂ) (x : ℝ) (h1 : -1 < x) (h2 : x < 1) (s : Set ℝ) (c : ℂ)
    (hs : ∀ᶠ ε : ℝ in 𝓝[s] (0 : ℝ), ‖(x : ℂ) + ε * I - 1‖ < 2 →
      legendreP3 ν μ (x + ε * I) = c * legendreP2 ν μ (x + ε * I)) :
    Tendsto (fun ε : ℝ => legendreP3 ν μ (x + ε * I)) (𝓝[s] 0) (𝓝 (c * legendreP2 ν μ x)) := by
  have hcont : ContinuousAt (legendreP2 ν μ) (x : ℂ) :=
    (solves_P2 ν μ x (real_mem_U2 x h1 h2)).1.continuousAt
  have hpath : Continuous (fun ε : ℝ => (x : ℂ) + ε * I) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => c * legendreP2 ν μ (x + ε * I)) (𝓝 0)
      (𝓝 (c * legendreP2 ν μ x)) := by
    have h0 : Tendsto (fun ε : ℝ => (x : ℂ) + ε * I) (𝓝 0) (𝓝 (x : ℂ)) := by
      have := hpath.tendsto 0
      simpa using this
    have := hcont.tendsto.comp h0
    exact this.const_mul c
  have hnorm : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ‖(x : ℂ) + ε * I - 1‖ < 2 := by
    have hc : Continuous (fun ε : ℝ => ‖(x : ℂ) + ε * I - 1‖) := by fun_prop
    have h0 : ‖(x : ℂ) + ((0 : ℝ) : ℂ) * I - 1‖ < 2 := by
      have := (real_mem_U2 x h1 h2).1
      rw [mem_ball_iff'] at this
      simpa using this
    exact hc.continuousAt.eventually_lt continuousAt_const h0
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hs, nhdsWithin_le_nhds hnorm] with ε hε hn
  exact (hε hn).symm

end OMA.P62358

open OMA.P62358 OMA.S_mo_62358 Complex Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_62358.main := by
  intro ν μ
  refine ⟨fun z hz hc => solves_P2 ν μ z ⟨(mem_ball_iff' z).mpr hz, hc⟩,
    fun z hz hc => solves_P3 ν μ z ⟨(mem_ball_iff' z).mpr hz, hc⟩,
    fun z _ hi => rel_upper ν μ z hi, fun z _ hi => rel_lower ν μ z hi,
    fun x h1 h2 => ⟨?_, ?_, rel_real ν μ x h1 h2⟩⟩
  · apply boundary ν μ x h1 h2
    filter_upwards [self_mem_nhdsWithin] with ε hε _
    have hi : 0 < ((x : ℂ) + ε * I).im := by simpa using hε
    exact rel_upper ν μ _ hi
  · apply boundary ν μ x h1 h2
    filter_upwards [self_mem_nhdsWithin] with ε hε _
    have hi : ((x : ℂ) + ε * I).im < 0 := by simpa using hε
    exact rel_lower ν μ _ hi

