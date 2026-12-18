import OMAStatements.S_arxiv_2411_07564

open scoped BigOperators
open OMA.S_arxiv_2411_07564

private lemma gamma_lower_bound_pos (m : ℝ) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, N ≤ k → C ≤ Real.Gamma (m + k + 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-m)
  have hmN : 1 ≤ m + N + 1 := by linarith
  have hpos : 0 < Real.Gamma (m + N + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨N, Real.Gamma (m + N + 1), hpos, fun k hk => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
      have hd : N ≤ N + d := Nat.le_add_right N d
      have hs : 1 ≤ m + ↑(N + d) + 1 := by push_cast; linarith
      have hne : m + ↑(N + d) + 1 ≠ 0 := by linarith
      have hstep : m + ↑(N + (d + 1)) + 1 = (m + ↑(N + d) + 1) + 1 := by push_cast; ring
      rw [hstep, Real.Gamma_add_one hne]
      have hih := ih hd
      nlinarith

private lemma summable_bessel_series (m x sgn : ℝ) (hsgn : |sgn| ≤ 1) :
    Summable (fun k : ℕ =>
      sgn ^ k / ((k.factorial : ℝ) * Real.Gamma (m + k + 1)) * (x / 2) ^ (2 * k)) := by
  obtain ⟨N, C, hCpos, hCbnd⟩ := gamma_lower_bound_pos m
  rw [← summable_nat_add_iff N]
  have hdom : Summable (fun j : ℕ => C⁻¹ * (((x / 2) ^ 2) ^ (j + N) / ((j + N).factorial : ℝ))) :=
    ((Real.summable_pow_div_factorial ((x / 2) ^ 2)).comp_injective
      (fun a b hab => by omega)).mul_left C⁻¹
  refine Summable.of_norm_bounded hdom fun j => ?_
  have hG : C ≤ Real.Gamma (m + ↑(j + N) + 1) := hCbnd (j + N) (by omega)
  have hGpos : 0 < Real.Gamma (m + ↑(j + N) + 1) := lt_of_lt_of_le hCpos hG
  have hsgn_pow : |sgn| ^ (j + N) ≤ 1 := pow_le_one₀ (abs_nonneg sgn) hsgn
  have hfac : 0 < ((j + N).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j + N)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul,
    abs_of_pos hfac, abs_of_pos hGpos]
  have hpow_sq : (x / 2) ^ (2 * (j + N)) = ((x / 2) ^ 2) ^ (j + N) := by
    rw [pow_mul]
  rw [hpow_sq, abs_of_nonneg (pow_nonneg (sq_nonneg (x / 2)) (j + N))]
  have hinv : (Real.Gamma (m + ↑(j + N) + 1))⁻¹ ≤ C⁻¹ := inv_anti₀ hCpos hG
  have h1 : |sgn| ^ (j + N) / (((j + N).factorial : ℝ) * Real.Gamma (m + ↑(j + N) + 1)) ≤
      C⁻¹ / ((j + N).factorial : ℝ) := by
    rw [div_eq_mul_inv, mul_inv, mul_comm (((j + N).factorial : ℝ)⁻¹), ← mul_assoc]
    calc
      |sgn| ^ (j + N) * (Real.Gamma (m + ↑(j + N) + 1))⁻¹ * ((j + N).factorial : ℝ)⁻¹
          ≤ 1 * C⁻¹ * ((j + N).factorial : ℝ)⁻¹ := by
            gcongr
      _ = C⁻¹ / ((j + N).factorial : ℝ) := by ring
  calc
    |sgn| ^ (j + N) / (((j + N).factorial : ℝ) * Real.Gamma (m + ↑(j + N) + 1)) *
        ((x / 2) ^ 2) ^ (j + N)
        ≤ (C⁻¹ / ((j + N).factorial : ℝ)) * ((x / 2) ^ 2) ^ (j + N) := by
          gcongr
    _ = C⁻¹ * (((x / 2) ^ 2) ^ (j + N) / ((j + N).factorial : ℝ)) := by ring

private lemma summable_bessel_pos (m x : ℝ) :
    Summable (fun k : ℕ =>
      (1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma (m + ↑k + 1)) * (x / 2) ^ (2 * k)) := by
  simpa only [one_pow] using summable_bessel_series m x 1 (by norm_num)

private lemma term_rec_J (m : ℝ) (j : ℕ) :
    (-1 : ℝ) ^ j / ((j.factorial : ℝ) * Real.Gamma ((m + 1) + ↑j + 1)) +
      (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) =
    m * ((-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1))) := by
  have hm1 : (m + 1) + ↑j + 1 = (m + ↑j + 1) + 1 := by ring
  have hm2 : (m - 1) + ↑(j + 1) + 1 = m + ↑j + 1 := by push_cast; ring
  have hm3 : m + ↑(j + 1) + 1 = (m + ↑j + 1) + 1 := by push_cast; ring
  rw [hm1, hm2, hm3]
  by_cases hs : m + ↑j + 1 = 0
  · have hm : m = -(↑j + 1 : ℝ) := by linarith
    rw [hs, Real.Gamma_zero, zero_add, Real.Gamma_one, hm]
    simp only [mul_one, mul_zero, div_zero, add_zero]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hj1 : (↑j + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hfac, hj1]
  · rw [Real.Gamma_add_one hs]
    by_cases hG : Real.Gamma (m + ↑j + 1) = 0
    · simp [hG]
    · have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have hj1 : (↑j + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hs, hG, hfac, hj1]
      ring

private lemma term_rec_I (m : ℝ) (j : ℕ) :
    (1 : ℝ) / (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) -
      (1 : ℝ) / ((j.factorial : ℝ) * Real.Gamma ((m + 1) + ↑j + 1)) =
    m * ((1 : ℝ) / (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1))) := by
  have hm1 : (m + 1) + ↑j + 1 = (m + ↑j + 1) + 1 := by ring
  have hm2 : (m - 1) + ↑(j + 1) + 1 = m + ↑j + 1 := by push_cast; ring
  have hm3 : m + ↑(j + 1) + 1 = (m + ↑j + 1) + 1 := by push_cast; ring
  rw [hm1, hm2, hm3]
  by_cases hs : m + ↑j + 1 = 0
  · have hm : m = -(↑j + 1 : ℝ) := by linarith
    rw [hs, Real.Gamma_zero, zero_add, Real.Gamma_one, hm]
    simp only [mul_one, mul_zero, div_zero, zero_sub]
    rw [Nat.factorial_succ]
    push_cast
    have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hj1 : (↑j + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hfac, hj1]
  · rw [Real.Gamma_add_one hs]
    by_cases hG : Real.Gamma (m + ↑j + 1) = 0
    · simp [hG]
    · have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      rw [Nat.factorial_succ]
      push_cast
      have hj1 : (↑j + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hs, hG, hfac, hj1]
      ring

private lemma zero_term_rec (m : ℝ) :
    1 / Real.Gamma ((m - 1) + 1) = m * (1 / Real.Gamma (m + 1)) := by
  have h1 : (m - 1) + 1 = m := by ring
  rw [h1]
  by_cases hm : m = 0
  · subst hm
    simp [Real.Gamma_zero]
  · rw [Real.Gamma_add_one hm]
    by_cases hG : Real.Gamma m = 0
    · simp [hG]
    · field_simp [hm, hG]

private lemma besselJ_rec (m x : ℝ) (hx : 0 < x) :
    besselJ (m + 1) x = 2 * m / x * besselJ m x - besselJ (m - 1) x := by
  have hx2pos : 0 < x / 2 := by linarith
  have hxne : x ≠ 0 := hx.ne'
  have hradd : ∀ a b : ℝ, (x / 2) ^ (a + b) = (x / 2) ^ a * (x / 2) ^ b :=
    fun a b => Real.rpow_add hx2pos a b
  have hs_p : Summable (fun k : ℕ =>
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma ((m + 1) + k + 1)) * (x / 2) ^ (2 * k)) :=
    summable_bessel_series (m + 1) x (-1) (by norm_num)
  have hs_m : Summable (fun k : ℕ =>
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma ((m - 1) + k + 1)) * (x / 2) ^ (2 * k)) :=
    summable_bessel_series (m - 1) x (-1) (by norm_num)
  have hs_0 : Summable (fun k : ℕ =>
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma (m + k + 1)) * (x / 2) ^ (2 * k)) :=
    summable_bessel_series m x (-1) (by norm_num)
  have hs_m' : Summable (fun j : ℕ =>
      (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
        (x / 2) ^ (2 * (j + 1))) :=
    (summable_nat_add_iff (f := fun k : ℕ =>
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma ((m - 1) + ↑k + 1)) *
        (x / 2) ^ (2 * k)) 1).mpr hs_m
  have hs_0' : Summable (fun j : ℕ =>
      (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)) *
        (x / 2) ^ (2 * (j + 1))) :=
    (summable_nat_add_iff (f := fun k : ℕ =>
      (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma (m + ↑k + 1)) *
        (x / 2) ^ (2 * k)) 1).mpr hs_0
  have hsplit_m :
      (∑' k : ℕ, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma ((m - 1) + ↑k + 1)) *
        (x / 2) ^ (2 * k)) =
        1 / Real.Gamma ((m - 1) + 1) +
          ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) /
            (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
            (x / 2) ^ (2 * (j + 1)) := by
    rw [hs_m.tsum_eq_zero_add]
    simp
  have hsplit_0 :
      (∑' k : ℕ, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma (m + ↑k + 1)) *
        (x / 2) ^ (2 * k)) =
        1 / Real.Gamma (m + 1) +
          ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) /
            (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)) *
            (x / 2) ^ (2 * (j + 1)) := by
    rw [hs_0.tsum_eq_zero_add]
    simp
  have hsum_eq :
      (x / 2) ^ 2 * (∑' k : ℕ, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma ((m + 1) + ↑k + 1)) *
          (x / 2) ^ (2 * k)) +
        ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) /
          (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
          (x / 2) ^ (2 * (j + 1)) =
      m * ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) /
        (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)) *
        (x / 2) ^ (2 * (j + 1)) := by
    rw [← tsum_mul_left, ← (hs_p.mul_left ((x / 2) ^ 2)).tsum_add hs_m', ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have hpow : (x / 2) ^ (2 * (j + 1)) = (x / 2) ^ 2 * (x / 2) ^ (2 * j) := by
      rw [mul_add, mul_one, add_comm (2 * j) 2, pow_add]
    rw [hpow]
    calc
      (x / 2) ^ 2 * ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * Real.Gamma ((m + 1) + ↑j + 1)) *
          (x / 2) ^ (2 * j)) +
        (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
          ((x / 2) ^ 2 * (x / 2) ^ (2 * j))
          = ((-1 : ℝ) ^ j / ((j.factorial : ℝ) * Real.Gamma ((m + 1) + ↑j + 1)) +
              (-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1))) *
              ((x / 2) ^ 2 * (x / 2) ^ (2 * j)) := by ring
      _ = (m * ((-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)))) *
            ((x / 2) ^ 2 * (x / 2) ^ (2 * j)) := by rw [term_rec_J]
      _ = m * ((-1 : ℝ) ^ (j + 1) / (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)) *
            ((x / 2) ^ 2 * (x / 2) ^ (2 * j))) := by ring
  dsimp [besselJ]
  have hpow_p : (x / 2) ^ (m + 1) = (x / 2) ^ (m - 1) * (x / 2) ^ 2 := by
    have hm12 : m + 1 = (m - 1) + 2 := by ring
    rw [hm12, hradd, Real.rpow_two]
  have hpow_0 : (x / 2) ^ m = (x / 2) ^ (m - 1) * (x / 2) := by
    have hm11 : m = (m - 1) + 1 := by ring
    conv_lhs => rw [hm11, hradd, Real.rpow_one]
  rw [hpow_p, hsplit_m, hpow_0, hsplit_0]
  have hx_factor : 2 * m / x * ((x / 2) ^ (m - 1) * (x / 2)) = (x / 2) ^ (m - 1) * m := by
    field_simp [hxne]
  calc
    (x / 2) ^ (m - 1) * (x / 2) ^ 2 *
        ∑' k : ℕ, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma (m + 1 + ↑k + 1)) *
          (x / 2) ^ (2 * k)
        = (x / 2) ^ (m - 1) *
            ((x / 2) ^ 2 *
              ∑' k : ℕ, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * Real.Gamma ((m + 1) + ↑k + 1)) *
                (x / 2) ^ (2 * k)) := by ring
    _ = (x / 2) ^ (m - 1) *
          (m * (∑' j : ℕ, (-1 : ℝ) ^ (j + 1) /
            (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)) *
            (x / 2) ^ (2 * (j + 1))) -
            ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) /
              (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
              (x / 2) ^ (2 * (j + 1))) := by
          congr 1; linarith [hsum_eq]
    _ = (x / 2) ^ (m - 1) *
          (m * (1 / Real.Gamma (m + 1) +
            ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) /
              (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)) *
              (x / 2) ^ (2 * (j + 1))) -
            (1 / Real.Gamma ((m - 1) + 1) +
              ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) /
                (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
                (x / 2) ^ (2 * (j + 1)))) := by
          have hz := zero_term_rec m
          congr 1
          linarith
    _ = 2 * m / x * ((x / 2) ^ (m - 1) * (x / 2) *
          (1 / Real.Gamma (m + 1) +
            ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) /
              (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)) *
              (x / 2) ^ (2 * (j + 1)))) -
        (x / 2) ^ (m - 1) *
          (1 / Real.Gamma ((m - 1) + 1) +
            ∑' j : ℕ, (-1 : ℝ) ^ (j + 1) /
              (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
              (x / 2) ^ (2 * (j + 1))) := by
          rw [← mul_assoc (2 * m / x), hx_factor]
          ring

private lemma besselI_rec (m x : ℝ) (hx : 0 < x) :
    besselI (m + 1) x = -(2 * m / x) * besselI m x + besselI (m - 1) x := by
  have hx2pos : 0 < x / 2 := by linarith
  have hxne : x ≠ 0 := hx.ne'
  have hradd : ∀ a b : ℝ, (x / 2) ^ (a + b) = (x / 2) ^ a * (x / 2) ^ b :=
    fun a b => Real.rpow_add hx2pos a b
  have hs_p : Summable (fun k : ℕ =>
      (1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma ((m + 1) + ↑k + 1)) * (x / 2) ^ (2 * k)) :=
    summable_bessel_pos (m + 1) x
  have hs_m : Summable (fun k : ℕ =>
      (1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma ((m - 1) + ↑k + 1)) * (x / 2) ^ (2 * k)) :=
    summable_bessel_pos (m - 1) x
  have hs_0 : Summable (fun k : ℕ =>
      (1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma (m + ↑k + 1)) * (x / 2) ^ (2 * k)) :=
    summable_bessel_pos m x
  have hs_m' : Summable (fun j : ℕ =>
      (1 : ℝ) / (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
        (x / 2) ^ (2 * (j + 1))) :=
    (summable_nat_add_iff (f := fun k : ℕ =>
      (1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma ((m - 1) + ↑k + 1)) *
        (x / 2) ^ (2 * k)) 1).mpr hs_m
  have hsplit_m :
      (∑' k : ℕ, (1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma ((m - 1) + ↑k + 1)) *
        (x / 2) ^ (2 * k)) =
        1 / Real.Gamma ((m - 1) + 1) +
          ∑' j : ℕ, (1 : ℝ) /
            (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
            (x / 2) ^ (2 * (j + 1)) := by
    rw [hs_m.tsum_eq_zero_add]
    simp
  have hsplit_0 :
      (∑' k : ℕ, (1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma (m + ↑k + 1)) *
        (x / 2) ^ (2 * k)) =
        1 / Real.Gamma (m + 1) +
          ∑' j : ℕ, (1 : ℝ) /
            (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)) *
            (x / 2) ^ (2 * (j + 1)) := by
    rw [hs_0.tsum_eq_zero_add]
    simp
  have hsum_eq :
      ∑' j : ℕ, (1 : ℝ) /
          (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
          (x / 2) ^ (2 * (j + 1)) -
        (x / 2) ^ 2 * (∑' k : ℕ, (1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma ((m + 1) + ↑k + 1)) *
          (x / 2) ^ (2 * k)) =
      m * ∑' j : ℕ, (1 : ℝ) /
        (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)) *
        (x / 2) ^ (2 * (j + 1)) := by
    rw [← tsum_mul_left, ← hs_m'.tsum_sub (hs_p.mul_left ((x / 2) ^ 2)), ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have hpow : (x / 2) ^ (2 * (j + 1)) = (x / 2) ^ 2 * (x / 2) ^ (2 * j) := by
      rw [mul_add, mul_one, add_comm (2 * j) 2, pow_add]
    rw [hpow]
    calc
      (1 : ℝ) / (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
          ((x / 2) ^ 2 * (x / 2) ^ (2 * j)) -
        (x / 2) ^ 2 * ((1 : ℝ) / ((j.factorial : ℝ) * Real.Gamma ((m + 1) + ↑j + 1)) *
          (x / 2) ^ (2 * j))
          = ((1 : ℝ) / (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) -
              (1 : ℝ) / ((j.factorial : ℝ) * Real.Gamma ((m + 1) + ↑j + 1))) *
              ((x / 2) ^ 2 * (x / 2) ^ (2 * j)) := by ring
      _ = (m * ((1 : ℝ) / (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)))) *
            ((x / 2) ^ 2 * (x / 2) ^ (2 * j)) := by rw [term_rec_I]
      _ = m * ((1 : ℝ) / (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)) *
            ((x / 2) ^ 2 * (x / 2) ^ (2 * j))) := by ring
  dsimp [besselI]
  have hpow_p : (x / 2) ^ (m + 1) = (x / 2) ^ (m - 1) * (x / 2) ^ 2 := by
    have hm12 : m + 1 = (m - 1) + 2 := by ring
    rw [hm12, hradd, Real.rpow_two]
  have hpow_0 : (x / 2) ^ m = (x / 2) ^ (m - 1) * (x / 2) := by
    have hm11 : m = (m - 1) + 1 := by ring
    conv_lhs => rw [hm11, hradd, Real.rpow_one]
  rw [hpow_p, hsplit_m, hpow_0, hsplit_0]
  have hx_factor : 2 * m / x * ((x / 2) ^ (m - 1) * (x / 2)) = (x / 2) ^ (m - 1) * m := by
    field_simp [hxne]
  calc
    (x / 2) ^ (m - 1) * (x / 2) ^ 2 *
        ∑' k : ℕ, (1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma (m + 1 + ↑k + 1)) *
          (x / 2) ^ (2 * k)
        = (x / 2) ^ (m - 1) *
            ((x / 2) ^ 2 *
              ∑' k : ℕ, (1 : ℝ) / ((k.factorial : ℝ) * Real.Gamma ((m + 1) + ↑k + 1)) *
                (x / 2) ^ (2 * k)) := by ring
    _ = (x / 2) ^ (m - 1) *
          (∑' j : ℕ, (1 : ℝ) /
            (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
            (x / 2) ^ (2 * (j + 1)) -
            m * ∑' j : ℕ, (1 : ℝ) /
              (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)) *
              (x / 2) ^ (2 * (j + 1))) := by
          congr 1; linarith [hsum_eq]
    _ = (x / 2) ^ (m - 1) *
          ((1 / Real.Gamma ((m - 1) + 1) +
            ∑' j : ℕ, (1 : ℝ) /
              (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
              (x / 2) ^ (2 * (j + 1))) -
            m * (1 / Real.Gamma (m + 1) +
              ∑' j : ℕ, (1 : ℝ) /
                (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)) *
                (x / 2) ^ (2 * (j + 1)))) := by
          have hz := zero_term_rec m
          congr 1
          linarith
    _ = -(2 * m / x) * ((x / 2) ^ (m - 1) * (x / 2) *
          (1 / Real.Gamma (m + 1) +
            ∑' j : ℕ, (1 : ℝ) /
              (((j + 1).factorial : ℝ) * Real.Gamma (m + ↑(j + 1) + 1)) *
              (x / 2) ^ (2 * (j + 1)))) +
        (x / 2) ^ (m - 1) *
          (1 / Real.Gamma ((m - 1) + 1) +
            ∑' j : ℕ, (1 : ℝ) /
              (((j + 1).factorial : ℝ) * Real.Gamma ((m - 1) + ↑(j + 1) + 1)) *
              (x / 2) ^ (2 * (j + 1))) := by
          have hneg_fac :
              -(2 * m / x) * ((x / 2) ^ (m - 1) * (x / 2)) = -((x / 2) ^ (m - 1) * m) := by
            rw [neg_mul, hx_factor]
          rw [← mul_assoc (-(2 * m / x)), hneg_fac]
          ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_07564.main := by
  intro m x hx
  have hxne : x ≠ 0 := hx.ne'
  have hJ := besselJ_rec m x hx
  have hI := besselI_rec m x hx
  have hJ_sub := besselJ_rec (m - 1) x hx
  have hI_sub := besselI_rec (m - 1) x hx
  rw [sub_add_cancel] at hJ_sub hI_sub
  refine ⟨hJ, hI, ?_, ?_⟩
  · intro hIm1
    dsimp [W, F]
    have hr1 : m + 1 - 1 = m := by ring
    have hJm2 : besselJ (m - 1 - 1) x = 2 * (m - 1) / x * besselJ (m - 1) x - besselJ m x := by
      linarith
    have hIm2 : besselI (m - 1 - 1) x = besselI m x + 2 * (m - 1) / x * besselI (m - 1) x := by
      linarith
    rw [hr1, hJ, hI, hJm2, hIm2]
    field_simp [hxne, hIm1]
    ring
  · intro hIp1
    dsimp [W, G]
    have hr1 : m + 1 - 1 = m := by ring
    have hJm1 : besselJ (m - 1) x = 2 * m / x * besselJ m x - besselJ (m + 1) x := by linarith
    have hIm1 : besselI (m - 1) x = besselI (m + 1) x + 2 * m / x * besselI m x := by linarith
    have hJm2 : besselJ (m - 1 - 1) x = 2 * (m - 1) / x * besselJ (m - 1) x - besselJ m x := by
      linarith
    have hIm2 : besselI (m - 1 - 1) x = besselI m x + 2 * (m - 1) / x * besselI (m - 1) x := by
      linarith
    rw [hr1, hJm2, hIm2, hJm1, hIm1]
    field_simp [hxne, hIp1]
    ring
