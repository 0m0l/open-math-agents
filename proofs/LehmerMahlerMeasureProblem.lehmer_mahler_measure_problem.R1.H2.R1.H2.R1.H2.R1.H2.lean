import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1_H2_R1

/-!
Estimate X^(2k) (X²-1) on a narrow horizontal strip.
The radial part follows from comparing a geometric sum with its smallest term.
The difference z² - |z|² is controlled by 2|z||Im z|.
-/

private lemma radial (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (k + 1 : ℝ) * |x ^ 2 - 1| * (x ^ 2) ^ k ≤ (max 1 x) ^ (4*k+2) := by
  rcases le_total x 1 with h | h
  · have hs : x ^ 2 ≤ 1 := by nlinarith
    have low : (k + 1 : ℝ) * (x ^ 2) ^ k ≤ ∑ j ∈ Finset.range (k+1), (x ^ 2) ^ j := by
      have hh := Finset.sum_le_sum (s := Finset.range (k+1))
        (f := fun _ => (x ^ 2) ^ k) (g := fun j => (x ^ 2) ^ j)
        (fun j hj => pow_le_pow_of_le_one (sq_nonneg x) hs
          (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      simpa using hh
    have t := mul_le_mul_of_nonneg_right low (sub_nonneg.mpr hs)
    have g := geom_sum_mul (x ^ 2) (k+1)
    rw [max_eq_left h, one_pow, abs_of_nonpos (sub_nonpos.mpr hs)]
    linarith only [t, g, pow_nonneg (sq_nonneg x) (k+1)]
  · have hs : 1 ≤ x ^ 2 := by nlinarith
    have b := one_add_mul_le_pow (by linarith : -2 ≤ x ^ 2 - 1) (k+1)
    rw [show 1 + (x ^ 2 - 1) = x ^ 2 by ring, Nat.cast_add, Nat.cast_one] at b
    rw [max_eq_right h, abs_of_nonneg (sub_nonneg.mpr hs)]
    calc
      _ ≤ (x ^ 2) ^ (k+1) * (x ^ 2) ^ k :=
        mul_le_mul_of_nonneg_right (by linarith only [b]) (by positivity)
      _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; omega

private lemma close_to_radial (z : ℂ) :
    ‖z ^ 2 - 1‖ ≤ |‖z‖ ^ 2 - 1| + 2 * |z.im| * ‖z‖ := by
  have hc : ‖z - (starRingEnd ℂ) z‖ = 2 * |z.im| := by
    have he : z - (starRingEnd ℂ) z = (2 : ℂ) * (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    rw [he, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    norm_num
  have ht : ‖z ^ 2 - 1‖ ≤ ‖z ^ 2 - z * (starRingEnd ℂ) z‖ + ‖z * (starRingEnd ℂ) z - 1‖ := by
    simpa only [dist_eq_norm] using dist_triangle (z ^ 2) (z * (starRingEnd ℂ) z) 1
  rw [show z ^ 2 - z * (starRingEnd ℂ) z = (z - (starRingEnd ℂ) z) * z by ring,
      norm_mul, hc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
  simpa only [Complex.ofReal_one, add_comm] using ht

private lemma growth (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    x * (x ^ 2) ^ k ≤ (max 1 x) ^ (4*k+2) := by
  rw [← pow_mul, ← pow_succ']
  exact (pow_le_pow_left₀ hx (le_max_right 1 x) _).trans
    (pow_le_pow_right₀ (le_max_left 1 x) (by omega))

private lemma near_bound (z : ℂ) (r : ℕ) (hz : 4 * (r + 1 : ℝ) * |z.im| ≤ 1) :
    2 * (r + 1 : ℝ) * (‖z ^ 2 - 1‖ * (‖z‖ ^ 2) ^ (2*r+1)) ≤
      2 * (max 1 ‖z‖) ^ (8*r+6) := by
  have t := radial ‖z‖ (norm_nonneg z) (2*r+1)
  have g := growth ‖z‖ (norm_nonneg z) (2*r+1)
  rw [show 4*(2*r+1)+2 = 8*r+6 by omega] at t g
  push_cast at t
  have v := mul_le_mul_of_nonneg_right hz
    (show 0 ≤ ‖z‖ * (‖z‖ ^ 2) ^ (2*r+1) by positivity)
  have w := mul_le_mul_of_nonneg_left (close_to_radial z)
    (show 0 ≤ 2 * (r + 1 : ℝ) * (‖z‖ ^ 2) ^ (2*r+1) by positivity)
  linarith only [t, g, v, w]

private lemma everywhere (z : ℂ) (r : ℕ) :
    ‖z ^ 2 - 1‖ * (‖z‖ ^ 2) ^ (2*r+1) ≤ 2 * (max 1 ‖z‖) ^ (8*r+6) := by
  let m := max 1 ‖z‖
  have h : 1 ≤ m := le_max_left _ _
  have g : ‖z‖ ≤ m := le_max_right _ _
  have h1 : ‖z ^ 2 - 1‖ ≤ 2 * m ^ 2 := by
    have b := norm_sub_le (z ^ 2) 1
    rw [norm_pow, norm_one] at b
    nlinarith [norm_nonneg z]
  calc
    _ ≤ 2 * m ^ 2 * (m ^ 2) ^ (2*r+1) := by gcongr
    _ = 2 * m ^ (2 + 2 * (2*r+1)) := by rw [pow_add m 2, pow_mul m 2, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by omega)) (by norm_num)

private lemma aggregate (s : Multiset ℂ) (r : ℕ) :
    (2 * (r + 1 : ℝ)) ^ (s.filter (fun z => 4 * (r + 1 : ℝ) * |z.im| ≤ 1)).card *
      (s.map (fun z => ‖z ^ 2 - 1‖ * (‖z‖ ^ 2) ^ (2*r+1))).prod ≤
    2 ^ s.card * (s.map (fun z => max 1 ‖z‖)).prod ^ (8*r+6) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have pos : 0 ≤ (2 * (r + 1 : ℝ)) ^
        (s.filter (fun z => 4 * (r + 1 : ℝ) * |z.im| ≤ 1)).card *
        (s.map (fun z => ‖z ^ 2 - 1‖ * (‖z‖ ^ 2) ^ (2*r+1))).prod :=
      mul_nonneg (by positivity) (Multiset.prod_map_nonneg (fun _ _ => by positivity))
    have top : 0 ≤ (2 : ℝ) * (max 1 ‖z‖) ^ (8*r+6) := by positivity
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [mul_pow (max 1 ‖z‖), pow_succ (2 : ℝ) s.card]
    by_cases hz : 4 * (r + 1 : ℝ) * |z.im| ≤ 1
    · rw [Multiset.filter_cons_of_pos (p := fun v : ℂ => 4 * (r + 1 : ℝ) * |v.im| ≤ 1) s hz,
          Multiset.card_cons, pow_succ]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul (near_bound z r hz) ih pos top
    · rw [Multiset.filter_cons_of_neg (p := fun v : ℂ => 4 * (r + 1 : ℝ) * |v.im| ≤ 1) s hz]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul (everywhere z r) ih pos top

theorem OMA.solution : OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro s r h
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show 1 ≤ 2 * (r + 1 : ℝ) by linarith [(Nat.cast_nonneg (α := ℝ) r)]) h)
    (Multiset.prod_map_nonneg (fun z _ => by positivity))).trans (aggregate s r)
