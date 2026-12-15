import OMAStatements.S_mo_421887
open Real

private def bp (v : ℚ) : ℚ := min v (1 / 2) * (1 - min v (1 / 2))
private def mq (a b : ℚ) : ℚ := max (a ^ 2) (b ^ 2)
private def b3 (l h : ℚ) : ℚ := h * mq (3 - 4 * h) (3 - 4 * l)
private def b4 (l h : ℚ) : ℚ := 4 * bp (mq (1 - 2 * h) (1 - 2 * l))
private def up (l h : ℚ) : ℚ := 64 * h ^ 2 * (1 - l) * bp (4 * b3 l h * bp (b4 l h))

private def cov (l h : ℚ) : ℕ → Bool
  | 0 => decide (up l h < 3 / 2)
  | n + 1 => decide (up l h < 3 / 2) || (cov l ((l + h) / 2) n && cov ((l + h) / 2) h n)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1600000 in
private lemma cov_ok : cov 0 1 11 = true := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_421887.main := by
  have hbp {p : ℝ} {v : ℚ} (hp : p ≤ v) : p * (1 - p) ≤ bp v := by
    unfold bp; push_cast
    rcases le_total (v : ℝ) (1 / 2) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith [sq_nonneg (p - 1 / 2)]
  have hmq {z : ℝ} {c d : ℚ} (hc : (c : ℝ) ≤ z) (hd : z ≤ d) : z ^ 2 ≤ mq c d := by
    unfold mq; push_cast
    rcases le_total 0 z with _ | _
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  have hcov : ∀ (n : ℕ) {l h : ℚ}, cov l h n = true → ∀ {x : ℝ}, (l : ℝ) ≤ x → x ≤ h →
      ∃ l' h' : ℚ, (l' : ℝ) ≤ x ∧ x ≤ h' ∧ up l' h' < 3 / 2 := fun n => by
    induction n with
    | zero => exact fun {l h} hc {x} h1 h2 => ⟨l, h, h1, h2, of_decide_eq_true hc⟩
    | succ n ih =>
      intro l h hc x h1 h2
      simp only [cov, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with hc | ⟨hl, hr⟩
      · exact ⟨l, h, h1, h2, hc⟩
      · rcases le_total x (((l + h) / 2 : ℚ) : ℝ) with hm | hm
        · exact ih hl h1 hm
        · exact ih hr hm h2
  intro t x ht; dsimp only
  set s := sin x ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := by nlinarith [sin_sq_add_cos_sq x, sq_nonneg (cos x)]
  obtain ⟨l, h, hl, hh, hlt⟩ := hcov 11 cov_ok (by simpa using hs0) (by simpa using hs1)
  have h2x : sin (2 * x) ^ 2 = 4 * s * (1 - s) := by rw [sin_two_mul]; linear_combination 4 * s * sin_sq_add_cos_sq x
  have h3x : sin (3 * x) ^ 2 = s * (3 - 4 * s) ^ 2 := by rw [sin_three_mul]; dsimp [s]; ring
  have h4x : sin (4 * x) ^ 2 = 4 * (1 - 2 * s) ^ 2 * (1 - (1 - 2 * s) ^ 2) := by
    have : sin (4 * x) ^ 2 = 4 * sin (2 * x) ^ 2 * (1 - sin (2 * x) ^ 2) := by
      rw [show 4 * x = 2 * (2 * x) by ring, sin_two_mul]; linear_combination 4 * sin (2 * x) ^ 2 * sin_sq_add_cos_sq (2 * x)
    rw [this, h2x]; ring
  set p := 4 * t * (1 - t) * sin (4 * x) ^ 2
  set u := 4 * sin (3 * x) ^ 2 * (p * (1 - p))
  have hp0 : 0 ≤ p := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.2 ht.2)) (sq_nonneg _)
  have hp1 : p ≤ 1 := by nlinarith [sin_sq_add_cos_sq (4 * x), sq_nonneg (cos (4 * x)), sq_nonneg (2 * t - 1)]
  have hp_le : p ≤ b4 l h := by
    have : sin (4 * x) ^ 2 ≤ b4 l h := by
      unfold b4; push_cast; rw [h4x]
      linarith [hbp (hmq (z := 1 - 2 * s) (c := 1 - 2 * h) (d := 1 - 2 * l) (by push_cast; linarith) (by push_cast; linarith))]
    nlinarith [sq_nonneg (2 * t - 1), sq_nonneg (sin (4 * x))]
  have hc_le : sin (3 * x) ^ 2 ≤ b3 l h := by
    unfold b3; push_cast; rw [h3x]
    exact mul_le_mul hh (hmq (c := 3 - 4 * h) (d := 3 - 4 * l) (by push_cast; linarith) (by push_cast; linarith)) (sq_nonneg _) (hs0.trans hh)
  have hu_le : u ≤ ((4 * b3 l h * bp (b4 l h) : ℚ) : ℝ) := by
    push_cast; linarith [mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by norm_num : (0 : ℝ) ≤ 4))
      (hbp hp_le) (mul_nonneg hp0 (sub_nonneg.2 hp1)) (by nlinarith [sq_nonneg (sin (3 * x))])]
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) (mul_nonneg hp0 (sub_nonneg.2 hp1))
  have hu1 : u ≤ 1 := by nlinarith [sin_sq_add_cos_sq (3 * x), sq_nonneg (cos (3 * x)), sq_nonneg (2 * p - 1), sq_nonneg (sin (3 * x))]
  have hLHS : 256 * t * (1 - t) * (1 - p) * (1 - 4 * (1 - p) * (1 - (1 - p)) * sin (3 * x) ^ 2) *
      (sin x * sin (2 * x) * sin (3 * x) * sin (4 * x)) ^ 2 = 64 * s ^ 2 * (1 - s) * (u * (1 - u)) := by
    rw [show (sin x * sin (2 * x) * sin (3 * x) * sin (4 * x)) ^ 2 = s * sin (2 * x) ^ 2 * sin (3 * x) ^ 2 * sin (4 * x) ^ 2 by dsimp [s]; ring, h2x]
    dsimp [u, p]; ring
  rw [hLHS]
  refine lt_of_le_of_lt ?_ (by simpa using (Rat.cast_lt (K := ℝ)).2 hlt : (up l h : ℝ) < 3 / 2)
  unfold up; push_cast
  exact mul_le_mul (by linarith [mul_le_mul (show s ^ 2 ≤ (h : ℝ) ^ 2 by nlinarith) (show 1 - s ≤ 1 - (l : ℝ) by linarith) (by linarith) (sq_nonneg (h : ℝ))])
    (hbp hu_le) (mul_nonneg hu0 (sub_nonneg.2 hu1)) (by nlinarith [sq_nonneg (h : ℝ)])
