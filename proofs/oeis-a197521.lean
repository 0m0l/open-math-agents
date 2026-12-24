import OMAStatements.S_oeis_a197521
import Mathlib

open Real Set OMA.S_oeis_a197521 in
theorem OMA.solution : type_of% @OMA.S_oeis_a197521.main := by
  let u (t : ℝ) := sin (π * t / 6)
  let f (t : ℝ) := 4 * u t * (1 - (u t) ^ 2) - 1
  have sf (t : ℝ) : sin (π * t / 6) - sin (π * t / 3) ^ 2 = -u t * f t := by
    dsimp [f, u]; rw [show π * t / 3 = 2 * (π * t / 6) by ring, sin_two_mul]
    linear_combination -4 * (sin (π * t / 6)) ^ 2 * sin_sq_add_cos_sq (π * t / 6)
  have cf (t : ℝ) : cos (π * (3 + t) / 2) - cos (π * (3 + t) / 3) ^ 2 = (u t + 1) * f t := by
    dsimp [f, u]
    rw [show π * (3 + t) / 2 = (3 * (π * t / 6) + π / 2) + π by ring, cos_add_pi, cos_add_pi_div_two,
      neg_neg, sin_three_mul, show π * (3 + t) / 3 = 2 * (π * t / 6) + π by ring, cos_add_pi, cos_two_mul_eq_one_sub]
    ring
  have ab {t : ℝ} (lo : -3 < t) (hi : t ≤ 1) : -(π / 2) < π * t / 6 ∧ π * t / 6 ≤ π / 2 :=
    ⟨by nlinarith [mul_pos pi_pos (show 0 < t + 3 by linarith)],
     by nlinarith [mul_nonneg pi_pos.le (show 0 ≤ 1 - t by linarith), pi_pos]⟩
  have pr {t : ℝ} (lo : -3 < t) (hi : t ≤ 1) (hz : f t = 0) : 0 < t := by
    by_contra! neg
    have sm : u t ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos pi_pos.le neg) (by norm_num))
      (by linarith [(ab lo hi).1, pi_pos])
    have bg : 0 ≤ 1 - (u t) ^ 2 := by dsimp [u]; nlinarith [sin_sq_add_cos_sq (π * t / 6), sq_nonneg (cos (π * t / 6))]
    dsimp [f] at hz; nlinarith [mul_nonpos_of_nonpos_of_nonneg sm bg]
  have cont : Continuous f := by dsimp [f, u]; fun_prop
  have lr : ∃ t, IsLeast (Icc (0 : ℝ) 1 ∩ {s | f s = 0}) t := by
    apply (isCompact_Icc.inter_right (isClosed_eq cont continuous_const)).exists_isLeast
    have h0 : f 0 = -1 := by norm_num [f, u]
    have h1 : f 1 = 1 / 2 := by norm_num [f, u, sin_pi_div_six]
    have hm : (0 : ℝ) ∈ Icc (f 0) (f 1) := by rw [h0, h1]; constructor <;> norm_num
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) cont.continuousOn hm
    exact ⟨s, hs, hfs⟩
  obtain ⟨t, ⟨⟨ht0, ht1⟩, hz⟩, least⟩ := lr
  change f t = 0 at hz
  have ht : 0 < t := pr (by linarith) ht1 hz
  refine ⟨3 + t, t, ⟨⟨by linarith, by have h := cf t; rw [hz, mul_zero] at h; linarith⟩, fun x ⟨xp, eq⟩ => by
    by_contra! bad
    let s := x - 3
    have lo : -3 < s := by dsimp [s]; linarith
    have hi : s ≤ 1 := by dsimp [s]; linarith
    rw [show x = 3 + s by dsimp [s]; ring] at eq
    have h := cf s; rw [eq, sub_self] at h
    have ug : -1 < u s := by
      obtain ⟨a, b⟩ := ab lo hi
      simpa only [u, sin_neg, sin_pi_div_two] using sin_lt_sin_of_lt_of_le_pi_div_two le_rfl b a
    have rt := (mul_eq_zero.1 h.symm).resolve_left (by linarith)
    have := least (show s ∈ Icc (0 : ℝ) 1 ∩ {v | f v = 0} from ⟨⟨(pr lo hi rt).le, hi⟩, rt⟩); linarith⟩,
    ⟨⟨ht, by have h := sf t; rw [hz, mul_zero] at h; linarith⟩, fun s ⟨sp, eq⟩ => by
    by_contra! bad
    have hi : s ≤ 1 := by linarith
    have spos : 0 < u s := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [(ab (by linarith) hi).2, pi_pos])
    have h := sf s; rw [eq, sub_self] at h
    have rt := (mul_eq_zero.1 h.symm).resolve_left (by linarith)
    have := least (show s ∈ Icc (0 : ℝ) 1 ∩ {v | f v = 0} from ⟨⟨sp.le, hi⟩, rt⟩); linarith⟩, rfl⟩
