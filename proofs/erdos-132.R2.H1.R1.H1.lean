import OMAReductions.R_erdos_132_R2_H1_R1

namespace Vesztergombi

open Finset
open scoped Classical

abbrev P2 := EuclideanSpace ℝ (Fin 2)

private def det2 (u v : P2) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma inner_eq (u v : P2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_eq (u : P2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; ring

private lemma lagrange (u v : P2) : (det2 u v) ^ 2 + (inner ℝ u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [det2, inner_eq, norm_sq_eq]; ring

private lemma norm_sub_sq_2d (u v : P2) : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := by
  simp only [norm_sq_eq, inner_eq, PiLp.sub_apply]; ring

private lemma norm_lincomb_sq_2d (a b : ℝ) (u v : P2) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * inner ℝ u v + b ^ 2 * ‖v‖ ^ 2 := by
  simp only [norm_sq_eq, inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma inner_lincomb_left_2d (a b : ℝ) (u v w : P2) :
    inner ℝ (a • u + b • v) w = a * inner ℝ u w + b * inner ℝ v w := by
  simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma inner_lincomb_right_2d (a b : ℝ) (u v w : P2) :
    inner ℝ w (a • u + b • v) = a * inner ℝ w u + b * inner ℝ w v := by
  simp only [inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma det2_anticomm (u v : P2) : det2 u v = -det2 v u := by
  simp only [det2]; ring

private lemma det2_lincomb_left (a b : ℝ) (u v w : P2) :
    det2 (a • u + b • v) w = a * det2 u w + b * det2 v w := by
  simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma det2_lincomb_right (a b : ℝ) (u v w : P2) :
    det2 w (a • u + b • v) = a * det2 w u + b * det2 w v := by
  simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma cramer_2d {u v : P2} (h : det2 u v ≠ 0) (w : P2) :
    w = (det2 w v / det2 u v) • u + (det2 u w / det2 u v) • v := by
  ext i
  have h' : u 0 * v 1 - u 1 * v 0 ≠ 0 := h
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2]
    have hnum : (w 0 * v 1 - w 1 * v 0) * u 0 + (u 0 * w 1 - u 1 * w 0) * v 0 =
        w 0 * (u 0 * v 1 - u 1 * v 0) := by ring
    calc w 0 = w 0 * (u 0 * v 1 - u 1 * v 0) / (u 0 * v 1 - u 1 * v 0) :=
          (mul_div_cancel_right₀ _ h').symm
      _ = ((w 0 * v 1 - w 1 * v 0) * u 0 + (u 0 * w 1 - u 1 * w 0) * v 0) /
          (u 0 * v 1 - u 1 * v 0) := by rw [hnum]
      _ = (w 0 * v 1 - w 1 * v 0) / (u 0 * v 1 - u 1 * v 0) * u 0 +
          (u 0 * w 1 - u 1 * w 0) / (u 0 * v 1 - u 1 * v 0) * v 0 := by ring
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2]
    have hnum : (w 0 * v 1 - w 1 * v 0) * u 1 + (u 0 * w 1 - u 1 * w 0) * v 1 =
        w 1 * (u 0 * v 1 - u 1 * v 0) := by ring
    calc w 1 = w 1 * (u 0 * v 1 - u 1 * v 0) / (u 0 * v 1 - u 1 * v 0) :=
          (mul_div_cancel_right₀ _ h').symm
      _ = ((w 0 * v 1 - w 1 * v 0) * u 1 + (u 0 * w 1 - u 1 * w 0) * v 1) /
          (u 0 * v 1 - u 1 * v 0) := by rw [hnum]
      _ = (w 0 * v 1 - w 1 * v 0) / (u 0 * v 1 - u 1 * v 0) * u 1 +
          (u 0 * w 1 - u 1 * w 0) / (u 0 * v 1 - u 1 * v 0) * v 1 := by ring

private lemma dist_sq_circle {x p q : P2} {d : ℝ} (hp : dist p x = d) (hq : dist q x = d) :
    dist p q ^ 2 = 2 * d ^ 2 - 2 * inner ℝ (p - x) (q - x) := by
  have hp' : ‖p - x‖ = d := by rwa [← dist_eq_norm]
  have hq' : ‖q - x‖ = d := by rwa [← dist_eq_norm]
  have hsub : p - q = (p - x) - (q - x) := by abel
  rw [dist_eq_norm, hsub, norm_sub_sq_2d, hp', hq']; ring

private lemma parallel_circle_eq_or_neg {u v : P2} {d : ℝ} (hu : ‖u‖ = d) (hv : ‖v‖ = d)
    (hdet : det2 u v = 0) : u = v ∨ v = -u := by
  have hlag := lagrange u v
  rw [hdet, hu, hv] at hlag
  have hsq : (inner ℝ u v) ^ 2 = (d ^ 2) ^ 2 := by nlinarith only [hlag]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hin | hin
  · left
    have hns : ‖u - v‖ ^ 2 = 0 := by rw [norm_sub_sq_2d, hu, hv, hin]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hns))
  · right
    have hns : ‖u + v‖ ^ 2 = 0 := by
      rw [show u + v = u - (-v) by abel, norm_sub_sq_2d]
      simp only [norm_neg, inner_neg_right, hu, hv, hin]; ring
    exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hns))

private lemma inner_lt_norm_sq {u v : P2} {d : ℝ} (hd : 0 < d)
    (hu : ‖u‖ = d) (hv : ‖v‖ = d) (hne : u ≠ v) : inner ℝ u v < d ^ 2 := by
  have hpos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_2d, hu, hv] at hpos
  linarith

/-! ### Part 1: Core algebraic circle lemmas -/

private lemma arc_sum_gt_one {u v w : P2} {d a b : ℝ} (hd : 0 < d)
    (hu : ‖u‖ = d) (hv : ‖v‖ = d) (hw : ‖w‖ = d)
    (huv : u ≠ v) (ha : 0 < a) (hb : 0 < b) (heq : w = a • u + b • v) :
    1 < a + b := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have hsq : d ^ 2 = a ^ 2 * d ^ 2 + 2 * a * b * inner ℝ u v + b ^ 2 * d ^ 2 := by
    have := congrArg (fun p : P2 => ‖p‖ ^ 2) heq
    rw [hw, norm_lincomb_sq_2d, hu, hv] at this
    exact this
  have hlt : inner ℝ u v < d ^ 2 := inner_lt_norm_sq hd hu hv huv
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hgt : d ^ 2 < (a + b) ^ 2 * d ^ 2 := by
    have : 2 * a * b * inner ℝ u v < 2 * a * b * d ^ 2 := by nlinarith only [hab_pos, hlt]
    linarith [show (a + b) ^ 2 * d ^ 2 = a ^ 2 * d ^ 2 + 2 * a * b * d ^ 2 + b ^ 2 * d ^ 2 by ring]
  have hgt1 : 1 < (a + b) ^ 2 := by nlinarith only [hgt, hd2]
  nlinarith only [hgt1, ha, hb]

private lemma arc_coeff_lt_one {u v w : P2} {d a b : ℝ} (hd : 0 < d)
    (hu : ‖u‖ = d) (hv : ‖v‖ = d) (hw : ‖w‖ = d)
    (hin : d ^ 2 / 2 ≤ inner ℝ u v) (ha : 0 < a) (hb : 0 < b) (heq : w = a • u + b • v) :
    a < 1 ∧ b < 1 := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have hsq : d ^ 2 = a ^ 2 * d ^ 2 + 2 * a * b * inner ℝ u v + b ^ 2 * d ^ 2 := by
    have := congrArg (fun p : P2 => ‖p‖ ^ 2) heq
    rw [hw, norm_lincomb_sq_2d, hu, hv] at this
    exact this
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hle : (a ^ 2 + a * b + b ^ 2) * d ^ 2 ≤ d ^ 2 := by
    have : a * b * d ^ 2 ≤ 2 * a * b * inner ℝ u v := by nlinarith only [hab_pos, hin]
    linarith [show (a ^ 2 + a * b + b ^ 2) * d ^ 2 = a ^ 2 * d ^ 2 + a * b * d ^ 2 + b ^ 2 * d ^ 2 by ring]
  have h1 : a ^ 2 + a * b + b ^ 2 ≤ 1 := by nlinarith only [hle, hd2]
  constructor <;> nlinarith only [h1, ha, hb, hab_pos]

private lemma arc_between_dist_eq {x p q r z : P2} {d a b : ℝ}
    (hp : dist p x = d) (hq : dist q x = d) (hr : dist r x = d)
    (heq : q - x = a • (p - x) + b • (r - x)) :
    a * (dist z p ^ 2 - d ^ 2) + b * (dist z r ^ 2 - d ^ 2) =
      (a + b - 1) * dist z x ^ 2 + (dist z q ^ 2 - d ^ 2) := by
  have hp' : ‖p - x‖ = d := by rwa [← dist_eq_norm]
  have hq' : ‖q - x‖ = d := by rwa [← dist_eq_norm]
  have hr' : ‖r - x‖ = d := by rwa [← dist_eq_norm]
  have hzp : dist z p ^ 2 = ‖z - x‖ ^ 2 - 2 * inner ℝ (z - x) (p - x) + d ^ 2 := by
    rw [dist_eq_norm, show z - p = (z - x) - (p - x) by abel, norm_sub_sq_2d, hp']
  have hzq : dist z q ^ 2 = ‖z - x‖ ^ 2 - 2 * inner ℝ (z - x) (q - x) + d ^ 2 := by
    rw [dist_eq_norm, show z - q = (z - x) - (q - x) by abel, norm_sub_sq_2d, hq']
  have hzr : dist z r ^ 2 = ‖z - x‖ ^ 2 - 2 * inner ℝ (z - x) (r - x) + d ^ 2 := by
    rw [dist_eq_norm, show z - r = (z - x) - (r - x) by abel, norm_sub_sq_2d, hr']
  have hin : inner ℝ (z - x) (q - x) = a * inner ℝ (z - x) (p - x) + b * inner ℝ (z - x) (r - x) := by
    rw [heq, inner_lincomb_right_2d]
  rw [hzp, hzq, hzr, hin, dist_eq_norm]
  ring

private lemma inner_strict_mono_arc {u v w : P2} {d a b : ℝ} (hd : 0 < d)
    (hu : ‖u‖ = d) (hv : ‖v‖ = d) (hw : ‖w‖ = d)
    (hdet : det2 u v ≠ 0) (ha : 0 < a) (hb : 0 < b) (heq : w = a • u + b • v) :
    inner ℝ u v < inner ℝ w v ∧ inner ℝ u v < inner ℝ u w := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have hlag := lagrange u v
  rw [hu, hv] at hlag
  have hs_lt : (inner ℝ u v) ^ 2 < d ^ 4 := by
    have : 0 < (det2 u v) ^ 2 := sq_pos_of_ne_zero hdet
    nlinarith only [hlag, this]
  have hsq : d ^ 2 = a ^ 2 * d ^ 2 + 2 * a * b * inner ℝ u v + b ^ 2 * d ^ 2 := by
    have := congrArg (fun p : P2 => ‖p‖ ^ 2) heq
    rw [hw, norm_lincomb_sq_2d, hu, hv] at this
    exact this
  set s := inner ℝ u v
  have h1 : inner ℝ w v = a * s + b * d ^ 2 := by
    rw [heq, inner_lincomb_left_2d, real_inner_self_eq_norm_sq, hv]
  have h2 : inner ℝ u w = a * d ^ 2 + b * s := by
    rw [heq, inner_lincomb_right_2d, real_inner_self_eq_norm_sq, hu]
  have hsq1 : (a * s + b * d ^ 2) ^ 2 - s ^ 2 = (d ^ 4 - s ^ 2) * (1 - a ^ 2) := by
    have hmul : d ^ 2 * (a ^ 2 * d ^ 2 + 2 * a * b * s + b ^ 2 * d ^ 2) = d ^ 4 := by
      rw [← hsq]; ring
    linear_combination hmul
  have hsq2 : (a * d ^ 2 + b * s) ^ 2 - s ^ 2 = (d ^ 4 - s ^ 2) * (1 - b ^ 2) := by
    have hmul : d ^ 2 * (a ^ 2 * d ^ 2 + 2 * a * b * s + b ^ 2 * d ^ 2) = d ^ 4 := by
      rw [← hsq]; ring
    linear_combination hmul
  constructor
  · rw [h1]
    by_cases hs : 0 ≤ s
    · have ha1 : a ^ 2 < 1 := by
        have : 0 < b ^ 2 * d ^ 2 := mul_pos (sq_pos_of_pos hb) hd2
        have : 0 ≤ 2 * a * b * s := by positivity
        nlinarith only [hsq, hd2, this, ‹0 < b ^ 2 * d ^ 2›]
      have hpos : 0 < a * s + b * d ^ 2 := by nlinarith only [ha, hb, hs, hd2]
      have hgt : s ^ 2 < (a * s + b * d ^ 2) ^ 2 := by nlinarith only [hsq1, hs_lt, ha1]
      nlinarith only [hgt, hpos, hs]
    · by_cases ha1 : a ≤ 1
      · have hbd : 0 < b * d ^ 2 := mul_pos hb hd2
        nlinarith only [hs, ha1, hbd]
      · have ha1' : 1 < a ^ 2 := by nlinarith only [ha1]
        have hlt : (a * s + b * d ^ 2) ^ 2 < s ^ 2 := by nlinarith only [hsq1, hs_lt, ha1']
        nlinarith only [hlt, hs]
  · rw [h2]
    by_cases hs : 0 ≤ s
    · have hb1 : b ^ 2 < 1 := by
        have : 0 < a ^ 2 * d ^ 2 := mul_pos (sq_pos_of_pos ha) hd2
        have : 0 ≤ 2 * a * b * s := by positivity
        nlinarith only [hsq, hd2, this, ‹0 < a ^ 2 * d ^ 2›]
      have hpos : 0 < a * d ^ 2 + b * s := by nlinarith only [ha, hb, hs, hd2]
      have hgt : s ^ 2 < (a * d ^ 2 + b * s) ^ 2 := by nlinarith only [hsq2, hs_lt, hb1]
      nlinarith only [hgt, hpos, hs]
    · by_cases hb1 : b ≤ 1
      · have had : 0 < a * d ^ 2 := mul_pos ha hd2
        nlinarith only [hs, hb1, had]
      · have hb1' : 1 < b ^ 2 := by nlinarith only [hb1]
        have hlt : (a * d ^ 2 + b * s) ^ 2 < s ^ 2 := by nlinarith only [hsq2, hs_lt, hb1']
        nlinarith only [hlt, hs]

private lemma unique_inter_circle {x v₁ v₂ z₁ z₂ : P2} {d D : ℝ}
    (hd : 0 < d) (hD : d < D)
    (hx1 : dist v₁ x = d) (hx2 : dist v₂ x = d)
    (hne12 : v₁ ≠ v₂) (h12 : dist v₁ v₂ ≤ d)
    (hz1_v2 : dist z₁ v₂ = d) (hz1_v1 : dist z₁ v₁ = D)
    (hz2_v2 : dist z₂ v₂ = d) (hz2_v1 : dist z₂ v₁ = D)
    (hz1_x : dist z₁ x ≤ d ∨ dist z₁ x = D)
    (hz2_x : dist z₂ x ≤ d ∨ dist z₂ x = D) : z₁ = z₂ := by
  by_contra hne
  set u := v₁ - v₂
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne12
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hu_le : ‖u‖ ≤ d := by rwa [← dist_eq_norm]
  have h1 : 2 * inner ℝ (z₁ - v₂) u = ‖u‖ ^ 2 - (D ^ 2 - d ^ 2) := by
    have hD1 : D ^ 2 = ‖z₁ - v₂‖ ^ 2 - 2 * inner ℝ (z₁ - v₂) u + ‖u‖ ^ 2 := by
      rw [← hz1_v1, dist_eq_norm, show z₁ - v₁ = (z₁ - v₂) - u by dsimp [u]; abel, norm_sub_sq_2d]
    have hd1 : ‖z₁ - v₂‖ = d := by rwa [← dist_eq_norm]
    rw [hd1] at hD1; linarith
  have h2 : 2 * inner ℝ (z₂ - v₂) u = ‖u‖ ^ 2 - (D ^ 2 - d ^ 2) := by
    have hD2 : D ^ 2 = ‖z₂ - v₂‖ ^ 2 - 2 * inner ℝ (z₂ - v₂) u + ‖u‖ ^ 2 := by
      rw [← hz2_v1, dist_eq_norm, show z₂ - v₁ = (z₂ - v₂) - u by dsimp [u]; abel, norm_sub_sq_2d]
    have hd2 : ‖z₂ - v₂‖ = d := by rwa [← dist_eq_norm]
    rw [hd2] at hD2; linarith
  have hux : 2 * inner ℝ u (x - v₂) = ‖u‖ ^ 2 := by
    have hx1' : d ^ 2 = ‖x - v₂‖ ^ 2 - 2 * inner ℝ (x - v₂) u + ‖u‖ ^ 2 := by
      rw [← hx1, dist_comm, dist_eq_norm, show x - v₁ = (x - v₂) - u by dsimp [u]; abel, norm_sub_sq_2d]
    have hx2' : ‖x - v₂‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hx2
    rw [hx2', real_inner_comm] at hx1'; linarith
  set m : P2 := (1 / 2 : ℝ) • (z₁ + z₂)
  set w : P2 := z₁ - z₂
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
  have hwu : inner ℝ w u = 0 := by
    have : w = (z₁ - v₂) - (z₂ - v₂) := by dsimp [w]; abel
    rw [this, inner_sub_left]; linarith
  have hwm : inner ℝ w (m - v₂) = 0 := by
    have h1' : ‖z₁ - v₂‖ ^ 2 = d ^ 2 := by rw [← dist_eq_norm, hz1_v2]
    have h2' : ‖z₂ - v₂‖ ^ 2 = d ^ 2 := by rw [← dist_eq_norm, hz2_v2]
    have h3 : 2 * inner ℝ w (m - v₂) = ‖z₁ - v₂‖ ^ 2 - ‖z₂ - v₂‖ ^ 2 := by
      simp only [w, m, inner_eq, norm_sq_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
    linarith
  have hdet_mu : det2 (m - v₂) u = 0 := by
    have hrel : det2 (m - v₂) u * w 0 = 0 ∧ det2 (m - v₂) u * w 1 = 0 := by
      simp only [det2, inner_eq] at hwu hwm ⊢
      constructor
      · linear_combination u 1 * hwm - (m - v₂) 1 * hwu
      · linear_combination (m - v₂) 0 * hwu - u 0 * hwm
    by_cases hw0 : w 0 ≠ 0
    · exact (mul_eq_zero.mp hrel.1).resolve_right hw0
    · push Not at hw0
      have hw1 : w 1 ≠ 0 := by
        intro h1'; apply hw_ne; ext i; fin_cases i <;> assumption
      exact (mul_eq_zero.mp hrel.2).resolve_right hw1
  have hm_eq : ‖u‖ ^ 2 • (m - v₂) = inner ℝ (m - v₂) u • u := by
    ext i
    simp only [det2, inner_eq, norm_sq_eq, PiLp.smul_apply, smul_eq_mul] at hdet_mu ⊢
    fin_cases i
    · change (u 0 ^ 2 + u 1 ^ 2) * (m - v₂) 0 = ((m - v₂) 0 * u 0 + (m - v₂) 1 * u 1) * u 0
      linear_combination u 1 * hdet_mu
    · change (u 0 ^ 2 + u 1 ^ 2) * (m - v₂) 1 = ((m - v₂) 0 * u 0 + (m - v₂) 1 * u 1) * u 1
      linear_combination -u 0 * hdet_mu
  have hmu : 2 * inner ℝ (m - v₂) u = ‖u‖ ^ 2 - (D ^ 2 - d ^ 2) := by
    have : 2 * inner ℝ (m - v₂) u = inner ℝ (z₁ - v₂) u + inner ℝ (z₂ - v₂) u := by
      simp only [m, inner_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    linarith
  have hmx : 4 * inner ℝ (m - v₂) (x - v₂) = ‖u‖ ^ 2 - (D ^ 2 - d ^ 2) := by
    have hscaled : ‖u‖ ^ 2 * inner ℝ (m - v₂) (x - v₂) =
        inner ℝ (m - v₂) u * inner ℝ u (x - v₂) := by
      have := congrArg (fun p : P2 => inner ℝ p (x - v₂)) hm_eq
      simpa [inner_smul_left] using this
    nlinarith [hscaled, hux, hmu, hu_pos]
  have hsum : dist z₁ x ^ 2 + dist z₂ x ^ 2 = 3 * d ^ 2 + D ^ 2 - ‖u‖ ^ 2 := by
    have hz1x : dist z₁ x ^ 2 = 2 * d ^ 2 - 2 * inner ℝ (z₁ - v₂) (x - v₂) := by
      rw [dist_eq_norm, show z₁ - x = (z₁ - v₂) - (x - v₂) by abel, norm_sub_sq_2d]
      have ha : ‖z₁ - v₂‖ = d := by rwa [← dist_eq_norm]
      have hb : ‖x - v₂‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hx2
      rw [ha, hb]; ring
    have hz2x : dist z₂ x ^ 2 = 2 * d ^ 2 - 2 * inner ℝ (z₂ - v₂) (x - v₂) := by
      rw [dist_eq_norm, show z₂ - x = (z₂ - v₂) - (x - v₂) by abel, norm_sub_sq_2d]
      have ha : ‖z₂ - v₂‖ = d := by rwa [← dist_eq_norm]
      have hb : ‖x - v₂‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hx2
      rw [ha, hb]; ring
    have hadd : inner ℝ (z₁ - v₂) (x - v₂) + inner ℝ (z₂ - v₂) (x - v₂) =
        2 * inner ℝ (m - v₂) (x - v₂) := by
      simp only [m, inner_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    linarith
  have hsum_ge : 2 * d ^ 2 + D ^ 2 ≤ dist z₁ x ^ 2 + dist z₂ x ^ 2 := by
    have : ‖u‖ ^ 2 ≤ d ^ 2 := by nlinarith [norm_nonneg u]
    linarith
  rcases hz1_x with h1le | h1eq <;> rcases hz2_x with h2le | h2eq
  · have h1sq : dist z₁ x ^ 2 ≤ d ^ 2 := by nlinarith only [h1le, dist_nonneg (x := z₁) (y := x)]
    have h2sq : dist z₂ x ^ 2 ≤ d ^ 2 := by nlinarith only [h2le, dist_nonneg (x := z₂) (y := x)]
    nlinarith only [hsum_ge, h1sq, h2sq, hd, hD]
  · have h1sq : dist z₁ x ^ 2 ≤ d ^ 2 := by nlinarith only [h1le, dist_nonneg (x := z₁) (y := x)]
    rw [h2eq] at hsum_ge; nlinarith only [hsum_ge, h1sq, hd]
  · have h2sq : dist z₂ x ^ 2 ≤ d ^ 2 := by nlinarith only [h2le, dist_nonneg (x := z₂) (y := x)]
    rw [h1eq] at hsum_ge; nlinarith only [hsum_ge, h2sq, hd]
  · have hwx : inner ℝ w (x - v₂) = 0 := by
      have hdiff : dist z₁ x ^ 2 - dist z₂ x ^ 2 = -2 * inner ℝ w (x - v₂) := by
        have hz1x : dist z₁ x ^ 2 = 2 * d ^ 2 - 2 * inner ℝ (z₁ - v₂) (x - v₂) := by
          rw [dist_eq_norm, show z₁ - x = (z₁ - v₂) - (x - v₂) by abel, norm_sub_sq_2d]
          have ha : ‖z₁ - v₂‖ = d := by rwa [← dist_eq_norm]
          have hb : ‖x - v₂‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hx2
          rw [ha, hb]; ring
        have hz2x : dist z₂ x ^ 2 = 2 * d ^ 2 - 2 * inner ℝ (z₂ - v₂) (x - v₂) := by
          rw [dist_eq_norm, show z₂ - x = (z₂ - v₂) - (x - v₂) by abel, norm_sub_sq_2d]
          have ha : ‖z₂ - v₂‖ = d := by rwa [← dist_eq_norm]
          have hb : ‖x - v₂‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hx2
          rw [ha, hb]; ring
        have hw_in : inner ℝ w (x - v₂) =
            inner ℝ (z₁ - v₂) (x - v₂) - inner ℝ (z₂ - v₂) (x - v₂) := by
          simp only [w, inner_eq, PiLp.sub_apply]; ring
        linarith
      rw [h1eq, h2eq] at hdiff; linarith
    have hdet_xu : det2 (x - v₂) u = 0 := by
      have hrel : det2 (x - v₂) u * w 0 = 0 ∧ det2 (x - v₂) u * w 1 = 0 := by
        simp only [det2, inner_eq] at hwu hwx ⊢
        constructor
        · linear_combination u 1 * hwx - (x - v₂) 1 * hwu
        · linear_combination (x - v₂) 0 * hwu - u 0 * hwx
      by_cases hw0 : w 0 ≠ 0
      · exact (mul_eq_zero.mp hrel.1).resolve_right hw0
      · push Not at hw0
        have hw1 : w 1 ≠ 0 := by
          intro h1'; apply hw_ne; ext i; fin_cases i <;> assumption
        exact (mul_eq_zero.mp hrel.2).resolve_right hw1
    have hlag := lagrange (x - v₂) u
    have hx2' : ‖x - v₂‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hx2
    rw [hdet_xu, hx2', real_inner_comm] at hlag
    have hu_sq_le : ‖u‖ ^ 2 ≤ d ^ 2 := by nlinarith only [hu_le, norm_nonneg u]
    nlinarith only [hlag, hux, hu_pos, hu_sq_le]

/-! ### Part 2: Arc ordering of N(x) when |N(x)| ≥ 4 -/

private lemma min_inner_ge_neg_half {N : Finset P2} {x : P2} {d c : ℝ}
    (hd : 0 < d) (hc_lt : c < d ^ 2 / 2) (hdeg : 4 ≤ N.card)
    (hmem_norm : ∀ p ∈ N, ‖p - x‖ = d)
    (hpair_inner : ∀ p ∈ N, ∀ q ∈ N,
      d ^ 2 / 2 ≤ inner ℝ (p - x) (q - x) ∨ inner ℝ (p - x) (q - x) = c)
    {u₀ v₀ : P2} (hu₀ : u₀ ∈ N) (hv₀ : v₀ ∈ N) (huv₀_ne : u₀ ≠ v₀)
    (huv₀_min : ∀ p ∈ N.offDiag, inner ℝ (u₀ - x) (v₀ - x) ≤ inner ℝ (p.1 - x) (p.2 - x)) :
    -(d ^ 2 / 2) ≤ inner ℝ (u₀ - x) (v₀ - x) := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  · by_contra hlt
    push Not at hlt
    have hmin_eq_c : inner ℝ (u₀ - x) (v₀ - x) = c := by
      rcases hpair_inner u₀ hu₀ v₀ hv₀ with h1 | h1
      · linarith
      · exact h1
    have hc_neg : c < -(d ^ 2 / 2) := by linarith
    have hc_gt : -(d ^ 2) < c := by
      have hlag := lagrange (u₀ - x) (v₀ - x)
      rw [hmem_norm u₀ hu₀, hmem_norm v₀ hv₀, hmin_eq_c] at hlag
      by_contra hle
      have hce : c = -(d ^ 2) := by nlinarith only [hlag, hle, hd2]
      have hdet0 : det2 (u₀ - x) (v₀ - x) = 0 := by nlinarith only [hlag, hce, hd2]
      rcases parallel_circle_eq_or_neg (hmem_norm u₀ hu₀) (hmem_norm v₀ hv₀) hdet0 with hpar | hpar
      · exact huv₀_ne (sub_left_inj.mp hpar)
      · obtain ⟨w, hw⟩ := Finset.nonempty_of_ne_empty (show ((N.erase u₀).erase v₀) ≠ ∅ by
          intro hem
          have := congrArg Finset.card hem
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv₀_ne.symm, hv₀⟩),
            Finset.card_erase_of_mem hu₀] at this
          simp at this; omega)
        have hwN : w ∈ N := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
        have hwu : w ≠ u₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
        have hwv : w ≠ v₀ := Finset.ne_of_mem_erase hw
        have hneg : inner ℝ (w - x) (v₀ - x) = -inner ℝ (w - x) (u₀ - x) := by
          rw [hpar, inner_neg_right]
        have h1 := inner_lt_norm_sq hd (hmem_norm w hwN) (hmem_norm u₀ hu₀) (fun h => hwu (sub_left_inj.mp h))
        have h2 := inner_lt_norm_sq hd (hmem_norm w hwN) (hmem_norm v₀ hv₀) (fun h => hwv (sub_left_inj.mp h))
        rcases hpair_inner w hwN u₀ hu₀ with ha | ha <;>
          rcases hpair_inner w hwN v₀ hv₀ with hb | hb <;> linarith
    have hdet_ne : det2 (u₀ - x) (v₀ - x) ≠ 0 := by
      have hlag := lagrange (u₀ - x) (v₀ - x)
      rw [hmem_norm u₀ hu₀, hmem_norm v₀ hv₀, hmin_eq_c] at hlag
      intro h0; rw [h0] at hlag; nlinarith
    set u' : P2 := x + ((2 * c / d ^ 2) • (v₀ - x) - (u₀ - x))
    set v' : P2 := x + ((2 * c / d ^ 2) • (u₀ - x) - (v₀ - x))
    have hchar : ∀ w ∈ N, w = u₀ ∨ w = v₀ ∨ w = u' ∨ w = v' := by
      intro w hw
      by_cases hwu : w = u₀
      · exact Or.inl hwu
      by_cases hwv : w = v₀
      · exact Or.inr (Or.inl hwv)
      set a := det2 (w - x) (v₀ - x) / det2 (u₀ - x) (v₀ - x)
      set b := det2 (u₀ - x) (w - x) / det2 (u₀ - x) (v₀ - x)
      have hw_eq : w - x = a • (u₀ - x) + b • (v₀ - x) := cramer_2d hdet_ne (w - x)
      have hnorm_w : (a ^ 2 + b ^ 2) * d ^ 2 + 2 * a * b * c = d ^ 2 := by
        have := congrArg (fun p : P2 => ‖p‖ ^ 2) hw_eq
        rw [hmem_norm w hw, norm_lincomb_sq_2d, hmem_norm u₀ hu₀, hmem_norm v₀ hv₀, hmin_eq_c] at this
        linarith
      have hiu : inner ℝ (w - x) (u₀ - x) = a * d ^ 2 + b * c := by
        rw [hw_eq, inner_lincomb_left_2d, real_inner_self_eq_norm_sq, hmem_norm u₀ hu₀,
          real_inner_comm, hmin_eq_c]
      have hiv : inner ℝ (w - x) (v₀ - x) = a * c + b * d ^ 2 := by
        rw [hw_eq, inner_lincomb_left_2d, real_inner_self_eq_norm_sq, hmem_norm v₀ hv₀, hmin_eq_c]
      rcases hpair_inner w hw u₀ hu₀ with ha_ge | ha_c <;>
        rcases hpair_inner w hw v₀ hv₀ with hb_ge | hb_c
      · have h1 : d ^ 2 ≤ (a + b) * (d ^ 2 + c) := by linarith
        have h2 : (a + b) ^ 2 * (d ^ 2 + c) ≤ 2 * d ^ 2 := by
          have hsq' : (a + b) ^ 2 * (d ^ 2 + c) + (a - b) ^ 2 * (d ^ 2 - c) = 2 * d ^ 2 := by
            linarith [hnorm_w, show (a + b) ^ 2 * (d ^ 2 + c) + (a - b) ^ 2 * (d ^ 2 - c) =
              2 * ((a ^ 2 + b ^ 2) * d ^ 2 + 2 * a * b * c) by ring]
          have hnn : 0 ≤ (a - b) ^ 2 * (d ^ 2 - c) := mul_nonneg (sq_nonneg _) (by linarith)
          linarith
        have h3 : (d ^ 2) ^ 2 ≤ ((a + b) * (d ^ 2 + c)) ^ 2 := by nlinarith only [h1, hd2]
        have h4 : ((a + b) * (d ^ 2 + c)) ^ 2 = ((a + b) ^ 2 * (d ^ 2 + c)) * (d ^ 2 + c) := by ring
        have h5 : ((a + b) ^ 2 * (d ^ 2 + c)) * (d ^ 2 + c) ≤ (2 * d ^ 2) * (d ^ 2 + c) :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
        nlinarith only [h3, h4, h5, hc_neg, hd2]
      · have hsol : (a - 1) * (a + 1) = 0 := by
          have hsub : b * d ^ 2 = c - a * c := by linarith
          have hmul : a ^ 2 * d ^ 4 + 2 * a * c * (b * d ^ 2) + (b * d ^ 2) ^ 2 = d ^ 4 := by
            linear_combination d ^ 2 * hnorm_w
          rw [hsub] at hmul
          have hfac : (a ^ 2 - 1) * (d ^ 4 - c ^ 2) = 0 := by linear_combination hmul
          have hne0 : d ^ 4 - c ^ 2 ≠ 0 := by nlinarith only [hc_gt, hc_neg, hd2]
          have ha2 : a ^ 2 - 1 = 0 := (mul_eq_zero.mp hfac).resolve_right hne0
          linarith
        rcases mul_eq_zero.mp hsol with ha1 | ha_neg1
        · have ha_eq : a = 1 := by linarith
          rw [ha_eq] at hiv
          have hb_eq : b = 0 := by nlinarith only [hiv, hb_c, hd2]
          exfalso; apply hwu; rw [ha_eq, hb_eq, one_smul, zero_smul, add_zero] at hw_eq
          exact sub_left_inj.mp hw_eq
        · have ha_eq : a = -1 := by linarith
          have hb_eq : b = 2 * c / d ^ 2 := by
            rw [ha_eq] at hiv
            have : b * d ^ 2 = 2 * c := by linarith
            field_simp [hd.ne']; linarith
          right; right; left
          have : w = x + (w - x) := by abel
          rw [this, hw_eq, ha_eq, hb_eq]; dsimp [u']; module
      · have hsol : (b - 1) * (b + 1) = 0 := by
          have hsub : a * d ^ 2 = c - b * c := by linarith
          have hmul : b ^ 2 * d ^ 4 + 2 * b * c * (a * d ^ 2) + (a * d ^ 2) ^ 2 = d ^ 4 := by
            linear_combination d ^ 2 * hnorm_w
          rw [hsub] at hmul
          have hfac : (b ^ 2 - 1) * (d ^ 4 - c ^ 2) = 0 := by linear_combination hmul
          have hne0 : d ^ 4 - c ^ 2 ≠ 0 := by nlinarith only [hc_gt, hc_neg, hd2]
          have hb2 : b ^ 2 - 1 = 0 := (mul_eq_zero.mp hfac).resolve_right hne0
          linarith
        rcases mul_eq_zero.mp hsol with hb1 | hb_neg1
        · have hb_eq : b = 1 := by linarith
          rw [hb_eq] at hiu
          have ha_eq : a = 0 := by nlinarith only [hiu, ha_c, hd2]
          exfalso; apply hwv; rw [ha_eq, hb_eq, zero_smul, one_smul, zero_add] at hw_eq
          exact sub_left_inj.mp hw_eq
        · have hb_eq : b = -1 := by linarith
          have ha_eq : a = 2 * c / d ^ 2 := by
            rw [hb_eq] at hiu
            have : a * d ^ 2 = 2 * c := by linarith
            field_simp [hd.ne']; linarith
          right; right; right
          have : w = x + (w - x) := by abel
          rw [this, hw_eq, ha_eq, hb_eq]; dsimp [v']; module
      · have hab : a = b := by
          have : (a - b) * (d ^ 2 - c) = 0 := by linarith [hiu, hiv, ha_c, hb_c]
          have hne0 : d ^ 2 - c ≠ 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hne0)
        rw [hab] at hiv hnorm_w
        have h1 : b * (d ^ 2 + c) = c := by linarith
        have h2 : 2 * b ^ 2 * (d ^ 2 + c) = d ^ 2 := by linarith
        have h3 : 2 * c ^ 2 = d ^ 2 * (d ^ 2 + c) := by
          have : 2 * (b * (d ^ 2 + c)) ^ 2 = (2 * b ^ 2 * (d ^ 2 + c)) * (d ^ 2 + c) := by ring
          rw [h1, h2] at this; linarith
        nlinarith only [h3, hc_neg, hc_gt, hd2]
    have hu'_mem : u' ∈ N := by
      by_contra hnot
      have : N ⊆ {u₀, v₀, v'} := by
        intro w hw; rcases hchar w hw with rfl | rfl | rfl | rfl <;> simp_all
      have := Finset.card_le_card this
      have hcard3 : ({u₀, v₀, v'} : Finset P2).card ≤ 3 := by
        calc ({u₀, v₀, v'} : Finset P2).card ≤ ({v₀, v'} : Finset P2).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({v'} : Finset P2).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp
      omega
    have hv'_mem : v' ∈ N := by
      by_contra hnot
      have : N ⊆ {u₀, v₀, u'} := by
        intro w hw; rcases hchar w hw with rfl | rfl | rfl | rfl <;> simp_all
      have := Finset.card_le_card this
      have hcard3 : ({u₀, v₀, u'} : Finset P2).card ≤ 3 := by
        calc ({u₀, v₀, u'} : Finset P2).card ≤ ({v₀, u'} : Finset P2).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({u'} : Finset P2).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp
      omega
    have hu'u : inner ℝ (u' - x) (u₀ - x) = 2 * c ^ 2 / d ^ 2 - d ^ 2 := by
      have : u' - x = (2 * c / d ^ 2) • (v₀ - x) + (-1 : ℝ) • (u₀ - x) := by dsimp [u']; module
      rw [this, inner_lincomb_left_2d, real_inner_self_eq_norm_sq, hmem_norm u₀ hu₀,
        real_inner_comm, hmin_eq_c]
      ring
    have hu'v' : inner ℝ (u' - x) (v' - x) = 4 * c ^ 3 / d ^ 4 - 3 * c := by
      have h1 : u' - x = (2 * c / d ^ 2) • (v₀ - x) + (-1 : ℝ) • (u₀ - x) := by dsimp [u']; module
      have h2 : v' - x = (2 * c / d ^ 2) • (u₀ - x) + (-1 : ℝ) • (v₀ - x) := by dsimp [v']; module
      rw [h1, h2, inner_lincomb_left_2d, inner_lincomb_right_2d, inner_lincomb_right_2d,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hmem_norm u₀ hu₀, hmem_norm v₀ hv₀,
        real_inner_comm (u₀ - x) (v₀ - x), hmin_eq_c]
      field_simp [hd.ne']; ring
    have hc2_ge : 3 * d ^ 4 / 4 ≤ c ^ 2 := by
      rcases hpair_inner u' hu'_mem u₀ hu₀ with hge | heq
      · rw [hu'u] at hge
        have : (2 * c ^ 2 / d ^ 2 - d ^ 2) * d ^ 2 ≥ (d ^ 2 / 2) * d ^ 2 := by
          nlinarith only [hge, hd2]
        have hsimp : (2 * c ^ 2 / d ^ 2 - d ^ 2) * d ^ 2 = 2 * c ^ 2 - d ^ 4 := by
          field_simp [hd.ne']
        linarith
      · rw [hu'u] at heq
        have hsimp : (2 * c ^ 2 / d ^ 2 - d ^ 2) * d ^ 2 = 2 * c ^ 2 - d ^ 4 := by
          field_simp [hd.ne']
        have : 2 * c ^ 2 - d ^ 4 = c * d ^ 2 := by
          have := congrArg (fun t => t * d ^ 2) heq; linarith
        nlinarith only [this, hc_neg, hd2]
    have hmid : c < inner ℝ (u' - x) (v' - x) ∧ inner ℝ (u' - x) (v' - x) ≤ 0 := by
      rw [hu'v']
      have hmul : (4 * c ^ 3 / d ^ 4 - 3 * c) * d ^ 4 = c * (4 * c ^ 2 - 3 * d ^ 4) := by
        field_simp [hd.ne']
      have hd4 : 0 < d ^ 4 := by positivity
      have hfac1 : 0 ≤ 4 * c ^ 2 - 3 * d ^ 4 := by linarith
      have hfac2 : 4 * c ^ 2 - 3 * d ^ 4 < d ^ 4 := by nlinarith only [hc_gt, hc_neg, hd2]
      constructor
      · nlinarith only [hmul, hfac2, hc_neg, hd4]
      · nlinarith only [hmul, hfac1, hc_neg, hd4]
    rcases hpair_inner u' hu'_mem v' hv'_mem with hge | heq <;> linarith

private lemma exists_arc_order {S : Finset P2} {d D : ℝ} (hd : 0 < d) (hD : d < D)
    (hS : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ d ∨ dist p q = D)
    {x : P2} (_hx : x ∈ S)
    (hdeg : 4 ≤ (S.filter (fun y => dist x y = d)).card) :
    let N := S.filter (fun y => dist x y = d)
    ∃ v : Fin N.card → P2,
      (∀ i, v i ∈ N) ∧
      Function.Injective v ∧
      (∀ i j l : Fin N.card, i < j → j < l →
        ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ v j - x = a • (v i - x) + b • (v l - x)) ∧
      (∀ i j : Fin N.card, i < j → ¬ (i.val = 0 ∧ j.val = N.card - 1) →
        dist (v i) (v j) ≤ d) := by
  intro N
  change 4 ≤ N.card at hdeg
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  set c : ℝ := d ^ 2 - D ^ 2 / 2
  have hc_lt : c < d ^ 2 / 2 := by dsimp [c]; nlinarith only [hd, hD]
  have hmem_dist : ∀ p ∈ N, dist p x = d := fun p hp => by
    rw [dist_comm]; exact (Finset.mem_filter.mp hp).2
  have hmem_norm : ∀ p ∈ N, ‖p - x‖ = d := fun p hp => by
    rw [← dist_eq_norm]; exact hmem_dist p hp
  have hpair_inner : ∀ p ∈ N, ∀ q ∈ N,
      d ^ 2 / 2 ≤ inner ℝ (p - x) (q - x) ∨ inner ℝ (p - x) (q - x) = c := by
    intro p hp q hq
    have hsq := dist_sq_circle (hmem_dist p hp) (hmem_dist q hq)
    rcases hS p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 with hle | heq
    · left
      have : dist p q ^ 2 ≤ d ^ 2 := by nlinarith only [hle, dist_nonneg (x := p) (y := q)]
      linarith
    · right
      rw [heq] at hsq; dsimp [c]; linarith
  have hoff_ne : N.offDiag.Nonempty := by
    have h1 : 1 < N.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  obtain ⟨⟨u₀, v₀⟩, huv₀_mem, huv₀_min⟩ :=
    Finset.exists_min_image N.offDiag (fun p => inner ℝ (p.1 - x) (p.2 - x)) hoff_ne
  have hu₀ : u₀ ∈ N := (Finset.mem_offDiag.mp huv₀_mem).1
  have hv₀ : v₀ ∈ N := (Finset.mem_offDiag.mp huv₀_mem).2.1
  have huv₀_ne : u₀ ≠ v₀ := (Finset.mem_offDiag.mp huv₀_mem).2.2
  have hmin_ge : -(d ^ 2 / 2) ≤ inner ℝ (u₀ - x) (v₀ - x) :=
    min_inner_ge_neg_half hd hc_lt hdeg hmem_norm hpair_inner hu₀ hv₀ huv₀_ne huv₀_min
  have hdet0_ne : det2 (u₀ - x) (v₀ - x) ≠ 0 := by
    have hlag := lagrange (u₀ - x) (v₀ - x)
    rw [hmem_norm u₀ hu₀, hmem_norm v₀ hv₀] at hlag
    have hlt := inner_lt_norm_sq hd (hmem_norm u₀ hu₀) (hmem_norm v₀ hv₀)
      (fun h => huv₀_ne (sub_left_inj.mp h))
    have hd2 : 0 < d ^ 2 := by positivity
    intro h0; rw [h0] at hlag; nlinarith only [hlag, hlt, hmin_ge, hd2]
  obtain ⟨u, v, huN, hvN, huv_ne, hdet_pos, huv_min⟩ :
      ∃ u v : P2, u ∈ N ∧ v ∈ N ∧ u ≠ v ∧ 0 < det2 (u - x) (v - x) ∧
        ∀ p ∈ N.offDiag, inner ℝ (u - x) (v - x) ≤ inner ℝ (p.1 - x) (p.2 - x) := by
    rcases lt_or_gt_of_ne hdet0_ne with hneg | hpos
    · refine ⟨v₀, u₀, hv₀, hu₀, huv₀_ne.symm, ?_, ?_⟩
      · rw [det2_anticomm]; linarith
      · intro p hp; rw [real_inner_comm]; exact huv₀_min p hp
    · exact ⟨u₀, v₀, hu₀, hv₀, huv₀_ne, hpos, huv₀_min⟩
  have hmin_ge' : -(d ^ 2 / 2) ≤ inner ℝ (u - x) (v - x) := by
    have := huv_min (u₀, v₀) huv₀_mem
    have := huv₀_min (u, v) (Finset.mem_offDiag.mpr ⟨huN, hvN, huv_ne⟩)
    linarith
  have hcone : ∀ w ∈ N, w ≠ u → w ≠ v →
      0 < det2 (w - x) (v - x) ∧ 0 < det2 (u - x) (w - x) := by
    intro w hw hwu hwv
    set a := det2 (w - x) (v - x) / det2 (u - x) (v - x)
    set b := det2 (u - x) (w - x) / det2 (u - x) (v - x)
    have hw_eq : w - x = a • (u - x) + b • (v - x) := cramer_2d hdet_pos.ne' (w - x)
    have ha_ne : a ≠ 0 := by
      intro ha0
      rw [ha0, zero_smul, zero_add] at hw_eq
      have hdet0 : det2 (w - x) (v - x) = 0 := by
        rw [hw_eq]; simp [det2]; ring
      rcases parallel_circle_eq_or_neg (hmem_norm w hw) (hmem_norm v hvN) hdet0 with hpar | hpar
      · exact hwv (sub_left_inj.mp hpar)
      · have hmin_w := huv_min (w, v) (Finset.mem_offDiag.mpr ⟨hw, hvN, hwv⟩)
        have hneg : inner ℝ (w - x) (v - x) = -(d ^ 2) := by
          rw [hpar, inner_neg_right, real_inner_self_eq_norm_sq, hmem_norm w hw]
        linarith
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_smul, add_zero] at hw_eq
      have hdet0 : det2 (w - x) (u - x) = 0 := by
        rw [hw_eq]; simp [det2]; ring
      rcases parallel_circle_eq_or_neg (hmem_norm w hw) (hmem_norm u huN) hdet0 with hpar | hpar
      · exact hwu (sub_left_inj.mp hpar)
      · have hmin_w := huv_min (w, u) (Finset.mem_offDiag.mpr ⟨hw, huN, hwu⟩)
        have hneg : inner ℝ (w - x) (u - x) = -(d ^ 2) := by
          rw [hpar, inner_neg_right, real_inner_self_eq_norm_sq, hmem_norm w hw]
        linarith
    have hnot_ab : ¬ (a < 0 ∧ 0 < b) := by
      rintro ⟨ha_neg, hb_pos⟩
      have hv_eq : v - x = ((-a) / b) • (u - x) + (1 / b) • (w - x) := by
        have : b • (v - x) = (-a) • (u - x) + (w - x) := by rw [hw_eq]; module
        have hb0 : b ≠ 0 := hb_pos.ne'
        calc v - x = (1 / b) • (b • (v - x)) := by rw [smul_smul]; field_simp [hb0]; simp
          _ = (1 / b) • ((-a) • (u - x) + (w - x)) := by rw [this]
          _ = ((-a) / b) • (u - x) + (1 / b) • (w - x) := by rw [smul_add, smul_smul]; ring_nf
      have hdet_uw : det2 (u - x) (w - x) ≠ 0 := by
        intro h0; apply hb_ne; dsimp [b]; rw [h0, zero_div]
      have hstr := (inner_strict_mono_arc hd (hmem_norm u huN) (hmem_norm w hw) (hmem_norm v hvN)
        hdet_uw (div_pos (neg_pos.mpr ha_neg) hb_pos) (div_pos one_pos hb_pos) hv_eq).2
      have hmin_w := huv_min (u, w) (Finset.mem_offDiag.mpr ⟨huN, hw, hwu.symm⟩)
      linarith
    have hnot_ba : ¬ (0 < a ∧ b < 0) := by
      rintro ⟨ha_pos, hb_neg⟩
      have hu_eq : u - x = (1 / a) • (w - x) + ((-b) / a) • (v - x) := by
        have : a • (u - x) = (w - x) + (-b) • (v - x) := by rw [hw_eq]; module
        have ha0 : a ≠ 0 := ha_pos.ne'
        calc u - x = (1 / a) • (a • (u - x)) := by rw [smul_smul]; field_simp [ha0]; simp
          _ = (1 / a) • ((w - x) + (-b) • (v - x)) := by rw [this]
          _ = (1 / a) • (w - x) + ((-b) / a) • (v - x) := by rw [smul_add, smul_smul]; ring_nf
      have hdet_wv : det2 (w - x) (v - x) ≠ 0 := by
        intro h0; apply ha_ne; dsimp [a]; rw [h0, zero_div]
      have hstr := (inner_strict_mono_arc hd (hmem_norm w hw) (hmem_norm v hvN) (hmem_norm u huN)
        hdet_wv (div_pos one_pos ha_pos) (div_pos (neg_pos.mpr hb_neg) ha_pos) hu_eq).1
      have hmin_w := huv_min (w, v) (Finset.mem_offDiag.mpr ⟨hw, hvN, hwv⟩)
      linarith
    have hnot_neg : ¬ (a < 0 ∧ b < 0) := by
      rintro ⟨ha_neg, hb_neg⟩
      set s := inner ℝ (u - x) (v - x)
      have hd2 : 0 < d ^ 2 := by positivity
      have hnorm_w : (a ^ 2 + b ^ 2) * d ^ 2 + 2 * a * b * s = d ^ 2 := by
        have := congrArg (fun p : P2 => ‖p‖ ^ 2) hw_eq
        rw [hmem_norm w hw, norm_lincomb_sq_2d, hmem_norm u huN, hmem_norm v hvN] at this
        linarith
      have hiu : inner ℝ (w - x) (u - x) = a * d ^ 2 + b * s := by
        rw [hw_eq, inner_lincomb_left_2d, real_inner_self_eq_norm_sq, hmem_norm u huN,
          real_inner_comm]
      have hiv : inner ℝ (w - x) (v - x) = a * s + b * d ^ 2 := by
        rw [hw_eq, inner_lincomb_left_2d, real_inner_self_eq_norm_sq, hmem_norm v hvN]
      have hmin1 := huv_min (w, u) (Finset.mem_offDiag.mpr ⟨hw, huN, hwu⟩)
      have hmin2 := huv_min (w, v) (Finset.mem_offDiag.mpr ⟨hw, hvN, hwv⟩)
      have hsum_ge : 2 * s ≤ (a + b) * (d ^ 2 + s) := by linarith
      have hsum_sq : (a + b) ^ 2 * (d ^ 2 + s) + (a - b) ^ 2 * (d ^ 2 - s) = 2 * d ^ 2 := by linarith
      have hs_lt : s < d ^ 2 := inner_lt_norm_sq hd (hmem_norm u huN) (hmem_norm v hvN)
        (fun h => huv_ne (sub_left_inj.mp h))
      have hd2_le : d ^ 2 ≤ (a + b) * s := by
        have h1 : (-a) * s ≤ (-a) * (a * d ^ 2 + b * s) := by nlinarith only [hmin1, hiu, ha_neg]
        have h2 : (-b) * s ≤ (-b) * (a * s + b * d ^ 2) := by nlinarith only [hmin2, hiv, hb_neg]
        linarith [h1, h2, hnorm_w]
      have hs_neg : s < 0 := by nlinarith only [hd2_le, ha_neg, hb_neg, hd2]
      have hs_eq : s = -(d ^ 2 / 2) := by
        have h1 : (a + b) * s * (d ^ 2 + s) ≤ 2 * s ^ 2 := by nlinarith only [hsum_ge, hs_neg]
        have h2 : d ^ 2 * (d ^ 2 + s) ≤ (a + b) * s * (d ^ 2 + s) := by
          nlinarith only [hd2_le, hmin_ge', hd2]
        have hprod : (d ^ 2 - s) * (d ^ 2 + 2 * s) ≤ 0 := by nlinarith only [h1, h2]
        nlinarith only [hprod, hs_lt, hmin_ge', hd2]
      have hab_eq : a = -1 ∧ b = -1 := by
        rw [hs_eq] at hd2_le hsum_sq
        have hab_le : a + b ≤ -2 := by nlinarith only [hd2_le, hd2]
        have hsq4 : (a + b) ^ 2 + 3 * (a - b) ^ 2 = 4 := by nlinarith only [hsum_sq, hd2]
        have hge4 : 4 ≤ (a + b) ^ 2 := by nlinarith only [hab_le]
        have hsq0 : (a - b) ^ 2 = 0 := by nlinarith only [hge4, hsq4, sq_nonneg (a - b)]
        have hab' : a = b := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq0)
        rw [hab'] at hab_le hsq4
        have hb1 : b = -1 := by nlinarith only [hab_le, hsq4]
        exact ⟨hab'.trans hb1, hb1⟩
      have htri : (u - x) + (v - x) + (w - x) = 0 := by
        rw [hw_eq, hab_eq.1, hab_eq.2]; module
      have hc_eq : c = -(d ^ 2 / 2) := by
        rcases hpair_inner u huN v hvN with h1 | h1
        · change d ^ 2 / 2 ≤ s at h1; linarith
        · change s = c at h1; linarith
      have h4 : ∃ w' ∈ N, w' ≠ u ∧ w' ≠ v ∧ w' ≠ w := by
        have hsub3 : ({u, v, w} : Finset P2).card ≤ 3 := by
          calc ({u, v, w} : Finset P2).card ≤ ({v, w} : Finset P2).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({w} : Finset P2).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ = 3 := by simp
        have hne_sdiff : (N \ {u, v, w}).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hem
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)
          omega
        obtain ⟨w', hw'⟩ := hne_sdiff
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
        exact ⟨w', hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2⟩
      obtain ⟨w', hw'N, hw'u, hw'v, hw'w⟩ := h4
      have hzero : inner ℝ (w' - x) (u - x) + inner ℝ (w' - x) (v - x) + inner ℝ (w' - x) (w - x) = 0 := by
        have := congrArg (fun p : P2 => inner ℝ (w' - x) p) htri
        simpa [inner_add_right] using this
      have hlt1 := inner_lt_norm_sq hd (hmem_norm w' hw'N) (hmem_norm u huN)
        (fun h => hw'u (sub_left_inj.mp h))
      have hlt2 := inner_lt_norm_sq hd (hmem_norm w' hw'N) (hmem_norm v hvN)
        (fun h => hw'v (sub_left_inj.mp h))
      have hlt3 := inner_lt_norm_sq hd (hmem_norm w' hw'N) (hmem_norm w hw)
        (fun h => hw'w (sub_left_inj.mp h))
      rcases hpair_inner w' hw'N u huN with h1 | h1 <;>
        rcases hpair_inner w' hw'N v hvN with h2 | h2 <;>
        rcases hpair_inner w' hw'N w hw with h3 | h3 <;> linarith
    have ha_pos : 0 < a := by
      rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
      · rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
        · exact False.elim (hnot_neg ⟨ha_neg, hb_neg⟩)
        · exact False.elim (hnot_ab ⟨ha_neg, hb_pos⟩)
      · exact ha_pos
    have hb_pos : 0 < b := by
      rcases lt_or_gt_of_ne hb_ne with hb_neg | hb_pos
      · exact False.elim (hnot_ba ⟨ha_pos, hb_neg⟩)
      · exact hb_pos
    constructor
    · have : det2 (w - x) (v - x) = a * det2 (u - x) (v - x) := by
        dsimp [a]; field_simp [hdet_pos.ne']
      rw [this]; exact mul_pos ha_pos hdet_pos
    · have : det2 (u - x) (w - x) = b * det2 (u - x) (v - x) := by
        dsimp [b]; field_simp [hdet_pos.ne']
      rw [this]; exact mul_pos hb_pos hdet_pos
  have hkey_inj : ∀ w₁ ∈ N, ∀ w₂ ∈ N,
      inner ℝ (u - x) (w₁ - x) = inner ℝ (u - x) (w₂ - x) → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ heq
    by_contra hne
    have hdet1 : 0 ≤ det2 (u - x) (w₁ - x) := by
      by_cases h1 : w₁ = u
      · rw [h1]; exact le_of_eq (by simp [det2]; ring)
      · by_cases h2 : w₁ = v
        · rw [h2]; exact hdet_pos.le
        · exact (hcone w₁ hw₁ h1 h2).2.le
    have hdet2 : 0 ≤ det2 (u - x) (w₂ - x) := by
      by_cases h1 : w₂ = u
      · rw [h1]; exact le_of_eq (by simp [det2]; ring)
      · by_cases h2 : w₂ = v
        · rw [h2]; exact hdet_pos.le
        · exact (hcone w₂ hw₂ h1 h2).2.le
    have hlag1 := lagrange (u - x) (w₁ - x)
    have hlag2 := lagrange (u - x) (w₂ - x)
    rw [hmem_norm u huN, hmem_norm w₁ hw₁] at hlag1
    rw [hmem_norm u huN, hmem_norm w₂ hw₂] at hlag2
    have hdet_eq : det2 (u - x) (w₁ - x) = det2 (u - x) (w₂ - x) := by
      rw [heq] at hlag1; nlinarith only [hlag1, hlag2, hdet1, hdet2]
    have hdiff_in : inner ℝ (u - x) (w₁ - w₂) = 0 := by
      have : w₁ - w₂ = (w₁ - x) - (w₂ - x) := by abel
      rw [this, inner_sub_right]; linarith
    have hdiff_det : det2 (u - x) (w₁ - w₂) = 0 := by
      have : w₁ - w₂ = (w₁ - x) - (w₂ - x) := by abel
      rw [this, show (w₁ - x) - (w₂ - x) = (1 : ℝ) • (w₁ - x) + (-1 : ℝ) • (w₂ - x) by module,
        det2_lincomb_right]; linarith
    have hlagd := lagrange (u - x) (w₁ - w₂)
    rw [hdiff_det, hdiff_in, hmem_norm u huN] at hlagd
    have h0 : ‖w₁ - w₂‖ ^ 2 = 0 := by nlinarith only [hlagd, hd2]
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))
  let key : P2 → ℝ := fun w => -inner ℝ (u - x) (w - x)
  let K : Finset ℝ := N.image key
  have hK_card : K.card = N.card :=
    Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ h => by
      dsimp [key] at h; exact hkey_inj w₁ hw₁ w₂ hw₂ (by linarith)
  let g : Fin N.card ↪o ℝ := K.orderEmbOfFin hK_card
  have hg_mem : ∀ i : Fin N.card, ∃ w ∈ N, key w = g i := fun i =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem K hK_card i)
  let f : Fin N.card → P2 := fun i => Classical.choose (hg_mem i)
  have hf_mem : ∀ i, f i ∈ N := fun i => (Classical.choose_spec (hg_mem i)).1
  have hf_key : ∀ i, key (f i) = g i := fun i => (Classical.choose_spec (hg_mem i)).2
  have hf_inj : Function.Injective f := by
    intro i j hij
    have : g i = g j := by rw [← hf_key i, ← hf_key j, hij]
    exact g.injective this
  have hf_surj : ∀ w ∈ N, ∃ j : Fin N.card, f j = w := by
    have himg : Finset.univ.image f = N := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact hf_mem i
      · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    intro w hw
    rw [← himg] at hw
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw
    exact ⟨j, hj⟩
  have hf_mono : ∀ i j : Fin N.card, i < j →
      inner ℝ (u - x) (f j - x) < inner ℝ (u - x) (f i - x) := by
    intro i j hij
    have hlt : g i < g j := g.strictMono hij
    rw [← hf_key i, ← hf_key j] at hlt
    dsimp [key] at hlt; linarith
  have hf0 : f ⟨0, by omega⟩ = u := by
    by_contra hne
    obtain ⟨j, hj⟩ := hf_surj u huN
    have hj0 : (⟨0, by omega⟩ : Fin N.card) < j := by
      by_contra hle; apply hne
      have : j = ⟨0, by omega⟩ := Fin.ext (by
        have h := not_lt.mp hle; change j.val ≤ 0 at h; change j.val = 0; omega)
      rw [← this, hj]
    have hlt := hf_mono ⟨0, by omega⟩ j hj0
    rw [hj, real_inner_self_eq_norm_sq, hmem_norm u huN] at hlt
    have hlt2 := inner_lt_norm_sq hd (hmem_norm u huN) (hmem_norm _ (hf_mem ⟨0, by omega⟩))
      (fun h => hne (sub_left_inj.mp h).symm)
    linarith
  have hflast : f ⟨N.card - 1, by omega⟩ = v := by
    by_contra hne
    obtain ⟨j, hj⟩ := hf_surj v hvN
    have hjlast : j < ⟨N.card - 1, by omega⟩ := by
      by_contra hle; apply hne
      have : j = ⟨N.card - 1, by omega⟩ := Fin.ext (by
        have h := not_lt.mp hle; change N.card - 1 ≤ j.val at h; change j.val = N.card - 1
        have := j.isLt; omega)
      rw [← this, hj]
    have hlt := hf_mono j ⟨N.card - 1, by omega⟩ hjlast
    rw [hj] at hlt
    have hmin_f := huv_min (u, f ⟨N.card - 1, by omega⟩)
      (Finset.mem_offDiag.mpr ⟨huN, hf_mem _, by
        intro heq
        have h2 := congrArg Fin.val (hf_inj (hf0.trans heq))
        change 0 = N.card - 1 at h2; omega⟩)
    linarith
  have hf_det : ∀ i j : Fin N.card, i < j → 0 < det2 (f i - x) (f j - x) := by
    intro i j hij
    by_cases hi0 : i.val = 0
    · have hfi : f i = u := by rw [← hf0]; congr; ext; exact hi0
      rw [hfi]
      by_cases hjlast : j.val = N.card - 1
      · have hfj : f j = v := by rw [← hflast]; congr; ext; exact hjlast
        rw [hfj]; exact hdet_pos
      · exact (hcone (f j) (hf_mem j) (by intro h; rw [← hfi] at h; exact hij.ne (hf_inj h).symm)
          (by intro h; rw [← hflast] at h; exact hjlast (congrArg Fin.val (hf_inj h)))).2
    · by_cases hjlast : j.val = N.card - 1
      · have hfj : f j = v := by rw [← hflast]; congr; ext; exact hjlast
        rw [hfj]
        exact (hcone (f i) (hf_mem i) (by intro h; rw [← hf0] at h; exact hi0 (congrArg Fin.val (hf_inj h)))
          (by intro h; rw [← hfj] at h; exact hij.ne (hf_inj h))).1
      · have hci := hcone (f i) (hf_mem i)
          (by intro h; rw [← hf0] at h; exact hi0 (congrArg Fin.val (hf_inj h)))
          (by intro h; rw [← hflast] at h; exact hij.ne (by
            have : i.val = N.card - 1 := congrArg Fin.val (hf_inj h); omega))
        have hcj := hcone (f j) (hf_mem j)
          (by intro h; rw [← hf0] at h; exact hij.ne (by
            have : j.val = 0 := congrArg Fin.val (hf_inj h); omega))
          (by intro h; rw [← hflast] at h; exact hjlast (congrArg Fin.val (hf_inj h)))
        set ai := det2 (f i - x) (v - x) / det2 (u - x) (v - x)
        set bi := det2 (u - x) (f i - x) / det2 (u - x) (v - x)
        set aj := det2 (f j - x) (v - x) / det2 (u - x) (v - x)
        set bj := det2 (u - x) (f j - x) / det2 (u - x) (v - x)
        have hfi_eq : f i - x = ai • (u - x) + bi • (v - x) := cramer_2d hdet_pos.ne' (f i - x)
        have hfj_eq : f j - x = aj • (u - x) + bj • (v - x) := cramer_2d hdet_pos.ne' (f j - x)
        have hdet_ij : det2 (f i - x) (f j - x) = (ai * bj - bi * aj) * det2 (u - x) (v - x) := by
          rw [hfi_eq, hfj_eq, det2_lincomb_left, det2_lincomb_right, det2_lincomb_right]
          have h0u : det2 (u - x) (u - x) = 0 := by simp only [det2]; ring
          have h0v : det2 (v - x) (v - x) = 0 := by simp only [det2]; ring
          rw [h0u, h0v, det2_anticomm (v - x) (u - x)]; ring
        have hlt_in := hf_mono i j hij
        by_contra hle
        push Not at hle
        have hcross : ai * bj - bi * aj ≤ 0 := by nlinarith only [hdet_ij, hdet_pos, hle]
        have hai_pos : 0 < ai := div_pos hci.1 hdet_pos
        have hbi_pos : 0 < bi := div_pos hci.2 hdet_pos
        have haj_pos : 0 < aj := div_pos hcj.1 hdet_pos
        have hbj_pos : 0 < bj := div_pos hcj.2 hdet_pos
        by_cases heq0 : bi * aj - ai * bj = 0
        · have hdet0 : det2 (f i - x) (f j - x) = 0 := by
            rw [hdet_ij, show ai * bj - bi * aj = 0 by linarith, zero_mul]
          rcases parallel_circle_eq_or_neg (hmem_norm _ (hf_mem i)) (hmem_norm _ (hf_mem j)) hdet0 with hpar | hpar
          · exact hij.ne (hf_inj (sub_left_inj.mp hpar))
          · have hmin_ij := huv_min (f i, f j) (Finset.mem_offDiag.mpr ⟨hf_mem i, hf_mem j, fun h => hij.ne (hf_inj h)⟩)
            have hneg : inner ℝ (f i - x) (f j - x) = -(d ^ 2) := by
              rw [hpar, inner_neg_right, real_inner_self_eq_norm_sq, hmem_norm _ (hf_mem i)]
            linarith
        · have hcomb2 : f j - x = ((bi * aj - ai * bj) / bi) • (u - x) + (bj / bi) • (f i - x) := by
            rw [hfi_eq, hfj_eq]; ext k
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hbi_pos.ne']; ring
          have hpos1 : 0 < (bi * aj - ai * bj) / bi :=
            div_pos (lt_of_le_of_ne (by linarith) (Ne.symm heq0)) hbi_pos
          have hstr := (inner_strict_mono_arc hd (hmem_norm u huN) (hmem_norm _ (hf_mem i))
            (hmem_norm _ (hf_mem j)) hci.2.ne' hpos1 (div_pos hbj_pos hbi_pos) hcomb2).2
          linarith
  refine ⟨f, hf_mem, hf_inj, ?_, ?_⟩
  · intro i j l hij hjl
    have hdet_il := hf_det i l (lt_trans hij hjl)
    have hdet_ij := hf_det i j hij
    have hdet_jl := hf_det j l hjl
    refine ⟨det2 (f j - x) (f l - x) / det2 (f i - x) (f l - x),
      det2 (f i - x) (f j - x) / det2 (f i - x) (f l - x),
      div_pos hdet_jl hdet_il, div_pos hdet_ij hdet_il, cramer_2d hdet_il.ne' (f j - x)⟩
  · intro i j hij hnot_end
    suffices hin : d ^ 2 / 2 ≤ inner ℝ (f i - x) (f j - x) by
      have hsq := dist_sq_circle (hmem_dist _ (hf_mem i)) (hmem_dist _ (hf_mem j))
      nlinarith only [hsq, hin, dist_nonneg (x := f i) (y := f j), hd]
    rcases hpair_inner (f i) (hf_mem i) (f j) (hf_mem j) with hge | heq
    · exact hge
    · exfalso
      have hc_lt : c < d ^ 2 / 2 := by dsimp [c]; nlinarith only [hd, hD]
      have hge_min : inner ℝ (u - x) (v - x) ≥ c := by
        rcases hpair_inner u huN v hvN with h1 | h1 <;> linarith
      have hgt : inner ℝ (u - x) (v - x) < inner ℝ (f i - x) (f j - x) := by
        by_cases hi0 : i.val = 0
        · have hfi : f i = u := by rw [← hf0]; congr; ext; exact hi0
          have hj_lt : j < ⟨N.card - 1, by omega⟩ := by
            simp only [Fin.lt_def]; have := j.isLt; omega
          have h1 := hf_mono j ⟨N.card - 1, by omega⟩ hj_lt
          rw [hflast] at h1; rw [hfi]; exact h1
        · have h0_lt : ⟨0, by omega⟩ < i := by simp only [Fin.lt_def]; omega
          have hdet_0j := hf_det ⟨0, by omega⟩ j (lt_trans h0_lt hij)
          have hdet_0i := hf_det ⟨0, by omega⟩ i h0_lt
          have hdet_ij := hf_det i j hij
          have hcomb := cramer_2d hdet_0j.ne' (f i - x)
          have hstr1 := (inner_strict_mono_arc hd (hmem_norm _ (hf_mem ⟨0, by omega⟩))
            (hmem_norm _ (hf_mem j)) (hmem_norm _ (hf_mem i)) hdet_0j.ne'
            (div_pos hdet_ij hdet_0j) (div_pos hdet_0i hdet_0j) hcomb).1
          rw [hf0] at hstr1
          have h2 : inner ℝ (u - x) (v - x) ≤ inner ℝ (u - x) (f j - x) :=
            huv_min (u, f j) (Finset.mem_offDiag.mpr ⟨huN, hf_mem j, by
              intro h; rw [← hf0] at h; exact (lt_trans h0_lt hij).ne (hf_inj h)⟩)
          linarith
      linarith

/-! ### Part 3: Degree bounds for interior neighbors -/

private lemma interior_deg_le_two {S : Finset P2} {d D : ℝ} (hd : 0 < d) (hD : d < D)
    (hS : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ d ∨ dist p q = D)
    {x v₁ v₂ v₃ v₄ : P2}
    (hx : x ∈ S) (hv₁ : v₁ ∈ S) (_hv₂ : v₂ ∈ S) (hv₃ : v₃ ∈ S) (hv₄ : v₄ ∈ S)
    (hx1 : dist v₁ x = d) (hx2 : dist v₂ x = d) (hx3 : dist v₃ x = d) (hx4 : dist v₄ x = d)
    (h12_ne : v₁ ≠ v₂) (h12_le : dist v₁ v₂ ≤ d)
    (h13_ne : v₁ ≠ v₃) (h24_ne : v₂ ≠ v₄) (h24_le : dist v₂ v₄ ≤ d)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hcomb1 : v₂ - x = a₁ • (v₁ - x) + b₁ • (v₃ - x))
    (hcomb2 : v₃ - x = a₂ • (v₂ - x) + b₂ • (v₄ - x)) :
    (S.filter (fun z => dist v₂ z = d)).card ≤ 2 := by
  have hx1' : ‖v₁ - x‖ = d := by rwa [← dist_eq_norm]
  have hx2' : ‖v₂ - x‖ = d := by rwa [← dist_eq_norm]
  have hx3' : ‖v₃ - x‖ = d := by rwa [← dist_eq_norm]
  have hx4' : ‖v₄ - x‖ = d := by rwa [← dist_eq_norm]
  have hab1 : 1 < a₁ + b₁ := arc_sum_gt_one hd hx1' hx3' hx2' (fun h => h13_ne (sub_left_inj.mp h)) ha₁ hb₁ hcomb1
  have hab2 : 1 < a₂ + b₂ := arc_sum_gt_one hd hx2' hx4' hx3' (fun h => h24_ne (sub_left_inj.mp h)) ha₂ hb₂ hcomb2
  have hin24 : d ^ 2 / 2 ≤ inner ℝ (v₂ - x) (v₄ - x) := by
    have hsq := dist_sq_circle hx2 hx4
    have : dist v₂ v₄ ^ 2 ≤ d ^ 2 := by nlinarith only [h24_le, dist_nonneg (x := v₂) (y := v₄)]
    linarith
  have hb2_lt : b₂ < 1 := (arc_coeff_lt_one hd hx2' hx4' hx3' hin24 ha₂ hb₂ hcomb2).2
  have hother_D : ∀ z ∈ S, dist v₂ z = d → z ≠ x → dist z v₁ = D := by
    intro z hz hzv2 hzx
    have hzv2' : dist z v₂ = d := by rw [dist_comm]; exact hzv2
    have hzx_pos : 0 < dist z x ^ 2 := sq_pos_of_pos (dist_pos.mpr hzx)
    have hzv3_le : dist z v₃ ≤ d := by
      rcases hS z hz v₃ hv₃ with hle | heq
      · exact hle
      · exfalso
        have hident := arc_between_dist_eq hx2 hx3 hx4 (z := z) hcomb2
        rw [hzv2', heq] at hident
        have hzv4_le : dist z v₄ ≤ D := by
          rcases hS z hz v₄ hv₄ with h1 | h1 <;> linarith
        have hzv4_sq : dist z v₄ ^ 2 ≤ D ^ 2 := by nlinarith only [hzv4_le, dist_nonneg (x := z) (y := v₄)]
        have hDsq : 0 < D ^ 2 - d ^ 2 := by nlinarith only [hd, hD]
        have hpos1 : 0 < (a₂ + b₂ - 1) * dist z x ^ 2 := mul_pos (by linarith) hzx_pos
        have hle2 : b₂ * (dist z v₄ ^ 2 - d ^ 2) ≤ b₂ * (D ^ 2 - d ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hb₂.le
        have hlt3 : b₂ * (D ^ 2 - d ^ 2) < D ^ 2 - d ^ 2 := by nlinarith only [hb2_lt, hDsq]
        linarith
    have hident1 := arc_between_dist_eq hx1 hx2 hx3 (z := z) hcomb1
    rw [hzv2'] at hident1
    have hzv3_sq : dist z v₃ ^ 2 ≤ d ^ 2 := by nlinarith only [hzv3_le, dist_nonneg (x := z) (y := v₃)]
    have hpos1 : 0 < (a₁ + b₁ - 1) * dist z x ^ 2 := mul_pos (by linarith) hzx_pos
    have hle3 : b₁ * (dist z v₃ ^ 2 - d ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb₁.le (by linarith)
    have hzv1_gt : d ^ 2 < dist z v₁ ^ 2 := by nlinarith only [hident1, hpos1, hle3, ha₁]
    rcases hS z hz v₁ hv₁ with hle | heq
    · nlinarith only [hle, hzv1_gt, dist_nonneg (x := z) (y := v₁)]
    · exact heq
  set M := (S.filter (fun z => dist v₂ z = d)).erase x
  have hM_le : M.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ => ?_
    have hz1S : z₁ ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz₁)).1
    have hz2S : z₂ ∈ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz₂)).1
    have hz1d : dist z₁ v₂ = d := by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz₁)).2
    have hz2d : dist z₂ v₂ = d := by rw [dist_comm]; exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz₂)).2
    have hz1D : dist z₁ v₁ = D := hother_D z₁ hz1S (by rw [dist_comm]; exact hz1d) (Finset.ne_of_mem_erase hz₁)
    have hz2D : dist z₂ v₁ = D := hother_D z₂ hz2S (by rw [dist_comm]; exact hz2d) (Finset.ne_of_mem_erase hz₂)
    exact unique_inter_circle hd hD hx1 hx2 h12_ne h12_le hz1d hz1D hz2d hz2D
      (hS z₁ hz1S x hx) (hS z₂ hz2S x hx)
  have hx_mem : x ∈ S.filter (fun z => dist v₂ z = d) := Finset.mem_filter.mpr ⟨hx, hx2⟩
  have hcard_erase : M.card = (S.filter (fun z => dist v₂ z = d)).card - 1 :=
    Finset.card_erase_of_mem hx_mem
  omega

private lemma double_interior_deg_eq_one {S : Finset P2} {d D : ℝ} (hd : 0 < d) (hD : d < D)
    (hS : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ d ∨ dist p q = D)
    {x v₁ v₂ v₃ v₄ v₅ : P2}
    (hx : x ∈ S) (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S) (_hv₃ : v₃ ∈ S) (hv₄ : v₄ ∈ S) (hv₅ : v₅ ∈ S)
    (hx1 : dist v₁ x = d) (hx2 : dist v₂ x = d) (hx3 : dist v₃ x = d) (hx4 : dist v₄ x = d) (hx5 : dist v₅ x = d)
    (h24_ne : v₂ ≠ v₄) (h13_ne : v₁ ≠ v₃) (h13_le : dist v₁ v₃ ≤ d)
    (h35_ne : v₃ ≠ v₅) (h35_le : dist v₃ v₅ ≤ d)
    {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hcomb0 : v₃ - x = a₀ • (v₂ - x) + b₀ • (v₄ - x))
    (hcomb1 : v₂ - x = a₁ • (v₁ - x) + b₁ • (v₃ - x))
    (hcomb2 : v₄ - x = a₂ • (v₃ - x) + b₂ • (v₅ - x)) :
    (S.filter (fun z => dist v₃ z = d)).card = 1 := by
  have hx1' : ‖v₁ - x‖ = d := by rwa [← dist_eq_norm]
  have hx2' : ‖v₂ - x‖ = d := by rwa [← dist_eq_norm]
  have hx3' : ‖v₃ - x‖ = d := by rwa [← dist_eq_norm]
  have hx4' : ‖v₄ - x‖ = d := by rwa [← dist_eq_norm]
  have hx5' : ‖v₅ - x‖ = d := by rwa [← dist_eq_norm]
  have hab0 : 1 < a₀ + b₀ := arc_sum_gt_one hd hx2' hx4' hx3' (fun h => h24_ne (sub_left_inj.mp h)) ha₀ hb₀ hcomb0
  have hab1 : 1 < a₁ + b₁ := arc_sum_gt_one hd hx1' hx3' hx2' (fun h => h13_ne (sub_left_inj.mp h)) ha₁ hb₁ hcomb1
  have hab2 : 1 < a₂ + b₂ := arc_sum_gt_one hd hx3' hx5' hx4' (fun h => h35_ne (sub_left_inj.mp h)) ha₂ hb₂ hcomb2
  have hin13 : d ^ 2 / 2 ≤ inner ℝ (v₁ - x) (v₃ - x) := by
    have hsq := dist_sq_circle hx1 hx3
    have : dist v₁ v₃ ^ 2 ≤ d ^ 2 := by nlinarith only [h13_le, dist_nonneg (x := v₁) (y := v₃)]
    linarith
  have hin35 : d ^ 2 / 2 ≤ inner ℝ (v₃ - x) (v₅ - x) := by
    have hsq := dist_sq_circle hx3 hx5
    have : dist v₃ v₅ ^ 2 ≤ d ^ 2 := by nlinarith only [h35_le, dist_nonneg (x := v₃) (y := v₅)]
    linarith
  have ha1_lt : a₁ < 1 := (arc_coeff_lt_one hd hx1' hx3' hx2' hin13 ha₁ hb₁ hcomb1).1
  have hb2_lt : b₂ < 1 := (arc_coeff_lt_one hd hx3' hx5' hx4' hin35 ha₂ hb₂ hcomb2).2
  have hDsq : 0 < D ^ 2 - d ^ 2 := by nlinarith only [hd, hD]
  have hS_eq : S.filter (fun z => dist v₃ z = d) = {x} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hzS, hzv3⟩
      by_contra hzx
      have hzv3' : dist z v₃ = d := by rw [dist_comm]; exact hzv3
      have hzx_pos : 0 < dist z x ^ 2 := sq_pos_of_pos (dist_pos.mpr hzx)
      have hzv2_le : dist z v₂ ≤ d := by
        rcases hS z hzS v₂ hv₂ with hle | heq
        · exact hle
        · exfalso
          have hident := arc_between_dist_eq hx1 hx2 hx3 (z := z) hcomb1
          rw [hzv3', heq] at hident
          have hzv1_le : dist z v₁ ≤ D := by rcases hS z hzS v₁ hv₁ with h1 | h1 <;> linarith
          have hzv1_sq : dist z v₁ ^ 2 ≤ D ^ 2 := by nlinarith only [hzv1_le, dist_nonneg (x := z) (y := v₁)]
          have hpos1 : 0 < (a₁ + b₁ - 1) * dist z x ^ 2 := mul_pos (by linarith) hzx_pos
          have hle1 : a₁ * (dist z v₁ ^ 2 - d ^ 2) ≤ a₁ * (D ^ 2 - d ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) ha₁.le
          have hlt1 : a₁ * (D ^ 2 - d ^ 2) < D ^ 2 - d ^ 2 := by nlinarith only [ha1_lt, hDsq]
          linarith
      have hzv4_le : dist z v₄ ≤ d := by
        rcases hS z hzS v₄ hv₄ with hle | heq
        · exact hle
        · exfalso
          have hident := arc_between_dist_eq hx3 hx4 hx5 (z := z) hcomb2
          rw [hzv3', heq] at hident
          have hzv5_le : dist z v₅ ≤ D := by rcases hS z hzS v₅ hv₅ with h1 | h1 <;> linarith
          have hzv5_sq : dist z v₅ ^ 2 ≤ D ^ 2 := by nlinarith only [hzv5_le, dist_nonneg (x := z) (y := v₅)]
          have hpos2 : 0 < (a₂ + b₂ - 1) * dist z x ^ 2 := mul_pos (by linarith) hzx_pos
          have hle2 : b₂ * (dist z v₅ ^ 2 - d ^ 2) ≤ b₂ * (D ^ 2 - d ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hb₂.le
          have hlt2 : b₂ * (D ^ 2 - d ^ 2) < D ^ 2 - d ^ 2 := by nlinarith only [hb2_lt, hDsq]
          linarith
      have hident0 := arc_between_dist_eq hx2 hx3 hx4 (z := z) hcomb0
      rw [hzv3'] at hident0
      have hzv2_sq : dist z v₂ ^ 2 ≤ d ^ 2 := by nlinarith only [hzv2_le, dist_nonneg (x := z) (y := v₂)]
      have hzv4_sq : dist z v₄ ^ 2 ≤ d ^ 2 := by nlinarith only [hzv4_le, dist_nonneg (x := z) (y := v₄)]
      have hpos0 : 0 < (a₀ + b₀ - 1) * dist z x ^ 2 := mul_pos (by linarith) hzx_pos
      have hle2 : a₀ * (dist z v₂ ^ 2 - d ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha₀.le (by linarith)
      have hle4 : b₀ * (dist z v₄ ^ 2 - d ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb₀.le (by linarith)
      linarith
    · rintro rfl; exact ⟨hx, hx3⟩
  rw [hS_eq, Finset.card_singleton]

end Vesztergombi

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_erdos_132_R2_H1_R1.H1 := by
  intro S d hd hrank
  have hD_exists : ∃ D : ℝ, d < D ∧ ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ d ∨ dist p q = D := by
    set B := (S.offDiag.image (fun p => dist p.1 p.2)).filter (fun r => d < r)
    by_cases hB : B.Nonempty
    · obtain ⟨D, hD_mem⟩ := hB
      have hD_gt : d < D := (Finset.mem_filter.mp hD_mem).2
      refine ⟨D, hD_gt, fun p hp q hq => ?_⟩
      by_cases hpq : p = q
      · left; rw [hpq, dist_self]; exact hd.le
      · by_cases hle : dist p q ≤ d
        · left; exact hle
        · right
          have hmem : dist p q ∈ B := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩,
              lt_of_not_ge hle⟩
          exact Finset.card_le_one.mp hrank (dist p q) hmem D hD_mem
    · refine ⟨d + 1, by linarith, fun p hp q hq => ?_⟩
      left
      by_cases hpq : p = q
      · rw [hpq, dist_self]; exact hd.le
      · by_contra hgt
        push Not at hgt
        exact hB ⟨dist p q, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩, hgt⟩⟩
  obtain ⟨D, hD, hS⟩ := hD_exists
  let deg : Vesztergombi.P2 → ℕ := fun x => (S.filter (fun y => dist x y = d)).card
  have hsum_deg : 2 * OMA.S_erdos_132.pairMultiplicity S d ≤ ∑ x ∈ S, deg x := by
    unfold OMA.S_erdos_132.pairMultiplicity
    have hdiv : 2 * ((S.offDiag.filter (fun p => dist p.1 p.2 = d)).card / 2) ≤
        (S.offDiag.filter (fun p => dist p.1 p.2 = d)).card := Nat.mul_div_le _ 2
    have hcard : (S.offDiag.filter (fun p => dist p.1 p.2 = d)).card = ∑ x ∈ S, deg x := by
      have hfilt : S.offDiag.filter (fun p => dist p.1 p.2 = d) =
          (S ×ˢ S).filter (fun p => dist p.1 p.2 = d) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
        constructor
        · rintro ⟨⟨hx, hy, _⟩, hdist⟩; exact ⟨⟨hx, hy⟩, hdist⟩
        · rintro ⟨⟨hx, hy⟩, hdist⟩
          refine ⟨⟨hx, hy, ?_⟩, hdist⟩
          rintro rfl; rw [dist_self] at hdist; linarith
      rw [hfilt, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [deg]; rw [Finset.card_filter]
    omega
  suffices hcharge : ∑ x ∈ S, (deg x : ℤ) ≤ 3 * (S.card : ℤ) by
    have : (∑ x ∈ S, deg x : ℤ) ≤ 3 * (S.card : ℤ) := by simpa using hcharge
    have : ∑ x ∈ S, deg x ≤ 3 * S.card := by exact_mod_cast this
    omega
  let give : Vesztergombi.P2 → Vesztergombi.P2 → ℤ := fun y x =>
    if dist x y = d then (if deg y = 1 then 4 else if deg y = 2 then 1 else 0) else 0
  let S4 := S.filter (fun x => 4 ≤ deg x)
  let S12 := S.filter (fun y => deg y = 1 ∨ deg y = 2)
  have hgive_le : ∀ y ∈ S12, ∑ x ∈ S4, give y x ≤ 2 * (3 - (deg y : ℤ)) := by
    intro y hy
    have hsub : S4 ⊆ S := Finset.filter_subset _ _
    have hle1 : ∑ x ∈ S4, give y x ≤ ∑ x ∈ S, give y x := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => ?_
      dsimp [give]; split_ifs <;> norm_num
    have hsum_y : ∑ x ∈ S, give y x =
        (deg y : ℤ) * (if deg y = 1 then 4 else if deg y = 2 then 1 else 0) := by
      have hrew : ∀ x ∈ S, give y x =
          if dist y x = d then (if deg y = 1 then 4 else if deg y = 2 then 1 else 0) else 0 :=
        fun x _ => by dsimp [give]; rw [dist_comm]
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_y] at hle1
    rcases (Finset.mem_filter.mp hy).2 with h1 | h2
    · rw [h1] at hle1 ⊢; norm_num at hle1 ⊢; linarith
    · rw [h2] at hle1 ⊢; norm_num at hle1 ⊢; linarith
  have hrecv_ge : ∀ x ∈ S4, 2 * ((deg x : ℤ) - 3) ≤ ∑ y ∈ S12, give y x := by
    intro x hx4
    have hxS : x ∈ S := (Finset.mem_filter.mp hx4).1
    have hdeg4 : 4 ≤ deg x := (Finset.mem_filter.mp hx4).2
    obtain ⟨v, hv_mem, hv_inj, hv_comb, hv_le⟩ := Vesztergombi.exists_arc_order hd hD hS hxS hdeg4
    let k := (S.filter (fun y => dist x y = d)).card
    have hk_eq : k = deg x := rfl
    have hk4 : 4 ≤ k := hdeg4
    have hvS : ∀ i : Fin k, v i ∈ S := fun i => (Finset.mem_filter.mp (hv_mem i)).1
    have hvdist : ∀ i : Fin k, dist (v i) x = d := fun i => by
      rw [dist_comm]; exact (Finset.mem_filter.mp (hv_mem i)).2
    have hdeg_v1 : deg (v ⟨1, by omega⟩) ≤ 2 := by
      obtain ⟨a1, b1, ha1, hb1, hc1⟩ := hv_comb ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by simp) (by simp)
      obtain ⟨a2, b2, ha2, hb2, hc2⟩ := hv_comb ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
        (by simp) (by simp)
      exact Vesztergombi.interior_deg_le_two hd hD hS hxS (hvS ⟨0, by omega⟩) (hvS ⟨1, by omega⟩)
        (hvS ⟨2, by omega⟩) (hvS ⟨3, by omega⟩)
        (hvdist ⟨0, by omega⟩) (hvdist ⟨1, by omega⟩) (hvdist ⟨2, by omega⟩) (hvdist ⟨3, by omega⟩)
        (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
        (hv_le ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp; omega))
        (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
        (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
        (hv_le ⟨1, by omega⟩ ⟨3, by omega⟩ (by simp) (by simp))
        ha1 hb1 ha2 hb2 hc1 hc2
    have hdeg_vk2 : deg (v ⟨k - 2, by omega⟩) ≤ 2 := by
      obtain ⟨a1, b1, ha1, hb1, hc1⟩ := hv_comb ⟨k - 3, by omega⟩ ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩
        (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
      obtain ⟨a2, b2, ha2, hb2, hc2⟩ := hv_comb ⟨k - 4, by omega⟩ ⟨k - 3, by omega⟩ ⟨k - 2, by omega⟩
        (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
      have hc1' : v ⟨k - 2, by omega⟩ - x = b1 • (v ⟨k - 1, by omega⟩ - x) + a1 • (v ⟨k - 3, by omega⟩ - x) := by
        rw [hc1]; abel
      have hc2' : v ⟨k - 3, by omega⟩ - x = b2 • (v ⟨k - 2, by omega⟩ - x) + a2 • (v ⟨k - 4, by omega⟩ - x) := by
        rw [hc2]; abel
      exact Vesztergombi.interior_deg_le_two hd hD hS hxS (hvS ⟨k - 1, by omega⟩)
        (hvS ⟨k - 2, by omega⟩) (hvS ⟨k - 3, by omega⟩) (hvS ⟨k - 4, by omega⟩)
        (hvdist ⟨k - 1, by omega⟩) (hvdist ⟨k - 2, by omega⟩) (hvdist ⟨k - 3, by omega⟩) (hvdist ⟨k - 4, by omega⟩)
        (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
        (by rw [dist_comm]; exact hv_le ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (by simp [Fin.lt_def]; omega) (by simp; omega))
        (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
        (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
        (by rw [dist_comm]; exact hv_le ⟨k - 4, by omega⟩ ⟨k - 2, by omega⟩ (by simp [Fin.lt_def]; omega) (by simp; omega))
        hb1 ha1 hb2 ha2 hc1' hc2'
    have hdeg_mid : ∀ i : Fin k, 2 ≤ i.val → i.val ≤ k - 3 → deg (v i) = 1 := by
      intro i hi1 hi2
      obtain ⟨a0, b0, ha0, hb0, hc0⟩ := hv_comb ⟨i.val - 1, by omega⟩ i ⟨i.val + 1, by omega⟩
        (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def])
      obtain ⟨a1, b1, ha1, hb1, hc1⟩ := hv_comb ⟨i.val - 2, by omega⟩ ⟨i.val - 1, by omega⟩ i
        (by simp [Fin.lt_def]; omega) (by simp [Fin.lt_def]; omega)
      obtain ⟨a2, b2, ha2, hb2, hc2⟩ := hv_comb i ⟨i.val + 1, by omega⟩ ⟨i.val + 2, by omega⟩
        (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
      exact Vesztergombi.double_interior_deg_eq_one hd hD hS hxS
        (hvS ⟨i.val - 2, by omega⟩) (hvS ⟨i.val - 1, by omega⟩) (hvS i)
        (hvS ⟨i.val + 1, by omega⟩) (hvS ⟨i.val + 2, by omega⟩)
        (hvdist ⟨i.val - 2, by omega⟩) (hvdist ⟨i.val - 1, by omega⟩) (hvdist i)
        (hvdist ⟨i.val + 1, by omega⟩) (hvdist ⟨i.val + 2, by omega⟩)
        (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
        (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
        (hv_le ⟨i.val - 2, by omega⟩ i (by simp [Fin.lt_def]; omega) (by simp; omega))
        (fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega)
        (hv_le i ⟨i.val + 2, by omega⟩ (by simp [Fin.lt_def]) (by simp; omega))
        ha0 hb0 ha1 hb1 ha2 hb2 hc0 hc1 hc2
    let I : Finset (Fin k) := Finset.univ.filter (fun i => 1 ≤ i.val ∧ i.val ≤ k - 2)
    have hv_in_S12 : ∀ i ∈ I, v i ∈ S12 := by
      intro i hi
      have hbounds := (Finset.mem_filter.mp hi).2
      have hdeg_pos : 1 ≤ deg (v i) :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hvdist i⟩⟩
      have hdeg_le : deg (v i) ≤ 2 := by
        by_cases h1 : i.val = 1
        · have : i = ⟨1, by omega⟩ := Fin.ext h1; rw [this]; exact hdeg_v1
        · by_cases h2 : i.val = k - 2
          · have : i = ⟨k - 2, by omega⟩ := Fin.ext h2; rw [this]; exact hdeg_vk2
          · rw [hdeg_mid i (by omega) (by omega)]; omega
      exact Finset.mem_filter.mpr ⟨hvS i, by omega⟩
    have hsub : I.image v ⊆ S12 := by
      intro y hy; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy; exact hv_in_S12 i hi
    have hsum_ge : ∑ y ∈ I.image v, give y x ≤ ∑ y ∈ S12, give y x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => by dsimp [give]; split_ifs <;> norm_num
    rw [Finset.sum_image (fun a _ b _ h => hv_inj h)] at hsum_ge
    let Imid : Finset (Fin k) := Finset.univ.filter (fun i => 2 ≤ i.val ∧ i.val ≤ k - 3)
    have hI_card : I.card = k - 2 := by
      have : I.image Fin.val = Finset.Icc 1 (k - 2) := by
        ext m; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
        constructor
        · rintro ⟨i, h, rfl⟩; exact h
        · intro h; exact ⟨⟨m, by omega⟩, h, rfl⟩
      rw [← Finset.card_image_of_injective I Fin.val_injective, this, Nat.card_Icc]; omega
    have hImid_card : Imid.card = k - 4 := by
      have : Imid.image Fin.val = Finset.Icc 2 (k - 3) := by
        ext m; simp only [Imid, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
        constructor
        · rintro ⟨i, h, rfl⟩; exact h
        · intro h; exact ⟨⟨m, by omega⟩, h, rfl⟩
      rw [← Finset.card_image_of_injective Imid Fin.val_injective, this, Nat.card_Icc]; omega
    have hsum_I : 4 * ((k : ℤ) - 4) + 2 ≤ ∑ i ∈ I, give (v i) x := by
      have hterm : ∀ i ∈ I, (if i ∈ Imid then (4 : ℤ) else 1) ≤ give (v i) x := by
        intro i hi
        have hdist_x : dist x (v i) = d := by rw [dist_comm]; exact hvdist i
        dsimp [give]
        rw [if_pos hdist_x]
        by_cases hm : i ∈ Imid
        · rw [if_pos hm]
          have hbounds := (Finset.mem_filter.mp hm).2
          rw [hdeg_mid i hbounds.1 hbounds.2]; norm_num
        · rw [if_neg hm]
          have hmem12 := (Finset.mem_filter.mp (hv_in_S12 i hi)).2
          rcases hmem12 with h1 | h2
          · simp [h1]
          · simp [h2]
      have hle_t := Finset.sum_le_sum hterm
      have hImid_sub : Imid ⊆ I := by
        intro i hi; simp only [Imid, I, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
      have hsplit : ∑ i ∈ I, (if i ∈ Imid then (4 : ℤ) else 1) =
          3 * (Imid.card : ℤ) + (I.card : ℤ) := by
        have h1 : ∀ i ∈ I, (if i ∈ Imid then (4 : ℤ) else 1) = (if i ∈ Imid then 3 else 0) + 1 := by
          intro i _; split_ifs <;> norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.sum_filter, show I.filter (· ∈ Imid) = Imid from Finset.filter_mem_eq_inter.trans
            (Finset.inter_eq_right.mpr hImid_sub), Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsplit, hImid_card, hI_card] at hle_t
      have h4k : (4 : ℤ) ≤ k := by exact_mod_cast hk4
      have hsub4 : ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 := by omega
      have hsub2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      rw [hsub4, hsub2] at hle_t
      linarith
    linarith
  have h1 : ∑ x ∈ S4, 2 * ((deg x : ℤ) - 3) ≤ ∑ x ∈ S4, ∑ y ∈ S12, give y x :=
    Finset.sum_le_sum hrecv_ge
  have h2 : ∑ y ∈ S12, ∑ x ∈ S4, give y x ≤ ∑ y ∈ S12, 2 * (3 - (deg y : ℤ)) :=
    Finset.sum_le_sum hgive_le
  rw [Finset.sum_comm] at h1
  have h3 : ∑ y ∈ S12, 2 * (3 - (deg y : ℤ)) ≤ ∑ y ∈ S \ S4, 2 * (3 - (deg y : ℤ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro y hy
      simp only [S12, S4, Finset.mem_filter, Finset.mem_sdiff] at hy ⊢
      exact ⟨hy.1, fun h => by omega⟩
    · intro y hy _
      simp only [S4, Finset.mem_sdiff, Finset.mem_filter] at hy
      have hy_not4 : ¬ 4 ≤ deg y := fun h => hy.2 ⟨hy.1, h⟩
      have : deg y ≤ 3 := by omega
      have : (deg y : ℤ) ≤ 3 := by exact_mod_cast this
      linarith
  have h4 : ∑ x ∈ S4, 2 * ((deg x : ℤ) - 3) ≤ ∑ y ∈ S \ S4, 2 * (3 - (deg y : ℤ)) :=
    le_trans h1 (le_trans h2 h3)
  have hnonneg : 0 ≤ ∑ x ∈ S, 2 * (3 - (deg x : ℤ)) := by
    have hsplit2 : ∑ x ∈ S, 2 * (3 - (deg x : ℤ)) =
        ∑ x ∈ S4, 2 * (3 - (deg x : ℤ)) + ∑ x ∈ S \ S4, 2 * (3 - (deg x : ℤ)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hneg : ∑ x ∈ S4, 2 * (3 - (deg x : ℤ)) = -(∑ x ∈ S4, 2 * ((deg x : ℤ) - 3)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith
  have hexp : ∑ x ∈ S, 2 * (3 - (deg x : ℤ)) = 6 * (S.card : ℤ) - 2 * ∑ x ∈ S, (deg x : ℤ) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith
