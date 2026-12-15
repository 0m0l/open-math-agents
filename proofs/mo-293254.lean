import OMAStatements.S_mo_293254
import Mathlib.Tactic

open OMA.S_mo_293254 Real

namespace OMA.P_mo_293254

lemma unit_norm (τ θ φ : ℝ) :
    let p := eulerMap τ θ φ
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 1 := by
  dsimp [eulerMap]
  linear_combination cos (θ / 2) ^ 2 * cos_sq_add_sin_sq ((τ + φ) / 2) +
    sin (θ / 2) ^ 2 * cos_sq_add_sin_sq ((τ - φ) / 2) + cos_sq_add_sin_sq (θ / 2)

lemma circle_speed (a da b db : ℝ) :
    (da * cos b + a * (-sin b * db)) ^ 2 +
      (da * sin b + a * (cos b * db)) ^ 2 = da ^ 2 + a ^ 2 * db ^ 2 := by
  linear_combination (da ^ 2 + a ^ 2 * db ^ 2) * cos_sq_add_sin_sq b

lemma scaled_length {lam τ h c L : ℝ}
    (hn : h ^ 2 + lam ^ 2 * c ^ 2 = 4)
    (he : (h ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 = 4 * π ^ 2)
    (hp : 2 * π + (1 - lam ^ 2) * c * L = τ) :
    (π ^ 2 - L ^ 2) * (4 * (lam ^ 2 - 1)) = lam ^ 2 * (2 * π - τ) ^ 2 := by
  have energy : 4 * L ^ 2 + lam ^ 2 * (lam ^ 2 - 1) * (c * L) ^ 2 = 4 * π ^ 2 := by
    linear_combination he - L ^ 2 * hn
  have phase : (lam ^ 2 - 1) * (c * L) = 2 * π - τ := by
    linear_combination -hp
  have phase_sq := congrArg (fun x : ℝ => x ^ 2) phase
  linear_combination -(lam ^ 2 - 1) * energy + lam ^ 2 * phase_sq

lemma stretch_exists {lam τ : ℝ} (hd : 0 < lam ^ 2 - 1) (ht : τ ≤ 2 * π)
    (hcut : 2 * π / lam ^ 2 ≤ τ) :
    ∃ h c L : ℝ, 0 < L ∧ h ^ 2 + lam ^ 2 * c ^ 2 = 4 ∧
      (h ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 = 4 * π ^ 2 ∧
      2 * π + (1 - lam ^ 2) * c * L = τ := by
  let x := (2 * π - τ) / (lam ^ 2 - 1)
  have hx : x * (lam ^ 2 - 1) = 2 * π - τ := div_mul_cancel₀ _ hd.ne'
  have hn : 0 ≤ lam ^ 2 * x := mul_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr ht) hd.le)
  have hb : lam ^ 2 * x ≤ 2 * π := by
    apply (mul_le_mul_iff_of_pos_right hd).mp
    have hc := (div_le_iff₀ (by linarith : 0 < lam ^ 2)).mp hcut
    linear_combination lam ^ 2 * hx + hc
  have hs := (sq_le_sq₀ hn (by positivity : 0 ≤ 2 * π)).2 hb
  let y := √(4 * π ^ 2 - lam ^ 4 * x ^ 2)
  have hy : y ^ 2 = 4 * π ^ 2 - lam ^ 4 * x ^ 2 := sq_sqrt (by linear_combination hs)
  let z := √((y ^ 2 + lam ^ 2 * x ^ 2) / 4)
  have hz0 : 0 < (y ^ 2 + lam ^ 2 * x ^ 2) / 4 := by
    by_contra! hz
    have hy0 : y = 0 := by nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg lam) (sq_nonneg x)]
    have hx0 : lam ^ 2 * x ^ 2 = 0 := by
      nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg lam) (sq_nonneg x)]
    have hp0 := sq_pos_of_pos pi_pos
    rw [hy0] at hy
    nlinarith only [hy, hp0, show lam ^ 4 * x ^ 2 = 0 by
      linear_combination lam ^ 2 * hx0]
  have hz := sqrt_pos_of_pos hz0
  have hz2 : z ^ 2 = (y ^ 2 + lam ^ 2 * x ^ 2) / 4 := sq_sqrt hz0.le
  have hc : (x / z) * z = x := div_mul_cancel₀ _ hz.ne'
  have hh : (y / z) * z = y := div_mul_cancel₀ _ hz.ne'
  refine ⟨y / z, x / z, z, hz, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hz.ne')
    calc
      _ = ((y / z) * z) ^ 2 + lam ^ 2 * ((x / z) * z) ^ 2 := by ring
      _ = _ := by rw [hh, hc, hz2]; ring
  · calc
      _ = ((y / z) * z) ^ 2 + lam ^ 4 * ((x / z) * z) ^ 2 := by ring
      _ = _ := by rw [hh, hc, hy]; ring
  · rw [mul_assoc, hc]
    linear_combination -hx

end OMA.P_mo_293254

open OMA.P_mo_293254

theorem OMA.solution : type_of% @OMA.S_mo_293254.main := by
  refine ⟨⟨unit_norm, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro τ θ φ t dτ dθ dφ ht hθ hφ
    have ha := hθ.div_const 2
    have hb := (ht.add hφ).div_const 2
    have hc := (ht.sub hφ).div_const 2
    dsimp only [eulerMap]
    refine ⟨_, _, _, _, ha.cos.mul hb.cos, ha.cos.mul hb.sin,
      ha.sin.mul hc.cos, ha.sin.mul hc.sin, ?_⟩
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show ∀ a b c d : ℝ, a + b + c + d = (a + b) + (c + d) by intros; ring,
      circle_speed, circle_speed]
    have hd : cos (θ t) = cos (θ t / 2) ^ 2 - sin (θ t / 2) ^ 2 := by
      simpa only [show 2 * (θ t / 2) = θ t by ring] using cos_two_mul' (θ t / 2)
    unfold bergerQuad
    linear_combination (dθ ^ 2 + dτ ^ 2 + dφ ^ 2) / 4 * cos_sq_add_sin_sq (θ t / 2) -
      dφ ^ 2 / 4 * cos_sq_add_sin_sq (θ t) - dτ * dφ / 2 * hd
  · intro τ₁ θ₁ φ₁ τ₂ θ₂ φ₂
    let p := eulerMap τ₁ θ₁ φ₁
    let q := eulerMap τ₂ θ₂ φ₂
    let ip := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2
    change _ ∧ -1 ≤ ip ∧ ip ≤ 1 ∧ cos (arccos ip) = ip
    have hp := unit_norm τ₁ θ₁ φ₁
    have hq := unit_norm τ₂ θ₂ φ₂
    have hlo : -1 ≤ ip := by
      dsimp only [ip]
      nlinarith only [hp, hq, sq_nonneg (p.1 + q.1), sq_nonneg (p.2.1 + q.2.1),
        sq_nonneg (p.2.2.1 + q.2.2.1), sq_nonneg (p.2.2.2 + q.2.2.2)]
    have hhi : ip ≤ 1 := by
      dsimp only [ip]
      nlinarith only [hp, hq, sq_nonneg (p.1 - q.1), sq_nonneg (p.2.1 - q.2.1),
        sq_nonneg (p.2.2.1 - q.2.2.1), sq_nonneg (p.2.2.2 - q.2.2.2)]
    refine ⟨?_, hlo, hhi, cos_arccos hlo hhi⟩
    dsimp [ip, p, q, eulerMap]
    rw [show ((τ₂ - τ₁) + (φ₂ - φ₁)) / 2 = (τ₂ + φ₂) / 2 - (τ₁ + φ₁) / 2 by ring,
      show ((τ₂ - τ₁) - (φ₂ - φ₁)) / 2 = (τ₂ - φ₂) / 2 - (τ₁ - φ₁) / 2 by ring,
      cos_sub, cos_sub]
    ring
  · intro lam θ dτ dθ dφ hl
    have ha := sq_nonneg (dτ + cos θ * dφ)
    have hb : 0 ≤ dθ ^ 2 + sin θ ^ 2 * dφ ^ 2 := by positivity
    unfold bergerQuad
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases le_total lam 1 with h | h
      · rw [min_eq_right h]
        have hs := (sq_le_sq₀ hl.le zero_le_one).2 h
        nlinarith only [mul_nonneg (show 0 ≤ 1 - lam ^ 2 by simpa using sub_nonneg.mpr hs) hb]
      · rw [min_eq_left h]
        have hs := (sq_le_sq₀ zero_le_one hl.le).2 h
        nlinarith only [mul_nonneg (show 0 ≤ lam ^ 2 - 1 by simpa using sub_nonneg.mpr hs) ha]
    · rcases le_total lam 1 with h | h
      · rw [max_eq_left h]
        have hs := (sq_le_sq₀ hl.le zero_le_one).2 h
        nlinarith only [mul_nonneg (show 0 ≤ 1 - lam ^ 2 by simpa using sub_nonneg.mpr hs) ha]
      · rw [max_eq_right h]
        have hs := (sq_le_sq₀ zero_le_one hl.le).2 h
        nlinarith only [mul_nonneg (show 0 ≤ lam ^ 2 - 1 by simpa using sub_nonneg.mpr hs) hb]
    · linarith only [mul_nonneg (sq_nonneg lam) ha]
    · constructor
      · intro h
        have hz : lam ^ 2 * (dτ + cos θ * dφ) ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hl.ne'))
      · rintro h
        simp [h]
  · intro lam τ h c L hl hlt _ ht hL hn he hp
    have hd : 0 < 1 - lam ^ 2 := by
      simpa using sub_pos.mpr ((sq_lt_sq₀ hl.le zero_le_one).2 hlt)
    have hs := scaled_length hn he hp
    have hab : L ^ 2 = π ^ 2 + lam ^ 2 / (4 * (1 - lam ^ 2)) * (2 * π - τ) ^ 2 := by
      rw [div_mul_eq_mul_div]
      have hq : L ^ 2 - π ^ 2 = lam ^ 2 * (2 * π - τ) ^ 2 / (4 * (1 - lam ^ 2)) := by
        apply (eq_div_iff (by positivity : 4 * (1 - lam ^ 2) ≠ 0)).2
        linear_combination hs
      linarith only [hq]
    have hπ : π ≤ L := by
      apply (sq_le_sq₀ pi_pos.le hL.le).1
      rw [hab]
      exact le_add_of_nonneg_right (by positivity)
    refine ⟨by rw [← hab, sqrt_sq hL.le], ?_⟩
    have hτ := mul_le_mul_of_nonneg_left ht hl.le
    nlinarith only [hτ, hπ, mul_pos (sub_pos.mpr hlt) pi_pos]
  · intro lam τ hl ht
    have hd : 0 < lam ^ 2 - 1 := by
      simpa using sub_pos.mpr ((sq_lt_sq₀ zero_le_one (by linarith : 0 ≤ lam)).2 hl)
    refine ⟨?_, stretch_exists hd ht⟩
    rintro ⟨h, c, L, hL, _, he, hp⟩
    have hb : lam ^ 2 * (c * L) ≤ 2 * π := by
      by_contra! hgt
      have hs := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * π)
        ((by positivity : 0 < 2 * π).trans hgt).le).2 hgt
      nlinarith only [hs, he, sq_nonneg (h * L)]
    apply (div_le_iff₀ (by linarith : 0 < lam ^ 2)).2
    linear_combination (lam ^ 2 - 1) * hb + lam ^ 2 * hp
  · intro lam τ h c L hl ht hL hn he hp
    have hl0 : 0 < lam := by linarith
    have hd : 0 < lam ^ 2 - 1 := by
      simpa using sub_pos.mpr ((sq_lt_sq₀ zero_le_one hl0.le).2 hl)
    have hs := scaled_length hn he hp
    have hab : L ^ 2 = π ^ 2 - lam ^ 2 / (4 * (lam ^ 2 - 1)) * (2 * π - τ) ^ 2 := by
      rw [div_mul_eq_mul_div]
      have hq := (eq_div_iff (by positivity : 4 * (lam ^ 2 - 1) ≠ 0)).2 hs
      linarith only [hq]
    have gap : (lam * τ / 2) ^ 2 - L ^ 2 =
        (lam ^ 2 * τ - 2 * π) ^ 2 / (4 * (lam ^ 2 - 1)) := by
      apply (eq_div_iff (by positivity : 4 * (lam ^ 2 - 1) ≠ 0)).2
      linear_combination hs
    have ht0 := (by positivity : 0 < 2 * π / lam ^ 2).le.trans ht
    have hv : 0 ≤ lam * τ / 2 := by positivity
    refine ⟨by rw [← hab, sqrt_sq hL.le], gap, (sq_le_sq₀ hL.le hv).1 ?_, ?_⟩
    · exact sub_nonneg.mp (gap ▸ (by positivity : 0 ≤ (lam ^ 2 * τ - 2 * π) ^ 2 /
        (4 * (lam ^ 2 - 1))))
    · intro hcut
      have hpos : 0 < lam ^ 2 * τ - 2 * π := by
        exact sub_pos.mpr (by simpa only [mul_comm τ] using
          (div_lt_iff₀ (by positivity : 0 < lam ^ 2)).mp hcut)
      apply (sq_lt_sq₀ hL.le hv).1
      apply sub_pos.mp
      rw [gap]
      positivity
