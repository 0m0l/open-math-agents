import OMAReductions.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1

/-!
# Proof of `DiophantineTuple.noIntegralDiophantineFiveTuple.R1.H2.R1.H2`

We rule out any integral Diophantine 5-tuple `{a, b, c, d, e}` satisfying the non-Euler
bounded-irregular hypotheses `a + b + 2 * r < c`, `b + c + 2 * t ≤ d`, and
`d < a + b + c + 2 * a * b * c + 2 * r * s * t` by comparing the two smaller regular twins
`a₀` of `(b, c, d)` and `b₀` of `(a, c, d)` over `ℤ`.
-/

namespace OMA.P_DiophantineTuple_R1_H2_R1_H2

open DiophantineTuple

private theorem extract_sqrt_pos {x y : ℕ} (h : IsSquare (x * y + 1)) :
    ∃ r : ℕ, 0 < r ∧ x * y + 1 = r ^ 2 := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_, by rw [sq]; exact hr⟩
  by_contra h0
  have hr0 : r = 0 := by omega
  rw [hr0, mul_zero] at hr
  omega

private lemma sym_poly {u v w p q m k : ℤ}
    (hp : u * v + 1 = p ^ 2) (hq : u * w + 1 = q ^ 2) (hm : v * w + 1 = m ^ 2) :
    (u + v + w + 2 * u * v * w - k) ^ 2 - (2 * p * q * m) ^ 2 =
      k ^ 2 + u ^ 2 + v ^ 2 + w ^ 2 -
        2 * (k * u + k * v + k * w + u * v + u * w + v * w) - 4 * k * u * v * w - 4 := by
  linear_combination 4 * p ^ 2 * q ^ 2 * hm + 4 * p ^ 2 * (v * w + 1) * hq +
    4 * (u * w + 1) * (v * w + 1) * hp

private lemma twin_props {u v w p q m : ℤ}
    (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (hp_pos : 0 < p) (hq_pos : 0 < q) (hm_pos : 0 < m)
    (hp : u * v + 1 = p ^ 2) (hq : u * w + 1 = q ^ 2) (hm : v * w + 1 = m ^ 2)
    (hw_lo : u + v + 2 * p ≤ w) :
    let u₀ := u + v + w + 2 * u * v * w - 2 * p * q * m
    let p₀ := p * q - u * m
    let q₀ := p * m - v * q
    0 ≤ u₀ ∧ 0 < p₀ ∧ 0 < q₀ ∧
      p₀ ^ 2 = u₀ * u + 1 ∧ q₀ ^ 2 = u₀ * v + 1 ∧
      w = u₀ + u + v + 2 * u₀ * u * v + 2 * p₀ * q₀ * p := by
  dsimp only
  have hv : 0 < v := by omega
  have hw : 0 < w := by omega
  have hu₀_sq : (u + v + w + 2 * u * v * w) ^ 2 - (2 * p * q * m) ^ 2 =
      (w - u - v) ^ 2 - 4 * p ^ 2 := by
    have h0 := sym_poly hp hq hm (k := 0)
    linear_combination h0 - 4 * hp
  have hu₀_nonneg : 0 ≤ u + v + w + 2 * u * v * w - 2 * p * q * m := by
    have h1 : 0 ≤ (w - u - v) ^ 2 - 4 * p ^ 2 := by nlinarith only [hp_pos, hw_lo]
    have h2 : 0 < u + v + w + 2 * u * v * w + 2 * p * q * m := by positivity
    nlinarith only [hu₀_sq, h1, h2]
  have hp₀_pos : 0 < p * q - u * m := by
    have h1 : (p * q) ^ 2 - (u * m) ^ 2 = u * v + u * w + 1 - u ^ 2 := by
      linear_combination -p ^ 2 * hq - (u * w + 1) * hp + u ^ 2 * hm
    have h2 : 0 < p * q + u * m := by positivity
    nlinarith only [h1, h2, hu, huv, hvw]
  have hq₀_pos : 0 < p * m - v * q := by
    have h1 : (p * m) ^ 2 - (v * q) ^ 2 = u * v + v * w + 1 - v ^ 2 := by
      linear_combination -p ^ 2 * hm - (v * w + 1) * hp + v ^ 2 * hq
    have h2 : 0 < p * m + v * q := by positivity
    nlinarith only [h1, h2, hu, hv, hvw]
  refine ⟨hu₀_nonneg, hp₀_pos, hq₀_pos, ?_, ?_, ?_⟩
  · linear_combination -p ^ 2 * hq - (u * w + 1) * hp - u ^ 2 * hm
  · linear_combination -p ^ 2 * hm - (v * w + 1) * hp - v ^ 2 * hq
  · linear_combination 2 * (p * q * m - 2 * u * v * w - u - v) * hp -
      2 * v * p ^ 2 * hq - 2 * u * p ^ 2 * hm

private lemma compare_step {p₁ q₁ p₂ q₂ c r₁ s₁ t₁ r₂ s₂ t₂ : ℤ}
    (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁) (hp₂ : 0 ≤ p₂) (hq₂ : 0 ≤ q₂)
    (hc : p₁ + q₁ + 2 ≤ c)
    (hr₁_pos : 0 < r₁) (hs₁_pos : 0 < s₁) (ht₁_pos : 0 < t₁)
    (hr₂_pos : 0 < r₂) (hs₂_pos : 0 < s₂) (ht₂_pos : 0 < t₂)
    (hr₁ : r₁ ^ 2 = p₁ * q₁ + 1) (hs₁ : s₁ ^ 2 = p₁ * c + 1) (ht₁ : t₁ ^ 2 = q₁ * c + 1)
    (hr₂ : r₂ ^ 2 = p₂ * q₂ + 1) (hs₂ : s₂ ^ 2 = p₂ * c + 1) (ht₂ : t₂ ^ 2 = q₂ * c + 1)
    (hlt : p₁ * q₁ + 1 ≤ p₂ * q₂) :
    p₁ + q₁ + 2 * p₁ * q₁ * c + 2 * r₁ * s₁ * t₁ <
      p₂ + q₂ + 2 * p₂ * q₂ * c + 2 * r₂ * s₂ * t₂ := by
  set u : ℤ := p₁ * q₁ with hu_def
  have hu : 0 ≤ u := mul_nonneg hp₁ hq₁
  have hc_pos : 2 ≤ c := by omega
  have h1_sq : (r₁ * s₁ * t₁) ^ 2 < ((u + 1) * c) ^ 2 := by
    have hdiff : ((u + 1) * c) ^ 2 - (r₁ * s₁ * t₁) ^ 2 =
        (u + 1) * (c ^ 2 - (p₁ + q₁) * c - 1) := by
      calc ((u + 1) * c) ^ 2 - (r₁ * s₁ * t₁) ^ 2
          = (u + 1) ^ 2 * c ^ 2 - r₁ ^ 2 * s₁ ^ 2 * t₁ ^ 2 := by ring
        _ = (u + 1) ^ 2 * c ^ 2 - (u + 1) * (p₁ * c + 1) * (q₁ * c + 1) := by
            rw [hr₁, hs₁, ht₁]
        _ = (u + 1) * (c ^ 2 - (p₁ + q₁) * c - 1) := by rw [hu_def]; ring
    have hfac : 0 < c ^ 2 - (p₁ + q₁) * c - 1 := by nlinarith only [hc, hc_pos]
    nlinarith only [hdiff, hfac, hu]
  have h1 : r₁ * s₁ * t₁ < (u + 1) * c := by
    have hsum : 0 < (u + 1) * c + r₁ * s₁ * t₁ := by positivity
    nlinarith only [h1_sq, hsum]
  have h2_sq : ((u + 1) * c) ^ 2 < (r₂ * s₂ * t₂) ^ 2 := by
    have hprod : (r₂ * s₂ * t₂) ^ 2 = (p₂ * q₂ + 1) * (p₂ * c + 1) * (q₂ * c + 1) := by
      calc (r₂ * s₂ * t₂) ^ 2 = r₂ ^ 2 * s₂ ^ 2 * t₂ ^ 2 := by ring
        _ = (p₂ * q₂ + 1) * (p₂ * c + 1) * (q₂ * c + 1) := by rw [hr₂, hs₂, ht₂]
    have hmid : (u + 1) * c ^ 2 ≤ (p₂ * c + 1) * (q₂ * c + 1) := by
      have hexp : (p₂ * c + 1) * (q₂ * c + 1) = p₂ * q₂ * c ^ 2 + (p₂ + q₂) * c + 1 := by ring
      have hsq : 0 ≤ c ^ 2 := sq_nonneg c
      nlinarith only [hexp, hlt, hu_def, hsq, hp₂, hq₂, hc_pos]
    have hstep : (u + 2) * ((u + 1) * c ^ 2) ≤ (r₂ * s₂ * t₂) ^ 2 := by
      rw [hprod]
      have hge1 : u + 2 ≤ p₂ * q₂ + 1 := by omega
      have hnn : 0 ≤ (u + 1) * c ^ 2 := by positivity
      calc (u + 2) * ((u + 1) * c ^ 2)
          ≤ (p₂ * q₂ + 1) * ((u + 1) * c ^ 2) := mul_le_mul_of_nonneg_right hge1 hnn
        _ ≤ (p₂ * q₂ + 1) * ((p₂ * c + 1) * (q₂ * c + 1)) :=
            mul_le_mul_of_nonneg_left hmid (by omega)
        _ = (p₂ * q₂ + 1) * (p₂ * c + 1) * (q₂ * c + 1) := by ring
    have hstrict : ((u + 1) * c) ^ 2 < (u + 2) * ((u + 1) * c ^ 2) := by
      have hdiff : (u + 2) * ((u + 1) * c ^ 2) - ((u + 1) * c) ^ 2 = (u + 1) * c ^ 2 := by ring
      have hpos : 0 < (u + 1) * c ^ 2 := by positivity
      linarith
    linarith
  have h2 : (u + 1) * c < r₂ * s₂ * t₂ := by
    have hsum : 0 < r₂ * s₂ * t₂ + (u + 1) * c := by positivity
    nlinarith only [h2_sq, hsum]
  have hmul : (u + 1) * c ≤ p₂ * q₂ * c := by nlinarith only [hlt, hu_def, hc_pos]
  linarith [show 2 * p₁ * q₁ * c = 2 * u * c by rw [hu_def]; ring]

private theorem h2_int (a b c d r s t x y z : ℤ)
    (ha : 1 ≤ a) (hab : a < b) (hr_pos : 1 ≤ r)
    (hs_pos : 1 ≤ s) (hst : s < t)
    (hx_pos : 1 ≤ x) (hy_pos : 1 ≤ y) (hz_pos : 1 ≤ z)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hx : a * d + 1 = x ^ 2) (hy : b * d + 1 = y ^ 2) (hz : c * d + 1 = z ^ 2)
    (hc : a + b + 2 * r < c)
    (hd_lo : b + c + 2 * t ≤ d)
    (hd_hi : d < a + b + c + 2 * a * b * c + 2 * r * s * t) : False := by
  have ht_pos : 1 ≤ t := by omega
  have hbc : b < c := by omega
  have hcd : c < d := by omega
  set a₀ : ℤ := b + c + d + 2 * b * c * d - 2 * t * y * z with ha₀_def
  set b₀ : ℤ := a + c + d + 2 * a * c * d - 2 * s * x * z with hb₀_def
  set r₀ : ℤ := t * y - b * z
  set s₀ : ℤ := t * z - c * y
  set r₁ : ℤ := s * x - a * z
  set t₁ : ℤ := s * z - c * x
  have ⟨ha₀_nn, hr₀_pos, hs₀_pos, hr₀_sq, hs₀_sq, hd_eq1⟩ :
      0 ≤ a₀ ∧ 0 < r₀ ∧ 0 < s₀ ∧ r₀ ^ 2 = a₀ * b + 1 ∧ s₀ ^ 2 = a₀ * c + 1 ∧
        d = a₀ + b + c + 2 * a₀ * b * c + 2 * r₀ * s₀ * t :=
    twin_props (by omega) hbc hcd (by omega) (by omega) (by omega) ht hy hz hd_lo
  have ⟨hb₀_nn, hr₁_pos, ht₁_pos, hr₁_sq, ht₁_sq, hd_eq2⟩ :
      0 ≤ b₀ ∧ 0 < r₁ ∧ 0 < t₁ ∧ r₁ ^ 2 = b₀ * a + 1 ∧ t₁ ^ 2 = b₀ * c + 1 ∧
        d = b₀ + a + c + 2 * b₀ * a * c + 2 * r₁ * t₁ * s :=
    twin_props (by omega) (by omega) hcd (by omega) (by omega) (by omega) hs hx hz (by omega)
  have hd_mid : (a + b + c + 2 * a * b * c - d) ^ 2 - (2 * r * s * t) ^ 2 < 0 := by
    have hlow_sq : (a + b + 2 * a * b * c) ^ 2 < (2 * r * s * t) ^ 2 := by
      have h0 := sym_poly hr hs ht (k := c)
      have h1 : (a + b + 2 * a * b * c) ^ 2 - (2 * r * s * t) ^ 2 =
          (b - a) ^ 2 - 4 * (a * b * c ^ 2) - 4 * (a * c) - 4 * (b * c) - 4 := by
        linear_combination h0
      have hba : (b - a) ^ 2 < c ^ 2 := by nlinarith only [ha, hab, hbc]
      have hab1 : 1 ≤ a * b := by nlinarith only [ha, hab]
      have habc : c ^ 2 ≤ a * b * c ^ 2 := by nlinarith only [hab1, sq_nonneg c]
      have hac : 0 < a * c := by nlinarith only [ha, hab, hbc]
      have hbc_pos : 0 < b * c := by nlinarith only [ha, hab, hbc]
      linarith [sq_nonneg c]
    have hlow : a + b + 2 * a * b * c < 2 * r * s * t := by
      have hb_pos : 0 < b := by omega
      have hc_pos : 0 < c := by omega
      have hsum : 0 < 2 * r * s * t + (a + b + 2 * a * b * c) := by positivity
      nlinarith only [hlow_sq, hsum]
    have hd_gt : a + b + c + 2 * a * b * c - 2 * r * s * t < d := by linarith
    nlinarith only [hd_hi, hd_gt]
  have ha₀_lt : a₀ < a := by
    have heq : (b + c + d + 2 * b * c * d - a) ^ 2 - (2 * t * y * z) ^ 2 =
        (a + b + c + 2 * a * b * c - d) ^ 2 - (2 * r * s * t) ^ 2 := by
      rw [sym_poly ht hy hz, sym_poly hr hs ht]
      ring
    have hpos : 0 < 2 * t * y * z := by positivity
    nlinarith only [heq, hd_mid, hpos, ha₀_def]
  have hb₀_lt : b₀ < b := by
    have heq : (a + c + d + 2 * a * c * d - b) ^ 2 - (2 * s * x * z) ^ 2 =
        (a + b + c + 2 * a * b * c - d) ^ 2 - (2 * r * s * t) ^ 2 := by
      rw [sym_poly hs hx hz, sym_poly hr hs ht]
      ring
    have hpos : 0 < 2 * s * x * z := by positivity
    nlinarith only [heq, hd_mid, hpos, hb₀_def]
  have hmain : a₀ + b + 2 * a₀ * b * c + 2 * r₀ * s₀ * t =
      a + b₀ + 2 * a * b₀ * c + 2 * r₁ * s * t₁ := by
    linear_combination -hd_eq1 + hd_eq2
  have hr₁_sq' : r₁ ^ 2 = a * b₀ + 1 := by linear_combination hr₁_sq
  rcases lt_trichotomy (a₀ * b) (a * b₀) with hlt | heq | hgt
  · have hstrict : a₀ + b + 2 * a₀ * b * c + 2 * r₀ * s₀ * t <
        a + b₀ + 2 * a * b₀ * c + 2 * r₁ * s * t₁ :=
      compare_step ha₀_nn (by omega) (by omega) hb₀_nn
        (by linarith only [ha₀_lt, hc, hr_pos])
        hr₀_pos hs₀_pos (by omega) hr₁_pos (by omega) ht₁_pos
        hr₀_sq hs₀_sq ht.symm hr₁_sq' hs.symm ht₁_sq (Int.add_one_le_of_lt hlt)
    linarith
  · have hr_eq : r₀ = r₁ := by nlinarith only [hr₀_sq, hr₁_sq', heq, hr₀_pos, hr₁_pos]
    have hsum_lt : a + b₀ < a₀ + b := by
      have hmul : a * (a₀ + b - (a + b₀)) = (a - a₀) * (b - a) := by
        linear_combination heq
      have hpos : 0 < (a - a₀) * (b - a) := by nlinarith only [ha₀_lt, hab]
      nlinarith only [hmul, hpos, ha]
    have hst_lt : s * t₁ < s₀ * t := by
      have hsq : (s₀ * t) ^ 2 - (s * t₁) ^ 2 = (a₀ + b - (a + b₀)) * c := by
        calc (s₀ * t) ^ 2 - (s * t₁) ^ 2
            = s₀ ^ 2 * t ^ 2 - s ^ 2 * t₁ ^ 2 := by ring
          _ = (a₀ * c + 1) * (b * c + 1) - (a * c + 1) * (b₀ * c + 1) := by
              rw [hs₀_sq, ← ht, ← hs, ht₁_sq]
          _ = (a₀ * b - a * b₀) * c ^ 2 + (a₀ + b - (a + b₀)) * c := by ring
          _ = (a₀ + b - (a + b₀)) * c := by rw [heq]; ring
      have hpos : 0 < s₀ * t + s * t₁ := by positivity
      have hcc : 0 < (a₀ + b - (a + b₀)) * c := by nlinarith only [hsum_lt, ha, hab, hbc]
      nlinarith only [hsq, hpos, hcc]
    have hprod_lt : r₁ * s * t₁ < r₀ * s₀ * t := by
      rw [hr_eq]
      nlinarith only [hr₁_pos, hst_lt]
    have hmid_eq : 2 * a₀ * b * c = 2 * a * b₀ * c := by linear_combination 2 * c * heq
    linarith
  · have hstrict : a + b₀ + 2 * a * b₀ * c + 2 * r₁ * s * t₁ <
        a₀ + b + 2 * a₀ * b * c + 2 * r₀ * s₀ * t :=
      compare_step (by omega) hb₀_nn ha₀_nn (by omega)
        (by linarith only [hb₀_lt, hc, hr_pos])
        hr₁_pos (by omega) ht₁_pos hr₀_pos hs₀_pos (by omega)
        hr₁_sq' hs.symm ht₁_sq hr₀_sq hs₀_sq ht.symm (Int.add_one_le_of_lt hgt)
    linarith

end OMA.P_DiophantineTuple_R1_H2_R1_H2

theorem OMA.solution : OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H2_R1.H2 := by
  intro a b c d e r s t z _ ha hab _ hr2 hz_pos hr hs ht hz hc hd_lo hd_hi _ _ _ _ _ _ ht5
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hs
    omega
  have hbc : b < c := by omega
  have hst : s < t := by
    have hsq : s ^ 2 < t ^ 2 := by nlinarith only [hab, hbc, hs, ht]
    nlinarith only [hsq]
  have hcd : c < d := by omega
  obtain ⟨x, hx_pos, hx⟩ := OMA.P_DiophantineTuple_R1_H2_R1_H2.extract_sqrt_pos
    (ht5.2 a (by simp) d (by simp) (by omega))
  obtain ⟨y, hy_pos, hy⟩ := OMA.P_DiophantineTuple_R1_H2_R1_H2.extract_sqrt_pos
    (ht5.2 b (by simp) d (by simp) (by omega))
  exact OMA.P_DiophantineTuple_R1_H2_R1_H2.h2_int
    (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) (r : ℤ) (s : ℤ) (t : ℤ) (x : ℤ) (y : ℤ) (z : ℤ)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by exact_mod_cast hr) (by exact_mod_cast hs) (by exact_mod_cast ht)
    (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hz)
    (by exact_mod_cast hc) (by exact_mod_cast hd_lo) (by exact_mod_cast hd_hi)
