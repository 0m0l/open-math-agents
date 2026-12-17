import OMAReductions.R_oeis_a364654_R1

namespace OMA.Sol_oeis_a364654_R1_H1

theorem gap (u v : ℤ) (hv : 0 ≤ v) (huv : v < u) (h : u ^ 7 - v ^ 7 ≤ 75) :
    u ^ 7 - v ^ 7 ≤ 1 := by
  rcases (show v = 0 ∨ 1 ≤ v by omega) with rfl | hv1
  · have hu : u ≤ 1 := by
      by_contra hc
      push_neg at hc
      have h2 : (2 : ℤ) ^ 7 ≤ u ^ 7 := pow_le_pow_left₀ (by norm_num) (by omega) 7
      norm_num at h2 h
      linarith
    have hu1 : u = 1 := by omega
    subst hu1
    norm_num
  · exfalso
    have h1 : (v + 1) ^ 7 ≤ u ^ 7 := pow_le_pow_left₀ (by omega) (by omega) 7
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by ring⟩
    have hw : 0 ≤ w := by omega
    nlinarith [pow_nonneg hw 2, pow_nonneg hw 3, pow_nonneg hw 4, pow_nonneg hw 5,
      pow_nonneg hw 6]

theorem odd7 (y : ℤ) : (-y) ^ 7 = -(y ^ 7) := by ring

theorem small_term (m : ℕ) (x y : ℤ) (hm : (m : ℤ) = x ^ 7 + y ^ 7) (h0 : 0 < m)
    (h75 : m ≤ 75) : m ≤ 2 := by
  have h0' : (0 : ℤ) < m := by exact_mod_cast h0
  have h75' : (m : ℤ) ≤ 75 := by exact_mod_cast h75
  suffices hz : (m : ℤ) ≤ 2 by exact_mod_cast hz
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · have hx1 : x ≤ 1 := by
      by_contra hc
      push_neg at hc
      have h2 : (2 : ℤ) ^ 7 ≤ x ^ 7 := pow_le_pow_left₀ (by norm_num) (by omega) 7
      have : 0 ≤ y ^ 7 := pow_nonneg hy 7
      norm_num at h2
      linarith
    have hy1 : y ≤ 1 := by
      by_contra hc
      push_neg at hc
      have h2 : (2 : ℤ) ^ 7 ≤ y ^ 7 := pow_le_pow_left₀ (by norm_num) (by omega) 7
      have : 0 ≤ x ^ 7 := pow_nonneg hx 7
      norm_num at h2
      linarith
    have hx7 : x ^ 7 ≤ 1 := pow_le_one₀ hx hx1
    have hy7 : y ^ 7 ≤ 1 := pow_le_one₀ hy hy1
    linarith
  · set v := -y with hvdef
    have hyv : y = -v := by omega
    rw [hyv, odd7] at hm
    have hv : 0 ≤ v := by omega
    have hvx : v < x := by
      by_contra hc
      push_neg at hc
      have : x ^ 7 ≤ v ^ 7 := pow_le_pow_left₀ hx hc 7
      linarith
    have := gap x v hv hvx (by linarith)
    linarith
  · set v := -x with hvdef
    have hxv : x = -v := by omega
    rw [hxv, odd7] at hm
    have hv : 0 ≤ v := by omega
    have hvy : v < y := by
      by_contra hc
      push_neg at hc
      have : y ^ 7 ≤ v ^ 7 := pow_le_pow_left₀ hy hc 7
      linarith
    have := gap y v hv hvy (by linarith)
    linarith
  · exfalso
    have ha : 0 < -x := by omega
    have hb : 0 < -y := by omega
    have h1 : 0 < (-x) ^ 7 := pow_pos ha 7
    have h2 : 0 < (-y) ^ 7 := pow_pos hb 7
    rw [odd7] at h1 h2
    linarith

end OMA.Sol_oeis_a364654_R1_H1

theorem OMA.solution : OMA.R_oeis_a364654_R1.H1 := by
  intro s t ht hs hsT htT htpos hst
  obtain ⟨x, y, hxy⟩ := hsT
  have hs3 : 3 ≤ s := by omega
  have := OMA.Sol_oeis_a364654_R1_H1.small_term s x y hxy (by omega) hs
  omega
