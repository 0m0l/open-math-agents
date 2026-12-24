import OMAStatements.S_mo_168577
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_168577

namespace OMA.X243w3_168577

theorem perN (F : ℚ → ℂ) (H1 : ∀ x, F (x + 1) = F x) (y : ℚ) (n : ℕ) : F (y + n) = F y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ← add_assoc, H1, ih]

theorem per (F : ℚ → ℂ) (H1 : ∀ x, F (x + 1) = F x) (y : ℚ) (k : ℤ) : F (y + k) = F y := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using perN F H1 y n
  · push_cast
    rw [← sub_eq_add_neg]
    have := perN F H1 (y - n) n
    rw [sub_add_cancel] at this
    exact this.symm

theorem perx (F : ℚ → ℂ) (H1 : ∀ x, F (x + 1) = F x) (x y : ℚ) (h : ∃ k : ℤ, x = y + k) :
    F x = F y := by
  obtain ⟨k, rfl⟩ := h
  exact per F H1 y k

theorem T3rel (F : ℚ → ℂ) (H1 : ∀ x, F (x + 1) = F x)
    (H3 : ∀ (a b c d : ℤ), a*d - b*c = 1 → 11 ∣ c →
        ∀ x y : ℚ, c*x + d ≠ 0 → c*y + d ≠ 0 →
        F ((a*x+b)/(c*x+d)) - F ((a*y+b)/(c*y+d)) = F x - F y)
    (H4 : ∀ x, F (x/2) + F ((x+1)/2) + F (2*x) = -2 * F x) :
    F (1/3 : ℚ) + F (2/3 : ℚ) + 3 * F (0 : ℚ) = 0 := by
  have H4r : ∀ x a b c : ℚ, (∃ k : ℤ, x/2 = a + k) → (∃ k : ℤ, (x+1)/2 = b + k) →
      (∃ k : ℤ, 2*x = c + k) → F a + F b + F c = -2 * F x := by
    intro x a b c ha hb hc
    rw [← perx F H1 _ _ ha, ← perx F H1 _ _ hb, ← perx F H1 _ _ hc]
    exact H4 x
  have H3r : ∀ (a b c d : ℤ) (x y X Y : ℚ), a*d - b*c = 1 → 11 ∣ c → (c:ℚ)*x + d ≠ 0 →
      (c:ℚ)*y + d ≠ 0 → (∃ k : ℤ, (a*x+b)/(c*x+d) = X + k) →
      (∃ k : ℤ, (a*y+b)/(c*y+d) = Y + k) → F X - F Y = F x - F y := by
    intro a b c d x y X Y h1 h2 h3 h4 hX hY
    rw [← perx F H1 _ _ hX, ← perx F H1 _ _ hY]
    exact H3 a b c d h1 h2 x y h3 h4
  have r0 := H4r (0 : ℚ) (0 : ℚ) (1/2 : ℚ) (0 : ℚ) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have r1 := H4r (1/5 : ℚ) (1/10 : ℚ) (3/5 : ℚ) (2/5 : ℚ) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have r2 := H4r (1/3 : ℚ) (1/6 : ℚ) (2/3 : ℚ) (2/3 : ℚ) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have r3 := H4r (1/2 : ℚ) (1/4 : ℚ) (3/4 : ℚ) (0 : ℚ) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  have r4 := H4r (2/3 : ℚ) (1/3 : ℚ) (5/6 : ℚ) (1/3 : ℚ) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  have r5 := H4r (4/5 : ℚ) (2/5 : ℚ) (9/10 : ℚ) (3/5 : ℚ) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  have r6 := H3r (1) (-1) (11) (-10) (4/5 : ℚ) (0 : ℚ) (1/6 : ℚ) (1/10 : ℚ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have r7 := H3r (1) (-1) (11) (-10) (5/6 : ℚ) (0 : ℚ) (1/5 : ℚ) (1/10 : ℚ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have r8 := H3r (1) (-1) (11) (-10) (6/7 : ℚ) (0 : ℚ) (1/4 : ℚ) (1/10 : ℚ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
  have r9 := H3r (1) (-1) (11) (-10) (9/10 : ℚ) (0 : ℚ) (0 : ℚ) (1/10 : ℚ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨1, by norm_num⟩ ⟨0, by norm_num⟩
  have r10 := H3r (-5) (4) (11) (-9) (3/4 : ℚ) (0 : ℚ) (2/3 : ℚ) (5/9 : ℚ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨-1, by norm_num⟩ ⟨-1, by norm_num⟩
  have r11 := H3r (-5) (4) (11) (-9) (4/5 : ℚ) (0 : ℚ) (0 : ℚ) (5/9 : ℚ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨0, by norm_num⟩ ⟨-1, by norm_num⟩
  have r12 := H3r (-5) (4) (11) (-9) (6/7 : ℚ) (0 : ℚ) (1/3 : ℚ) (5/9 : ℚ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨-1, by norm_num⟩ ⟨-1, by norm_num⟩
  linear_combination (2/3 : ℂ) * r0 + (-1/18 : ℂ) * r1 + (5/9 : ℂ) * r2 + (-1/3 : ℂ) * r3 + (1/9 : ℂ) * r4 + (1/18 : ℂ) * r5 + (-5/9 : ℂ) * r6 + (1/9 : ℂ) * r7 + (1/3 : ℂ) * r8 + (1/18 : ℂ) * r9 + (-1/3 : ℂ) * r10 + (2/3 : ℂ) * r11 + (-1/3 : ℂ) * r12


end OMA.X243w3_168577

theorem OMA.solution : type_of% @OMA.S_mo_168577.main := by
  intro F P Q hP hQ hF0 H1 H2 H3 H4 hL hO
  have hT := OMA.X243w3_168577.T3rel F H1 H3 H4
  have h23 : F (2/3 : ℚ) = F (-1/3 : ℚ) :=
    OMA.X243w3_168577.perx F H1 _ _ ⟨1, by norm_num⟩
  have hc13 : F (-1/3 : ℚ) = star (F (1/3 : ℚ)) := by
    rw [show (-1/3 : ℚ) = -(1/3) by norm_num]
    exact H2 _
  have h0im : (F 0).im = 0 := by
    have h := H2 0
    rw [neg_zero] at h
    have := congrArg Complex.im h
    simp at this
    linarith
  have h12 : F (-1/2 : ℚ) = F (1/2 : ℚ) :=
    OMA.X243w3_168577.perx F H1 _ _ ⟨-1, by norm_num⟩
  have h4 : F (1/2 : ℚ) = -4 * F 0 := by
    have h := H4 0
    norm_num at h
    linear_combination h
  have hst : second F + third F = -5 * F 0 := by
    unfold second third
    rw [h12, h4]
    ring
  have hstre : (second F).re + (third F).re = -5 * (F 0).re := by
    have := congrArg Complex.re hst
    simpa using this
  have hstim : (second F).im + (third F).im = 0 := by
    have := congrArg Complex.im hst
    simp [h0im] at this
    linarith
  have hsre : (second F).re = -5/2 * (F 0).re := by
    have h1 := congrArg Complex.re hT
    rw [h23] at h1
    have h2 := congrArg Complex.re hc13
    simp at h1 h2
    unfold second
    rw [Complex.sub_re]
    linarith
  -- lattice
  obtain ⟨m1, n1, hsr, hsi⟩ := (hL (second F).re (second F).im).mp ⟨1, 0, by simp, by simp⟩
  obtain ⟨m2, n2, htr, hti⟩ := (hL (third F).re (third F).im).mp ⟨0, 1, by simp, by simp⟩
  obtain ⟨p1, q1, hP1, hP2⟩ := (hL P 0).mpr ⟨1, 0, by simp, by simp⟩
  obtain ⟨p2, q2, hQ1, hQ2⟩ := (hL (P/2) Q).mpr ⟨0, 1, by simp, by simp⟩
  have hQne : Q ≠ 0 := hQ.ne'
  have hPne : P ≠ 0 := hP.ne'
  have eA : ((p1 * n1 + q1 * n2 : ℤ) : ℝ) = 0 := by
    apply mul_right_cancel₀ hQne
    push_cast
    linear_combination -hP2 - p1 * hsi - q1 * hti
  have eB : ((p2 * n1 + q2 * n2 : ℤ) : ℝ) = 1 := by
    apply mul_right_cancel₀ hQne
    push_cast
    linear_combination -hQ2 - p2 * hsi - q2 * hti
  have eA' : (p1 * n1 + q1 * n2 : ℤ) = 0 := by exact_mod_cast eA
  have eB' : (p2 * n1 + q2 * n2 : ℤ) = 1 := by exact_mod_cast eB
  have eAr : (p1 : ℝ) * n1 + q1 * n2 = 0 := by exact_mod_cast eA'
  have eBr : (p2 : ℝ) * n1 + q2 * n2 = 1 := by exact_mod_cast eB'
  have eC : ((p1 * m1 + q1 * m2 : ℤ) : ℝ) = 1 := by
    apply mul_right_cancel₀ hPne
    push_cast
    linear_combination -hP1 - p1 * hsr - q1 * htr - (P/2) * eAr
  have eD : ((p2 * m1 + q2 * m2 : ℤ) : ℝ) = 0 := by
    apply mul_right_cancel₀ hPne
    push_cast
    linear_combination -hQ1 - p2 * hsr - q2 * htr - (P/2) * eBr
  have eC' : (p1 * m1 + q1 * m2 : ℤ) = 1 := by exact_mod_cast eC
  have eD' : (p2 * m1 + q2 * m2 : ℤ) = 0 := by exact_mod_cast eD
  have hdet : (p1 * q2 - q1 * p2) * (m1 * n2 - m2 * n1) = 1 := by
    linear_combination (p2 * n1 + q2 * n2) * eC' + eB' - (p2 * m1 + q2 * m2) * eA'
  have hdet' : m1 * n2 - m2 * n1 = 1 ∨ m1 * n2 - m2 * n1 = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact hdet)
  have hn : n1 + n2 = 0 := by
    have : ((n1 + n2 : ℤ) : ℝ) * Q = 0 := by
      push_cast
      linear_combination hstim - hsi - hti
    have := (mul_eq_zero.mp this).resolve_right hQne
    exact_mod_cast this
  have hor : ((m1 * n2 - m2 * n1 : ℤ) : ℝ) * (P * Q) < 0 := by
    have : (second F).re * (third F).im - (second F).im * (third F).re =
        ((m1 * n2 - m2 * n1 : ℤ) : ℝ) * (P * Q) := by
      rw [hsr, hsi, htr, hti]
      push_cast
      ring
    rw [← this]
    exact hO
  have hdetneg : m1 * n2 - m2 * n1 = -1 := by
    rcases hdet' with h | h
    · rw [h] at hor
      have : (0 : ℝ) < P * Q := mul_pos hP hQ
      norm_num at hor
      linarith
    · exact h
  have hn2 : n2 = -n1 := by omega
  have hprod : n1 * (m1 + m2) = 1 := by
    rw [hn2] at hdetneg
    linear_combination -hdetneg
  have hsum : ((m1 + m2 : ℤ) : ℝ) * P = -5 * (F 0).re := by
    rw [← hstre, hsr, htr]
    have : ((n1 + n2 : ℤ) : ℝ) = 0 := by exact_mod_cast hn
    push_cast at this ⊢
    linear_combination -(P / 2) * this
  have hneg : m1 + m2 < 0 := by
    have : ((m1 + m2 : ℤ) : ℝ) < 0 := by
      by_contra hc
      push Not at hc
      have := mul_nonneg hc hP.le
      linarith
    exact_mod_cast this
  have hvals : n1 = -1 ∧ m1 + m2 = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hprod with h | h
    · omega
    · exact h
  obtain ⟨hn1, hm⟩ := hvals
  have hF0P : (F 0).re = P / 5 := by
    rw [hm] at hsum
    push_cast at hsum
    linarith
  have hsi' : (second F).im = -Q := by
    rw [hsi, hn1]
    push_cast
    ring
  have hti' : (third F).im = Q := by
    rw [hti, hn2, hn1]
    push_cast
    ring
  have hsr' : (second F).re = -P/2 := by
    rw [hsre, hF0P]
    ring
  have htr' : (third F).re = -P/2 := by
    linarith
  refine ⟨hF0P, h0im, hsr', hsi', htr', hti', ?_, ?_, ?_⟩
  · unfold normalized
    rw [hF0P, h0im, zero_div, add_zero]
    field_simp
  · unfold normalized
    rw [hsr', hsi']
    field_simp
    ring
  · unfold normalized
    rw [htr', hti']
    field_simp
    ring
