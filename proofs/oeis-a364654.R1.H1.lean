import OMAReductions.R_oeis_a364654_R1

/-! Start-up range of A364654: a sum of two integer seventh powers lying in `[0, 75]` is at most
`2`, so `t ≤ 25` forces `t ∈ {1, 2}` and `3 * t ∈ {3, 6}` is not a term. -/

namespace OMA.P_oeis_a364654_R1_H1

open OMA.S_oeis_a364654

theorem mono7 {a b : ℤ} (h : a ≤ b) : a ^ 7 ≤ b ^ 7 :=
  (Odd.strictMono_pow (by decide : Odd 7)).monotone h

/-- A sum of two seventh powers in `[0, 75]` is at most `2` (ordered case). -/
theorem small_ord (x y : ℤ) (hxy : y ≤ x) (h0 : 0 ≤ x ^ 7 + y ^ 7) (h75 : x ^ 7 + y ^ 7 ≤ 75) :
    x ^ 7 + y ^ 7 ≤ 2 := by
  have hneg : (-y) ^ 7 = -(y ^ 7) := by ring
  rcases le_or_gt 0 y with hy | hy
  · have hx1 : x ≤ 1 := by
      by_contra h
      have h2 : (2 : ℤ) ^ 7 ≤ x ^ 7 := mono7 (by omega)
      have : 0 ≤ y ^ 7 := pow_nonneg hy 7
      norm_num at h2
      linarith
    have hx0 : 0 ≤ x := le_trans hy hxy
    interval_cases x <;> interval_cases y <;> norm_num
  · rcases le_or_gt (x + y) 0 with hs | hs
    · have : x ^ 7 ≤ (-y) ^ 7 := mono7 (by omega)
      linarith
    · have h1 : (-y) ^ 7 ≤ (x - 1) ^ 7 := mono7 (by omega)
      have hw : 0 ≤ x - 2 := by omega
      have e : x ^ 7 - (x - 1) ^ 7 = 7 * (x - 2) ^ 6 + 63 * (x - 2) ^ 5 + 245 * (x - 2) ^ 4 +
          525 * (x - 2) ^ 3 + 651 * (x - 2) ^ 2 + 441 * (x - 2) + 127 := by ring
      have := pow_nonneg hw 6
      have := pow_nonneg hw 5
      have := pow_nonneg hw 4
      have := pow_nonneg hw 3
      have := pow_nonneg hw 2
      linarith

theorem small {m : ℕ} (hm : IsTerm m) (h75 : m ≤ 75) : m ≤ 2 := by
  obtain ⟨x, y, h⟩ := hm
  have h0 : (0 : ℤ) ≤ x ^ 7 + y ^ 7 := by rw [← h]; positivity
  have h75' : x ^ 7 + y ^ 7 ≤ 75 := by rw [← h]; exact_mod_cast h75
  have : (m : ℤ) ≤ 2 := by
    rw [h]
    rcases le_total y x with hxy | hxy
    · exact small_ord x y hxy h0 h75'
    · rw [add_comm] at h0 h75' ⊢
      exact small_ord y x hxy h0 h75'
  exact_mod_cast this

end OMA.P_oeis_a364654_R1_H1

theorem OMA.solution : OMA.R_oeis_a364654_R1.H1 := by
  intro s t ht hs hS hT htpos hst
  have h1 := OMA.P_oeis_a364654_R1_H1.small hT (by omega)
  have h2 := OMA.P_oeis_a364654_R1_H1.small hS hs
  omega
