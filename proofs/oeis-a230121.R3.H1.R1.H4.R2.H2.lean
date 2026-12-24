import OMAReductions.R_oeis_a230121_R3_H1_R1_H4_R2
import Mathlib

-- Step oeis-a230121.R3.H1.R1.H4.R2.H2: if a > 2b or c > 2d use that factor itself; otherwise the Eisenstein product gives r = ac+ad+bd (or ac+bc+bd) and s = |ad - bc| with r > 2s and r^2+rs+s^2 equal to the product
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1_H4_R2.H2 := by
  show ∀ a b c d : ℕ, 0 < b → b ≤ a → 0 < d → d ≤ c → a*d ≠ b*c → ∃ r s : ℕ, 0 < s ∧ 2*s < r ∧ r*r+r*s+s*s ∣ (a*a+a*b+b*b)*(c*c+c*d+d*d)
  intro a b c d hb hba hd hdc hne
  by_cases h1 : 2*b < a
  · exact ⟨a, b, hb, h1, Dvd.intro _ rfl⟩
  by_cases h2 : 2*d < c
  · exact ⟨c, d, hd, h2, Dvd.intro_left _ rfl⟩
  have ha2 : a ≤ 2*b := Nat.le_of_not_lt h1
  have hc2 : c ≤ 2*d := Nat.le_of_not_lt h2
  have hbd : 0 < b*d := Nat.mul_pos hb hd
  have e1 : b*c ≤ a*c := Nat.mul_le_mul_right c hba
  have e2 : b*d ≤ a*d := Nat.mul_le_mul_right d hba
  have e3 : a*d ≤ a*c := Nat.mul_le_mul_left a hdc
  have e4 : b*d ≤ b*c := Nat.mul_le_mul_left b hdc
  have e5 : b*c ≤ 2*(b*d) := by
    have h := Nat.mul_le_mul_left b hc2
    have h' : b*(2*d) = 2*(b*d) := by ring
    omega
  have e6 : a*d ≤ 2*(b*d) := by
    have h := Nat.mul_le_mul_right d ha2
    have h' : 2*b*d = 2*(b*d) := by ring
    omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
    have hkpos : 0 < k := by omega
    have hr : 2*k < a*c+a*d+b*d := by omega
    have hid : (a*c+a*d+b*d)*(a*c+a*d+b*d)+(a*c+a*d+b*d)*k+k*k = (a*a+a*b+b*b)*(c*c+c*d+d*d) := by
      have hk' : (k:ℤ) = (b:ℤ)*(c:ℤ) - (a:ℤ)*(d:ℤ) := by
        have h := congrArg (Nat.cast : ℕ → ℤ) hk
        push_cast at h
        linarith
      have hz : (((a*c+a*d+b*d)*(a*c+a*d+b*d)+(a*c+a*d+b*d)*k+k*k : ℕ) : ℤ) = (((a*a+a*b+b*b)*(c*c+c*d+d*d) : ℕ) : ℤ) := by
        push_cast
        rw [hk']
        ring
      exact_mod_cast hz
    exact ⟨a*c+a*d+b*d, k, hkpos, hr, dvd_of_eq hid⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hgt)
    have hkpos : 0 < k := by omega
    have hr : 2*k < a*c+b*c+b*d := by omega
    have hid : (a*c+b*c+b*d)*(a*c+b*c+b*d)+(a*c+b*c+b*d)*k+k*k = (a*a+a*b+b*b)*(c*c+c*d+d*d) := by
      have hk' : (k:ℤ) = (a:ℤ)*(d:ℤ) - (b:ℤ)*(c:ℤ) := by
        have h := congrArg (Nat.cast : ℕ → ℤ) hk
        push_cast at h
        linarith
      have hz : (((a*c+b*c+b*d)*(a*c+b*c+b*d)+(a*c+b*c+b*d)*k+k*k : ℕ) : ℤ) = (((a*a+a*b+b*b)*(c*c+c*d+d*d) : ℕ) : ℤ) := by
        push_cast
        rw [hk']
        ring
      exact_mod_cast hz
    exact ⟨a*c+b*c+b*d, k, hkpos, hr, dvd_of_eq hid⟩
