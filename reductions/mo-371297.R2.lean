import OMAStatements.S_mo_371297

namespace OMA.R_mo_371297_R2

/- Credit: @bigdegenenergy. -/

/-- Away from powers of two, the exponent has an odd factor greater than one. -/
def H1 : Prop :=
  ∀ n d : ℕ, 0 < n → 0 < d → (¬ ∃ k : ℕ, d = 2 ^ k) →
    ¬ (n ^ d + (n + 1) ^ d).Prime

/-- The remaining existence question only tests powers of two, including 1. -/
def H2 : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, ¬ (n ^ (2 ^ k) + (n + 1) ^ (2 ^ k)).Prime

/-- The odd part of the exponent provides a proper divisor. -/
lemma non_power_of_two_case : H1 := by
  intro n d hn hd hnot hp
  obtain ⟨k, m, hmOdd, hdm⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hd)
  have hm0 : m ≠ 0 := by
    intro he
    rw [he, mul_zero] at hdm
    exact (Nat.ne_of_gt hd) hdm
  have hm1 : m ≠ 1 := by
    intro he
    exact hnot ⟨k, by simpa only [he, mul_one] using hdm⟩
  have hm : 1 < m := by omega
  have he : 0 < (2 : ℕ) ^ k := by positivity
  have hed : (2 : ℕ) ^ k < d := by
    calc
      (2 : ℕ) ^ k = 2 ^ k * 1 := by rw [mul_one]
      _ < 2 ^ k * m := Nat.mul_lt_mul_of_pos_left hm he
      _ = d := hdm.symm
  have hdiv : n ^ (2 ^ k) + (n + 1) ^ (2 ^ k) ∣ n ^ d + (n + 1) ^ d := by
    rw [hdm, pow_mul, pow_mul]
    exact hmOdd.nat_add_dvd_pow_add_pow _ _
  have hb : 1 < n + 1 := by omega
  have hlarge : 1 < n ^ (2 ^ k) + (n + 1) ^ (2 ^ k) := by
    have h : 1 < (n + 1) ^ (2 ^ k) := one_lt_pow₀ hb (Nat.ne_of_gt he)
    omega
  have hsmall : n ^ (2 ^ k) + (n + 1) ^ (2 ^ k) < n ^ d + (n + 1) ^ d :=
    add_lt_add_of_le_of_lt (pow_le_pow_right₀ hn hed.le) (pow_lt_pow_right₀ hb hed)
  rcases hp.eq_one_or_self_of_dvd _ hdiv with h | h
  · exact (ne_of_gt hlarge) h
  · exact (ne_of_lt hsmall) h

theorem main : H1 → H2 → type_of% @OMA.S_mo_371297.main := by
  intro h1 h2
  obtain ⟨n, hn, hpowers⟩ := h2
  refine ⟨n, hn, ?_⟩
  intro d hd
  by_cases h : ∃ k : ℕ, d = 2 ^ k
  · obtain ⟨k, rfl⟩ := h
    exact hpowers k
  · exact h1 n d hn hd h

end OMA.R_mo_371297_R2
