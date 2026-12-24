import OMAReductions.R_oeis_a375889_R1_H3_R1

-- Credit: @Zihanbubu, mask in the reduction.
-- It suffices for the modulus to be any common multiple, and the
-- binary width only has to cover the residue.
private theorem maskAt {r y d k : ℕ} (small : r < 2^k)
    (hr : r ∣ d) (hk : 2^k ∣ d) (h : y % d = r) :
    Nat.gcd r y = r ∧ r &&& y = min r y := by
  have le : r ≤ y := h ▸ Nat.mod_le y d
  have div : r ∣ y := by
    have he := Nat.mod_mod_of_dvd y hr
    rw [h,Nat.mod_self] at he
    exact Nat.dvd_of_mod_eq_zero he.symm
  have bits : y % 2^k = r := by
    rw [← Nat.mod_mod_of_dvd y hk,h,Nat.mod_eq_of_lt small]
  refine ⟨Nat.gcd_eq_left div,?_⟩
  have low : r &&& y < 2^k := lt_of_le_of_lt Nat.and_le_left small
  rw [min_eq_left le,← Nat.mod_eq_of_lt low,Nat.and_mod_two_pow,bits,
    Nat.mod_eq_of_lt small,Nat.and_self]

theorem OMA.solution : OMA.R_oeis_a375889_R1_H3_R1.H2 := by
  intro m y hm h
  obtain ⟨hg,hb⟩ := maskAt (Nat.lt_two_pow_self (n := m))
    (dvd_mul_right _ _) (dvd_mul_left _ _) h
  exact ⟨by rw [hg]; exact hm,hb⟩
