import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Proof of `Erdos242.erdos_242.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1`

Eliminates five of the six mod-840 classes (`1` via `5 ∣ gcd(p + 4, 4 * p + 1)`, and
`121, 289, 361, 529` mod 7), rules out all twelve values `169 + 840 * k ≤ 10000`, and proves the
rational identity from the cleared-denominator `ℕ` equation.
-/

theorem OMA.solution :
    OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  constructor
  · intro p hp h840 h11 h13 h4p1 hcop h7
    have h169 : p % 840 = 169 := by
      rcases h840 with h | h | h | h | h | h
      · exfalso
        have h5a : 5 ∣ p + 4 := ⟨(p + 4) / 5, by omega⟩
        have h5b : 5 ∣ 4 * p + 1 := ⟨(4 * p + 1) / 5, by omega⟩
        have h5g : 5 ∣ Nat.gcd (p + 4) (4 * p + 1) := Nat.dvd_gcd h5a h5b
        rw [hcop.gcd_eq_one] at h5g
        exact absurd h5g (by decide)
      · omega
      · exact h
      · omega
      · omega
      · omega
    refine ⟨h169, ?_⟩
    by_contra hle
    obtain ⟨k, hk⟩ : ∃ k : ℕ, p / 840 = k := ⟨p / 840, rfl⟩
    have hp_eq : p = 840 * k + 169 := by omega
    have hk_le : k ≤ 11 := by omega
    interval_cases k
    · rcases h13 with h | h | h | h | h | h | h | h | h <;> omega
    · rcases h11 with h | h | h | h | h | h | h <;> omega
    · have h43 : 43 ∣ p := ⟨43, by omega⟩
      rcases hp.eq_one_or_self_of_dvd 43 h43 with h | h <;> omega
    · rcases h13 with h | h | h | h | h | h | h | h | h <;> omega
    · rcases h13 with h | h | h | h | h | h | h | h | h <;> omega
    · have h17 : 17 ∣ p := ⟨257, by omega⟩
      rcases hp.eq_one_or_self_of_dvd 17 h17 with h | h <;> omega
    · exact h4p1 67 ⟨311, by omega⟩ (by decide)
    · rcases h11 with h | h | h | h | h | h | h <;> omega
    · have h83 : 83 ∣ p := ⟨83, by omega⟩
      rcases hp.eq_one_or_self_of_dvd 83 h83 with h | h <;> omega
    · rcases h11 with h | h | h | h | h | h | h <;> omega
    · rcases h11 with h | h | h | h | h | h | h <;> omega
    · have h97 : 97 ∣ p := ⟨97, by omega⟩
      rcases hp.eq_one_or_self_of_dvd 97 h97 with h | h <;> omega
  · intro p x y z hp hx hxy hyz heq
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hx0 : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hy0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq : (4 : ℚ) * x * y * z = p * (y * z + x * z + x * y) := by exact_mod_cast heq
    have h1 : (1 / (x : ℚ) + 1 / y + 1 / z) * ((p : ℚ) * x * y * z) =
        (p : ℚ) * ((y : ℚ) * z + (x : ℚ) * z + (x : ℚ) * y) := by
      rw [add_mul, add_mul]
      have hx' : (1 / (x : ℚ)) * ((p : ℚ) * x * y * z) = (p : ℚ) * ((y : ℚ) * z) := by
        rw [one_div, show (p : ℚ) * x * y * z = x * ((p : ℚ) * ((y : ℚ) * z)) by ring,
          inv_mul_cancel_left₀ hx0]
      have hy' : (1 / (y : ℚ)) * ((p : ℚ) * x * y * z) = (p : ℚ) * ((x : ℚ) * z) := by
        rw [one_div, show (p : ℚ) * x * y * z = y * ((p : ℚ) * ((x : ℚ) * z)) by ring,
          inv_mul_cancel_left₀ hy0]
      have hz' : (1 / (z : ℚ)) * ((p : ℚ) * x * y * z) = (p : ℚ) * ((x : ℚ) * y) := by
        rw [one_div, show (p : ℚ) * x * y * z = z * ((p : ℚ) * ((x : ℚ) * y)) by ring,
          inv_mul_cancel_left₀ hz0]
      rw [hx', hy', hz']
      ring
    have h2 : (4 / (p : ℚ)) * ((p : ℚ) * x * y * z) = 4 * (x : ℚ) * y * z := by
      rw [div_eq_mul_inv, show (p : ℚ) * x * y * z = p * ((x : ℚ) * y * z) by ring,
        mul_assoc, inv_mul_cancel_left₀ hp0]
      ring
    have hden : (p : ℚ) * x * y * z ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hp0 hx0) hy0) hz0
    exact mul_right_cancel₀ hden (by rw [h2, h1, hq])
