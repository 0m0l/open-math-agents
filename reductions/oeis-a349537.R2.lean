import OMAStatements.S_oeis_a349537

/-! Split Zhi-Wei Sun's A349537 conjecture using the fixed divisor 66.
A prime dividing 66 cannot occur just once in any least separating modulus.
This leaves moduli coprime to 66 and moduli divisible by one of 4, 9 or 121. -/

namespace OMA.R_oeis_a349537_R2

open OMA.S_oeis_a349537

private theorem fixed_divisor (k : ℕ) : 66 ∣ 33 * k ^ 2 * (k ^ 3 + 1) := by
  obtain ⟨t, h | h⟩ := Nat.even_or_odd' k <;> subst k
  · exact ⟨2 * t ^ 2 * ((2 * t) ^ 3 + 1), by ring⟩
  · exact ⟨(2 * t + 1) ^ 2 * (4 * t ^ 3 + 6 * t ^ 2 + 3 * t + 1), by ring⟩

private theorem remove_coprime_factor {n d q : ℕ} (hd : d ∣ 66) (hc : d.Coprime q)
    (had : IsAdmissible n (d * q)) : IsAdmissible n q := by
  obtain ⟨hpos, hsep⟩ := had
  refine ⟨Nat.pos_of_mul_pos_left hpos, ?_⟩
  intro i j hi hij hj heq
  apply hsep i j hi hij hj
  apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
  exact ⟨(hd.trans (fixed_divisor i)).modEq_zero_nat.trans
    (hd.trans (fixed_divisor j)).zero_modEq_nat, heq⟩

private theorem least_forces_square {n m p : ℕ} (hm : IsLeast {r | IsAdmissible n r} m)
    (hp : Nat.Prime p) (hp66 : p ∣ 66) (hpm : p ∣ m) : p ^ 2 ∣ m := by
  obtain ⟨q, rfl⟩ := hpm
  by_contra h
  have hnq : ¬ p ∣ q := by
    rintro ⟨k, rfl⟩
    exact h ⟨k, by ring⟩
  have hq := remove_coprime_factor hp66 (hp.coprime_iff_not_dvd.mpr hnq) hm.1
  have hlarge : q < p * q := by
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.1
  exact hlarge.not_ge (hm.2 hq)

/-- The least moduli relatively prime to the fixed divisor of the polynomial. -/
def H1 : Prop := ∀ n m : ℕ, 2 < n → IsLeast {r | IsAdmissible n r} m →
    m.Coprime 66 → m.Prime

/-- The three repeated-prime obstructions 4, 9 and 121. -/
def H2 : Prop := ∀ n m p : ℕ, 2 < n → IsLeast {r | IsAdmissible n r} m →
    p.Prime → p ∣ 66 → ¬ p ^ 2 ∣ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349537.main := by
  intro h₁ h₂ n m hn hm
  by_cases hc : m.Coprime 66
  · exact h₁ n m hn hm hc
  · obtain ⟨p, hp, hpm, hp66⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact (h₂ n m p hn hm hp hp66 (least_forces_square hm hp hp66 hpm)).elim

end OMA.R_oeis_a349537_R2
