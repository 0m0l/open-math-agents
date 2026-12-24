import OMAReductions.R_oeis_a364294_R1_H1_R1
import Mathlib

-- Step oeis-a364294.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a364294.R1.H1.R1
-- Credit: @nunukim
-- P(n) ≥ n + 2 gives LHS ≥ (i+j+2)^(a+1) * (j+2)^b ≥ 2^(a+b+i+j+1), and RHS < 2^(a+b+i+j+1).

namespace OMA.A364294H2

theorem main : ∀ a i b j : ℕ, 0 < i → 0 < b → 0 < j → 14 ≤ i+j → 2 ≤ a+b →
  2^(a+b+i+j+1) ≤ (i+j+2)^(a+1) * (j+2)^b →
  Nat.nth Nat.Prime (i+j)^(a+1) * Nat.nth Nat.Prime j^b ≠
    2^j * (2^b * (2^i * (2^a+1) - 1) + 1) - 1 := by
  intro a i b j _ _ _ _ _ h
  have h1 : (i+j+2)^(a+1) * (j+2)^b ≤ Nat.nth Nat.Prime (i+j)^(a+1) * Nat.nth Nat.Prime j^b :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_two_le_nth_prime _) _)
      (Nat.pow_le_pow_left (Nat.add_two_le_nth_prime _) _)
  have ha : 1 ≤ 2^a := Nat.one_le_two_pow
  have hb : 1 ≤ 2^b := Nat.one_le_two_pow
  have hi : 1 ≤ 2^i := Nat.one_le_two_pow
  have hj : 1 ≤ 2^j := Nat.one_le_two_pow
  have hX : 1 ≤ 2^i * (2^a+1) := Nat.mul_pos hi (by omega)
  have h2 : 2^b * (2^i * (2^a+1) - 1) + 1 ≤ 2^b * (2^i * (2^a+1)) := by
    rw [Nat.mul_sub, mul_one]
    have : 2^b ≤ 2^b * (2^i * (2^a+1)) := Nat.le_mul_of_pos_right _ hX
    omega
  have h3 : 2^b * (2^i * (2^a+1)) ≤ 2^b * (2^i * 2^(a+1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by rw [pow_succ]; omega))
  have h4 : 2^j * (2^b * (2^i * (2^a+1) - 1) + 1) ≤ 2^(a+b+i+j+1) := by
    calc 2^j * (2^b * (2^i * (2^a+1) - 1) + 1) ≤ 2^j * (2^b * (2^i * 2^(a+1))) :=
          Nat.mul_le_mul_left _ (h2.trans h3)
      _ = 2^(a+b+i+j+1) := by ring
  have h5 : 1 ≤ 2^j * (2^b * (2^i * (2^a+1) - 1) + 1) := Nat.mul_pos hj (by omega)
  omega

end OMA.A364294H2

theorem OMA.solution : OMA.R_oeis_a364294_R1_H1_R1.H2 := OMA.A364294H2.main
