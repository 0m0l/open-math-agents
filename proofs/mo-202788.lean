import OMAStatements.S_mo_202788
import Mathlib

-- Problem: X^4 + X^2 + X on a field with 2^q elements (MathOverflow 202788)
-- Proof: 2 = 0 in F gives additivity. A nonzero kernel element z has z^3 + z + 1 = 0, hence
-- z^7 = 1 and z ≠ 1, so orderOf z = 7 divides 2^q - 1, forcing 3 ∣ q.

namespace OMA.P202788

theorem pow_two_mod_seven (q : ℕ) : 2 ^ q % 7 = 2 ^ (q % 3) % 7 := by
  conv_lhs => rw [← Nat.div_add_mod q 3, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod]
  norm_num

end OMA.P202788

theorem OMA.solution : type_of% @OMA.S_mo_202788.main := by
  intro F _ _ q hq
  have h2 : (2 : F) = 0 := by
    have h := FiniteField.cast_card_eq_zero F
    rw [hq] at h
    push_cast at h
    exact pow_eq_zero_iff'.mp h |>.1
  have hadd : ∀ x y : F, (x + y) ^ 4 + (x + y) ^ 2 + (x + y)
      = (x ^ 4 + x ^ 2 + x) + (y ^ 4 + y ^ 2 + y) := by
    intro x y
    linear_combination (2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 + x * y) * h2
  refine ⟨hadd, ?_⟩
  intro h3
  rw [← Finite.injective_iff_bijective]
  have hker : ∀ z : F, z ^ 4 + z ^ 2 + z = 0 → z = 0 := by
    intro z hz
    by_contra hz0
    have hc : z ^ 3 + z + 1 = 0 := by
      have : z * (z ^ 3 + z + 1) = 0 := by linear_combination hz
      exact (mul_eq_zero.mp this).resolve_left hz0
    have h7 : z ^ 7 = 1 := by
      linear_combination (z ^ 4 + z ^ 2 + z + 1) * hc -
        (z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1) * h2
    have hz1 : z ≠ 1 := by
      intro h1
      rw [h1] at hc
      have : (1 : F) = 0 := by linear_combination hc - h2
      exact one_ne_zero this
    haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have hord : orderOf z = 7 := orderOf_eq_prime h7 hz1
    have hpow := FiniteField.pow_card_sub_one_eq_one z hz0
    have hdvd : 7 ∣ Fintype.card F - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hpow
    rw [hq] at hdvd
    have hm := OMA.P202788.pow_two_mod_seven q
    have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    have : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases this with h | h <;> rw [h] at hm <;> norm_num at hm <;> omega
  intro x y hxy
  have hs : (x + y) ^ 4 + (x + y) ^ 2 + (x + y) = 0 := by
    rw [hadd]
    simp only at hxy
    rw [hxy]
    linear_combination (y ^ 4 + y ^ 2 + y) * h2
  have := hker _ hs
  linear_combination this - y * h2
