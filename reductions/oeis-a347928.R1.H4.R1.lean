import OMAReductions.R_oeis_a347928_R1
import Mathlib

-- Reduction oeis-a347928.R1.H4.R1 of step oeis-a347928.R1.H4 (A347928, index 2 * m + 1).
-- Credit: @MK-Henry
-- Write K = v2(m) + 1. Step R1.H4 says that no odd prime q dividing 2^K - 1 divides the content
-- of P(2 * m + 1), except q = 3 with 3 not dividing K (that is steps H1, H2 of R1). It is split here:
-- H1 is the prime 7 when 3 | K, 7 does not divide K and 2 * m + 1 is not 0 or 1 modulo 7. A complete
-- proof exists (Theorem B: the second Taylor coefficient of P(2 * m + 1) at X = -2 is a unit times
-- K n (n - 1) modulo 7, computed through the refinement with one variable per 2-adic level and its
-- symmetry W(g^(2^j) a_j) = g^n W(a), valid for every g) and will be filed as the proof of the step.
-- H2 is everything else (q = 7 with 7 | K or 2 * m + 1 = 0, 1 mod 7; all q not 3 or 7; q = 3 with 6 | K).

namespace OMA.R_oeis_a347928_R1_H4_R1

open OMA.S_oeis_a347928

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → 3 ∣ padicValNat 2 m + 1 → ¬ 7 ∣ padicValNat 2 m + 1 →
    (2 * m + 1) % 7 ≠ 0 → (2 * m + 1) % 7 ≠ 1 → ¬ (7 : ℤ) ∣ (P (2 * m + 1)).content

def H2 : Prop :=
  ∀ m q : ℕ, 1 ≤ m → q.Prime → q ≠ 2 → q ∣ 2 ^ (padicValNat 2 m + 1) - 1 →
    (q = 3 → 3 ∣ padicValNat 2 m + 1) →
    (q = 7 → 7 ∣ padicValNat 2 m + 1 ∨ (2 * m + 1) % 7 = 0 ∨ (2 * m + 1) % 7 = 1) →
    ¬ (q : ℤ) ∣ (P (2 * m + 1)).content

lemma two_pow_mod_seven : ∀ K : ℕ, 2 ^ K % 7 = 2 ^ (K % 3) % 7
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | (K + 3) => by
    have ih := two_pow_mod_seven K
    rw [show (K + 3) % 3 = K % 3 by omega, ← ih, pow_add, Nat.mul_mod,
      show 2 ^ 3 % 7 = 1 by norm_num, mul_one, Nat.mod_mod]

lemma three_dvd_of_seven (K : ℕ) (h : 7 ∣ 2 ^ K - 1) : 3 ∣ K := by
  have hpos : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have h1 : 2 ^ K % 7 = 1 := by omega
  rw [two_pow_mod_seven] at h1
  have hlt : K % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hk : K % 3
  · omega
  · norm_num at h1
  · norm_num at h1

theorem main : H1 → H2 → OMA.R_oeis_a347928_R1.H4 := by
  intro h1 h2 m q hm hq hq2 hdiv h3
  by_cases h7 : q = 7
  · subst h7
    have hK3 : 3 ∣ padicValNat 2 m + 1 := three_dvd_of_seven _ hdiv
    by_cases hc : ¬ 7 ∣ padicValNat 2 m + 1 ∧ (2 * m + 1) % 7 ≠ 0 ∧ (2 * m + 1) % 7 ≠ 1
    · exact_mod_cast h1 m hm hK3 hc.1 hc.2.1 hc.2.2
    · exact h2 m 7 hm hq hq2 hdiv h3 (fun _ => by omega)
  · exact h2 m q hm hq hq2 hdiv h3 (fun h => absurd h h7)

end OMA.R_oeis_a347928_R1_H4_R1
