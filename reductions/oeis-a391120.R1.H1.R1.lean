import OMAReductions.R_oeis_a391120_R1
import Mathlib

-- Reduction oeis-a391120.R1.H1.R1 of step oeis-a391120.R1.H1
-- Credit: @josephabickel

/-!
# Bases ending in 2, 4 or 8: a 9 in n^k by exponent 11, last three digits

The assigned step asks that every n > 2 with n % 10 ∈ ([2, 4, 8] : List ℕ) has a 9 among the
decimal digits of n^k for some k ≤ 11. For every residue class modulo 1000
other than the leftover classes listed in H1 and H2, an explicit exponent
and a position in the last three digits are verified. The leftover classes
are split at 500.
-/

namespace OMA.R_oeis_a391120_R1_H1_R1

open OMA.S_oeis_a391120

/-- Leftover classes with residue less than 500. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n % 10 ∈ ([2, 4, 8] : List ℕ) → n % 1000 ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ) → ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

/-- Leftover classes with residue at least 500. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 10 ∈ ([2, 4, 8] : List ℕ) → n % 1000 ∈ ([502, 552, 568, 574, 624, 652, 678, 682, 702, 718, 752, 802, 818, 868, 874] : List ℕ) → ∃ k : ℕ, k ≤ 11 ∧ 9 ∈ Nat.digits 10 (n ^ k)

lemma digits_div (m j : ℕ) :
    Nat.digits 10 (m / 10 ^ j) = (Nat.digits 10 m).drop j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ih]
    by_cases h : m = 0
    · simp [h]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) h]
      rfl

lemma last_nine (m : ℕ) (h : m % 10 = 9) : 9 ∈ Nat.digits 10 m := by
  have hm : m ≠ 0 := by omega
  rw [Nat.digits_eq_cons_digits_div (by decide) hm, h]
  simp

lemma digit_at (m i : ℕ) (h : (m / 10 ^ i) % 10 = 9) : 9 ∈ Nat.digits 10 m := by
  apply List.mem_of_mem_drop (i := i)
  rw [← digits_div]
  exact last_nine _ h

lemma last3 (m i : ℕ) (hi : i < 3) :
    (m / 10 ^ i) % 10 = ((m % 1000) / 10 ^ i) % 10 := by
  have hi' : i + 1 ≤ 3 := by omega
  have hdiv : 10 ^ (i + 1) ∣ 1000 := by
    have : 1000 = 10 ^ 3 := by decide
    rw [this]
    exact pow_dvd_pow (10 : ℕ) hi'
  have h1 : (m % 10 ^ (i + 1)) / 10 ^ i = (m / 10 ^ i) % 10 := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  have h2 : ((m % 1000) % 10 ^ (i + 1)) / 10 ^ i = ((m % 1000) / 10 ^ i) % 10 := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  have h3 : m % 10 ^ (i + 1) = (m % 1000) % 10 ^ (i + 1) :=
    (Nat.mod_mod_of_dvd m hdiv).symm
  rw [← h1, h3, h2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma certificates : ∀ t : Fin 1000,
    t.val % 10 ∈ ([2, 4, 8] : List ℕ) →
      t.val ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468, 502, 552, 568, 574, 624, 652, 678, 682, 702, 718, 752, 802, 818, 868, 874] : List ℕ) ∨
        ∃ k : Fin 12, ∃ i : Fin 3,
          ((t.val ^ (k : ℕ) % 1000) / 10 ^ (i : ℕ)) % 10 = 9 := by
  decide +kernel

lemma mem_split {r : ℕ}
    (h : r ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468, 502, 552, 568, 574, 624, 652, 678, 682, 702, 718, 752, 802, 818, 868, 874] : List ℕ)) :
    r ∈ ([2, 52, 68, 74, 124, 152, 178, 182, 202, 218, 252, 302, 318, 368, 374, 402, 428, 432, 452, 468] : List ℕ) ∨ r ∈ ([502, 552, 568, 574, 624, 652, 678, 682, 702, 718, 752, 802, 818, 868, 874] : List ℕ) := by
  decide +revert

lemma of_residue {n k i : ℕ} (hi : i < 3)
    (h : ((n % 1000) ^ k % 1000 / 10 ^ i) % 10 = 9) :
    9 ∈ Nat.digits 10 (n ^ k) := by
  apply digit_at _ i
  have hmod : n ^ k % 1000 = (n % 1000) ^ k % 1000 := by
    rw [← Nat.pow_mod]
  rw [last3 (n ^ k) i hi, hmod]
  exact h

theorem main : H1 → H2 → OMA.R_oeis_a391120_R1.H1 := by
  intro hlo hhi n hn hend
  have hcert := certificates ⟨n % 1000, Nat.mod_lt n (by decide : 0 < 1000)⟩
  have hend' : n % 1000 % 10 ∈ ([2, 4, 8] : List ℕ) := by
    simpa [Nat.mod_mod_of_dvd n (by decide : 10 ∣ 1000)] using hend
  rcases hcert hend' with hleft | ⟨k, i, hit⟩
  · rcases mem_split hleft with hmemlo | hmemhi
    · exact hlo n hn hend hmemlo
    · exact hhi n hn hend hmemhi
  · have hk : (k : ℕ) ≤ 11 := Nat.lt_succ_iff.mp k.isLt
    exact ⟨k, hk, of_residue i.isLt hit⟩

end OMA.R_oeis_a391120_R1_H1_R1
