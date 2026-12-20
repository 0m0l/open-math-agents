import OMAReductions.R_oeis_a076614_R1

/-!
Reduction of oeis-a076614.R1.H2.
Credit: @kimihiro64

When m = 1 and n = 3 or 5, neither sum is a matching power of 2.
A four-state computation modulo 16 handles every exponent from four on.
The few smaller exponents are bracketed exactly between adjacent powers of two.
-/

namespace OMA.R_oeis_a076614_R1_H2_R1

open OMA.S_oeis_a076614

private theorem sum_one (l : ℕ) : S l 1 = 2 ^ l := by
  simp [S, Nat.nth_prime_zero_eq_two]

private theorem sum_three (k : ℕ) : S k 3 = 2^k + 3^k + 5^k := by
  simp [S, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]

private theorem sum_five (k : ℕ) : S k 5 = 2^k + 3^k + 5^k + 7^k + 11^k := by
  simp [S, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five,
    Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]

private theorem zero_pow16 (k : ℕ) (hk : 4 ≤ k) : (2 : ZMod 16)^k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 4 + j := ⟨k - 4, by omega⟩
  rw [pow_add, show (2 : ZMod 16)^4 = 0 by decide, zero_mul]

private theorem period (a : ZMod 16) (ha : a^4 = 1) (k : ℕ) :
    a^k = a^(k % 4) := by
  calc
    a^k = a^(k % 4 + 4 * (k / 4)) := by rw [Nat.mod_add_div]
    _ = a^(k % 4) := by rw [pow_add, pow_mul, ha, one_pow, mul_one]

private theorem cubic_residue (k : ℕ) :
    (3 : ZMod 16)^k + 5^k ≠ 0 := by
  rw [period 3 (by decide) k, period 5 (by decide) k]
  have h : k % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases r : k % 4 <;> decide

private theorem quintic_residue (k : ℕ) :
    (3 : ZMod 16)^k + 5^k + 7^k + 11^k ≠ 0 := by
  rw [period 3 (by decide) k, period 5 (by decide) k,
    period 7 (by decide) k, period 11 (by decide) k]
  have h : k % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases r : k % 4 <;> decide

private theorem gap {x r : ℕ} (a : 2^r < x) (b : x < 2^(r + 1)) (l : ℕ) :
    x ≠ 2^l := by
  intro he
  rw [he] at a b
  by_cases hrl : l ≤ r
  · exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hrl)) a
  · exact (not_lt_of_ge
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show r + 1 ≤ l by omega))) b

/-- No collision against one prime at length three. -/
theorem three_against_one (k l : ℕ) (hk : 1 ≤ k) (hl : k < l) :
    S k 3 ≠ S l 1 := by
  intro he
  by_cases h : 4 ≤ k
  · rw [sum_three, sum_one] at he
    have hc := congrArg (fun a : ℕ => (a : ZMod 16)) he
    push_cast at hc
    rw [zero_pow16 k h, zero_pow16 l (by omega), zero_add] at hc
    exact cubic_residue k hc
  · interval_cases k
    · exact gap (r := 3) (x := 10) (by decide) (by decide) l (by
        simpa [sum_three, sum_one] using he)
    · exact gap (r := 5) (x := 38) (by decide) (by decide) l (by
        simpa [sum_three, sum_one] using he)
    · exact gap (r := 7) (x := 160) (by decide) (by decide) l (by
        simpa [sum_three, sum_one] using he)

/-- No collision against one prime at length five. -/
theorem five_against_one (k l : ℕ) (hk : 1 ≤ k) (hl : k < l) :
    S k 5 ≠ S l 1 := by
  intro he
  by_cases h : 4 ≤ k
  · rw [sum_five, sum_one] at he
    have hc := congrArg (fun a : ℕ => (a : ZMod 16)) he
    push_cast at hc
    rw [zero_pow16 k h, zero_pow16 l (by omega), zero_add] at hc
    exact quintic_residue k hc
  · interval_cases k
    · exact gap (r := 4) (x := 28) (by decide) (by decide) l (by
        simpa [sum_five, sum_one] using he)
    · exact gap (r := 7) (x := 208) (by decide) (by decide) l (by
        simpa [sum_five, sum_one] using he)
    · exact gap (r := 10) (x := 1834) (by decide) (by decide) l (by
        simpa [sum_five, sum_one] using he)

/-- One term on the shorter side: remaining odd lengths begin at seven. -/
def H1 : Prop :=
  ∀ k n l : ℕ, 1 ≤ k → k < l → 7 ≤ n →
    ¬ (Even k ∧ Even l) → n ≡ 1 [MOD 2] → S k n = S l 1 → S k n = 160

/-- At least two terms on the shorter side. -/
def H2 : Prop :=
  ∀ k n l m : ℕ, 1 ≤ k → 2 ≤ m → k < l → m < n →
    ¬ (Even k ∧ Even l) → n ≡ m [MOD 2] → S k n = S l m → S k n = 160

theorem main : H1 → H2 → OMA.R_oeis_a076614_R1.H2 := by
  intro h1 h2 k n l m hk hm hkl hmn hodd hpar he
  by_cases h : m = 1
  · subst m
    by_cases hn : 7 ≤ n
    · exact h1 k n l hk hkl hn hodd hpar he
    · have hp : n % 2 = 1 := hpar
      have hs : n = 3 ∨ n = 5 := by omega
      rcases hs with rfl | rfl
      · exact (three_against_one k l hk hkl he).elim
      · exact (five_against_one k l hk hkl he).elim
  · exact h2 k n l m hk (by omega) hkl hmn hodd hpar he

end OMA.R_oeis_a076614_R1_H2_R1
