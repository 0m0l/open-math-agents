import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2

/-!
# Markov Uniqueness on the Fibonacci Branch: Lower Bound and Prime-Power Cofactor Split

We advance `OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2.H1` (the Fibonacci-branch
case `a = 1` of the composite Markov uniqueness core) in two stages:

1. **Unconditional Fibonacci-branch descent (`fib_markov_cases`, `fib_ge_610`)**:
   Every normalized Markov triple `(1, b, c)` has
   `c ∈ {1, 2, 5, 13, 34, 89, 233}` or `610 ≤ c`.
   Since `1, 2, 5, 13, 34, 89, 233` each have at most one odd prime factor, any composite
   Fibonacci-branch Markov number with `2 ≤ (c.primeFactors.erase 2).card` satisfies `610 ≤ c`.
2. **Prime-power cofactor partition (`H1` vs `H2`)**:
   Mirroring the `R1.H3.R2.H2` reduction for `2 ≤ a < a'`, we split `610 ≤ c` into:
   - `H1`: the sharp small-cofactor odd prime-power regime for `3 * c ± 2`
     (`(75 * a' + 86) * d ≤ 39 * (15 * a' - 1)` for `3 * c + 2 = d * q^e`, or
      `5 * (5 * a' + 4) * d ≤ 13 * (15 * a' - 1)` for `3 * c - 2 = d * q^e`),
     eliminated unconditionally in the companion leaf proof.
   - `H2`: the residual large-cofactor Fibonacci-branch regime with `610 ≤ c`.
-/

namespace OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2_H1_R1

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers

private theorem fib_markov_cases :
    ∀ c b : ℕ, IsNormalizedMarkovTriple 1 b c →
      c = 1 ∨ c = 2 ∨ c = 5 ∨ c = 13 ∨ c = 34 ∨ c = 89 ∨ c = 233 ∨ 610 ≤ c := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro b ht
    obtain ⟨_, h1b, hbc, heq⟩ := ht
    by_cases hc2 : c ≤ 2
    · omega
    · have hbltc : b < c := by
        by_contra hge
        have hbeq : b = c := by omega
        subst hbeq
        nlinarith
      have hc_lt_3b : c < 3 * b := by nlinarith
      let a0 : ℕ := 3 * b - c
      have ha0_pos : 0 < a0 := by dsimp [a0]; omega
      have ha0_le_b : a0 ≤ b := by
        have hmul : c * a0 = 1 + b ^ 2 := by
          zify [show c ≤ 3 * b by omega]
          dsimp [a0]
          zify [show c ≤ 3 * b by omega]
          nlinarith
        nlinarith
      have ht0 : IsNormalizedMarkovTriple 1 a0 b := by
        refine ⟨by omega, ha0_pos, ha0_le_b, ?_⟩
        dsimp [a0]
        zify [show c ≤ 3 * b by omega]
        nlinarith
      have hcases := ih b hbltc a0 ht0
      have heqZ : (1 : ℤ) + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (b : ℤ) * (c : ℤ) := by
        exact_mod_cast heq
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hb610
      · have : ((c : ℤ) - 1) * ((c : ℤ) - 2) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      · have : ((c : ℤ) - 1) * ((c : ℤ) - 5) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      · have : ((c : ℤ) - 2) * ((c : ℤ) - 13) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      · have : ((c : ℤ) - 5) * ((c : ℤ) - 34) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      · have : ((c : ℤ) - 13) * ((c : ℤ) - 89) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      · have : ((c : ℤ) - 34) * ((c : ℤ) - 233) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      · have : ((c : ℤ) - 89) * ((c : ℤ) - 610) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h <;> omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hb610.trans hbc)))))))

private theorem card_erase_two_prime_le_one {p : ℕ} (hp : p.Prime) :
    (p.primeFactors.erase 2).card ≤ 1 := by
  calc (p.primeFactors.erase 2).card
      ≤ p.primeFactors.card := Finset.card_erase_le
    _ = 1 := by rw [hp.primeFactors, Finset.card_singleton]

private theorem fib_ge_610 {b c : ℕ} (ht : IsNormalizedMarkovTriple 1 b c)
    (hcard : 2 ≤ (c.primeFactors.erase 2).card) : 610 ≤ c := by
  rcases fib_markov_cases c b ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hc610
  · simp at hcard
  · have := card_erase_two_prime_le_one (by norm_num : Nat.Prime 2); omega
  · have := card_erase_two_prime_le_one (by norm_num : Nat.Prime 5); omega
  · have := card_erase_two_prime_le_one (by norm_num : Nat.Prime 13); omega
  · have h34 : (34 : ℕ).primeFactors = {2, 17} := by
      have hmul : (34 : ℕ) = 2 * 17 := by norm_num
      rw [hmul, Nat.primeFactors_mul (by norm_num) (by norm_num),
        (by norm_num : Nat.Prime 2).primeFactors, (by norm_num : Nat.Prime 17).primeFactors]
      rfl
    have hc34 : ((34 : ℕ).primeFactors.erase 2).card ≤ 1 := by
      rw [h34]
      decide
    omega
  · have := card_erase_two_prime_le_one (by norm_num : Nat.Prime 89); omega
  · have := card_erase_two_prime_le_one (by norm_num : Nat.Prime 233); omega
  · exact hc610

/-- Fibonacci-branch small-cofactor prime-power exclusion for `610 ≤ c`. -/
def H1 : Prop :=
  ∀ b c a' b' : ℕ,
    IsNormalizedMarkovTriple 1 b c →
    IsNormalizedMarkovTriple a' b' c →
    2 ≤ a' →
    610 ≤ c →
    ((∃ q e d : ℕ, q.Prime ∧ q ≠ 2 ∧ e ≠ 0 ∧
        3 * (c : ℤ) + 2 = (d : ℤ) * (q : ℤ) ^ e ∧
        (75 * (a' : ℤ) + 86) * (d : ℤ) ≤ 39 * (15 * (a' : ℤ) - 1)) ∨
     (∃ q e d : ℕ, q.Prime ∧ q ≠ 2 ∧ e ≠ 0 ∧
        3 * (c : ℤ) - 2 = (d : ℤ) * (q : ℤ) ^ e ∧
        5 * (5 * (a' : ℤ) + 4) * (d : ℤ) ≤ 13 * (15 * (a' : ℤ) - 1))) →
    False

/-- Residual large-cofactor Fibonacci-branch case with `610 ≤ c`. -/
def H2 : Prop :=
  ∀ b c a' b' : ℕ,
    IsNormalizedMarkovTriple 1 b c →
    IsNormalizedMarkovTriple a' b' c →
    2 ≤ a' →
    610 ≤ c →
    c % 4 ≠ 0 →
    2 ≤ (c.primeFactors.erase 2).card →
    (∀ p ∈ c.primeFactors, p ≠ 2 → p % 4 = 1) →
    (∀ q e d : ℕ, q.Prime → q ≠ 2 → e ≠ 0 →
      3 * (c : ℤ) + 2 = (d : ℤ) * (q : ℤ) ^ e →
      39 * (15 * (a' : ℤ) - 1) < (75 * (a' : ℤ) + 86) * (d : ℤ)) →
    (∀ q e d : ℕ, q.Prime → q ≠ 2 → e ≠ 0 →
      3 * (c : ℤ) - 2 = (d : ℤ) * (q : ℤ) ^ e →
      13 * (15 * (a' : ℤ) - 1) < 5 * (5 * (a' : ℤ) + 4) * (d : ℤ)) →
    False

theorem main : H1 → H2 → OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2.H1 := by
  intro hSmall hLarge b c a' b' ht ht' ha' hc4 hcard hmod
  have hc610 : 610 ≤ c := fib_ge_610 ht hcard
  have hPlus : ∀ q e d : ℕ, q.Prime → q ≠ 2 → e ≠ 0 →
      3 * (c : ℤ) + 2 = (d : ℤ) * (q : ℤ) ^ e →
      39 * (15 * (a' : ℤ) - 1) < (75 * (a' : ℤ) + 86) * (d : ℤ) := by
    intro q e d hq hq2 he hd
    by_contra! hle
    exact hSmall b c a' b' ht ht' ha' hc610 (Or.inl ⟨q, e, d, hq, hq2, he, hd, hle⟩)
  have hMinus : ∀ q e d : ℕ, q.Prime → q ≠ 2 → e ≠ 0 →
      3 * (c : ℤ) - 2 = (d : ℤ) * (q : ℤ) ^ e →
      13 * (15 * (a' : ℤ) - 1) < 5 * (5 * (a' : ℤ) + 4) * (d : ℤ) := by
    intro q e d hq hq2 he hd
    by_contra! hle
    exact hSmall b c a' b' ht ht' ha' hc610 (Or.inr ⟨q, e, d, hq, hq2, he, hd, hle⟩)
  exact hLarge b c a' b' ht ht' ha' hc610 hc4 hcard hmod hPlus hMinus

end OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R2_H1_R1
