import OMAReductions.R_mse_3206134_R1
import Mathlib

/-!
Two-adic, ten-adic, and small-product reduction for the five-coprime even-product regime

In `OMA.R_mse_3206134_R1.H2`, every factor of the progression is coprime to five, the step is a
multiple of five, and at least one factor is even. We eliminate all products below `10 ^ 12`
(`H1`), isolate the Legendre two-adic divisibility bound for odd-step progressions (`H2`),
connect palindromicity to reversed leading digit prefixes modulo `10 ^ k`, and split the remaining
products of at least thirteen decimal digits into the two non-overlapping step classes modulo ten:
`d % 10 = 5` (`H3`) and `d % 10 = 0` (`H4`), each enriched with its exact two-adic and ten-adic
prefix congruences.

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R1_H2_R1

open Finset OMA.S_mse_3206134

/-- No progression in the five-coprime even-product regime yields a palindrome below `10 ^ 12`. -/
def H1 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → (a % 2 = 0 ∨ d % 2 = 1) →
    a % 5 ≠ 0 → d % 5 = 0 →
    ∏ i ∈ range n, (a + i * d) < 10 ^ 12 →
    ¬ IsPalindrome (∏ i ∈ range n, (a + i * d))

/-- Legendre two-adic divisibility bound for products of odd-step arithmetic progressions. -/
def H2 : Prop :=
  ∀ n a d : ℕ, d % 2 = 1 →
    2 ^ (∑ m ∈ range n, n / 2 ^ (m + 1)) ∣ ∏ i ∈ range n, (a + i * d)

/-- Odd-step five-multiple progressions above `10 ^ 12` with Legendre two-adic prefix constraints. -/
def H3 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    10 ^ 12 ≤ ∏ i ∈ range n, (a + i * d) →
    13 ≤ (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
    2 ^ (∑ m ∈ range n, n / 2 ^ (m + 1)) ∣ ∏ i ∈ range n, (a + i * d) →
    (∏ i ∈ range n, (a + i * d)) % 2 = 0 →
    (∏ i ∈ range n, (a + i * d)) % 5 = a ^ n % 5 →
    (∀ k : ℕ,
      Nat.ofDigits 10 ((Nat.digits 10 (∏ i ∈ range n, (a + i * d))).reverse.take k) =
        (∏ i ∈ range n, (a + i * d)) % 10 ^ k) →
    (Even (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
      ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome (∏ i ∈ range n, (a + i * d))

/-- Ten-multiple step progressions above `10 ^ 12` with two-adic and second-order ten-adic constraints. -/
def H4 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 0 → a % 2 = 0 → a % 5 ≠ 0 →
    10 ^ 12 ≤ ∏ i ∈ range n, (a + i * d) →
    13 ≤ (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
    2 ^ n ∣ ∏ i ∈ range n, (a + i * d) →
    (∏ i ∈ range n, (a + i * d)) % (5 * 2 ^ n) = a ^ n % (5 * 2 ^ n) →
    (∏ i ∈ range n, (a + i * d)) % d ^ 2 =
      (a ^ n + (∑ i ∈ range n, i) * a ^ (n - 1) * d) % d ^ 2 →
    (∀ k : ℕ,
      Nat.ofDigits 10 ((Nat.digits 10 (∏ i ∈ range n, (a + i * d))).reverse.take k) =
        (∏ i ∈ range n, (a + i * d)) % 10 ^ k) →
    (Even (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length →
      ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome (∏ i ∈ range n, (a + i * d))

theorem ofDigits_reverse_take_eq_mod {m : ℕ} (hpal : IsPalindrome m) (k : ℕ) :
    Nat.ofDigits 10 ((Nat.digits 10 m).reverse.take k) = m % 10 ^ k := by
  unfold IsPalindrome at hpal
  rw [hpal]
  exact (Nat.self_mod_pow_eq_ofDigits_take k m (by decide)).symm

theorem thirteen_le_digits_length {m : ℕ} (hm : 10 ^ 12 ≤ m) :
    13 ≤ (Nat.digits 10 m).length := by
  by_contra h
  have hle : (Nat.digits 10 m).length ≤ 12 := by omega
  rw [Nat.digits_length_le_iff (by decide : 1 < 10) m] at hle
  omega

theorem prod_mod_five (n a d : ℕ) (hd5 : d % 5 = 0) :
    (∏ i ∈ range n, (a + i * d)) % 5 = a ^ n % 5 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, pow_succ, Nat.mul_mod, ih]
    have hstep : (a + n * d) % 5 = a % 5 := by
      rw [Nat.add_mod, Nat.mul_mod, hd5]
      simp
    rw [hstep, ← Nat.mul_mod]

theorem two_pow_dvd_of_even (n a d : ℕ) (ha2 : a % 2 = 0) (hd2 : d % 2 = 0) :
    2 ^ n ∣ ∏ i ∈ range n, (a + i * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, pow_succ]
    refine Nat.mul_dvd_mul ih ?_
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, ha2, hd2]
    simp

theorem prod_mod_five_mul_two_pow (n a d : ℕ) (ha2 : a % 2 = 0) (hd10 : d % 10 = 0) :
    (∏ i ∈ range n, (a + i * d)) % (5 * 2 ^ n) = a ^ n % (5 * 2 ^ n) := by
  have h5 : (∏ i ∈ range n, (a + i * d)) ≡ a ^ n [MOD 5] :=
    prod_mod_five n a d (by omega)
  have h2p : 2 ^ n ∣ ∏ i ∈ range n, (a + i * d) :=
    two_pow_dvd_of_even n a d ha2 (by omega)
  have h2a : 2 ^ n ∣ a ^ n := by
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero ha2
    rw [mul_pow]
    exact dvd_mul_right (2 ^ n) (k ^ n)
  have h2 : (∏ i ∈ range n, (a + i * d)) ≡ a ^ n [MOD 2 ^ n] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_zero_of_dvd h2p, Nat.mod_eq_zero_of_dvd h2a]
  have hcop : Nat.Coprime 5 (2 ^ n) := (by decide : Nat.Coprime 5 2).pow_right n
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h5, h2⟩

theorem prod_succ_mod_sq (m a d : ℕ) :
    (∏ i ∈ range (m + 1), (a + i * d)) % d ^ 2 =
      (a ^ (m + 1) + (∑ i ∈ range (m + 1), i) * a ^ m * d) % d ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmod : (∏ i ∈ range (m + 1), (a + i * d)) ≡
        a ^ (m + 1) + (∑ i ∈ range (m + 1), i) * a ^ m * d [MOD d ^ 2] := ih
    rw [prod_range_succ (fun i => a + i * d) (m + 1), sum_range_succ (fun i => i) (m + 1)]
    have hmul : (∏ i ∈ range (m + 1), (a + i * d)) * (a + (m + 1) * d) ≡
        (a ^ (m + 1) + (∑ i ∈ range (m + 1), i) * a ^ m * d) * (a + (m + 1) * d) [MOD d ^ 2] :=
      hmod.mul_right (a + (m + 1) * d)
    have hring : (a ^ (m + 1) + (∑ i ∈ range (m + 1), i) * a ^ m * d) * (a + (m + 1) * d) =
        (a ^ (m + 2) + ((∑ i ∈ range (m + 1), i) + (m + 1)) * a ^ (m + 1) * d) +
          ((∑ i ∈ range (m + 1), i) * (m + 1) * a ^ m) * d ^ 2 := by ring
    unfold Nat.ModEq at hmul
    rw [hmul, hring, Nat.add_mul_mod_self_right]

theorem prod_mod_sq {n : ℕ} (hn : 1 ≤ n) (a d : ℕ) :
    (∏ i ∈ range n, (a + i * d)) % d ^ 2 =
      (a ^ n + (∑ i ∈ range n, i) * a ^ (n - 1) * d) % d ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using prod_succ_mod_sq m a d

theorem prod_even_of_odd_step {n a d : ℕ} (hn : 2 ≤ n) (hd : d % 2 = 1) :
    (∏ i ∈ range n, (a + i * d)) % 2 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  by_cases ha : a % 2 = 0
  · have h0 : 2 ∣ a + 0 * d := by
      simpa using Nat.dvd_of_mod_eq_zero ha
    exact h0.trans (dvd_prod_of_mem (fun i => a + i * d) (mem_range.mpr (by omega)))
  · have h1 : 2 ∣ a + 1 * d := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    exact h1.trans (dvd_prod_of_mem (fun i => a + i * d) (mem_range.mpr (by omega)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3206134_R1.H2 := by
  intro h1 h2 h3 h4 n a d hn ha hd hpar ha5 hd5 h11 hpal
  by_cases hsmall : ∏ i ∈ range n, (a + i * d) < 10 ^ 12
  · exact h1 n a d hn ha hd hpar ha5 hd5 hsmall hpal
  have hlarge : 10 ^ 12 ≤ ∏ i ∈ range n, (a + i * d) := by omega
  have hlen13 : 13 ≤ (Nat.digits 10 (∏ i ∈ range n, (a + i * d))).length :=
    thirteen_le_digits_length hlarge
  have hpref : ∀ k : ℕ,
      Nat.ofDigits 10 ((Nat.digits 10 (∏ i ∈ range n, (a + i * d))).reverse.take k) =
        (∏ i ∈ range n, (a + i * d)) % 10 ^ k :=
    ofDigits_reverse_take_eq_mod hpal
  by_cases hd2 : d % 2 = 1
  · exact h3 n a d hn ha hd (by omega) ha5 hlarge hlen13 (h2 n a d hd2)
      (prod_even_of_odd_step (by omega) hd2) (prod_mod_five n a d hd5) hpref h11 hpal
  · have ha2 : a % 2 = 0 := by omega
    have hd10 : d % 10 = 0 := by omega
    exact h4 n a d hn ha hd hd10 ha2 ha5 hlarge hlen13
      (two_pow_dvd_of_even n a d ha2 (by omega))
      (prod_mod_five_mul_two_pow n a d ha2 hd10)
      (prod_mod_sq (by omega) a d) hpref h11 hpal

end OMA.R_mse_3206134_R1_H2_R1
