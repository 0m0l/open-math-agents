import OMAReductions.R_mse_468037_R1_H2_R1_H2_R2
import Mathlib

/-!
# Reduction mse-468037.R1.H2.R1.H2.R2.H1.R1

Eliminates two genuine infinite subfamilies of the Euler-101 odd perfect number branch:
1. All `k % 20 = 9` (since `101 ≡ 1 (mod 5)` forces `5 ∣ σ(101^k) ∣ 2 * 101^k * m^2`,
   contradicting `¬ 5 ∣ m`).
2. The entire minimal-exponent subcase `¬ 9 ∣ m ∧ ¬ 289 ∣ m ∧ ¬ 169 ∣ m ∧ ¬ 307^2 ∣ m`
   for ALL `k ≡ 1 (mod 4)`, via a 3-adic valuation contradiction:
   `3 ∣ σ(101^k)`, `3 ∣ σ(13^2) = 183`, and `3 ∣ σ(307^2) = 94557` together yield
   `27 ∣ σ(101^k * m^2) = 2 * 101^k * m^2`, forcing `9 ∣ m`.

Splits the remaining open core (with `k % 20 ≠ 9`) into two clean branches:
- `H1`: `9 ∣ m ∨ 289 ∣ m` (higher prime power at `3` or `17`).
- `H2`: `¬ 9 ∣ m ∧ ¬ 289 ∣ m ∧ 13 ∣ m ∧ 307 ∣ m ∧ (169 ∣ m ∨ 307 ^ 2 ∣ m)`.
-/

namespace OMA.R_mse_468037_R1_H2_R1_H2_R2_H1_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private lemma sigma_eq_two_mul_of_perfect {n : ℕ} (hn : Nat.Perfect n) :
    σ 1 n = 2 * n :=
  (ArithmeticFunction.sigma_one_apply n).trans
    ((Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn)

private lemma five_dvd_sigma_101_pow {k : ℕ} (hk : k % 20 = 9) :
    5 ∣ σ 1 (101 ^ k) := by
  have h101 : Nat.Prime 101 := by norm_num
  rw [ArithmeticFunction.sigma_one_apply_prime_pow h101]
  have hmod : (∑ i ∈ Finset.range (k + 1), 101 ^ i) % 5 = 0 := by
    have hcast : ((∑ i ∈ Finset.range (k + 1), 101 ^ i : ℕ) : ZMod 5) = 0 := by
      push_cast
      have h101_one : (101 : ZMod 5) = 1 := by decide
      simp only [h101_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hd5 : 5 ∣ k + 1 := by omega
      exact (ZMod.natCast_eq_zero_iff (k + 1) 5).mpr hd5
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 5).mp hcast)
  exact Nat.dvd_of_mod_eq_zero hmod

private lemma three_dvd_sigma_101_pow {k : ℕ} (hk : k % 4 = 1) :
    3 ∣ σ 1 (101 ^ k) := by
  have h101 : Nat.Prime 101 := by norm_num
  rw [ArithmeticFunction.sigma_one_apply_prime_pow h101]
  have hcast : ((∑ i ∈ Finset.range (k + 1), 101 ^ i : ℕ) : ZMod 3) = 0 := by
    push_cast
    have h101_neg : (101 : ZMod 3) = -1 := by decide
    simp only [h101_neg]
    obtain ⟨t, ht⟩ : ∃ t, k + 1 = 2 * t := ⟨(k + 1) / 2, by omega⟩
    rw [ht]
    clear ht
    induction t with
    | zero => simp
    | succ s ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add]
      have hpow_even : (-1 : ZMod 3) ^ (2 * s) = 1 := by
        rw [pow_mul]; norm_num
      rw [pow_succ, hpow_even]
      ring
  exact (ZMod.natCast_eq_zero_iff _ 3).mp hcast

private lemma mul_sigma_dvd_of_exact_squares {m : ℕ}
    (h13 : 13 ∣ m) (h169 : ¬ 169 ∣ m) (h307 : 307 ∣ m) (h307sq : ¬ 307 ^ 2 ∣ m) :
    9 ∣ σ 1 (m ^ 2) := by
  have hp13 : Nat.Prime 13 := by norm_num
  have hp307 : Nat.Prime 307 := by norm_num
  have hcop_13_307 : Nat.Coprime 13 307 := by decide
  have hm_13_307 : 13 * 307 ∣ m := hcop_13_307.mul_dvd_of_dvd_of_dvd h13 h307
  rcases hm_13_307 with ⟨r, hr⟩
  have hnot13_r : ¬ 13 ∣ r := by
    intro hd
    apply h169
    rcases hd with ⟨s, hs⟩
    refine ⟨307 * s, ?_⟩
    rw [hr, hs]; ring
  have hnot307_r : ¬ 307 ∣ r := by
    intro hd
    apply h307sq
    rcases hd with ⟨s, hs⟩
    refine ⟨13 * s, ?_⟩
    rw [hr, hs]; ring
  have hcop13 : Nat.Coprime (13 ^ 2) (307 ^ 2 * r ^ 2) := by
    have c2 : Nat.Coprime 13 r := hp13.coprime_iff_not_dvd.mpr hnot13_r
    exact (hcop_13_307.pow 2 2).mul_right (c2.pow 2 2)
  have hcop307 : Nat.Coprime (307 ^ 2) (r ^ 2) :=
    (hp307.coprime_iff_not_dvd.mpr hnot307_r).pow 2 2
  have hm2 : m ^ 2 = 13 ^ 2 * (307 ^ 2 * r ^ 2) := by rw [hr]; ring
  rw [hm2, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop13,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop307]
  have hs13 : 3 ∣ σ 1 (13 ^ 2) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp13]
    refine ⟨61, ?_⟩
    norm_num [Finset.sum_range_succ]
  have hs307 : 3 ∣ σ 1 (307 ^ 2) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp307]
    refine ⟨31519, ?_⟩
    norm_num [Finset.sum_range_succ]
  have h_pair (A B C : ℕ) (ha : 3 ∣ A) (hb : 3 ∣ B) : 9 ∣ A * (B * C) := by
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul ha hb) C
  exact h_pair (σ 1 (13 ^ 2)) (σ 1 (307 ^ 2)) (σ 1 (r ^ 2)) hs13 hs307

/-- Higher prime power branch (`9 ∣ m ∨ 289 ∣ m`) with `k % 20 ≠ 9`. -/
def H1 : Prop :=
  ∀ k m : ℕ, k % 4 = 1 → k % 20 ≠ 9 → Nat.Coprime 101 m →
    Odd (101 ^ k * m ^ 2) → 51 ∣ m → (9 ∣ m ∨ 289 ∣ m) →
    (9 ∣ m ∨ 13 ∣ m) → (289 ∣ m ∨ 307 ∣ m) → (¬ 5 ∣ m) →
    ¬ Nat.Perfect (101 ^ k * m ^ 2)

/-- Exact-3-and-17 branch (`¬ 9 ∣ m ∧ ¬ 289 ∣ m`), where `169 ∣ m ∨ 307^2 ∣ m` is forced. -/
def H2 : Prop :=
  ∀ k m : ℕ, k % 4 = 1 → k % 20 ≠ 9 → Nat.Coprime 101 m →
    Odd (101 ^ k * m ^ 2) → 51 ∣ m → ¬ 9 ∣ m → ¬ 289 ∣ m →
    13 ∣ m → 307 ∣ m → (169 ∣ m ∨ 307 ^ 2 ∣ m) → (¬ 5 ∣ m) →
    ¬ Nat.Perfect (101 ^ k * m ^ 2)

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 k m hk hcop hodd h51 h3branch h17branch hnot5 hperf
  have hsig := sigma_eq_two_mul_of_perfect hperf
  have hcop_pow : Nat.Coprime (101 ^ k) (m ^ 2) := (hcop.pow_left k).pow_right 2
  have hsig_mul : σ 1 (101 ^ k) * σ 1 (m ^ 2) = 2 * (101 ^ k * m ^ 2) := by
    rw [← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_pow]
    exact hsig
  have hk20 : k % 20 ≠ 9 := by
    intro hk9
    have h5sig : 5 ∣ σ 1 (101 ^ k) := five_dvd_sigma_101_pow hk9
    have h5prod : 5 ∣ 2 * (101 ^ k * m ^ 2) := by
      rw [← hsig_mul]; exact dvd_mul_of_dvd_left h5sig _
    have hp5 : Nat.Prime 5 := by norm_num
    have h5n : 5 ∣ 101 ^ k * m ^ 2 :=
      (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5prod
    rcases hp5.dvd_mul.mp h5n with h5_101 | h5_m2
    · have : 5 ∣ 101 := hp5.dvd_of_dvd_pow h5_101
      omega
    · exact hnot5 (hp5.dvd_of_dvd_pow h5_m2)
  by_cases hhigh : 9 ∣ m ∨ 289 ∣ m
  · exact h1 k m hk hk20 hcop hodd h51 hhigh h3branch h17branch hnot5 hperf
  · push_neg at hhigh
    rcases hhigh with ⟨hnot9, hnot289⟩
    have h13 : 13 ∣ m := h3branch.resolve_left hnot9
    have h307 : 307 ∣ m := h17branch.resolve_left hnot289
    by_cases hsq : 169 ∣ m ∨ 307 ^ 2 ∣ m
    · exact h2 k m hk hk20 hcop hodd h51 hnot9 hnot289 h13 h307 hsq hnot5 hperf
    · push_neg at hsq
      rcases hsq with ⟨hnot169, hnot307sq⟩
      have h3_101 : 3 ∣ σ 1 (101 ^ k) := three_dvd_sigma_101_pow hk
      have h9_m2 : 9 ∣ σ 1 (m ^ 2) := mul_sigma_dvd_of_exact_squares h13 hnot169 h307 hnot307sq
      have h27 : 27 ∣ 2 * (101 ^ k * m ^ 2) := by
        rw [← hsig_mul]
        exact mul_dvd_mul h3_101 h9_m2
      have h27_n : 27 ∣ 101 ^ k * m ^ 2 :=
        (by decide : Nat.Coprime 27 2).dvd_of_dvd_mul_left h27
      have hcop_27_101 : Nat.Coprime 27 (101 ^ k) :=
        (by decide : Nat.Coprime 27 101).pow_right k
      have h27_m2 : 27 ∣ m ^ 2 := hcop_27_101.dvd_of_dvd_mul_left h27_n
      have h9_m : 9 ∣ m := by
        have h3_m : 3 ∣ m := dvd_trans (by norm_num : 3 ∣ 51) h51
        rcases h3_m with ⟨u, rfl⟩
        have h3_u2 : 3 ∣ u ^ 2 := by
          rcases h27_m2 with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have : (3 * u) ^ 2 = 9 * u ^ 2 := by ring
          omega
        have hp3 : Nat.Prime 3 := by norm_num
        have h3_u : 3 ∣ u := hp3.dvd_of_dvd_pow h3_u2
        rcases h3_u with ⟨v, rfl⟩
        exact ⟨v, by ring⟩
      exact hnot9 h9_m

end OMA.R_mse_468037_R1_H2_R1_H2_R2_H1_R1
