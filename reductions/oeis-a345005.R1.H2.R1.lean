import OMAReductions.R_oeis_a345005_R1

/-! Remove all odd 3-adic depths and force a divisor at every even depth.
The integer is first split into its full 3-power and a coprime cofactor. -/

namespace OMA.R_oeis_a345005_R1_H2_R1

private theorem sigma_three (e : ℕ) :
    ArithmeticFunction.sigma 1 (3 ^ e) = ∑ j ∈ Finset.range (e + 1), (3 : ℕ) ^ j := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow (by decide : Nat.Prime 3) e,
    Finset.sum_map]
  simp

private theorem sigma_three_step (e : ℕ) :
    ArithmeticFunction.sigma 1 (3 ^ (e + 2)) =
      ArithmeticFunction.sigma 1 (3 ^ e) + 4 * 3 ^ (e + 1) := by
  rw [sigma_three, sigma_three, show e + 2 + 1 = ((e + 1) + 1) + 1 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ, pow_succ (3 : ℕ) (e + 1)]
  ring

private theorem sigma_three_mod4 (e : ℕ) :
    ArithmeticFunction.sigma 1 (3 ^ e) % 4 = if e % 2 = 0 then 1 else 0 := by
  induction e using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [sigma_three]
    norm_num [Finset.sum_range_succ]
  | more e ih _ =>
    rw [sigma_three_step]
    have hmod : (e + 2) % 2 = e % 2 := by omega
    rw [hmod, ← ih]
    omega

/-- Small even 3-adic depths, with the resulting divisor already forced. -/
def H1 : Prop :=
  ∀ k : ℕ, 45 ≤ k → k % 36 = 9 → ¬ Squarefree k →
    ∀ e : ℕ, e = k.factorization 3 → 2 ≤ e → e < 12 → e % 2 = 0 →
      ArithmeticFunction.sigma 1 (3 ^ e) ∣ k →
        ArithmeticFunction.sigma 1 k ≠ 2 * k

/-- Deep even 3-adic depths, with the same forced divisor condition. -/
def H2 : Prop :=
  ∀ k : ℕ, 45 ≤ k → k % 36 = 9 → ¬ Squarefree k →
    ∀ e : ℕ, e = k.factorization 3 → 12 ≤ e → e % 2 = 0 →
      ArithmeticFunction.sigma 1 (3 ^ e) ∣ k →
        ArithmeticFunction.sigma 1 k ≠ 2 * k

theorem main : H1 → H2 → OMA.R_oeis_a345005_R1.H2 := by
  intro hsmall hdeep k hk hm hsq hperf
  have hp : Nat.Prime 3 := by decide
  have hk0 : k ≠ 0 := by omega
  let e := k.factorization 3
  have h9 : (3 : ℕ) ^ 2 ∣ k := by
    change 9 ∣ k
    exact ⟨4 * (k / 36) + 1, by omega⟩
  have hle : 2 ≤ e := (hp.pow_dvd_iff_le_factorization hk0).mp h9
  have hsplit : 3 ^ e * (k / 3 ^ e) = k := Nat.ordProj_mul_ordCompl_eq_self k 3
  have hcop : (3 ^ e).Coprime (k / 3 ^ e) := (Nat.coprime_ordCompl hp hk0).pow_left e
  have hdvd : ArithmeticFunction.sigma 1 (3 ^ e) ∣ 2 * k := by
    rw [← hperf, ← hsplit, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact dvd_mul_right _ _
  have hlocal := sigma_three_mod4 e
  have he : e % 2 = 0 := by
    by_contra h
    rw [if_neg h] at hlocal
    have h4 : 4 ∣ ArithmeticFunction.sigma 1 (3 ^ e) := Nat.dvd_of_mod_eq_zero hlocal
    have hh := Nat.mod_eq_zero_of_dvd (dvd_trans h4 hdvd)
    omega
  rw [if_pos he] at hlocal
  have hc : (ArithmeticFunction.sigma 1 (3 ^ e)).Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
      have hh := Nat.mod_eq_zero_of_dvd h
      omega)).symm
  have hforced := hc.dvd_of_dvd_mul_left hdvd
  by_cases h : 12 ≤ e
  · exact hdeep k hk hm hsq e rfl h he hforced hperf
  · exact hsmall k hk hm hsq e rfl hle (by omega) he hforced hperf

end OMA.R_oeis_a345005_R1_H2_R1
