import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R6.H2.R3.H2.R2.H3.R1 of step Erdos1052.erdos_1052.R6.H2.R3.H2.R2.H3
-- Credit: @TheBarLab

/-!
# Sharp `v₂(n) ≥ 6` Upgrade and 3-Adic Parity Split with Forced `q ≡ 2 (mod 3)` Supplier (`R6.H2.R3.H2.R2.H3.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2.H3` (`9 ∣ n`, `5 ≤ ω(n)`, `3 ≤ v₂(n)`,
exact 2-adic and 3-adic conservation) by proving unconditionally:

1. **Mod-3 parity law for `1 + 2^a` (`three_dvd_one_add_two_pow_of_odd`,
   `not_three_dvd_one_add_two_pow_of_even`)**:
   `Odd a → 3 ∣ 1 + 2 ^ a`, whereas `Even a → ¬ 3 ∣ 1 + 2 ^ a` and `(1 + 2 ^ a).factorization 3 = 0`.
2. **Forced odd `3`-supplier in the even-`v₂` regime (`exists_odd_three_supplier_of_even_v2`)**:
   When `Even (padicValNat 2 n)` and `2 ≤ n.factorization 3`, exact 3-adic conservation
   `∑ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p).factorization 3 = n.factorization 3`
   loses the `p = 2` contribution (`= 0`), forcing an odd prime `q ∈ (n.primeFactors.erase 2).erase 3`
   with `3 ∣ 1 + q ^ n.factorization q`, `q % 3 = 2`, and `Odd (n.factorization q)`.

This splits `OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2.H3` cleanly into:
- `H1`: Sharp unconditional `v₂(n) ≥ 6` theorem for every unitary perfect number with `5 ≤ ω(n)`;
- `H2`: Odd-`v₂` regime (`7 ≤ v₂(n)`, `Odd`, `3 ∣ 1 + 2^a`, `2 ≤ v₃(n)`, `5 ≤ ω(n)`, 2-adic & 3-adic balance);
- `H3`: Even-`v₂` regime (`6 ≤ v₂(n)`, `Even`, `¬ 3 ∣ 1 + 2^a`, forced odd supplier `q ≡ 2 (mod 3)` with
  odd exponent, `2 ≤ v₃(n)`, `5 ≤ ω(n)`, exact 2-adic & 3-adic balance).
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1

open scoped BigOperators
open Finset

/-- Sharp unconditional 2-adic lower bound for `ω(n) ≥ 5`: every unitary perfect number with at
least five distinct prime factors satisfies `6 ≤ padicValNat 2 n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card → 6 ≤ padicValNat 2 n

/-- Odd-`v₂` higher-`3` branch (`7 ≤ v₂(n)` odd, `3 ∣ 1 + 2^a`, `2 ≤ v₃(n)`, `5 ≤ ω(n)`, exact
2-adic and 3-adic conservation). -/
def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    2 ≤ n.factorization 3 → 5 ≤ n.primeFactors.card → 7 ≤ a → Odd a → 3 ∣ 1 + 2 ^ a →
    (2 ^ a + 1) ∣ n / 2 ^ a →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) = a + 1 →
    (∑ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p).factorization 3) =
      n.factorization 3 →
    a ≤ A₁

/-- Even-`v₂` higher-`3` branch (`6 ≤ v₂(n)` even, `¬ 3 ∣ 1 + 2^a`, forced odd `q ≡ 2 (mod 3)`
supplier with odd exponent dividing `n`, `2 ≤ v₃(n)`, `5 ≤ ω(n)`, exact 2-adic & 3-adic balance). -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    2 ≤ n.factorization 3 → 5 ≤ n.primeFactors.card → 6 ≤ a → Even a → ¬ 3 ∣ 1 + 2 ^ a →
    (2 ^ a + 1) ∣ n / 2 ^ a →
    (∃ q ∈ (n.primeFactors.erase 2).erase 3,
      q % 3 = 2 ∧ Odd (n.factorization q) ∧ 3 ∣ 1 + q ^ n.factorization q) →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) = a + 1 →
    (∑ p ∈ (n.primeFactors.erase 3).erase 2, (1 + p ^ n.factorization p).factorization 3) =
      n.factorization 3 →
    a ≤ A₂

lemma pow_mod_three_eq_one_of_mod_one {p k : ℕ} (hp : p % 3 = 1) : p ^ k % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp]

lemma pow_mod_three_of_mod_two_even {p k : ℕ} (hp : p % 3 = 2) (hk : Even k) : p ^ k % 3 = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have hsq : p ^ 2 % 3 = 1 := by rw [pow_two, Nat.mul_mod, hp]
  rw [← two_mul, pow_mul]
  exact pow_mod_three_eq_one_of_mod_one hsq

lemma pow_mod_three_of_mod_two_odd {p k : ℕ} (hp : p % 3 = 2) (hk : Odd k) : p ^ k % 3 = 2 := by
  obtain ⟨m, rfl⟩ := hk
  have hev : p ^ (2 * m) % 3 = 1 := pow_mod_three_of_mod_two_even hp ⟨m, by ring⟩
  rw [pow_succ, Nat.mul_mod, hev, hp]

lemma three_dvd_one_add_two_pow_of_odd {a : ℕ} (ha : Odd a) : 3 ∣ 1 + 2 ^ a := by
  have h := pow_mod_three_of_mod_two_odd (by decide : 2 % 3 = 2) ha
  omega

lemma not_three_dvd_one_add_two_pow_of_even {a : ℕ} (ha : Even a) : ¬ 3 ∣ 1 + 2 ^ a := by
  have h := pow_mod_three_of_mod_two_even (by decide : 2 % 3 = 2) ha
  omega

lemma mod_three_two_and_odd_of_three_dvd_one_add_pow {q e : ℕ}
    (hq : q.Prime) (hq3 : q ≠ 3) (hd : 3 ∣ 1 + q ^ e) :
    q % 3 = 2 ∧ Odd e := by
  have hqmod : q % 3 = 1 ∨ q % 3 = 2 := by
    have hnd : ¬ 3 ∣ q := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h).symm
    omega
  rcases hqmod with h1 | h2
  · have := pow_mod_three_eq_one_of_mod_one (k := e) h1; omega
  · refine ⟨h2, ?_⟩
    rcases Nat.even_or_odd e with hev | hodd
    · have := pow_mod_three_of_mod_two_even h2 hev; omega
    · exact hodd

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2.H3 := by
  rintro h6 ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, fun n hn hv3 hω _ h2a hbal2 _ hbal3 => ?_⟩
  have ha6 : 6 ≤ padicValNat 2 n := h6 n hn hω
  rcases Nat.even_or_odd (padicValNat 2 n) with hev | hodd
  · have hnd : ¬ 3 ∣ 1 + 2 ^ padicValNat 2 n := not_three_dvd_one_add_two_pow_of_even hev
    have hfac2 : n.factorization 2 = padicValNat 2 n :=
      Nat.factorization_def n Nat.prime_two
    have h2term : (1 + 2 ^ n.factorization 2).factorization 3 = 0 := by
      rw [hfac2]
      exact Nat.factorization_eq_zero_of_not_dvd hnd
    have hbal3_er :
        ∑ p ∈ (n.primeFactors.erase 3).erase 2, (1 + p ^ n.factorization p).factorization 3 =
          n.factorization 3 := by
      by_cases h2mem : 2 ∈ n.primeFactors.erase 3
      · have hsum := Finset.add_sum_erase (n.primeFactors.erase 3)
          (fun p => (1 + p ^ n.factorization p).factorization 3) h2mem
        rw [h2term, zero_add] at hsum
        rw [hsum, hbal3]
      · rw [Finset.erase_eq_of_notMem h2mem, hbal3]
    have hex_q : ∃ q ∈ (n.primeFactors.erase 2).erase 3,
        q % 3 = 2 ∧ Odd (n.factorization q) ∧ 3 ∣ 1 + q ^ n.factorization q := by
      have hpos_sum : 0 < ∑ p ∈ (n.primeFactors.erase 3).erase 2,
          (1 + p ^ n.factorization p).factorization 3 := by omega
      obtain ⟨q, hqmem, hqpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum.ne'
      have hq3 : q ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hqmem)).1
      have hq2 : q ≠ 2 := (Finset.mem_erase.mp hqmem).1
      have hqpf : q ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hqmem)
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqpf
      have hdvd : 3 ∣ 1 + q ^ n.factorization q :=
        Nat.dvd_of_factorization_pos hqpos
      obtain ⟨hmod, hoddq⟩ := mod_three_two_and_odd_of_three_dvd_one_add_pow hqprime hq3 hdvd
      exact ⟨q, Finset.mem_erase.mpr ⟨hq3, Finset.mem_erase.mpr ⟨hq2, hqpf⟩⟩, hmod, hoddq, hdvd⟩
    exact (hA₂ n hn hv3 hω ha6 hev hnd h2a hex_q hbal2 hbal3_er).trans (le_max_right _ _)
  · have ha7 : 7 ≤ padicValNat 2 n := by obtain ⟨k, hk⟩ := hodd; omega
    have h3dvd : 3 ∣ 1 + 2 ^ padicValNat 2 n := three_dvd_one_add_two_pow_of_odd hodd
    exact (hA₁ n hn hv3 hω ha7 hodd h3dvd h2a hbal2 hbal3).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H3_R1
