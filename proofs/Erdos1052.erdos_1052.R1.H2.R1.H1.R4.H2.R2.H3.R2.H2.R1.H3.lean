import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2_H2_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R2.H3.R2.H2.R1.H3: three consequences of the balance equation
`∏ p ∈ n.primeFactors, (1 + p ^ v_p(n)) = 2 n` for a unitary perfect `n` with `a = v₂(n) ≥ 10`:
the abundancy identity `∏ p ≠ 2, (1 + 1 / p ^ v_p(n)) = 2 · 2 ^ a / (2 ^ a + 1)`; for every odd prime
`q ∣ n`, `q ^ v_q(n)` divides `(1 + 2 ^ a)` times the product of the factors at the other odd primes;
and the counting bound `#odd primes + #{v_p = 1, p ≡ 3 mod 4} + #{v_p = 1, p ≡ 7 mod 8} ≤ a + 1`.

The balance equation (`prod_eq_two_mul`) and `∏ p ∈ n.primeFactors, p ^ v_p(n) = n`
(`prod_primeFactors_pow_self`) are in the ancestor reduction `Erdos1052.erdos_1052.R1`, imported
through the parent chain. Dividing one by the other gives the identity. For the divisibility,
`q ^ v_q(n) ∣ 2 n = (1 + q ^ v_q(n)) * (the rest)` and `q ^ v_q(n)` is coprime to `1 + q ^ v_q(n)`.
For the count, taking `v₂` of the balance equation gives `a + 1 = ∑ p ≠ 2, v₂(1 + p ^ v_p(n))`, and
each term is at least `1`, at least `2` when `v_p(n) = 1` and `p ≡ 3 mod 4`, and at least `3` when
moreover `p ≡ 7 mod 8`.
-/

namespace OMA.E1052H3R2H2R1H3

theorem padicValNat_two_prod (g : ℕ → ℕ) :
    ∀ S : Finset ℕ, (∀ p ∈ S, g p ≠ 0) →
      padicValNat 2 (∏ p ∈ S, g p) = ∑ p ∈ S, padicValNat 2 (g p) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert x S hx ih =>
    intro hg
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hS : ∀ p ∈ S, g p ≠ 0 := fun p hp => hg p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      padicValNat.mul (hg x (Finset.mem_insert_self x S)) (Finset.prod_ne_zero_iff.mpr hS), ih hS]

end OMA.E1052H3R2H2R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H3_R2_H2_R1.H3 := by
  intro n hn _ _ _ _ _ ha
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := by
    have h := (padicValNat_dvd_iff_le (p := 2) hpos.ne').mpr (by omega : 1 ≤ padicValNat 2 n)
    simpa using h
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩
  have hodd2 : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
    have h2a : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    omega
  have hsplitP :=
    Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
  rw [hbal, hfac2] at hsplitP
  have hsplitS :=
    Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem
  rw [hself, hfac2] at hsplitS
  have hne : ∀ p ∈ n.primeFactors.erase 2, 1 + p ^ n.factorization p ≠ 0 :=
    fun _ _ => by positivity
  have hPne : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hne
  refine ⟨?_, ?_, ?_⟩
  · -- the abundancy identity
    have hB : ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p ≠ 0 := by
      intro h
      rw [h, mul_zero] at hsplitS
      omega
    have hq : ∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
        ((∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) : ℕ) : ℚ) /
          ((∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p : ℕ) : ℚ) := by
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).ne_zero
      have hpq : (p : ℚ) ^ n.factorization p ≠ 0 := by positivity
      push_cast
      rw [add_div, div_self hpq, add_comm]
    have hkey : (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
        2 * 2 ^ padicValNat 2 n * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
      rw [hsplitP, mul_assoc, hsplitS]
    have hden : (2 : ℚ) ^ padicValNat 2 n + 1 ≠ 0 := by positivity
    rw [hq, div_eq_div_iff (Nat.cast_ne_zero.mpr hB) hden]
    generalize ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = A at hkey ⊢
    generalize ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = B at hkey ⊢
    have hc := congrArg (Nat.cast : ℕ → ℚ) hkey
    push_cast at hc
    linear_combination hc
  · -- the divisibility
    intro q hq
    have hqmem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hqmem
    have hk : 1 ≤ n.factorization q :=
      (Nat.Prime.dvd_iff_one_le_factorization hqp hpos.ne').mp hqn
    have hsplitQ :=
      Finset.mul_prod_erase (n.primeFactors.erase 2) (fun p => 1 + p ^ n.factorization p) hq
    have h2n' : (1 + q ^ n.factorization q) * ((1 + 2 ^ padicValNat 2 n) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) = 2 * n := by
      rw [← hsplitP, ← hsplitQ]
      ring
    have hqk : q ^ n.factorization q ∣ (1 + q ^ n.factorization q) * ((1 + 2 ^ padicValNat 2 n) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) := by
      rw [h2n']
      exact (Nat.ordProj_dvd n q).trans (dvd_mul_left n 2)
    have hcq : Nat.Coprime q (1 + q ^ n.factorization q) := by
      rw [Nat.Prime.coprime_iff_not_dvd hqp]
      intro h
      have h1 : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
      rw [add_comm] at h
      have h3 := (Nat.dvd_add_right h1).mp h
      exact hqp.one_lt.ne' (Nat.dvd_one.mp h3)
    exact (Nat.Coprime.pow_left _ hcq).dvd_of_dvd_mul_left hqk
  · -- the counting bound
    have hsum : padicValNat 2 n + 1 =
        ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) := by
      have hv := congrArg (padicValNat 2) hsplitP
      rw [padicValNat.mul (by positivity) hPne, padicValNat.mul (by norm_num) hpos.ne',
        padicValNat.self (by norm_num)] at hv
      have hodd0 : padicValNat 2 (1 + 2 ^ padicValNat 2 n) = 0 :=
        padicValNat.eq_zero_of_not_dvd hodd2
      rw [hodd0, zero_add, OMA.E1052H3R2H2R1H3.padicValNat_two_prod _ _ hne] at hv
      omega
    have hterm : ∀ p ∈ n.primeFactors.erase 2,
        1 + (if n.factorization p = 1 ∧ p % 4 = 3 then 1 else 0) +
          (if n.factorization p = 1 ∧ p % 8 = 7 then 1 else 0) ≤
          padicValNat 2 (1 + p ^ n.factorization p) := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hpodd : Odd p := hpp.odd_of_ne_two hp2
      have hne1 : 1 + p ^ n.factorization p ≠ 0 := by positivity
      have hev : 2 ∣ 1 + p ^ n.factorization p :=
        even_iff_two_dvd.mp (Odd.add_odd odd_one (hpodd.pow))
      have h1le : 1 ≤ padicValNat 2 (1 + p ^ n.factorization p) :=
        one_le_padicValNat_of_dvd hne1 hev
      by_cases h1 : n.factorization p = 1 ∧ p % 4 = 3
      · by_cases h2 : n.factorization p = 1 ∧ p % 8 = 7
        · rw [if_pos h1, if_pos h2]
          have h8 : 2 ^ 3 ∣ 1 + p ^ n.factorization p := by
            rw [h1.1, pow_one]
            have := h2.2
            exact Nat.dvd_of_mod_eq_zero (by norm_num; omega)
          have := (padicValNat_dvd_iff_le hne1).mp h8
          omega
        · rw [if_pos h1, if_neg h2]
          have h4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by
            rw [h1.1, pow_one]
            have := h1.2
            exact Nat.dvd_of_mod_eq_zero (by norm_num; omega)
          have := (padicValNat_dvd_iff_le hne1).mp h4
          omega
      · have h2 : ¬ (n.factorization p = 1 ∧ p % 8 = 7) := by
          rintro ⟨he, h7⟩
          exact h1 ⟨he, by omega⟩
        rw [if_neg h1, if_neg h2]
        omega
    rw [hsum, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm
