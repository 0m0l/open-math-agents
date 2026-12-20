import OMAReductions.R_oeis_a391938_R3

/-!
Reduction of oeis-a391938.R3.H3.
Credit: @kimihiro64

A cofactor divisible by four has an even arithmetic derivative, so the
equation would force the output to be even. A NoPP output then has exactly
one factor of two and its primorial logarithm is odd, a contradiction.
-/

namespace OMA.R_oeis_a391938_R3_H3_R1

open OMA.S_oeis_a391938 Nat Finset

private theorem even_derivative_of_four (b : ℕ) (h : 4 ∣ b) :
    2 ∣ arithDeriv b := by
  unfold arithDeriv
  apply Finset.dvd_sum
  intro p hp
  apply dvd_mul_of_dvd_right
  by_cases ht : p = 2
  · subst p
    exact Nat.dvd_div_of_mul_dvd h
  · have hp' := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have h2 : 2 ∣ b := (by decide : 2 ∣ (4 : ℕ)).trans h
    rw [← Nat.div_mul_cancel hpd] at h2
    rcases Nat.prime_two.dvd_mul.mp h2 with hq | hq
    · exact hq
    · exact (ht ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp').mp hq).symm).elim

private theorem odd_log_of_even (k : ℕ) (h : NoPP k) (he : 2 ∣ k) :
    ¬ 2 ∣ primorialLog k := by
  have hk : k ≠ 0 := by
    intro hz
    subst k
    exact h 2 Nat.prime_two (dvd_zero _)
  have hmem : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he, hk⟩
  have hpos : 0 < k.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hk he
  have hlt : ¬ 2 ≤ k.factorization 2 := fun hf =>
    h 2 Nat.prime_two ((Nat.prime_two.pow_dvd_iff_le_factorization hk).mpr hf)
  have hfac : k.factorization 2 = 1 := by omega
  have htail : 2 ∣ ∑ p ∈ k.primeFactors.erase 2, k.factorization p * primorial (p-1) := by
    apply Finset.dvd_sum
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
    have hge := (Nat.prime_of_mem_primeFactors hp).two_le
    exact dvd_mul_of_dvd_right (Nat.prime_two.dvd_primorial_iff.mpr (by omega)) _
  intro hd
  unfold primorialLog at hd
  rw [← Finset.add_sum_erase _ _ hmem, hfac,
    show primorial (2-1) = 1 by decide, one_mul] at hd
  exact (by decide : ¬ 2 ∣ (1 : ℕ)) ((Nat.dvd_add_iff_left htail).mpr hd)

/-- Every cofactor divisible by four is impossible in the repeated-prime branch. -/
theorem four_excluded (k b q : ℕ) (hk : NoPP k) (hb : 4 ∣ b)
    (hl : primorialLog k = q^(k.factorization q+1)*b) :
    k ≠ q^(k.factorization q) * ((k.factorization q+1)*b + q*arithDeriv b) := by
  intro he
  have hb2 : 2 ∣ b := (by decide : 2 ∣ (4 : ℕ)).trans hb
  have hk2 : 2 ∣ k := by
    rw [he]
    exact dvd_mul_of_dvd_right
      (dvd_add (dvd_mul_of_dvd_right hb2 _)
        (dvd_mul_of_dvd_right (even_derivative_of_four b hb) _)) _
  apply odd_log_of_even k hk hk2
  rw [hl]
  exact dvd_mul_of_dvd_right hb2 _

/-- The cofactor is odd. -/
def H1 : Prop :=
  ∀ k b q : ℕ, NoPP k → q.Prime → q ∣ k → ¬ q ∣ b →
    Odd b → let e := k.factorization q
    e+1 < q → primorialLog k = q^(e+1)*b →
    k ≠ q^e * ((e+1)*b + q*arithDeriv b)

/-- The cofactor is even but not divisible by four. -/
def H2 : Prop :=
  ∀ k b q : ℕ, NoPP k → q.Prime → q ∣ k → ¬ q ∣ b →
    b % 4 = 2 → let e := k.factorization q
    e+1 < q → primorialLog k = q^(e+1)*b →
    k ≠ q^e * ((e+1)*b + q*arithDeriv b)

theorem main : H1 → H2 → OMA.R_oeis_a391938_R3.H3 := by
  intro h1 h2 k b q hk hq hqk hqb
  dsimp only
  intro he hl
  by_cases hb : 4 ∣ b
  · exact four_excluded k b q hk hb hl
  by_cases ho : Odd b
  · exact h1 k b q hk hq hqk hqb ho he hl
  · rw [Nat.odd_iff] at ho
    exact h2 k b q hk hq hqk hqb (by omega) he hl

end OMA.R_oeis_a391938_R3_H3_R1
