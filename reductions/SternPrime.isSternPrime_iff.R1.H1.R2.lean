import OMAReductions.R_SternPrime_isSternPrime_iff_R1

-- Reduction SternPrime.isSternPrime_iff.R1.H1.R2 of step SternPrime.isSternPrime_iff.R1.H1
-- Credit: @Alewawa

/-!
# Stern prime exhaustiveness by residue classes

The finite check covers primes up to 1493. The two hypotheses cover the remaining
prime inputs in the classes 1 and 2 modulo 3.
-/

namespace OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2

/-- For primes in the class 1 modulo 3, exclude the summand 5 and
search square shifts whose difference is coprime to 5. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 1493 < q → q % 3 = 1 →
    (¬ ∃ b : ℕ, 0 < b ∧ q = 5 + 2 * b ^ 2) →
    ∃ b : ℕ, 0 < b ∧ (2 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 2 * b ^ 2).Prime

/-- For primes in the class 2 modulo 3, exclude the summands 3 and 5 and
search square shifts with square parameter divisible by 3. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 1493 < q → q % 3 = 2 →
    (¬ ∃ b : ℕ, 0 < b ∧ q = 3 + 2 * b ^ 2) →
    (¬ ∃ b : ℕ, 0 < b ∧ q = 5 + 2 * b ^ 2) →
    ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime

private def primeTest (n : ℕ) : Bool :=
  @decide n.Prime (Nat.decidablePrime' n)

private theorem primeTest_eq_true (n : ℕ) : primeTest n = true ↔ n.Prime :=
  @decide_eq_true_iff n.Prime (Nat.decidablePrime' n)

private def smallCheck (q : ℕ) : Bool :=
  !primeTest q || ([2, 3, 17, 137, 227, 977, 1187, 1493] : List ℕ).contains q ||
    (List.range 27).any (fun b => primeTest (q - 2 * (b + 1) ^ 2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem smallCheck_all : (List.range 1494).all smallCheck = true := by
  decide +kernel

private theorem small_range (q : ℕ) (hsmall : q < 1494) (hq : SternPrime.IsSternPrime q) :
    q ∈ ([2, 3, 17, 137, 227, 977, 1187, 1493] : List ℕ) := by
  have hc := List.all_eq_true.mp smallCheck_all q (List.mem_range.mpr hsmall)
  have hprime := (primeTest_eq_true q).mpr hq.1
  simp only [smallCheck, hprime, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hc
  rcases hc with hmem | hwitness
  · simpa using hmem
  · obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hwitness
    have hp := (primeTest_eq_true _).mp hb
    have hp_pos := hp.pos
    exact (hq.2 ⟨q - 2 * (b + 1) ^ 2, b + 1, hp, by omega, by omega⟩).elim

theorem main : H1 → H2 → OMA.R_SternPrime_isSternPrime_iff_R1.H1 := by
  intro h1 h2 q hq
  by_cases hsmall : q < 1494
  · simpa using small_range q hsmall hq
  exfalso
  have hlarge : 1493 < q := by omega
  have hmod : q % 3 ≠ 0 := by
    intro hz
    have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero hz
    have heq : (3 : ℕ) = q := (Nat.dvd_prime_two_le hq.1 (by decide)).mp hdvd
    omega
  have h5 : ¬ ∃ b : ℕ, 0 < b ∧ q = 5 + 2 * b ^ 2 := by
    rintro ⟨b, hb, heq⟩
    exact hq.2 ⟨5, b, by decide, hb, heq⟩
  apply hq.2
  by_cases hclass : q % 3 = 1
  · obtain ⟨b, hb, _, hp⟩ := h1 q hq.1 hlarge hclass h5
    have hp_pos := hp.pos
    exact ⟨q - 2 * b ^ 2, b, hp, hb, by omega⟩
  · have hclass₂ : q % 3 = 2 := by omega
    have h3 : ¬ ∃ b : ℕ, 0 < b ∧ q = 3 + 2 * b ^ 2 := by
      rintro ⟨b, hb, heq⟩
      exact hq.2 ⟨3, b, by decide, hb, heq⟩
    obtain ⟨b, hb, _, hp⟩ := h2 q hq.1 hlarge hclass₂ h3 h5
    have hp_pos := hp.pos
    refine ⟨q - 18 * b ^ 2, 3 * b, hp, by omega, ?_⟩
    calc
      q = (q - 18 * b ^ 2) + 18 * b ^ 2 := by omega
      _ = (q - 18 * b ^ 2) + 2 * (3 * b) ^ 2 := by ring

end OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2
