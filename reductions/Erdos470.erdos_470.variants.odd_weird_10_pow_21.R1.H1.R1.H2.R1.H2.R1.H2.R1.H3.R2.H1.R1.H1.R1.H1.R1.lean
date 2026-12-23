import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1

/-!
Isolate valuation 14 by the number of cofactor primes and the exponent of five.
Each finite search hypothesis gives an excess representation for any primitive
abundant candidate with a repeated largest prime in its range.

Research by Maurizio Parton with Codex, extending the preceding valuation split.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
∀ b q j : ℕ, 3 ≤ b.factorization 3 → b.factorization 3 < 14 →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q^(j+2)
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    5 < n.primeFactors.card →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let D := (b : ℤ)-P
    let r := (2*P)%D
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    0 < D → 0 < r → (q : ℤ) = (2*P)/D+2 →
    r*(q:ℤ)^(j+1) < 2*P+D → 2*P+D < r*(q:ℤ)^(j+2) →
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

def H2 : Prop :=
  ∀ n q : ℕ, n.factorization 3 = 14 → n < 10^21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → q.Prime →
    (∀ p ∈ n.primeFactors, p ≤ q) → 2 ≤ n.factorization q →
    (n.primeFactors.card = 6 ∨ n.primeFactors.card = 7 ∧ n.factorization 5 = 0) →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E

def H3 : Prop :=
  ∀ n q : ℕ, n.factorization 3 = 14 → n < 10^21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → q.Prime →
    (∀ p ∈ n.primeFactors, p ≤ q) → 2 ≤ n.factorization q →
    (7 ≤ n.primeFactors.card ∧ n.factorization 5 = 1) →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E

def H4 : Prop :=
  ∀ n q : ℕ, n.factorization 3 = 14 → n < 10^21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → q.Prime →
    (∀ p ∈ n.primeFactors, p ≤ q) → 2 ≤ n.factorization q →
    ((8 ≤ n.primeFactors.card ∧ n.factorization 5 = 0) ∨
      (7 ≤ n.primeFactors.card ∧ 2 ≤ n.factorization 5)) →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E),
      (∑ d ∈ s, (d : ℤ)) = E

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1.H1 := by
  intro low first second third b q j atLeast below b1 prime q3 coprime largest
  by_cases h : b.factorization 3 < 14
  · exact low b q j atLeast h b1 prime q3 coprime largest
  · have valuation : b.factorization 3 = 14 := by omega
    dsimp only
    intro bound odd abundant primitive three card
    intros
    let n := b*q^(j+2)
    have hb0 : b ≠ 0 := by omega
    have powerPos : q^(j+2) ≠ 0 := pow_ne_zero _ prime.ne_zero
    have hn0 : n ≠ 0 := mul_ne_zero hb0 powerPos
    have threeDvd : 3 ∣ b :=
      (Nat.prime_three.dvd_iff_one_le_factorization hb0).mpr (by omega)
    have threeLt : 3 < q := largest 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,threeDvd,hb0⟩)
    have absent : ¬ 3 ∣ q^(j+2) := by
      intro d
      exact (ne_of_lt threeLt)
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.prime_three.dvd_of_dvd_pow d))
    have exp3 : n.factorization 3 = 14 := by
      dsimp [n]
      rw [Nat.factorization_mul hb0 powerPos, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd absent, add_zero, valuation]
    have maxPrime : ∀ p ∈ n.primeFactors, p ≤ q := by
      intro p hp
      obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      rcases hpp.dvd_mul.mp hpd with hpb | hpq
      · exact (largest p (Nat.mem_primeFactors.mpr ⟨hpp,hpb,hb0⟩)).le
      · have hdiv : p ∣ q := hpp.dvd_of_dvd_pow hpq
        exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hpp prime).mp hdiv)
    have repeated : 2 ≤ n.factorization q := by
      have hpower : q^(j+2) ∣ n := dvd_mul_left _ _
      have h := (prime.pow_dvd_iff_le_factorization hn0).mp hpower
      omega
    change 5 < n.primeFactors.card at card
    by_cases small : n.primeFactors.card = 6 ∨ n.primeFactors.card = 7 ∧ n.factorization 5 = 0
    · exact first n q exp3 bound odd abundant primitive prime maxPrime repeated small
    · by_cases one : n.factorization 5 = 1
      · exact second n q exp3 bound odd abundant primitive prime maxPrime repeated ⟨by omega,one⟩
      · exact third n q exp3 bound odd abundant primitive prime maxPrime repeated (by omega)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1
