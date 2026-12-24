import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2

/-!
# Unitary Product, Dyadic Factor Transfer, and Mod-4 2-adic Surplus Reduction

Splits Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H3 into four components:
1. H1: Subbarao-Warren unitary divisor product formula and parity (every unitary perfect number
   is positive, even, and satisfies prod (1 + p ^ v_p(n)) = 2 * n).
2. H2: Dyadic factor transfer (2 ^ v_2(n) + 1 divides the odd part n / 2 ^ v_2(n)) and exact
   2-adic valuation balance over the odd prime factors.
3. H3: Mod-4 2-adic surplus cardinality bound counting primes 3 mod 4 with odd exponent twice.
4. H4: The open core enriched with these three structural invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R2

open scoped Classical

/-- Every unitary perfect number is positive, even, and satisfies the unitary product equation. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 1 ≤ padicValNat 2 n ∧
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Dyadic factor transfer to the odd part and exact 2-adic valuation balance. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 1 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n) ∧
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1)

/-- Refined Subbarao-Warren cardinality bound accounting for primes 3 mod 4 with odd exponent. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1) →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1

/-- Open core enriched with the unitary product, dyadic transfer, and mod-4 surplus invariants. -/
def H4 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n → 1 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (4 / 3 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2.H3 := by
  intro h1 h2 h3 h4 hp1 hp2
  obtain ⟨K, hK⟩ := h4 hp1 hp2
  refine ⟨K, fun n hn => ?_⟩
  obtain ⟨hpos, ha, hprod⟩ := h1 n hn
  obtain ⟨hdvd, hsum⟩ := h2 n hpos ha hprod
  have hcard := h3 n hpos hsum
  exact hK n hn hpos ha hprod hdvd hcard

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R2
