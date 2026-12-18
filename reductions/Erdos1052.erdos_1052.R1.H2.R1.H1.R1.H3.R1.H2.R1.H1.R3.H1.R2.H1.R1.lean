import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R2
import Mathlib

/-!
# Subbarao-Warren Structural Decomposition for `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R2.H1`

Splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R2.H1` into four load-bearing components:
- `H1`: Unitary divisor multiplicative identity `σ*(n) = 2n`.
- `H2`: Subbarao-Warren parity (`2 ∣ n`), odd-part divisibility `(1 + 2^v_2(n)) ∣ ordCompl[2] n`,
  and exact 2-adic valuation conservation across odd prime factors.
- `H3`: Subbarao-Warren mod-4 & mod-3 valuation bounds and complete classification of `v_2(n) ≤ 2`
  (`n ∈ {6, 60, 90}`).
- `H4`: The remaining open core strengthened with these structural invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R2_H1_R1

open scoped Classical

/-- Multiplicative unitary-divisor sum identity `σ*(n) = 2n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Subbarao-Warren parity, odd-part divisibility by `1 + 2 ^ v_2(n)`, and exact 2-adic
valuation conservation across odd prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    2 ∈ n.primeFactors ∧
    (1 + 2 ^ n.factorization 2) ∣ ordCompl[2] n ∧
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1

/-- Subbarao-Warren mod-4 and mod-3 valuation bounds and complete classification for `v_2(n) ≤ 2`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    2 ∈ n.primeFactors →
    (1 + 2 ^ n.factorization 2) ∣ ordCompl[2] n →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 →
    (n.primeFactors.erase 2).card +
        (n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1 ∧
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 ∧
    (n.factorization 2 ≤ 2 → n = 6 ∨ n = 60 ∨ n = 90)

/-- Open core strengthened with unitary-divisor, 2-adic, mod-4, mod-3, and small-`v_2` invariants. -/
def H4 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (1 + 2 ^ n.factorization 2) ∣ ordCompl[2] n →
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 →
    (n.primeFactors.erase 2).card +
        (n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1 →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 →
    (n.factorization 2 ≤ 2 → n = 6 ∨ n = 60 ∨ n = 90) →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) →
    n.factorization 3=1 → padicValNat 2 n % 2=1 →
    ∀ p k : ℕ, p.Prime → p%3=1 → p^k ∣ padicValNat 2 n → 256 < p^k →
    (p^k).sqrt ≤ ((n.primeFactors.erase 2).filter (fun q => ¬q ∣ 2^padicValNat 2 n+1)).card →
    (∃ b ∈ S, ∃ q ∈ (n.primeFactors.erase 2).filter (fun q => ¬q ∣ 2^padicValNat 2 n+1),
      (p^k).sqrt < q ∧ q ∣ 1+b^n.factorization b) →
    p^k ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R2.H1 := by
  classical
  intro h1 h2 h3 h4
  obtain ⟨B, htmp⟩ := h4
  refine ⟨B, ?_⟩
  intro n hn
  have hprod := h1 n hn
  obtain ⟨h2mem, hdvd, hsum2⟩ := h2 n hn hprod
  obtain ⟨hmod4, hmod3, hsmall⟩ := h3 n hn hprod h2mem hdvd hsum2
  exact (htmp) n hn hprod hdvd hsum2 hmod4 hmod3 hsmall

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R2_H1_R1
