import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R1

/-!
# Split on the number of distinct odd bases outside the binary seed

Write `a = padicValNat 2 n`, `s = 2^a + 1`, and `u = n / (2^a * s)`.
Split on whether `u` has at most two or at least three distinct prime factors.

* `H1` (at most two): a *classical, already proved* complete classification
  (`OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3.two_prime_seed_quotient_iff`,
  merged reduction `Erdos1052.erdos_1052.R4.H1.R2.H2.R3`, which in turn
  rests on `classify_two_prime_seed_quotient`) gives
  `n ∈ {6, 60, 90, 87360}`, hence `a ≤ 6`.  `H1` needs only
  unitary perfection plus the `card ≤ 2` hypothesis.  (An LTS proof file
  may import only Mathlib plus this reduction's module; reuse by copying
  the classification, keeping its credit line.)
* `H2` (at least three): the open residual case.

`main` splits on `card ≤ 2` versus `3 ≤ card` and takes the maximum bound.
A case split here does not restate an identity: `H1` is a proved restricted
case and `H2` is target under an extra hypothesis; they cover the target.

Reviewed against `main` on 2026-12-16: this splits the sole remaining open
leaf `Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H2.R1.H2`.
-/

-- Credit: @steven-khimba

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1

/-- Case `(n / (2^a * (2^a + 1))).primeFactors.card ≤ 2`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (n / (2 ^ padicValNat 2 n * (2 ^ padicValNat 2 n + 1))).primeFactors.card ≤ 2 →
    padicValNat 2 n ≤ A

/-- Case `3 ≤ (n / (2^a * (2^a + 1))).primeFactors.card`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    2 < (n / (2 ^ padicValNat 2 n * (2 ^ padicValNat 2 n + 1))).primeFactors.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, fun n hn ha hd hrep => ?_⟩
  by_cases hfew : (n / (2 ^ padicValNat 2 n * (2 ^ padicValNat 2 n + 1))).primeFactors.card ≤ 2
  · exact (hA1 n hn ha hd hrep hfew).trans (le_max_left _ _)
  · have hmany : 2 < (n / (2 ^ padicValNat 2 n * (2 ^ padicValNat 2 n + 1))).primeFactors.card := by
      omega
    exact (hA2 n hn ha hd hrep hmany).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1
