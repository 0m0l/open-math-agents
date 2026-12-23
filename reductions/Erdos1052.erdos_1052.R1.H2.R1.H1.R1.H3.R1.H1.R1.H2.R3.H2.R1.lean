import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3

/-!
# Splitting the simple-prime bound by the dyadic budget

For a unitary perfect `n = 2 ^ a * m` (`m` odd), `sigma*(n) = (1 + 2 ^ a) * ∏ (1 + p ^ e)`
equals `2 ^ (a+1) * m`; comparing 2-adic valuations gives
`∑ over odd components p ^ e of v2 (1 + p ^ e) = a + 1`, and each odd component
contributes at least one, so the number of odd prime factors of `n` is at most
`v2(n) + 1`. Hence the number of *simple* odd primes is at most `v2(n) + 1`, and
the target bound holds with `J = k + 1` whenever `v2(n) ≤ k`.

The residual case `k < v2(n)` isolates the open core: bounding the simple primes
is equivalent to bounding the dyadic exponent for this family, which is the
fixed-core finiteness question on this branch.
-/

-- Credit: @theopavlove
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3_H2_R1

open scoped BigOperators

/-- The dyadic-budget-bounded case `v2(n) ≤ k`: the simple-prime count is at most
`k + 1`, independent of the anchor structure. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    S.card≤k →
    n.factorization 2 ≤ k →
    (∀ B : Finset ℕ, (∀ r∈B, r.Prime ∧ r≠2) → k<B.card →
      ((1+3^(n.factorization 3)).primeFactors.filter
        (fun q => q≠2 ∧ ∀ r∈B, r^2∣1+q)).card ≤ k) →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)).card ≤ J

/-- The large-dyadic-budget case `k < v2(n)`: the isolated open core, where the
simple-prime bound is equivalent to bounding the dyadic exponent. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    S.card≤k →
    k < n.factorization 2 →
    (∀ B : Finset ℕ, (∀ r∈B, r.Prime ∧ r≠2) → k<B.card →
      ((1+3^(n.factorization 3)).primeFactors.filter
        (fun q => q≠2 ∧ ∀ r∈B, r^2∣1+q)).card ≤ k) →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)).card ≤ J

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨J₁, h₁⟩ := h1 k
  obtain ⟨J₂, h₂⟩ := h2 k
  refine ⟨max J₁ J₂, ?_⟩
  intro n hUP S hS hcard hneg h3 hd hd5 hd7 hsk hB
  by_cases hv : n.factorization 2 ≤ k
  · exact (h₁ n hUP S hS hcard hneg h3 hd hd5 hd7 hsk hv hB).trans (le_max_left _ _)
  · exact (h₂ n hUP S hS hcard hneg h3 hd hd5 hd7 hsk (by omega : k < n.factorization 2) hB).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R3_H2_R1
