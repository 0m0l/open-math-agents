import FormalConjectures.Wikipedia.EswarathasanLevineConjecture

-- Reduction EswarathasanLevineConjecture.eswarathasan_levine_harmonic_primes_infinite.R1 of the Eswarathasan-Levine harmonic-prime conjecture
-- Credit: @green-notes
-- Separates the known Eswarathasan-Levine (1991) three-element inclusion {p - 1, p^2 - p, p^2 - 1} <= J_p (H1) from the open claim that infinitely many primes p >= 5 have no additional elements in J_p (H2).

namespace OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ({p - 1, p ^ 2 - p, p ^ 2 - 1} : Set ℕ) ⊆
      EswarathasanLevineConjecture.harmonicNumDivisibleSet p

def H2 : Prop :=
  {p : ℕ | p.Prime ∧ 5 ≤ p ∧
    EswarathasanLevineConjecture.harmonicNumDivisibleSet p ⊆
      {p - 1, p ^ 2 - p, p ^ 2 - 1}}.Infinite

theorem main : H1 → H2 → type_of% @EswarathasanLevineConjecture.eswarathasan_levine_harmonic_primes_infinite := by
  intro h1 h2
  refine h2.mono ?_
  rintro p ⟨hp, hp5, hsub⟩
  refine ⟨hp, hp5, ?_⟩
  have heq : EswarathasanLevineConjecture.harmonicNumDivisibleSet p =
      {p - 1, p ^ 2 - p, p ^ 2 - 1} :=
    Set.Subset.antisymm hsub (h1 p hp hp5)
  rw [heq]
  have hp2 : 5 * p ≤ p ^ 2 := by nlinarith
  have h12 : p - 1 ≠ p ^ 2 - p := by omega
  have h13 : p - 1 ≠ p ^ 2 - 1 := by omega
  have h23 : p ^ 2 - p ≠ p ^ 2 - 1 := by omega
  have hmem1 : p - 1 ∉ ({p ^ 2 - p, p ^ 2 - 1} : Set ℕ) := by
    simp [h12, h13]
  have hmem2 : p ^ 2 - p ∉ ({p ^ 2 - 1} : Set ℕ) := by
    simp [h23]
  rw [Set.ncard_insert_of_notMem hmem1 (by simp),
      Set.ncard_insert_of_notMem hmem2 (Set.finite_singleton _),
      Set.ncard_singleton]

end OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1
