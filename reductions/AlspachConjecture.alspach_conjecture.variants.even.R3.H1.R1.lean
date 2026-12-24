import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R3
import Mathlib

-- Reduction of AlspachConjecture.alspach_conjecture.variants.even.R3.H1
-- Credit: @vantawhiteout
-- Splits the parameter q at 100.

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R3_H1_R1

open SimpleGraph AlspachConjecture

def H1 : Prop :=
  ∀ (q : ℕ) (m : Multiset ℕ), q ≤ 100 →
    (∀ k ∈ m, 3 ≤ k ∧ k ≤ 2 * q) → m.sum + 2 * q = 2 * q * q →
    (∃ k ∈ m, 2 * q ≤ k + 1) →
      ∃ C : Multiset (Cycle ((completeGraph (Fin q)).comap (Prod.fst (β := Bool)))),
        IsCycleDecomposition _ C ∧ lengths C = m

def H2 : Prop :=
  ∀ (q : ℕ) (m : Multiset ℕ), 100 < q →
    (∀ k ∈ m, 3 ≤ k ∧ k ≤ 2 * q) → m.sum + 2 * q = 2 * q * q →
    (∃ k ∈ m, 2 * q ≤ k + 1) →
      ∃ C : Multiset (Cycle ((completeGraph (Fin q)).comap (Prod.fst (β := Bool)))),
        IsCycleDecomposition _ C ∧ lengths C = m

theorem main : H1 → H2 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R3.H1 := by
  intro h1 h2 q m hkm hsum hlarge
  by_cases h : q ≤ 100
  · exact h1 q m h hkm hsum hlarge
  · exact h2 q m (by omega) hkm hsum hlarge

end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R3_H1_R1
