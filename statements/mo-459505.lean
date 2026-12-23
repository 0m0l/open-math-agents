import Mathlib

/-!
# Inverse closure of the hierarchy of a finite irreducible subgroup

Source: https://mathoverflow.net/questions/459505

Ian Gershon Teixeira asks whether the sets obtained by iterated conjugation
of a finite irreducible subgroup of the complex general linear group are
closed under inverse. The answer is no. In dimension eight, take the signed
translations of the standard coordinate basis labeled by the group
`ZMod 2 × ZMod 4`. There is a permutation matrix in the third level whose
inverse falls outside that level.

The ambient group consists of all complex linear automorphisms of the
coordinate space. Irreducibility is the absence of a proper nonzero
invariant complex linear subspace. Index zero represents the first level
of the question. Each successor tests conjugation of every element of the
original subgroup. The example concerns the general question, leaving
the observation about dimension two open. The source has no posted answer.
Related Clifford hierarchy counterexamples appear in arXiv:2510.04993.
-/

namespace OMA.S_mo_459505

abbrev Space := Fin 8 → ℂ
abbrev GL8 := Space ≃ₗ[ℂ] Space

def level (H : Subgroup GL8) : ℕ → Set GL8
  | 0 => H
  | r+1 => {g | ∀ h ∈ H, g * h * g⁻¹ ∈ level H r}

theorem main :
    ∃ H : Subgroup GL8, Finite H ∧
      (∀ M : Submodule ℂ Space,
        (∀ g ∈ H, ∀ v ∈ M, g v ∈ M) → M = ⊥ ∨ M = ⊤) ∧
      ∃ g : GL8, g ∈ level H 2 ∧ g⁻¹ ∉ level H 2 := by
  sorry

end OMA.S_mo_459505
