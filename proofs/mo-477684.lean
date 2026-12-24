import OMAStatements.S_mo_477684

/-!
Source: https://mathoverflow.net/questions/477684
Credit: @Kay0k1

Kronecker affine quiver with two arrows from source to sink, dimension (1,1).
Compute the two simple Hall products as Euler characteristics of subrepresentation
fibres: one is constant one and the reverse is the indicator of the origin.
Each candidate coordinate subspace pair is unique, so fibres are empty or points.
This computes constructible structure functions, not the full algebra.
-/

open OMA.S_mo_477684

theorem OMA.solution : type_of% @OMA.S_mo_477684.main := by
  classical
  intro a b
  have he : (∀ z : ℂ, z ∈ (⊤ : Submodule ℂ ℂ) →
      a*z ∈ (⊥ : Submodule ℂ ℂ) ∧ b*z ∈ (⊥ : Submodule ℂ ℂ)) ↔ a = 0 ∧ b = 0 := by
    constructor
    · intro h
      simpa using h 1 (by simp)
    · rintro ⟨rfl,rfl⟩ z _
      simp
  unfold fibreEuler
  constructor
  · exact if_pos (by simp)
  · by_cases h : a = 0 ∧ b = 0
    · rw [if_pos (he.mpr h), if_pos h]
    · rw [if_neg (mt he.mp h), if_neg h]
