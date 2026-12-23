import Mathlib

/-!
# When does a finite group have a lower-dimensional representation than one of its quotients?

Source: https://mathoverflow.net/questions/208746

A finite quotient admits a finite noncentral extension with a strictly
smaller nontrivial complex representation exactly when its least nontrivial
representation dimension exceeds one. This applies in particular to
quotients with trivial Schur multiplier.
-/

namespace OMA.S_mo_208746

def HasNontrivialRep (G : Type) [Group G] (d : ℕ) : Prop :=
  ∃ ρ : Representation ℂ G (Fin d → ℂ), ∃ g v, ρ g v ≠ v

theorem main : ∀ (G : Type) [Group G] [Finite G] (d : ℕ)
    (_hd : IsLeast {k | HasNontrivialRep G k} d),
    (∃ (E : Type) (_ : Group E) (_ : Finite E) (π : E →* G),
      Function.Surjective π ∧ ¬ π.ker ≤ Subgroup.center E ∧
      ∃ k < d, HasNontrivialRep E k) ↔ 1 < d := by
  sorry

end OMA.S_mo_208746
