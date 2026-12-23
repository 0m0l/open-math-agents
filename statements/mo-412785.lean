import Mathlib

/-! # How many ways are there to characterise ℙⁿ?
Source: https://mathoverflow.net/questions/412785

An additional characterization: complex projective space is the space of
rank-one orthogonal projections on standard Hermitian complex (n+1)-space.
The equivalence sends a projection to its image line.
-/

namespace OMA.S_mo_412785

abbrev Ambient (n : ℕ) := EuclideanSpace ℂ (Fin (n + 1))

abbrev Projections (n : ℕ) :=
  { P : Ambient n →ₗ[ℂ] Ambient n //
      P.comp P = P ∧
      (∀ x y, inner ℂ (P x) y = inner ℂ x (P y)) ∧
      Module.finrank ℂ P.range = 1 }

theorem main : ∀ n : ℕ, ∃ e : Projections n ≃ Projectivization ℂ (Ambient n),
    ∀ P, (e P).submodule = P.val.range := by sorry

end OMA.S_mo_412785
