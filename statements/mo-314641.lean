import Mathlib

/-!
# Extension of scalars for the free abelian group

Source: https://mathoverflow.net/questions/314641/group-c-vs-group-von-neumann-algebras

We formalize the post's assertion that for every `d`, all finitely generated projective
Hilbert modules over the reduced group C*-algebra of `ℤ^d` become free after extension
of scalars to the group von Neumann algebra. We use the Fourier models from the post,
`C(T^d, ℂ) → L∞(T^d)`, where `T^d = (ℝ/ℤ)^d`.

An idempotent `P` in an `n × n` matrix algebra over the continuous functions represents
its image, a finitely generated projective module. Rectangular matrices `A` and `B`
with `AB = P` and `BA = Iᵣ` identify its extended image with the free module of rank `r`.
The entries of `A` and `B` are bounded Borel representatives of elements of `L∞`.
The identities are proved everywhere and hence also hold modulo Haar null sets.
This module assertion gives the stated zero map on K₀ modulo the class of the unit.
-/

namespace OMA.S_mo_314641

/-- The d-dimensional torus. -/
abbrev Torus (d : ℕ) := Fin d → AddCircle (1 : ℝ)

local instance (d : ℕ) : MeasurableSpace (Torus d) := borel (Torus d)

/-- A bounded Borel representative, suitable for passing to the Haar a.e. quotient. -/
def BoundedBorel {d : ℕ} (f : Torus d → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

theorem main :
    ∀ (d n : ℕ) (P : Torus d → Matrix (Fin n) (Fin n) ℂ),
    Continuous P → (∀ x, P x * P x = P x) →
    ∃ (r : ℕ) (A : Torus d → Matrix (Fin n) (Fin r) ℂ)
      (B : Torus d → Matrix (Fin r) (Fin n) ℂ),
      (∀ i j, BoundedBorel fun x => A x i j) ∧
      (∀ i j, BoundedBorel fun x => B x i j) ∧
      (∀ x, A x * B x = P x ∧ B x * A x = 1) := by
  sorry

end OMA.S_mo_314641
