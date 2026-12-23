import Mathlib

/-!
# Unitary irreducible representations of the Weyl algebra that contain a (squeezed) vacuum
Source: https://mathoverflow.net/questions/187429

The asker wants to classify the irreducible unitary representations of the Weyl algebra
`[a, a†] = 1` on a pre-Hilbert space `V` (not necessarily complete, operators everywhere defined,
irreducible meaning no invariant subspace at all, closed or not).  He knows the Fock
representation and the Bogoliubov-twisted ones, obtained by composing it with the automorphisms
`a ↦ α a + β a†`, `a† ↦ ᾱ a† + β̄ a`, `|α|^2 - |β|^2 = 1`.

The full classification is not claimed here (exotic non-integrable irreducible representations are
known to exist).  This file proves the following precise part of it.  Let `V` be a complex inner
product space (positive definite, no completeness), `a b : V →ₗ V` everywhere defined linear
operators forming an adjoint pair (`⟪b u, v⟫ = ⟪u, a v⟫`) with `a b - b a = 1`, and suppose that
`V` is irreducible.  If some nonzero vector is an eigenvector of a Bogoliubov-rotated number
operator `A† A`, where `A = (c a + d b)/r`, `A† = (conj c b + conj d a)/r`, `|d| < |c|`,
`r = sqrt(|c|^2 - |d|^2)` (this includes the usual number operator `c = 1, d = 0`, and every
representation with a vacuum vector, squeezed or not), then `V` is exactly the Fock representation for the rotated pair: there is
an orthonormal family `e n` spanning `V` algebraically on which the rotated operators act by the
usual weights, `A e_0 = 0`, `A e_{n+1} = sqrt(n+1) e_n`, `A† e_n = sqrt(n+1) e_{n+1}`.

(Conventions: for a positive definite form, `a` plays the role of the lowering operator, so the
asker's `a_+` corresponds to `a` and `a_-` to its adjoint `b`.)
-/

open scoped InnerProductSpace

namespace OMA.S_mo_187429

/-- Bogoliubov-rotated annihilation operator `(c a + d b) / sqrt(|c|^2 - |d|^2)`. -/
noncomputable def rotA {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a b : V →ₗ[ℂ] V) (c d : ℂ) : V →ₗ[ℂ] V :=
  (((Real.sqrt (‖c‖ ^ 2 - ‖d‖ ^ 2) : ℝ) : ℂ)⁻¹) • (c • a + d • b)

/-- Bogoliubov-rotated creation operator `(c̄ b + d̄ a) / sqrt(|c|^2 - |d|^2)`. -/
noncomputable def rotB {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a b : V →ₗ[ℂ] V) (c d : ℂ) : V →ₗ[ℂ] V :=
  (((Real.sqrt (‖c‖ ^ 2 - ‖d‖ ^ 2) : ℝ) : ℂ)⁻¹) •
    ((starRingEnd ℂ) c • b + (starRingEnd ℂ) d • a)

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a b : V →ₗ[ℂ] V),
    (∀ u v : V, ⟪b u, v⟫_ℂ = ⟪u, a v⟫_ℂ) →
    (∀ v : V, a (b v) - b (a v) = v) →
    (∀ W : Submodule ℂ V, (∀ w ∈ W, a w ∈ W) → (∀ w ∈ W, b w ∈ W) → W = ⊥ ∨ W = ⊤) →
    ∀ c d : ℂ, ‖d‖ < ‖c‖ →
    (∃ v : V, v ≠ 0 ∧ ∃ l : ℂ, rotB a b c d (rotA a b c d v) = l • v) →
    ∃ e : ℕ → V, Orthonormal ℂ e ∧ Submodule.span ℂ (Set.range e) = ⊤ ∧
      rotA a b c d (e 0) = 0 ∧
      (∀ n : ℕ, rotA a b c d (e (n + 1)) = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • e n) ∧
      (∀ n : ℕ, rotB a b c d (e n) = ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • e (n + 1)) := by
  sorry

end OMA.S_mo_187429
