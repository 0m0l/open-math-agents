import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Complex.Basic

/-!
# Relatively bounded forms preserve self-adjointness

Source: https://mathoverflow.net/questions/155125
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The Hilbert space V carries the norm of a closed nonnegative form
plus the ambient norm. Its continuous dense inclusion J into H
represents the unperturbed form by the difference of inner products.
The perturbation is relatively form bounded with relative bound
strictly below one. The variational graph is self-adjoint and has
an explicit lower bound. Applied to the negatives of nonpositive
operators, a nonnegative form sum preserves nonpositivity.
-/

namespace OMA.S_mo_155125

open scoped InnerProductSpace

noncomputable section

variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def referenceForm (J : V →L[ℂ] H) (u v : V) : ℂ :=
  ⟪u, v⟫_ℂ - ⟪J u, J v⟫_ℂ

def perturbedForm (J : V →L[ℂ] H) (B : V →L[ℂ] V) (u v : V) : ℂ :=
  referenceForm J u v + ⟪u, B v⟫_ℂ

def formGraph (J : V →L[ℂ] H) (B : V →L[ℂ] V) : Set (H × H) :=
  {xy | ∃ u : V, J u = xy.1 ∧ ∀ v : V, perturbedForm J B v u = ⟪J v, xy.2⟫_ℂ}

theorem main :
    ∀ (V H : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (J : V →L[ℂ] H) (B : V →L[ℂ] V) (a b : ℝ),
      Function.Injective J → DenseRange J → ‖J‖ ≤ 1 → IsSelfAdjoint B →
      0 ≤ a → a < 1 → 0 ≤ b →
      (∀ u : V, ‖⟪u, B u⟫_ℂ‖ ≤ a * (referenceForm J u u).re + b * ‖J u‖ ^ 2) →
      let G := formGraph J B
      Dense {x : H | ∃ y : H, (x, y) ∈ G} ∧
      (∀ x y z : H, (x, y) ∈ G → (x, z) ∈ G → y = z) ∧
      (∀ x y : H, (x, y) ∈ G ↔ ∀ u v : H, (u, v) ∈ G → ⟪x, v⟫_ℂ = ⟪y, u⟫_ℂ) ∧
      (∀ x y : H, (x, y) ∈ G → -b * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ : ℂ).re) ∧
      ((∀ u : V, 0 ≤ (perturbedForm J B u u).re) →
        ∀ x y : H, (x, y) ∈ G → (⟪x, -y⟫_ℂ : ℂ).re ≤ 0) := by
  sorry

end

end OMA.S_mo_155125
