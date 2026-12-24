import Mathlib

/-!
Source: https://mathoverflow.net/questions/90405
Credit: @Kay0k1

Discrete direct-limit criterion in finite Schur multiplier tests. Take
successive quotients of one group with every limit relation eventually
valid. If for each finite approximation request the stage multipliers
can be supported on images of one fixed finite set, the same Schur
bound passes to the limit. Compactness extracts coefficients; each
finite matrix test uses only finitely many eventual relations. Uniform
support control is extra, not inferred from the constants alone.
-/

namespace OMA.S_mo_90405

open Filter Topology

def Contractive (n : ℕ) (A : Fin n → Fin n → ℂ) (M : ℝ) : Prop :=
  ∀ u : Fin n → ℂ, ∑ i, ‖∑ j, A i j * u j‖ ^ 2 ≤ M ^ 2 * ∑ j, ‖u j‖ ^ 2

def Schur {G : Type} [Group G] (φ : G → ℂ) (M : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → G) (A : Fin n → Fin n → ℂ), Contractive n A 1 →
    Contractive n (fun i j => φ ((x i)⁻¹ * x j) * A i j) M

theorem main :
    ∀ (G Q : Type) [Group G] [Group Q] (q : G →* Q), Function.Surjective q →
    ∀ (H : ℕ → Type) [∀ k, Group (H k)] (p : ∀ k, G →* H k),
    (∀ a b, q a = q b → ∀ᶠ k in atTop, p k a = p k b) →
    (∀ k a b, p k a = p k b → q a = q b) →
    ∀ (M : ℝ) (F S : Set G), S.Finite → ∀ ε : ℝ, 0 < ε →
    (∀ k, ∃ φ : H k → ℂ, Schur φ M ∧ (∀ x, ‖φ x‖ ≤ M) ∧
      (∀ x ∈ F, ‖φ (p k x) - 1‖ ≤ ε) ∧ Function.support φ ⊆ p k '' S) →
    ∃ ψ : Q → ℂ, Schur ψ M ∧ (Function.support ψ).Finite ∧
      ∀ x ∈ F, ‖ψ (q x) - 1‖ ≤ ε := by
  sorry

end OMA.S_mo_90405
