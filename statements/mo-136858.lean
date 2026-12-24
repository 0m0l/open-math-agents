import Mathlib

/-! Source: https://mathoverflow.net/questions/136858 -/

namespace OMA.S_mo_136858

open MvPolynomial
open scoped MonomialOrder

def Eliminates {σ : Type} (m : MonomialOrder σ) (s : Set σ) : Prop :=
  ∀ d e : σ →₀ ℕ, d ≼[m] e → (↑e.support : Set σ) ⊆ s → (↑d.support : Set σ) ⊆ s

def Reduced {σ k A : Type} [Field k] [CommRing A] [Algebra k A] (v : σ → A)
    (m : MonomialOrder σ) (r : MvPolynomial σ k) : Prop :=
  ∀ d ∈ r.support, ∀ p : MvPolynomial σ k, p ≠ 0 → aeval v p = 0 → ¬ m.degree p ≤ d

/-- Subalgebra membership is detected by the variables in the canonical remainder for an elimination order on the presentation. -/
theorem main : ∀ (σ k A : Type) [Field k] [CommRing A] [Algebra k A]
    (v : σ → A) (m : MonomialOrder σ) (s : Set σ) (f : MvPolynomial σ k),
  Eliminates m s →
  ∃! r : MvPolynomial σ k, aeval v r = aeval v f ∧ Reduced v m r ∧
    (aeval v f ∈ Algebra.adjoin k (v '' s) ↔ (↑r.vars : Set σ) ⊆ s) := by sorry

end OMA.S_mo_136858
