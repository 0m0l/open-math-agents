import Mathlib
/-! # Velocity field of fluid and Maurer–Cartan form
Source: https://mathoverflow.net/questions/85441

For a smooth family of diffeomorphisms, the Eulerian velocity is the
right-trivialized (right Maurer–Cartan/logarithmic) derivative, while composing
on the other side gives the left-trivialized derivative.  The theorem states
these translation identities pointwise, so it does not pretend that the full
diffeomorphism group has a convenient Lie-group manifold structure.
-/
namespace OMA.S_mo_85441
 theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (φ : ℝ → E ≃ E),
      ContDiff ℝ ⊤ (fun p : ℝ × E => φ p.1 p.2) →
      (∀ t, ContDiff ℝ ⊤ (φ t).symm) →
      φ 0 = Equiv.refl E →
      ∃! v : ℝ → E → E,
        (∀ t a, HasDerivAt (fun s => φ s a) (v t (φ t a)) t) ∧
        (∀ t x, v t x = deriv (fun s => φ s ((φ t).symm x)) t) ∧
        (∀ t x, HasDerivAt (fun s => φ s ((φ t).symm x)) (v t x) t) ∧
        (∀ t a, HasDerivAt (fun s => (φ t).symm (φ s a))
          ((fderiv ℝ (φ t).symm (φ t a)) (v t (φ t a))) t) ∧
        (∀ (ψ : E ≃ E) (t x),
          HasDerivAt (fun s => φ s (ψ x)) (v t (φ t (ψ x))) t) ∧
        (∀ (ψ : E ≃ E), (∀ y, DifferentiableAt ℝ ψ y) →
          ∀ t x, HasDerivAt (fun s => ψ (φ s x))
            ((fderiv ℝ ψ (φ t x)) (v t (φ t x))) t) := by
  sorry
end OMA.S_mo_85441
