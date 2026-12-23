import Mathlib

namespace OMA.S_mo_328482

/-- Lipschitz min implies Lipschitzian argmin?
Source: https://mathoverflow.net/questions/328482

Under the literal global Lipschitz assumption in the question, the answer is yes,
but there are no examples on a nonzero Hilbert space: global Lipschitz continuity
and supercoercivity force the space to be trivial. We state this stronger fact
explicitly as well as the requested Lipschitz conclusion. Supercoercivity means
that outside a sufficiently large ball the function exceeds every linear rate.
`g` is the unique argmin map and `m` is the minimum-value map. -/
theorem main :
    ∀ (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X],
      ∀ (f : X × X → ℝ) (g : X → X) (m : X → ℝ),
      (∃ K : NNReal, LipschitzWith K f) →
      (∀ C : ℝ, ∃ R : ℝ, ∀ z : X × X, R ≤ ‖z‖ → C * ‖z‖ ≤ f z) →
      ConvexOn ℝ Set.univ f →
      (∀ y x : X, f (g y, y) ≤ f (x, y)) →
      (∀ y x : X, f (x, y) ≤ f (g y, y) → x = g y) →
      (∀ y : X, m y = f (g y, y)) →
      (∃ L : NNReal, LipschitzWith L m) →
      Subsingleton X ∧ ∃ A : NNReal, LipschitzWith A g := by sorry

end OMA.S_mo_328482
