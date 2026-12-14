import Mathlib

/- Source: https://mathoverflow.net/questions/407923
   The Hilbert-space energy increment argument yields a finite
   structured approximation from any dictionary of unit-bounded
   test vectors. Orthogonal projection onto the selected span gives
   the structured part, and the residual has uniformly small
   correlation with every dictionary vector. -/

namespace OMA.S_mo_407923

open scoped InnerProductSpace

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (A : Set E) (f : E) (ε : ℝ),
      (∀ a ∈ A, ‖a‖ ≤ 1) → 0 < ε →
      ∃ (S : Finset E) (g : E),
        (↑S : Set E) ⊆ A ∧ S.card ≤ ⌈(‖f‖ / ε)^2⌉₊ ∧
        g ∈ Submodule.span ℝ (S : Set E) ∧
        (∀ v ∈ Submodule.span ℝ (S : Set E), inner ℝ (f - g) v = 0) ∧
        (∀ a ∈ A, |inner ℝ (f - g) a| ≤ ε) ∧
        ‖f‖^2 = ‖g‖^2 + ‖f - g‖^2 := by
  sorry

end OMA.S_mo_407923
