import Mathlib

/-!
# The Lax-Milgram theorem

The question has a non-coercive bilinear form `a(u, v) = ∫ u v'` on `H¹₀` and asks what can replace
the Lax-Milgram theorem. Formalized here: the Lax-Milgram theorem it cannot use: for a coercive
continuous bilinear form `B` on a real Hilbert space, every continuous linear functional `ℓ` is
`v ↦ B u v` for some `u`.

Source: https://mathoverflow.net/questions/337249
-/

namespace OMA.S_mo_337249

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ), IsCoercive B →
    ∀ ℓ : StrongDual ℝ V, ∃ u : V, ∀ v : V, B u v = ℓ v := by
  sorry

end OMA.S_mo_337249
