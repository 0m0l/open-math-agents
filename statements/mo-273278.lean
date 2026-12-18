import Mathlib

/-!
# The open mapping theorem for Banach spaces

The question asks for a direct proof that the image of `d₀` is closed in a homological
characterization of amenable Banach algebras, because outside the category of Banach algebras the
Open Mapping Theorem is not available. Formalized here: that theorem: a surjective continuous linear
map between real Banach spaces is an open map.

Source: https://mathoverflow.net/questions/273278
-/

namespace OMA.S_mo_273278

theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : E →L[ℝ] F), Function.Surjective f → IsOpenMap f := by
  sorry

end OMA.S_mo_273278
