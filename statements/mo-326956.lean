import Mathlib.RepresentationTheory.Character
import Mathlib.Data.Complex.Basic

/-!
# Orthogonality relations for characters of irreducible representations of a finite group

Source: https://mathoverflow.net/questions/326956 (question body).

As motivation for asking whether an analog holds for characters of irreducible modules of a
rational unitary vertex operator algebra, the question recalls the character orthogonality
relations for irreducible representations of a finite group `G`:
`(1 / |G|) * ∑_{g ∈ G} χ₁(g) * χ₂(g⁻¹) = δ_{χ₁, χ₂}` (where `χ₂(g⁻¹) = conj(χ₂(g))` over `ℂ`).

This formalization states the orthogonality relation for irreducible finite-dimensional complex
representations `V, W : FDRep ℂ G` of a finite group `G`, using Mathlib's `FDRep.character`.

Credit: @yhay81

Not stated here: the open question on whether an analogous orthogonality relation exists for
characters of irreducible modules of a rational unitary vertex operator algebra.
-/

namespace OMA.S_mo_326956

open CategoryTheory

open scoped Classical in
/-- Orthogonality of characters of irreducible finite-dimensional complex representations of a
finite group `G`. -/
theorem main :
    ∀ {G : Type} [Group G] [Fintype G] (V W : FDRep ℂ G) [Simple V] [Simple W],
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, V.character g * W.character g⁻¹ =
        if Nonempty (V ≅ W) then (1 : ℂ) else (0 : ℂ) := by
  sorry

end OMA.S_mo_326956
