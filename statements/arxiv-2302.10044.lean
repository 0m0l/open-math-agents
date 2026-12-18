import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.MulChar.Duality

/-!
Evans, Macias Castillo and Wiersema, equation (4) in the proof of Lemma 2.1.
https://arxiv.org/abs/2302.10044

The character-idempotent expansion of an arbitrary vector of complex
coefficients, written in the inverse group-element basis.
-/

open scoped BigOperators MonoidAlgebra

namespace OMA.S_arxiv_2302_10044

noncomputable def characterIdempotent {G : Type*} [CommGroup G] [Fintype G]
    (χ : MulChar G ℂ) : ℂ[G] :=
  ∑ g : G, MonoidAlgebra.single g⁻¹ ((Fintype.card G : ℂ)⁻¹ * χ g)

noncomputable instance {G : Type*} [CommGroup G] [Fintype G] :
    Fintype (MulChar G ℂ) := Fintype.ofFinite _

theorem main : ∀ {G : Type} [CommGroup G] [Fintype G]
    (x : MulChar G ℂ → ℂ),
    (∑ χ, x χ • characterIdempotent χ) =
      ∑ g : G, MonoidAlgebra.single g⁻¹
        ((Fintype.card G : ℂ)⁻¹ * ∑ χ, χ g * x χ) := by
  sorry

end OMA.S_arxiv_2302_10044
