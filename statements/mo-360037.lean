import Mathlib

/-!
# The category of finite flat group schemes

Credit: @evnsnclr
-/

namespace OMA.S_mo_360037

open AlgebraicGeometry CategoryTheory

universe u

/-- The condition that a group scheme over `S` have finite and flat structural morphism. -/
def finiteFlat (S : Scheme.{u}) : ObjectProperty (Grp (Over S)) :=
  fun G => IsFinite G.X.hom ∧ Flat G.X.hom

/-- The category of finite flat group schemes over `S`, with group scheme homomorphisms over `S`. -/
abbrev FiniteFlatGroupSchemes (S : Scheme.{u}) :=
  (finiteFlat S).FullSubcategory

/--
Source: https://mathoverflow.net/questions/360037, asked by Aoi Koshigaya.

For every locally noetherian scheme `S`, is the category of finite flat group schemes over `S`
abelian? The base hypothesis comes from the opening sentence. The final sentence asks about
finite flat group schemes, which here includes noncommutative group schemes, as in the first
sentence of R. van Dobben de Bruyn’s comment at
https://mathoverflow.net/questions/360037#comment906808_360037. The opening reference to abelian
sheaves is in the setup of the morphism questions. `Nonempty` expresses existence of an abelian
category structure on the given category.

Not stated here: The closed immersion and injectivity equivalence and the faithful flatness and
surjectivity equivalence are separate morphism questions. This statement takes the category question
named by the title.

Control: For the constant groups over a field, the finite-group calculation compared both products
of the transpositions `(12)` and `(23)` in `S₃`. They were distinct. Exhaustively testing the six
possible images of the remaining element of `C₂ × C₂` gave zero homomorphisms to `S₃` extending
the two maps from `C₂` sending its generator to those transpositions. This tests the coproduct
property of the product with its canonical inclusions, which an abelian category would have.
-/
theorem main :
    ∀ (S : Scheme.{u}) [IsLocallyNoetherian S], Nonempty (Abelian (FiniteFlatGroupSchemes S)) := by
  sorry

end OMA.S_mo_360037

