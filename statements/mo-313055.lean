import Mathlib

open CategoryTheory

universe u

namespace OMA.S_mo_313055

-- Type FP∞ means admitting a projective resolution whose terms are all
-- finitely generated. In the graded problem take S = A₀, with the A-action
-- given by the degree-zero projection. A graded simple is concentrated in
-- one degree and is a simple A₀-module after forgetting its degree.
-- Since A₀ is finite dimensional and semisimple, these simples are retracts
-- of the regular A₀-module and are finite dimensional over k.
theorem main : ∀ (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (S L N : ModuleCat.{u} A) (P : ProjectiveResolution S),
    (∀ n, Module.Finite A (P.complex.X n)) →
    ∀ (i : L ⟶ S) (p : S ⟶ L), i ≫ p = 𝟙 L →
    (letI : Module k N := ModuleCat.moduleOfAlgebraModule N
     Module.Finite k N → ∀ n : ℕ, Module.Finite k (Abelian.Ext L N n)) := by
  sorry

end OMA.S_mo_313055
