import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel

/-!
Source: https://mathoverflow.net/questions/207051
Credit: @Kay0k1

Cartier divisors in codimension one on a smooth integral variety.
Use rational local equations fᵢ on a nonempty affine cover and regard
regular forms as additive subgroups of rational forms. Take D to be
the universal derivation of the function field for the Hodge class;
the computation works for every derivation. Our transition convention
is fᵢ/fⱼ. Regularity of the logarithmic differentials of these units
on overlaps is the input for the Cech construction.

We prove the cocycle law, additivity, invariance under changes by local
units with regular logarithmic differentials, and a sharp equality
criterion modulo regular coboundaries: the differences of the local
logarithmic derivatives must have the principal parts of one rational
form. This computes Cech representatives, not the Cech comparison
theorem, projective comparison or higher codimension classes.
-/

namespace OMA.S_mo_207051

variable {R F M I : Type} [CommRing R] [Field F] [Algebra R F]
  [AddCommGroup M] [Module F M] [Module R M] [IsScalarTower R F M]

noncomputable def dl (D : Derivation R F M) (x : Fˣ) : M :=
  ((x : F)⁻¹) • D (x : F)

noncomputable def cl (D : Derivation R F M) (f : I → Fˣ) (i j : I) :=
  dl D (f i / f j)

def Same (U : I → AddSubgroup M) (a b : I → I → M) :=
  ∃ s : I → M, (∀ i, s i ∈ U i) ∧ ∀ i j, a i j - b i j = s i - s j

theorem main :
    ∀ (R F M I : Type) [CommRing R] [Field F] [Algebra R F]
      [AddCommGroup M] [Module F M] [Module R M] [IsScalarTower R F M]
      [Nonempty I] (D : Derivation R F M) (U : I → AddSubgroup M) (f g : I → Fˣ),
      (∀ i j k, cl D f i j + cl D f j k = cl D f i k) ∧
      (∀ i j, cl D (f*g) i j = cl D f i j + cl D g i j) ∧
      ((∀ i, dl D (g i) ∈ U i) → Same U (cl D (f*g)) (cl D f)) ∧
      (Same U (cl D f) (cl D g) ↔
        ∃ ω : M, ∀ i, dl D (f i) - dl D (g i) - ω ∈ U i) := by
  sorry

end OMA.S_mo_207051
