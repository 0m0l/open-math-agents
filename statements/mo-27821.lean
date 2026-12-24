import Mathlib

/-!
# Finite alterations of regular varieties with good compactification

Source: https://mathoverflow.net/questions/27821
Credit: @xstreck1
-/

namespace OMA.S_mo_27821

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable (k : Type) [Field k]

noncomputable abbrev base := Spec (CommRingCat.of k)

abbrev grading (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

noncomputable local instance (n : ℕ) : GradedAlgebra (grading k n) :=
  MvPolynomial.gradedAlgebra

noncomputable def projectiveSpaceMap (n : ℕ) : Proj (grading k n) ⟶ base k :=
  Proj.toSpecZero (grading k n) ≫ Spec.map (CommRingCat.ofHom
    ((GradedRing.projZeroRingHom' (grading k n)).comp MvPolynomial.C))

def ProjectiveOver {X : Scheme} (p : X ⟶ base k) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ Proj (grading k n)),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceMap k n = p

/-- The irreducible components of a strict normal crossings boundary are
smooth divisors. Every nonempty scheme-theoretic intersection of distinct
components is smooth of the expected pure dimension. Over a perfect field
this describes strict normal crossings in a regular ambient variety. -/
def GoodCompactification {U : Scheme} (u : U ⟶ base k) : Prop :=
  ∃ (B : Scheme) (b : B ⟶ base k) (j : U ⟶ B) (d r : ℕ)
    (D : Fin r → B.IdealSheafData),
    IsIntegral B ∧ ProjectiveOver k b ∧ SmoothOfRelativeDimension d b ∧
    IsOpenImmersion j ∧ j ≫ b = u ∧ DenseRange j ∧
    (Set.range j)ᶜ = ⋃ i, ((D i).support : Set B) ∧
    (∀ i, IsIntegral (D i).subscheme) ∧
    ∀ s : Finset (Fin r), Nonempty (s.sup D).subscheme →
      s.card ≤ d ∧ SmoothOfRelativeDimension (d - s.card) ((s.sup D).subschemeι ≫ b)

/-- A finite dominant morphism of integral varieties is proper and generically
finite. Quasi-projectivity is a locally closed immersion into projective space,
and for a finite-type variety over a perfect field regularity equals smoothness. -/
theorem main :
    ∀ (k : Type) [Field k] [PerfectField k] (X : Scheme.{0}) (x : X ⟶ base k),
    IsIntegral X → Smooth x →
    (∃ (n : ℕ) (i : X ⟶ Proj (grading k n)),
      IsImmersion i ∧ i ≫ projectiveSpaceMap k n = x) →
    ∃ (U : Scheme) (f : U ⟶ X),
      IsIntegral U ∧ IsFinite f ∧ IsDominant f ∧ Smooth (f ≫ x) ∧
      GoodCompactification k (f ≫ x) := by
  sorry

end OMA.S_mo_27821
