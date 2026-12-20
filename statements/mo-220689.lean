import Mathlib

/-!
# On finite quotients of unions of $n$ affine varieties

Source: https://mathoverflow.net/questions/220689
Credit: @qadmium
Conventions: Over ℂ, as suggested in the question. Varieties are reduced separated schemes of finite type (Arkhipov–Bondarko, arXiv:2507.06816v2, §1). A quasi-projective immersion supplies separatedness and finite type. The quotient is characterized over ℂ as in Mustață, Appendix 1, §1, pp. 1–2 (https://websites.umich.edu/mmustata/appendix.pdf), which also gives existence in this setting. The input affine opens need not be stable under G.
-/

namespace OMA.S_mo_220689

open CategoryTheory AlgebraicGeometry MvPolynomial

noncomputable abbrev Base := Spec (CommRingCat.of ℂ)

def QuasiProjective {Q : Scheme.{0}} (p : Q ⟶ Base) : Prop :=
  ∃ m : ℕ,
    let A := homogeneousSubmodule (Fin (m + 1)) ℂ
    letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
    ∃ j : Q ⟶ Proj A, IsImmersion j ∧
      j ≫ Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ ↥(A 0))) = p

def HasAffineCover (Q : Scheme.{0}) (n : ℕ) : Prop :=
  ∃ r : ℕ, r ≤ n ∧ ∃ U : Fin r → Q.Opens,
    (∀ i, IsAffineOpen (U i)) ∧ ∀ x : Q, ∃ i, x ∈ U i

def IsQuotientOver {Q Y : Scheme.{0}} {G : Type} [Group G]
    (p : Q ⟶ Base) (ρ : G →* Aut Q) (q : Y ⟶ Base) (π : Q ⟶ Y) : Prop :=
  π ≫ q = p ∧ (∀ g, (ρ g).hom ≫ π = π) ∧
    ∀ (Z : Scheme.{0}) (s : Z ⟶ Base) (f : Q ⟶ Z),
      f ≫ s = p → (∀ g, (ρ g).hom ≫ f = f) →
        ∃! h : Y ⟶ Z, h ≫ s = q ∧ π ≫ h = f

theorem main :
    ∀ (n : ℕ) (Q : Scheme.{0}) (p : Q ⟶ Base),
      AlgebraicGeometry.IsReduced Q → QuasiProjective p →
      ∀ (G : Type) [Group G] [Finite G] (ρ : G →* Aut Q),
        (∀ g, (ρ g).hom ≫ p = p) → HasAffineCover Q n →
          ∀ (Y : Scheme.{0}) (q : Y ⟶ Base) (π : Q ⟶ Y),
            IsQuotientOver p ρ q π → HasAffineCover Y n := by
  sorry

end OMA.S_mo_220689
