import Mathlib

namespace OMA.S_mo_347823

open AlgebraicGeometry CategoryTheory MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

def rigid (s : Set (MvPolynomial (Fin (n + 1)) K)) : Prop :=
  let A := homogeneousSubmodule (Fin (n + 1)) K
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  let I : (Proj A).IdealSheafData := Scheme.IdealSheafData.vanishingIdeal
    ⟨ProjectiveSpectrum.zeroLocus A s, ProjectiveSpectrum.isClosed_zeroLocus A s⟩
  let p : I.subscheme ⟶ Spec (CommRingCat.of K) :=
    I.subschemeι ≫ Proj.toSpecZero A ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (A 0)))
  ∀ e : I.subscheme ≅ I.subscheme, e.hom ≫ p = p → e.hom = 𝟙 _

def nonsingular (f : MvPolynomial (Fin (n + 1)) K) : Prop :=
  ∀ x : Fin (n + 1) → K, x ≠ 0 → eval x f = 0 →
    ∃ i, eval x (pderiv i f) ≠ 0

def smoothSection (f l : MvPolynomial (Fin (n + 1)) K) : Prop :=
  l ∣ f ∨ ∀ x : Fin (n + 1) → K, x ≠ 0 → eval x f = 0 → eval x l = 0 →
    ∀ c : K, ∃ i, eval x (pderiv i f) ≠ c * eval x (pderiv i l)

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (n d : ℕ),
    0 < n → 0 < d →
    (d = 3 → n ≠ 2 ∧ n ≠ 3) → (d = 4 → n ≠ 3 ∧ n ≠ 4) →
    ∀ f : MvPolynomial (Fin (n + 1)) K, f ≠ 0 → f.IsHomogeneous d →
    nonsingular f → (rigid {f} ∨ (CharZero K ∧ 2 < d)) →
    ∃ l : MvPolynomial (Fin (n + 1)) K, l ≠ 0 ∧ l.IsHomogeneous 1 ∧
      smoothSection f l ∧ rigid {f, l} := by sorry

end OMA.S_mo_347823
