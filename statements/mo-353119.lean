import Mathlib

/-!
# How general are Gröbner degenerations?

Source: https://mathoverflow.net/questions/353119

We formalize the first question. Does there exist an ideal in
`ℂ[t][x₁, …, xₙ]` that is homogeneous in the `xᵢ) and radical, whose
quotient is flat over `ℂ[t]`, whose fibers at nonzero complex parameters
are pairwise isomorphic as complex algebras, and whose fibers cannot be
matched by those of a Gröbner family?

For fiberwise comparison, a Gröbner family has a homogeneous ideal at
parameter one and its radical initial ideal at zero. The other fibers
are isomorphic to the fiber at one. The initial ideal can come from a
monomial order or an integer weight grading, with maximal weight terms
retained together. The radical condition for an arbitrary flat family
applies to the total ideal, as in the question.
-/

namespace OMA.S_mo_353119

open MvPolynomial
abbrev Base := Polynomial ℂ
abbrev FamilyRing (n : ℕ) := MvPolynomial (Fin n) Base
abbrev FiberRing (n : ℕ) := MvPolynomial (Fin n) ℂ

noncomputable def fiber {n : ℕ} (I : Ideal (FamilyRing n)) (c : ℂ) :
    Ideal (FiberRing n) :=
  I.map (MvPolynomial.map (Polynomial.evalRingHom c))

def IsHomogeneousIdeal {R : Type} [CommRing R] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) R)) : Prop :=
  letI : GradedAlgebra (homogeneousSubmodule (Fin n) R) := MvPolynomial.gradedAlgebra
  I.IsHomogeneous (homogeneousSubmodule (Fin n) R)

def IsFlatFamily {n : ℕ} (I : Ideal (FamilyRing n)) : Prop :=
  IsHomogeneousIdeal I ∧
    I.IsRadical ∧
    Module.Flat Base (FamilyRing n ⧸ I) ∧
    ∀ c d : ℂ, c ≠ 0 → d ≠ 0 →
      Nonempty ((FiberRing n ⧸ fiber I c) ≃ₐ[ℂ] (FiberRing n ⧸ fiber I d))

noncomputable def exponentWeight {n : ℕ} (w : Fin n → ℤ) (a : Fin n →₀ ℕ) : ℤ :=
  a.sum fun i k => (k : ℤ) * w i

noncomputable def weightInitial {n : ℕ} (w : Fin n → ℤ) (f : FiberRing n) :
    FiberRing n := by
  classical
  exact ∑ a ∈ f.support.filter (fun a =>
    ∀ b ∈ f.support, exponentWeight w b ≤ exponentWeight w a),
    monomial a (f.coeff a)

def IsInitialIdeal {n : ℕ} (J K : Ideal (FiberRing n)) : Prop :=
  (∃ m : MonomialOrder.{0, 0} (Fin n), K = Ideal.span (m.leadingTerm '' (J : Set (FiberRing n)))) ∨
  (∃ w : Fin n → ℤ, K = Ideal.span (weightInitial w '' (J : Set (FiberRing n))))

def HasGroebnerFibers {n : ℕ} (I : Ideal (FamilyRing n)) : Prop :=
  ∃ J K : Ideal (FiberRing n),
    IsHomogeneousIdeal J ∧
    K.IsRadical ∧ IsInitialIdeal J K ∧
    Nonempty ((FiberRing n ⧸ fiber I 0) ≃ₐ[ℂ] (FiberRing n ⧸ K)) ∧
    ∀ c : ℂ, c ≠ 0 →
      Nonempty ((FiberRing n ⧸ fiber I c) ≃ₐ[ℂ] (FiberRing n ⧸ J))

theorem main : ∃ (n : ℕ) (I : Ideal (FamilyRing n)),
    IsFlatFamily I ∧ ¬ HasGroebnerFibers I := by
  sorry

end OMA.S_mo_353119
