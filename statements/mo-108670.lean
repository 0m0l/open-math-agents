import Mathlib

/-! # Additive functors preserving quasi-isomorphism

Source: https://mathoverflow.net/questions/108670

A class requiring no one-sided exactness of the functor: quasi-isomorphisms
between K-injectives, or between K-projectives, even for unbounded complexes.
-/
namespace OMA.S_mo_108670
open CategoryTheory

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
variable (F : A ⥤ B) [F.Additive] {K L : CochainComplex A ℤ} (f : K ⟶ L)
variable [QuasiIso f]

theorem main :
    ((K.IsKInjective ∧ L.IsKInjective) ∨
      (K.IsKProjective ∧ L.IsKProjective)) →
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f) := by sorry

end OMA.S_mo_108670
