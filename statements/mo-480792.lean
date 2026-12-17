import Mathlib

namespace OMA.S_mo_480792

open CategoryTheory
open scoped Classical

universe u

structure Arr (X : Type u) [Groupoid.{u} X] where
  src : X
  tgt : X
  hom : src ⟶ tgt

variable {X : Type u} [Groupoid.{u} X]

-- The arrow a b⁻¹ for arrows with common source.
def divide (a b : Arr X) (h : a.src = b.src) : Arr X :=
  ⟨b.tgt, a.tgt, Groupoid.inv b.hom ≫ eqToHom h.symm ≫ a.hom⟩

-- Continuous division gives continuous inversion and multiplication.
def Etale (X : Type u) [Groupoid.{u} X] [TopologicalSpace X]
    [TopologicalSpace (Arr X)] : Prop :=
  IsLocalHomeomorph (Arr.src (X := X)) ∧
  Continuous (fun x : X => (⟨x, x, 𝟙 x⟩ : Arr X)) ∧
  Continuous (fun p : {q : Arr X × Arr X // q.1.src = q.2.src} =>
    divide p.val.1 p.val.2 p.property)

noncomputable abbrev RegularSpace (X : Type u) [Groupoid.{u} X] :=
  lp (fun _ : Arr X => ℂ) 2

-- Operator norm closure of the direct sum of the source-fibre representations.
def reduced (X : Type u) [Groupoid.{u} X] [TopologicalSpace (Arr X)] :
    Set (RegularSpace X →L[ℂ] RegularSpace X) :=
  closure {T | ∃ f : Arr X → ℂ, Continuous f ∧ HasCompactSupport f ∧
    ∀ a b : Arr X, T (lp.single 2 b 1) a =
      if h : a.src = b.src then f (divide a b h) else 0}

theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ¬ FiniteDimensional ℂ H →
      ∃ (X : Type u) (_ : Groupoid.{u} X) (_ : TopologicalSpace X)
        (_ : TopologicalSpace (Arr X)) (_ : T2Space (Arr X))
        (_ : LocallyCompactSpace (Arr X)), Etale X ∧
        ∃ Φ : (H →L[ℂ] H) →⋆ₙₐ[ℂ] (RegularSpace X →L[ℂ] RegularSpace X),
          Isometry Φ ∧ Set.range Φ = reduced X := by sorry

end OMA.S_mo_480792
