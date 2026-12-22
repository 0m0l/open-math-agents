import Mathlib

namespace OMA.S_mo_508027

open Set
open scoped Topology

structure Plot (X : Type*) where
  n : ℕ
  U : Set (EuclideanSpace ℝ (Fin n))
  isOpen_U : IsOpen U
  f : U → X

noncomputable def SmoothOnOpen {m n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin m))}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (g : V → U) : Prop := by
  classical
  exact ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun x : EuclideanSpace ℝ (Fin m) =>
      if h : x ∈ V then (g ⟨x, h⟩ : EuclideanSpace ℝ (Fin n)) else 0) V

def IsDiffeology {X : Type*} (D : Set (Plot X)) : Prop :=
  (∀ (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (x : X),
    (⟨n, U, hU, fun _ => x⟩ : Plot X) ∈ D) ∧
  (∀ (p : Plot X), p ∈ D →
    ∀ (m : ℕ) (V : Set (EuclideanSpace ℝ (Fin m))) (hV : IsOpen V)
      (g : V → p.U), SmoothOnOpen g →
    (⟨m, V, hV, fun v => p.f (g v)⟩ : Plot X) ∈ D) ∧
  (∀ (p : Plot X),
    (∀ x : p.U, ∃ (V : Set (EuclideanSpace ℝ (Fin p.n))) (hV : IsOpen V)
      (hVU : V ⊆ p.U) (_hx : x.1 ∈ V),
      (⟨p.n, V, hV, fun v => p.f ⟨v.1, hVU v.2⟩⟩ : Plot X) ∈ D) →
    p ∈ D)

def generated {X : Type*} (F : Set (Plot X)) : Set (Plot X) :=
  ⋂₀ {D : Set (Plot X) | IsDiffeology D ∧ F ⊆ D}

def Gen {X : Type*} (D F : Set (Plot X)) : Prop :=
  IsDiffeology D ∧ generated F = D

def IsLocallyConstant {α β : Type*} [TopologicalSpace α] (f : α → β) : Prop :=
  ∀ x : α, ∃ V : Set α, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, f y = f x

def discreteDiffeology (X : Type*) : Set (Plot X) :=
  {p | IsLocallyConstant p.f}

def emptyPlot (X : Type*) : Plot X where
  n := 0
  U := ∅
  isOpen_U := isOpen_empty
  f := fun x => False.elim x.2

def pointPlot {X : Type*} (x : X) : Plot X where
  n := 0
  U := Set.univ
  isOpen_U := isOpen_univ
  f := fun _ => x

def pointPlots (X : Type*) : Set (Plot X) :=
  {p | ∃ x : X, p = pointPlot x}

noncomputable def plotDim {X : Type*} (p : Plot X) : ℤ := by
  classical
  exact if p.U.Nonempty then (p.n : ℤ) else -1

noncomputable def familyDim {X : Type*} (F : Set (Plot X)) : WithTop ℤ := by
  classical
  exact if h : F.Nonempty then sSup ((fun p => (plotDim p : WithTop ℤ)) '' F) else (-1 : WithTop ℤ)

noncomputable def literalDim {X : Type*} (D : Set (Plot X)) : WithTop ℤ :=
  sInf (familyDim '' {F : Set (Plot X) | Gen D F})

noncomputable def correctedDim {X : Type*} (D : Set (Plot X)) : WithTop ℤ :=
  sInf (familyDim '' {F : Set (Plot X) | Gen D F ∧ (∃ p ∈ F, p.U.Nonempty)})

theorem main : ∀ (X : Type*) [Nonempty X],
    IsDiffeology (discreteDiffeology X) ∧
    literalDim (discreteDiffeology X) = ((-1 : ℤ) : WithTop ℤ) ∧
    correctedDim (discreteDiffeology X) = ((0 : ℤ) : WithTop ℤ) ∧
    (∀ (D : Set (Plot X)), IsDiffeology D →
      (correctedDim D = ((0 : ℤ) : WithTop ℤ) ↔ D = discreteDiffeology X)) := by
  sorry

end OMA.S_mo_508027
