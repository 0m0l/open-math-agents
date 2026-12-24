import Mathlib

/-!
# Modelling rational spaces of finite $\mathbb{Q}$-type with spaces with finite simplices in every simplicial dimension

Source: https://mathoverflow.net/questions/363800
Credit: @qadmium
EDIT 2 asks for one map in either direction. Nilpotence of the model is optional.
Integration compares polynomial forms naturally to rational cochains (Berglund–Zeman,
arXiv:2203.02462, Prop. 3.37). Duality over ℚ detects quasi-isomorphisms on homology.
Transport moves the entire boundary of a based cube along a loop. The action on each
higher homotopy group must be trivial on successive quotients of a finite filtration.
-/

namespace OMA.S_mo_363800

open CategoryTheory

universe u

noncomputable abbrev coeff := ModuleCat.of ℚ (ULift.{u} ℚ)

def RationalEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ n : ℕ, IsIso (SSet.homologyMap f coeff.{u} n)

def Transport {T : Type u} [TopologicalSpace T] {x : T} {n : ℕ}
    (a b : GenLoop (Fin n) T x) : Prop :=
  ∃ (γ : Path x x) (H : ContinuousMap.Homotopy a.val b.val),
    ∀ t : unitInterval, ∀ z ∈ Cube.boundary (Fin n), H (t, z) = γ t

def basedClass {T : Type u} [TopologicalSpace T] {x : T} {n : ℕ}
    (a : GenLoop (Fin n) T x) : HomotopyGroup (Fin n) T x :=
  Quotient.mk (GenLoop.Homotopic.setoid _ _) a

def NilpotentAction {T : Type u} [TopologicalSpace T] (x : T) (n : ℕ) : Prop :=
  ∃ F : ℕ → Subgroup (HomotopyGroup (Fin (n + 2)) T x),
    F 0 = ⊤ ∧ Antitone F ∧ (∃ k, F k = ⊥) ∧
    ∀ (i : ℕ) (a b : GenLoop (Fin (n + 2)) T x),
      basedClass a ∈ F i → Transport a b → basedClass b * (basedClass a)⁻¹ ∈ F (i + 1)

def NilpotentSpace (T : TopCat.{u}) : Prop :=
  ∀ x : T, Group.IsNilpotent (FundamentalGroup T x) ∧ ∀ n : ℕ, NilpotentAction x n

theorem main :
    ∀ X : SSet.{u}, X.KanComplex → X.IsConnected → NilpotentSpace (SSet.toTop.obj X) →
      (∀ n : ℕ, FiniteDimensional ℚ (X.homology coeff.{u} n : ModuleCat.{u} ℚ)) →
      ∃ Y : SSet.{u}, Y.IsConnected ∧ (∀ n : ℕ, (Y.nonDegenerate n).Finite) ∧
        ((∃ f : X ⟶ Y, RationalEquivalence f) ∨ (∃ f : Y ⟶ X, RationalEquivalence f)) := by
  sorry

end OMA.S_mo_363800
