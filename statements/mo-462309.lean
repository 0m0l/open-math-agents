import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Algebra.Category.Grp.Limits

/-!
# Injectivity of degree-two Čech refinement
Source: https://mathoverflow.net/questions/462309

Injectivity is expressed on cocycles modulo coboundaries: a cocycle whose
restriction is a coboundary must already be a coboundary on the original cover.
We use the Čech complex on all ordered tuples, allowing repetitions.
-/

namespace OMA.S_mo_462309

open CategoryTheory Opposite TopologicalSpace

variable {X : TopCat.{0}} {I : Type}

abbrev Sections (F : X.Presheaf AddCommGrpCat.{0}) (U : Opens X) :=
  F.obj (op U)

def restrict (F : X.Presheaf AddCommGrpCat.{0}) {U V : Opens X}
    (h : U ≤ V) (x : Sections F V) : Sections F U :=
  F.map (homOfLE h).op x

def Cover (U : I → Opens X) : Prop := ∀ x : X, ∃ i, x ∈ U i

abbrev Pair (U : I → Opens X) (i j : I) := U i ⊓ U j
abbrev Triple (U : I → Opens X) (i j k : I) := (U i ⊓ U j) ⊓ U k
abbrev Quad (U : I → Opens X) (i j k l : I) := ((U i ⊓ U j) ⊓ U k) ⊓ U l

abbrev C1 (F : X.Presheaf AddCommGrpCat.{0}) (U : I → Opens X) :=
  ∀ i j, Sections F (Pair U i j)
abbrev C2 (F : X.Presheaf AddCommGrpCat.{0}) (U : I → Opens X) :=
  ∀ i j k, Sections F (Triple U i j k)

def coboundary (F : X.Presheaf AddCommGrpCat.{0}) (U : I → Opens X)
    (b : C1 F U) : C2 F U :=
  fun i j k =>
    restrict F (U := Triple U i j k) (V := Pair U j k) (fun _ h => ⟨h.1.2, h.2⟩) (b j k) -
    restrict F (U := Triple U i j k) (V := Pair U i k) (fun _ h => ⟨h.1.1, h.2⟩) (b i k) +
    restrict F (U := Triple U i j k) (V := Pair U i j) (fun _ h => h.1) (b i j)

def Cocycle (F : X.Presheaf AddCommGrpCat.{0}) (U : I → Opens X)
    (c : C2 F U) : Prop :=
  ∀ i j k l,
    (restrict F (U := Quad U i j k l) (V := Triple U j k l)
      (fun _ h => ⟨⟨h.1.1.2, h.1.2⟩, h.2⟩) (c j k l) -
    restrict F (U := Quad U i j k l) (V := Triple U i k l)
      (fun _ h => ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩) (c i k l) +
    restrict F (U := Quad U i j k l) (V := Triple U i j l) (fun _ h => ⟨h.1.1, h.2⟩) (c i j l) -
    restrict F (U := Quad U i j k l) (V := Triple U i j k) (fun _ h => h.1) (c i j k)) = 0

def refineCocycle (F : X.Presheaf AddCommGrpCat.{0}) {J : Type}
    {U : I → Opens X} {V : J → Opens X} (t : J → I) (h : ∀ j, V j ≤ U (t j))
    (c : C2 F U) : C2 F V :=
  fun i j k =>
    restrict F (U := Triple V i j k) (V := Triple U (t i) (t j) (t k))
      (fun _ hx => ⟨⟨h i hx.1.1, h j hx.1.2⟩, h k hx.2⟩) (c (t i) (t j) (t k))

theorem main :
    ∀ (X : TopCat.{0}) (F : X.Sheaf AddCommGrpCat.{0})
      (I J : Type) (U : I → Opens X) (V : J → Opens X),
      Cover U → Cover V →
      ∀ (t : J → I) (h : ∀ j, V j ≤ U (t j))
        (c : C2 F.presheaf U), Cocycle F.presheaf U c →
        (∃ b, coboundary F.presheaf V b = refineCocycle F.presheaf t h c) →
        ∃ b, coboundary F.presheaf U b = c := by
  sorry

end OMA.S_mo_462309
