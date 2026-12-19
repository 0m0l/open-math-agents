import Mathlib

/-!
# A section separating two points in the potentially birational divisor argument

Source: https://mathoverflow.net/questions/254115

In the smooth case of Hacon–McKernan–Xu, Lemma 2.3.4(1), let
`L = O_X(K_X + ⌈D⌉)` and let
`J = J(Δ + ε B + ⌈D⌉ - D)`.
The question asks why there is a global section of `L` whose value at `y` is zero
and whose value at `x` is nonzero, given `H¹(X, L ⊗ J) = 0`.

We state this implication on the underlying Zariski space, using the abelian sheaves
in the short exact sequence `0 → L ⊗ J → L → L/JL → 0`.
Potential birationality after tie breaking gives a non-klt point at `y` and an
isolated non-klt point at `x`. The very general point `x` avoids the supports
of `B` and `D`, so the added effective divisor does not change the multiplier
ideal near `x`. These conditions give the isolated support hypothesis for the
quotient sheaf and make the two residue-fiber maps factor through its stalks.
The maps to the residue fibers are nonzero since `L` is a line bundle.
The vanishing is the hypothesis supplied by Nadel vanishing in the question.
-/

namespace OMA.S_mo_254115

open CategoryTheory Opposite TopologicalSpace TopCat

universe u

/-- Abelian sheaves on the site of opens of the given space. -/
abbrev AbelianSheaf (X : TopCat.{u}) :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/-- The presheaf underlying an abelian sheaf. -/
abbrev AbelianSheaf.presheaf {X : TopCat.{u}} (Q : AbelianSheaf X) :
    TopCat.Presheaf AddCommGrpCat.{u} X := Q.obj

/-- Evaluate a global section in a fiber of the quotient at the given point. -/
noncomputable def value {X : TopCat.{u}} {L Q : AbelianSheaf X} (q : L ⟶ Q)
    (x : X) {V : AddCommGrpCat.{u}} (fiber : Q.presheaf.stalk x ⟶ V)
    (s : L.obj.obj (op ⊤)) : V :=
  fiber ((Presheaf.stalkFunctor AddCommGrpCat x).map q.hom (L.presheaf.Γgerm x s))

theorem main : ∀ (X : TopCat.{u}) (S : ShortComplex (AbelianSheaf X))
    (hS : S.ShortExact) (hvan : Subsingleton (S.X₁.H 1))
    (x y : X) (hxy : x ≠ y) (hx : IsClosed ({x} : Set X))
    (hy : IsClosed ({y} : Set X))
    (U : Opens X) (hxU : x ∈ U)
    (hiso : ∀ z ∈ U, z ≠ x → Subsingleton (S.X₃.presheaf.stalk z))
    {Vx Vy : AddCommGrpCat.{u}}
    (fiberX : S.X₃.presheaf.stalk x ⟶ Vx) (fiberY : S.X₃.presheaf.stalk y ⟶ Vy)
    (hfiberX : fiberX ≠ 0) (hfiberY : fiberY ≠ 0),
    ∃ s : S.X₂.obj.obj (op ⊤), value S.g y fiberY s = 0 ∧ value S.g x fiberX s ≠ 0 := by
  sorry

end OMA.S_mo_254115
