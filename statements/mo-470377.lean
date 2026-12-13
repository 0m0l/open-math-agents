import Mathlib

/-!
# Left, right and two-sided homotopies of edges in a simplicial set need not agree
Source: https://mathoverflow.net/questions/470377

For vertices `x, y` of a simplicial set `X` the asker compares the left-pinched morphism space
`Hom^L_X(x,y) = X_{x/} ×_X {y}`, the right-pinched one `Hom^R_X(x,y) = {x} ×_X X_{/y}`
(Kerodon 01KW) and the two-sided one `Hom_X(x,y) = {x} ×_X Fun(Δ¹, X) ×_X {y}` (Kerodon 01J4).
All three have the edges `x → y` as vertices, and two edges are left, right or two-sided
homotopic when they lie in the same connected component (`π₀`) of the corresponding space.
For quasi-categories and Kan complexes the three `π₀` agree; the asker asks what is known
about agreement or disagreement for an arbitrary simplicial set.

The edges of the three spaces, written with Mathlib's `SSet.Edge` and `SSet.Edge.CompStruct`
(a `2`-simplex with faces `d₂ = e₀₁`, `d₀ = e₁₂`, `d₁ = e₀₂`):
* `Hom^L`: a `2`-simplex `σ` with `σ|{0,1} = f`, `σ|{0,2} = g`, `σ|{1,2}` degenerate at `y`;
* `Hom^R`: a `2`-simplex `σ` with `σ|{0,1}` degenerate at `x`, `σ|{0,2} = f`, `σ|{1,2} = g`;
* `Hom`: a map `Δ¹ × Δ¹ → X`, i.e. two `2`-simplices glued along their common diagonal `d`,
  with boundary `f`, `id_y`, `g`, `id_x`.

Claim: the notions disagree in general. There is a simplicial set `X` (the `2`-simplex with
its edge `{1,2}` collapsed to a point) with two edges `f, g : x → y` that are left homotopic
and two-sided homotopic but not right homotopic. In particular the comparison map
`π₀ Hom^R_X(x,y) → π₀ Hom_X(x,y)` induced by `ι^R` is not injective, and left and right
homotopy are different equivalence relations on the edges `x → y`.
-/

namespace OMA.S_mo_470377

open CategoryTheory Simplicial SSet

/-- `f` and `g` are joined by an edge of `Hom^L_X(x,y)`. -/
def LeftStep {X : SSet.{0}} {x y : X _⦋0⦌} (f g : Edge x y) : Prop :=
  Nonempty (Edge.CompStruct f (Edge.id y) g)

/-- `f` and `g` are joined by an edge of `Hom^R_X(x,y)`. -/
def RightStep {X : SSet.{0}} {x y : X _⦋0⦌} (f g : Edge x y) : Prop :=
  Nonempty (Edge.CompStruct (Edge.id x) g f)

/-- `f` and `g` are joined by an edge of `Hom_X(x,y)`: a square `Δ¹ × Δ¹ → X` with diagonal
`d`, horizontal sides `f` and `g`, and degenerate vertical sides at `x` and `y`. -/
def TwoSidedStep {X : SSet.{0}} {x y : X _⦋0⦌} (f g : Edge x y) : Prop :=
  ∃ d : Edge x y, Nonempty (Edge.CompStruct f (Edge.id y) d) ∧
    Nonempty (Edge.CompStruct (Edge.id x) g d)

theorem main : ∃ (X : SSet.{0}) (x y : X _⦋0⦌) (f g : Edge x y),
    Relation.EqvGen LeftStep f g ∧ Relation.EqvGen TwoSidedStep f g ∧
      ¬ Relation.EqvGen RightStep f g := by
  sorry

end OMA.S_mo_470377
