import Mathlib

namespace OMA.S_mo_158429

open CategoryTheory

universe u v

/-- The groupoid presenting the quotient of a point by the constant group G. Its unique object
is the point atlas and its arrows index the copies of the point in the atlas relation. -/
abbrev ClassifyingStackPresentation (G : Type u) := SingleObj G

/-- The ordinary point, presented by the groupoid with only an identity arrow. -/
abbrev Point := ClassifyingStackPresentation Unit

/-- The structure morphism from the quotient stack to the ordinary point. -/
def st (G : Type u) [Group G] : ClassifyingStackPresentation G ⥤ Point :=
  SingleObj.mapHom G Unit (1 : G →* Unit)

/-- The degree of the point atlas over an object, given by the number of arrows from the
atlas object. These index the copies of the base point in the base-changed atlas. -/
def atlasDegree {G : Type u} [Group G] [Fintype G] (x : ClassifyingStackPresentation G) : ℕ :=
  letI : Fintype (SingleObj.star G ⟶ x) := inferInstanceAs (Fintype G)
  Fintype.card (SingleObj.star G ⟶ x)

/-- The rational degree-zero Chow group for this presentation. There is one integral
zero-dimensional closed substack and there are no positive-dimensional cycles giving
rational equivalences. The unique object indexes the one cycle coefficient. -/
abbrev ChowZero (G : Type u) := ClassifyingStackPresentation G → ℚ

/-- The fundamental cycle has multiplicity one at the unique point of the reduced stack. -/
def fundamentalClass (G : Type u) : ChowZero G := fun _ => 1

/-- Proper pushforward on the degree-zero Chow groups for these presentations.
Vistoli's degree is the degree of the composite from the source atlas to the target
divided by the degree of the source atlas over the source. -/
def pushforward {G : Type u} {H : Type v} [Group G] [Fintype G] [Group H] [Fintype H]
    (f : ClassifyingStackPresentation G ⥤ ClassifyingStackPresentation H) :
    ChowZero G →ₗ[ℚ] ChowZero H where
  toFun cycle := fun _ =>
    ((atlasDegree (G := H) (f.obj (SingleObj.star G)) : ℚ) /
      (atlasDegree (G := G) (SingleObj.star G) : ℚ)) * cycle (SingleObj.star G)
  map_add' := by
    intro a b
    funext x
    exact mul_add _ _ _
  map_smul' := by
    intro r a
    funext x
    exact mul_left_comm _ _ _

/--
Rob Silversmith, https://mathoverflow.net/questions/158429.

For a finite cyclic group G, does the structure map from BG to the point send
the fundamental class of BG to the fundamental class of the point?

The sentence ‘Let G be a finite cyclic group’ gives the group and finiteness assumptions.
The sentence describing the classifying stack and its map to a point is interpreted using
the linked answer at https://math.stackexchange.com/a/731327, which takes the point to be
Spec(k) and BG to be its quotient by the constant group G. The groupoid in the statement
presents this quotient over any field k. Its atlas relation is a disjoint union of points
over k, so the degree-zero cycle groups and the degrees used here are independent of k.
The answer identifies intersection theory à la Vistoli as the convention. Accordingly
the statement uses rational Chow groups and the proper pushforward defined using the
ratio of atlas degrees (Vistoli, Definition 1.15, https://doi.org/10.1007/BF01388892).

Lean evaluation compared both cycle coefficients at the unique target point for the
trivial group and the cyclic groups of orders 2 and 3. It gave (1, 1), (1/2, 1), and
(1/3, 1), respectively. The last two groups give counterexamples with a nonrepresentable
structure map.

Not stated here: the pullback equalities and their proposed equivalence to the pushforward
equality concern separate claims. The general meaning of a fundamental class asks for a
definition. The final expression applies the pushforward to a class on its target.
-/
theorem main : ∀ (G : Type u) [Group G] [Fintype G] [IsCyclic G],
    pushforward (st G) (fundamentalClass G) = fundamentalClass Unit := by
  sorry

end OMA.S_mo_158429
