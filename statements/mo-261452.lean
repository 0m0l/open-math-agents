import Mathlib

/-!
# Quotienting ⟨a, b | a^2 = b^3 = 1⟩ by ababab keeps a free subgroup of rank two

Source: https://mathoverflow.net/questions/261452 ("Group on 2 generators and greedy relations
that preserve exponential growth"), question body. The asker starts from the free group on a, b
and greedily adds relations, keeping a relation as long as the quotient "still contains a free
group on two elements" (their test for exponential growth); this gives ⟨a, b | a^2 = b^3 = 1⟩,
and the body continues: "It seems that ababab is the next word we can quotient by while …"
(the text available to us is cut after "while"; we read it, with the title, as: the quotient by
ababab still contains a free group on two elements).

Stated here is that claim: in G = ⟨a, b | a^2, b^3, (ab)^3⟩, the Mathlib `PresentedGroup` on
`FreeGroup (Fin 2)` with a = `of 0` and b = `of 1`, there are x, y whose generated subgroup is
free on them, i.e. the homomorphism `FreeGroup (Fin 2) →* G` sending the generators to x and y
is injective.

Credit: @yhay81

Not stated: the greedy process in general, whether it terminates, and the comments' questions
on simple groups with free subgroups.
-/

namespace OMA.S_mo_261452

/-- The relators a^2, b^3 and (ab)^3. -/
def rels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 3, (FreeGroup.of 0 * FreeGroup.of 1) ^ 3}

theorem main :
    ∃ x y : PresentedGroup rels, Function.Injective (FreeGroup.lift ![x, y]) := by
  sorry

end OMA.S_mo_261452
