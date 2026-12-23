import Mathlib

/-!
# Finite resolutions by étale extension by zero

Source: https://mathoverflow.net/questions/473433

The post asks about the dévissage in SGA 5, Exposé III, Proposition 2.3.
It proposes that every constructible étale sheaf of Λ-modules on X has a
finite resolution by terms `gᵢ! Λ`, given by extension by zero along étale
morphisms `gᵢ : Uᵢ → X`.

We state the proposed finite resolution claim in the case X = Spec ℂ and
Λ = ℤ/4ℤ. This coefficient ring is Noetherian and is killed by 4, which is
invertible on X. In this case every étale Uᵢ is a disjoint union of copies
of X. Sheaves of Λ-modules identify with Λ-modules, constructible sheaves
with finite Λ-modules, and `gᵢ! Λ` with the direct sum of copies of Λ indexed
by the components of Uᵢ. See https://stacks.math.columbia.edu/tag/04JN
for the point case and https://stacks.math.columbia.edu/tag/03S5 for the
stalk formula. The domains Uᵢ may have infinitely many components, so
the statement permits free modules of arbitrary rank.

## Dévissage in SGA 5

The reduction can proceed one cohomological degree at a time. Fix the other
inputs and let E be the variable first input. If E has cohomology in degrees
at most b, choose a surjection from a finite sum P of sheaves `g! Λ` onto
Hᵇ(E). Refine the étale domains so that the sections lift to cycles in a
complex representing E. This gives a map P[-b] → E. Its cone has
constructible cohomology in degrees at most b − 1. The same construction
appears in the proof at https://stacks.math.columbia.edu/tag/03TT.

Both comparison functors are contravariant in E and take triangles to
triangles. When the upper cohomology bound for E tends to −∞, the lower
cohomology bound for both functors tends to +∞. This follows from the
bounds for derived internal Hom and derived tensor. On the left, the
fixed internal Hom has finite Tor dimension by SGA 5, III, 1.1.
Thus, for any fixed comparison degree, finitely many such triangles
suffice. The elementary case handles each P[-b] by shifts and finite
sums. Once the last cone contributes zero in the comparison degree
and its neighbors, the long exact sequences transfer the isomorphism
back through the triangles. Apply this argument to each variable Eᵢ.
See https://grothendiecksga.com/read/sga5/en/III-1.html and
https://grothendiecksga.com/read/sga5/en/III-2.html.
-/

namespace OMA.S_mo_473433

universe u

/-- A length at most n free resolution, with n = 0 meaning that M is free.
Each successor step takes the kernel of a surjection from a free module. -/
def HasFreeResolution : ℕ → ModuleCat.{u} (ZMod 4) → Prop
  | 0, M => ∃ I : Type u, Nonempty ((I →₀ ZMod 4) ≃ₗ[ZMod 4] M)
  | n + 1, M => ∃ (I : Type u) (d : (I →₀ ZMod 4) →ₗ[ZMod 4] M),
      Function.Surjective d ∧ HasFreeResolution n (ModuleCat.of (ZMod 4) d.ker)

theorem main : ∀ M : ModuleCat.{u} (ZMod 4), Finite M → ∃ n : ℕ, HasFreeResolution n M := by
  sorry

end OMA.S_mo_473433
