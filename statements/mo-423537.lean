import Mathlib

/-!
Source: https://mathoverflow.net/questions/423537

Let X be a Noetherian integral regular scheme and F a torsion-free coherent
sheaf of O_X-modules. Does F embed into a locally free sheaf? Can the
locally free sheaf have rank equal to the rank of F? The second assertion
implies the first.

We use the description inside the constant sheaf of rational vectors.
Choose a basis of the rank-r generic fiber. Torsion-freeness identifies F
with a subsheaf of K^r, where K is the function field. Its stalks are
O_{X,x}-submodules of K^r. On a neighborhood of each point a finite list of
rational vectors generates these submodules, and the generic stalk is K^r.
Conversely, such a family defines a subsheaf by taking the vectors that
belong to every stalk submodule on a nonempty open. Local finite generation
gives coherence on a Noetherian scheme: after clearing denominators near
each point the local generators are columns of a matrix over O_X.

For the target, a basis over K on each neighborhood must generate all
its stalk submodules there over their respective local rings. Each basis
then gives a local trivialization of rank r. An embedding is an inclusion
on each stalk, using the same generic coordinates on the source and target.
-/

open AlgebraicGeometry TopologicalSpace

namespace OMA.S_mo_423537

variable (X : Scheme.{0}) [IsIntegral X]

/-- Stalks of a subsheaf of the constant sheaf of rational vectors. -/
abbrev RationalStalks (r : ℕ) :=
  (x : X) → Submodule (X.presheaf.stalk x) (Fin r → X.functionField)

/-- Coherence for a subsheaf in rational coordinates. -/
def LocallyFinitelyGenerated {r : ℕ} (F : RationalStalks X r) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∃ (n : ℕ) (v : Fin n → Fin r → X.functionField),
      ∀ y : U, F y = Submodule.span (X.presheaf.stalk y) (Set.range v)

/-- Local freeness of rank r, with bases written in rational coordinates. -/
def LocallyFreeOfRank {r : ℕ} (E : RationalStalks X r) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∃ b : Module.Basis (Fin r) X.functionField (Fin r → X.functionField),
      ∀ y : U, E y = Submodule.span (X.presheaf.stalk y) (Set.range b)

theorem main :
    ∀ (X : Scheme.{0}) [IsIntegral X] [IsNoetherian X],
      (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) →
      ∀ (r : ℕ) (F : RationalStalks X r),
        LocallyFinitelyGenerated X F → F (genericPoint X) = ⊤ →
        ∃ E : RationalStalks X r, LocallyFreeOfRank X E ∧ ∀ x : X, F x ≤ E x := by sorry

end OMA.S_mo_423537
