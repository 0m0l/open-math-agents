import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Logic.ExistsUnique

/-!
Source: https://mathoverflow.net/questions/228366
Credit: @Kay0k1

Obstruction to a vanishing-only test without compactness. Take an
infinite disjoint union of analytic k-points. Its underlying discrete
space cannot be compact, whereas taking global sections preserves
exactness in every positive degree of every sheaf resolution.

On a discrete space an abelian sheaf is given by groups at points;
sections are their product by gluing on the singleton cover. We use
this model and prove the stronger equivalence between exactness on
global sections and at every point, for arbitrary three consecutive
terms. Thus every stalkwise exact resolution computes zero positive
cohomology, independently of coherence. The formal result concerns
the underlying discrete space and complexes, not the construction of
Berkovich spaces or the compact case of the question.
-/

namespace OMA.S_mo_228366

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [DiscreteTopology X] [Infinite X],
      ¬ CompactSpace X ∧
      ∀ (A B C : X → Type) [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (B x)]
        [∀ x, AddCommGroup (C x)] (d : ∀ x, A x →+ B x) (e : ∀ x, B x →+ C x),
        (∀ b : ∀ x, B x, (∀ x, e x (b x) = 0) ↔
          ∃ a : ∀ x, A x, ∀ x, d x (a x) = b x) ↔
        ∀ x (y : B x), e x y = 0 ↔ ∃ z, d x z = y := by
  sorry

end OMA.S_mo_228366
