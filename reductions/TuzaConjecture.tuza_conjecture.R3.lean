import FormalConjectures.Wikipedia.TuzaConjecture

-- Credit: @yuka30240
/-!
# Local replacements on private triangle books

For a member t of a maximum packing P, fix two vertices B t on t.
Each x in X t gives a new triangle on B t whose two other edges
are unused by P. Choices for different members may conflict.

H1 gives a saving of two per marked triangle with three spare tips.
To cover, take the marked bases and the whole unmarked triangles.
An uncovered triangle J meets m members of P. Their available lists
outside J have size at least m, and each earlier replacement rules
out at most one tip on each remaining list. Replacing locally lets
one insert J. This uses the page exchange idea of N. M. Vuong,
arXiv:2612.12882, Section 6, with the original maximum packing.

H2 is the remaining induction step. In every maximum packing fewer
than half the members can have such a book, and the inequality is
available on every strictly smaller edge set.
-/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R3

open TuzaConjecture Finset

/-- A quantitative cover bound with no joint choice of private pages assumed. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (P S : Finset (Finset V)) (B X : Finset V → Finset V),
    IsTrianglePacking G (P : Set (Finset V)) → P.card = trianglePackingNumber G →
    S ⊆ P → (∀ t ∈ S, B t ⊆ t ∧ (B t).card = 2 ∧ 3 ≤ (X t).card ∧
      ∀ x ∈ X t, x ∉ t ∧ G.IsNClique 3 (insert x (B t)) ∧
        ∀ a ∈ B t, ∀ s ∈ P, a ∈ s → x ∉ s) →
    triangleCoverNumber G + 2 * S.card ≤ 3 * P.card

/-- The sparse case for a minimal counterexample. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ F : SimpleGraph V, F < G → triangleCoverNumber F ≤ 2 * trianglePackingNumber F) →
    (∀ (P S : Finset (Finset V)) (B X : Finset V → Finset V),
      IsTrianglePacking G (P : Set (Finset V)) → P.card = trianglePackingNumber G →
      S ⊆ P → (∀ t ∈ S, B t ⊆ t ∧ (B t).card = 2 ∧ 3 ≤ (X t).card ∧
        ∀ x ∈ X t, x ∉ t ∧ G.IsNClique 3 (insert x (B t)) ∧
          ∀ a ∈ B t, ∀ s ∈ P, a ∈ s → x ∉ s) →
      2 * S.card < P.card) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 → type_of% @TuzaConjecture.tuza_conjecture := by
  intro h1 h2 V _ G
  classical
  induction G using (measure (fun F : SimpleGraph V => F.edgeSet.ncard)).wf.induction with
  | h G ih =>
    by_contra bad
    apply bad
    apply h2 V G
    · intro F hF
      exact ih F (Set.ncard_lt_ncard (SimpleGraph.edgeSet_ssubset_edgeSet.mpr hF))
    · intro P S B X hP hmax hS hbook
      by_contra! h
      have hc := h1 V G P S B X hP hmax hS hbook
      omega

end OMA.R_TuzaConjecture_tuza_conjecture_R3
