import Mathlib

/-!
# Uniform point-contact degree bound for congruent convex planar bodies

Source: https://mathoverflow.net/questions/342405
Credit: @jaredwilder

READING CHOICES:
- We address the final question in the source: count an edge whenever two
  congruent planar bodies touch, even at a single point.
- A convex planar body is a nonempty-interior compact convex subset of the
  two-dimensional Euclidean plane; this is the usual convex-body convention.
- Isometric copies may be rotated, translated or reflected. Each copy is
  represented by an arbitrary Euclidean isometry equivalence.
- Non-overlapping means pairwise disjoint interiors, as clarified by the asker.
- The arrangement may have any index type, including infinite families.
- A neighbor is another copy whose sets have nonempty intersection. Because
  interiors are disjoint, every intersection is a boundary contact.
- We prove the stronger fact that for each fixed body C there exists a
  finite constant N(C) bounding EVERY vertex degree in EVERY arrangement.
  Thus the average degree of any finite induced contact graph is <= N(C),
  and likewise any limsup of averages over finite subarrangements.
- N(C) is built from a finite ball cover at the body's inscribed radius,
  applied to a fixed enclosing ball of twice its circumscribed radius.
- The upper bound depends on C; this does not assert a single universal
  optimal numeric constant over all possible convex-body shapes.
-/

namespace OMA.S_mo_342405

universe u

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main :
    ∀ (C : Set Plane), Convex ℝ C → IsCompact C →
      (interior C).Nonempty →
      ∃ N : ℕ, ∀ (ι : Type u) (φ : ι → Plane ≃ᵢ Plane),
        (∀ i j : ι, i ≠ j →
          Disjoint (interior (φ i '' C)) (interior (φ j '' C))) →
        ∀ i : ι,
          ( { j : ι | j ≠ i ∧ ((φ i '' C) ∩ (φ j '' C)).Nonempty }
            : Set ι).ncard ≤ N := by
  sorry

end OMA.S_mo_342405
