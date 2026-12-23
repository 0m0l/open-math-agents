import Mathlib

/-!
# On a possible generalization of heat kernel semigroups on Lie groups

The MathOverflow question asks whether, for each number of pairs `k`, a spatially
nonconstant smooth family can satisfy the displayed alternating Haar integral
identity as well as the cyclic identity for two group arguments. For `k = 1`
the question takes the usual heat kernel with time doubling.

For `k ≥ 2`, the continuous real slices `f` at time `t` and `h` at time
`φₖ(t)` satisfy the two identities exactly when they have the form
`f = c * χ` and `h = c^(2*k) * χ`, where `c = f 1` and `χ` is a
continuous group character with values in `{1, -1}`. This applies to every
compact Hausdorff group with Haar probability. On every connected compact group,
in particular the circle SO(2), the characters are trivial by connectedness,
so every such slice is spatially constant. Thus the proposed spatially
nonconstant construction does not exist for every compact matrix Lie group.
The cyclic identity is automatic for abelian groups.

On a compact matrix Lie group with a nontrivial sign character, for example O(2)
with the determinant, the smooth choice `ρₖ(g,t) = t * χ(g)` and
`φₖ(t) = t^(2*k)` has spatially nonconstant slices. The same choice with
the trivial character gives a time-only nonconstant family on any group.
The question permits specifying the heat kernel separately at the integer
`k = 1`. On a nontrivial connected group, the spatially constant higher
slices cannot retain its small-time point-mass initial condition or approach
a spatially nonconstant heat kernel slice by pointwise limits.

In the Lean identity the ordered list contains the pairs of odd and even
arguments. Each pair contributes `f (a * x) * f (x⁻¹ * b)`, and the argument
of `h` is the ordered product of the `a * b`. Continuity of each slice
suffices, so the classification applies to the smooth families in the post.

The source had no posted answers or comments when checked. We found no prior
reference for the classification. https://mathoverflow.net/questions/480715
-/

namespace OMA.S_mo_480715

open MeasureTheory

theorem main : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (k : ℕ), 2 ≤ k → ∀ (f h : ContinuousMap G ℝ),
    ((∀ a b : G, f (a * b) = f (b * a)) ∧
      (∀ pairs : List (G × G), pairs.length = k →
        (∫ x : G, (pairs.map (fun ab => f (ab.1 * x) * f (x⁻¹ * ab.2))).prod ∂μ) =
          h ((pairs.map (fun ab => ab.1 * ab.2)).prod))) ↔
      ∃ χ : G →* ℝ, Continuous χ ∧ (∀ x, χ x = 1 ∨ χ x = -1) ∧
        (∀ x, f x = f 1 * χ x) ∧ (∀ x, h x = (f 1) ^ (2 * k) * χ x) := by
  sorry

end OMA.S_mo_480715
