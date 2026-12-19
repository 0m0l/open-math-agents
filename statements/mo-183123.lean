import Mathlib

/-!
# MathOverflow 183123: Approximating a measurable function from a second-countable, locally compact Hausdorff group to a separable Banach space

Source: https://mathoverflow.net/questions/183123
Credit: @YevhenDiachenko0

Let G be a second-countable, locally compact Hausdorff group and B a separable Banach space. Question:
is every (Borel) measurable function f : G x G -> B the everywhere pointwise limit of a sequence of
simple functions sigma_n, each of the form sum_{k=1}^{m} chi_{E_k x F_k} * b_k with b_k in B and E_k, F_k
Borel subsets of G?

Conventions: B is a real Banach space (`NormedSpace ℝ B`, complete, separable). Measurability of `f` is
Borel measurability (`borel (G × G)` against `borel B`, the product carrying the product topology), and
Borel subsets of `G` are `borel G`-measurable sets. The n-th simple function has `m n` terms, indexed by
`Fin (m n)`, with sets `E n k`, `F n k` and values `b n k`; the rectangles need not be disjoint, exactly
as in the displayed form. Convergence is at every point of `G × G`, in the norm topology of `B`.
(The claim is false: for G = B = the reals, the indicator of {(x, y) : x - y rational} is not such a limit.)
-/

namespace OMA.S_mo_183123

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [TopologicalSpace.SeparableSpace B]
    (f : G × G → B), @Measurable (G × G) B (borel (G × G)) (borel B) f →
    ∃ (m : ℕ → ℕ) (E F : (n : ℕ) → Fin (m n) → Set G) (b : (n : ℕ) → Fin (m n) → B),
      (∀ n k, @MeasurableSet G (borel G) (E n k) ∧ @MeasurableSet G (borel G) (F n k)) ∧
      ∀ p : G × G, Filter.Tendsto
        (fun n => ∑ k : Fin (m n), (E n k ×ˢ F n k).indicator (fun _ => b n k) p)
        Filter.atTop (nhds (f p)) := by
  sorry

end OMA.S_mo_183123
