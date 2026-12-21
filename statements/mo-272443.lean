import Mathlib

/-!
# Which classes of rearrangements detect conditional convergence?

Source: https://mathoverflow.net/questions/272443/more-on-rearrangements-of-series
The source asks for natural descriptions of testing classes and refers to
involutions whose transpositions have both endpoints increasing. This statement
characterizes the testing classes obtained by allowing an arbitrary family of
supports for those ordered involutions. The test starts with a convergent real
series, as in the source's conditional-convergence formulation.

Related work: Aaron Meyerowitz in the preceding MathOverflow discussion,
and Filipów and Szuca, doi:10.1016/j.jmaa.2009.07.029, for permutations
supported in an ideal.
-/

namespace OMA.S_mo_272443

open Filter Set
open scoped BigOperators Topology

/-- The order on the smaller endpoints is the order on the larger endpoints. -/
def OrderedTranspositions (f : ℕ → ℕ) : Prop :=
  ∀ i j, i < j → i < f i → j < f j → f i < f j

/-- The allowed supports test conditional convergence exactly when one of them
captures infinite mass from each divergent nonnegative null sequence. -/
theorem main : ∀ (I : Set (Set ℕ)),
    (∀ (a : ℕ → ℝ) (L : ℝ),
      Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 L) →
      (∀ S ∈ I, ∀ σ : Equiv.Perm ℕ, Function.Involutive σ → OrderedTranspositions σ →
        (∀ n, n ∉ S → σ n = n) →
        Tendsto (fun N => ∑ n ∈ Finset.range N, a (σ n)) atTop (𝓝 L)) →
      ∀ σ : Equiv.Perm ℕ, Tendsto (fun N => ∑ n ∈ Finset.range N, a (σ n)) atTop (𝓝 L)) ↔
    (∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) → Tendsto w atTop (𝓝 0) → ¬ Summable w →
      ∃ S ∈ I, ¬ Summable (S.indicator w)) := by
  sorry

end OMA.S_mo_272443
