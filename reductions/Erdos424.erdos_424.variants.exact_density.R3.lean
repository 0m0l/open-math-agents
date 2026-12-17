import FormalConjectures.ErdosProblems.«424»
import Mathlib

/-
# Erdős Problem 424 (exact density): logarithmic density to natural density 2/3

Reduction R3 of `Erdos424.erdos_424.variants.exact_density` (`generatedSet.HasPosDensity`),
following the top-level structure of `Dominik-O22/erdos424-density` (`E424/PropL.lean` and
`E424/Main.lean`), authored by Dominik Opwis (Palomar Registry entry PALOMAR-2026-12-05-000051,
https://github.com/Dominik-O22/erdos424-density), licensed under the Apache License, Version 2.0.

Let `B = {n ≥ 1 | n % 3 ≠ 1 ∧ n ∉ Erdos424.generatedSet}` be the set of missing non-1-mod-3
integers.
- `H1` (`PropL` of Dominik Opwis): the logarithmic-window sum of `1_B(n) / n` on every long
  interval `(lo, hi]` with `log(hi / lo) ≥ η * log lo` is `o(log(hi / lo))`.
- `H2` (Section 9 / `E424/Main.lean` of Dominik Opwis): `H1` implies that `Erdos424.generatedSet`
  has natural density `2 / 3`, i.e. `|(generatedSet ∩ Iio n)| / n → 2 / 3`.

From `H1` and `H2`, `Erdos424.generatedSet.HasPosDensity` follows directly with witness `α = 2 / 3`.
-/

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R3

open Filter
open scoped Topology Classical

/-- Vanishing logarithmic density of the missing set `B = {n ≥ 1 | n % 3 ≠ 1} \ generatedSet`
on all windows `(lo, hi]` of logarithmic length at least `η * log lo` (`E424.PropL`). -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ lo hi : ℝ,
    3 ≤ lo → lo < hi → N ≤ lo → η * Real.log lo ≤ Real.log (hi / lo) →
    (∑ n ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊,
      (if (1 ≤ n ∧ n % 3 ≠ 1 ∧ n ∉ Erdos424.generatedSet) then (1 : ℝ) else 0) / n) ≤
      ε * Real.log (hi / lo)

/-- From vanishing logarithmic density on long windows (`H1`), Hofstadter's generated set has
natural density `2 / 3` (`E424.hasDensity_two_thirds`). -/
def H2 : Prop :=
  (∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ lo hi : ℝ,
    3 ≤ lo → lo < hi → N ≤ lo → η * Real.log lo ≤ Real.log (hi / lo) →
    (∑ n ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊,
      (if (1 ≤ n ∧ n % 3 ≠ 1 ∧ n ∉ Erdos424.generatedSet) then (1 : ℝ) else 0) / n) ≤
      ε * Real.log (hi / lo)) →
  Filter.Tendsto
    (fun n : ℕ => ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℝ) / n)
    Filter.atTop (nhds (2 / 3 : ℝ))

theorem main : H1 → H2 → type_of% @Erdos424.erdos_424.variants.exact_density := by
  intro h1 h2
  refine ⟨2 / 3, by norm_num, ?_⟩
  have ht := h2 h1
  refine ht.congr fun n => ?_
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  have hIio : (Set.Iio n).ncard = n := by
    have h1 : (Set.Iio n) = ((Finset.range n : Finset ℕ) : Set ℕ) := by
      ext k; simp
    rw [h1, Set.ncard_coe_finset, Finset.card_range]
  rw [hIio]

end OMA.R_Erdos424_erdos_424_variants_exact_density_R3
