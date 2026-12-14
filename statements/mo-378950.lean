import Mathlib

/-!
# The expected Hadwiger number of a random labelled graph

Source: https://mathoverflow.net/questions/378950
Credit: @romechenko

All simple graphs on the fixed vertex set are given equal weight.
The answer to the linear-growth question is negative. A nondecreasing
integer scale is the floor of n divided by the square root of log base two
of n, with harmless choices near zero. The expected Hadwiger number is
asymptotic to this scale.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_378950

def HasCompleteMinor {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ bags : Fin k → Finset (Fin n), (∀ i, (G.induce (bags i : Set (Fin n))).Connected) ∧
    ∀ i j, i ≠ j → Disjoint (bags i) (bags j) ∧
      ∃ u ∈ bags i, ∃ v ∈ bags j, G.Adj u v

noncomputable def hadwiger {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup {k | HasCompleteMinor G k}

noncomputable def expected (n : ℕ) : ℝ := by
  classical
  letI := Fintype.ofFinite (SimpleGraph (Fin n))
  exact (∑ G : SimpleGraph (Fin n), (hadwiger G : ℝ)) / Fintype.card (SimpleGraph (Fin n))

noncomputable def scale (n : ℕ) : ℕ :=
  max 1 ⌊(n : ℝ) / Real.sqrt (Real.logb 2 (max 3 (n : ℝ)))⌋₊

theorem main :
    Tendsto (fun n : ℕ => expected n / (n : ℝ)) atTop (𝓝 0) ∧
    Monotone scale ∧ Tendsto (fun n : ℕ => expected n / (scale n : ℝ)) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_378950
