import Mathlib

/-!
# Positive site weights in the random energy model

Source: https://mathoverflow.net/questions/488785
Credit: @kent234535

For the arbitrary positive weights allowed in the post, two deterministic
weight arrays with identical normalized weights (and thus identical entropy)
cannot both have finite limits of the free energy per system size. The
construction works pointwise for every realization of the energies, hence in
particular for the Gaussian model at any load from the post.

For the grouping proposed in the author's comment, the maximum of the log
weighted cluster contributions approximates the full log partition function
with an error between zero and the logarithm of the number of clusters. Thus
the error divided by the system size vanishes when that logarithm is sublinear.
This applies with the cluster contribution (A_c=u_c Z_c).
-/

namespace OMA.S_mo_488785

open Filter
open scoped Topology BigOperators

noncomputable def partition {s : ℕ} (β : ℝ) (energy weight : Fin s → ℝ) : ℝ :=
  ∑ i, weight i * Real.exp (-β * energy i)

noncomputable def freePerSite {s : ℕ} (β N : ℝ)
    (energy weight : Fin s → ℝ) : ℝ :=
  -(Real.log (partition β energy weight)) / (β * N)

noncomputable def normalized {s : ℕ} (weight : Fin s → ℝ) (i : Fin s) : ℝ :=
  weight i / ∑ j, weight j

/-- System sizes are (n+1), so the normalizing denominator is positive. -/
theorem main :
    (∀ (s : ℕ → ℕ) (hs : ∀ n, 0 < s n) (β : ℝ), 0 < β →
      ∀ w : (n : ℕ) → Fin (s n) → ℝ, (∀ n i, 0 < w n i) →
      ∃ v : (n : ℕ) → Fin (s n) → ℝ,
        (∀ n i, 0 < v n i) ∧
        (∀ n i, normalized (v n) i = normalized (w n) i) ∧
        ∀ E : (n : ℕ) → Fin (s n) → ℝ,
          ¬ (∃ a b : ℝ,
            Tendsto (fun n : ℕ => freePerSite β ((n : ℝ) + 1) (E n) (w n)) atTop (𝓝 a) ∧
            Tendsto (fun n : ℕ => freePerSite β ((n : ℝ) + 1) (E n) (v n)) atTop (𝓝 b))) ∧
    (∀ (k : ℕ) (A : Fin k → ℝ) (c : Fin k),
      (∀ i, 0 < A i) → (∀ i, A i ≤ A c) →
      Real.log (A c) ≤ Real.log (∑ i, A i) ∧
      Real.log (∑ i, A i) ≤ Real.log (A c) + Real.log k) := by
  sorry

end OMA.S_mo_488785
