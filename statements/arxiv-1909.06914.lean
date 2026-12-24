import Mathlib

namespace OMA.S_arxiv_1909_06914

open Filter MeasureTheory
open scoped Topology

private abbrev Rule (r n : ℕ) := (Fin r → Fin n) → Fin n

/-- Work on the spatial ring of length σ. At each site, apply the local
rule to the r sites from the leftmost neighbor through the site itself. -/
private def evolve {r n σ : ℕ} (rule : Rule r n) (word : ZMod σ → Fin n) :
    ZMod σ → Fin n :=
  fun i => rule (fun j => word (i + (j.val : ZMod σ) - ((r - 1 : ℕ) : ZMod σ)))

private def hasSpatialPeriodExactly {σ n : ℕ} (word : ZMod σ → Fin n) : Prop :=
  ∀ shift : ZMod σ, shift ≠ 0 → ∃ i : ZMod σ, word (i + shift) ≠ word i

private def realizesPeriod {r n : ℕ} (σ : ℕ) (rule : Rule r n) (t : ℕ) : Prop :=
  0 < t ∧ ∃ word : ZMod σ → Fin n,
    hasSpatialPeriodExactly word ∧ (evolve rule)^[t] word = word ∧
      ∀ u : ℕ, 0 < u → u < t → (evolve rule)^[u] word ≠ word

/-- The maximum temporal period, with value zero if there is no cycle
of the required spatial period. -/
private noncomputable def longestPeriod {r n : ℕ} (σ : ℕ) (rule : Rule r n) : ℕ :=
  sSup {t : ℕ | realizesPeriod σ rule t}

/-- Distribution function under the uniform law on all local rules. -/
private noncomputable def uniformCDF (r σ n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Rule r n)).filter (fun rule =>
      (longestPeriod σ rule : ℝ) / (n : ℝ) ^ ((σ : ℝ) / 2) ≤ x)).card : ℝ) /
    (Fintype.card (Rule r n) : ℝ)

/-- Conjecture 6.2 of https://arxiv.org/abs/1909.06914.
For fixed neighborhood size r and minimal spatial period σ, the longest
minimal temporal period, divided by n^(σ/2), converges in distribution
to a nondegenerate law as the number of states n tends to infinity. -/
theorem main :
    ∀ r σ : ℕ, 1 ≤ r → 1 ≤ σ →
      ∃ law : Measure ℝ, IsProbabilityMeasure law ∧
        (∀ x : ℝ, law {x} ≠ 1) ∧
        ∀ x : ℝ, law {x} = 0 →
          Tendsto (fun n : ℕ => uniformCDF r σ n x) atTop
            (𝓝 (law (Set.Iic x)).toReal) := by
  sorry

end OMA.S_arxiv_1909_06914
