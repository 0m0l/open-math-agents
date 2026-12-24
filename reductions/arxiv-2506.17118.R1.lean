import OMAStatements.S_arxiv_2506_17118
import Mathlib

/-!
Pass from fixed temperature to the maximum via a uniform entropy
bound. The finite-temperature input is suggested by Chen, Ho and Issa,
arXiv 2610.18744, Theorem 5.7, applied to pairs of membership bits
with a prescribed joint empirical law. Positivity can be treated
separately by taking the best columns in a fixed group of rows.
-/

namespace OMA.R_arxiv_2506_17118_R1
open OMA.S_arxiv_2506_17118 Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical

/-- Uniform deterministic log-sum-exp estimate. -/
def H1 : Prop := ∀ n k : ℕ, 0 < n → k ≤ n → ∀ T : ℝ, 0 < T → ∀ A : GaussianMatrix n,
    |Real.sqrt (n : ℝ) * largestAverage k A -
      (T / (n : ℝ)) * Real.log (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          Real.exp (((n : ℝ) / T) * (Real.sqrt (n : ℝ) *
            ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k : ℝ)^2))))| ≤ 2 * T

/-- Approximation at every precision by a deterministic center gives a unique limit. -/
def H2 : Prop := ∀ X : (n : ℕ) → GaussianMatrix n → ℝ,
    (∀ δ : ℝ, 0 < δ → ∃ d : ℝ, Tendsto (fun n : ℕ =>
      standardLaw n {A | δ ≤ |X n A - d|}) atTop (𝓝 0)) →
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      standardLaw n {A | ε ≤ |X n A - c|}) atTop (𝓝 0)

/-- Deterministic limit of the fixed-temperature free energy. -/
def H3 : Prop := ∀ α : ℝ, 0 < α → α < 1 → ∀ T : ℝ, 0 < T → ∃ d : ℝ,
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      standardLaw n {A | let k := ⌊α * (n : ℝ)⌋₊; ε ≤ |(T / (n : ℝ)) * Real.log (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                                   ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                                     Real.exp (((n : ℝ) / T) * (Real.sqrt (n : ℝ) *
                                       ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k : ℝ)^2)))) - d|})
        atTop (𝓝 0)

/-- Strict lower bound with high probability. -/
def H4 : Prop := ∀ α : ℝ, 0 < α → α < 1 → ∃ b : ℝ, 0 < b ∧
    Tendsto (fun n : ℕ => standardLaw n {A |
      Real.sqrt (n : ℝ) * largestAverage ⌊α * (n : ℝ)⌋₊ A < b}) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2506_17118.main := by
  intro entropy close pressure positive α ha hb
  let X (n : ℕ) (A : GaussianMatrix n) := Real.sqrt (n : ℝ) * largestAverage ⌊α * (n : ℝ)⌋₊ A
  have approx : ∀ δ : ℝ, 0 < δ → ∃ d : ℝ, Tendsto (fun n : ℕ =>
      standardLaw n {A | δ ≤ |X n A - d|}) atTop (𝓝 0) := by
    intro δ hδ
    have ht : 2 * (δ/4) + δ/2 ≤ δ := by linarith only
    obtain ⟨d,hd⟩ := pressure α ha hb (δ/4) (by positivity)
    refine ⟨d,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hd (δ/2) (by positivity)) (Eventually.of_forall fun _ => bot_le) ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hk : ⌊α * (n : ℝ)⌋₊ ≤ n :=
      Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hb.le)
    apply measure_mono
    intro A h
    exact le_of_not_gt fun hlt => by
      have hh := entropy n _ hn hk (δ/4) (by positivity) A
      change δ ≤ |Real.sqrt (n : ℝ) * largestAverage ⌊α * (n : ℝ)⌋₊ A - d| at h
      exact (not_lt_of_ge h) ((abs_sub_le _ _ _).trans_lt
        ((add_lt_add_of_le_of_lt hh hlt).trans_le ht))
  obtain ⟨c,hc⟩ := close X approx
  refine ⟨c,?_,hc⟩
  obtain ⟨b,hb',hp⟩ := positive α ha hb
  by_contra! h
  have hh := (hc b hb').add hp
  rw [zero_add] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
  have : IsProbabilityMeasure (standardLaw n) := by unfold standardLaw; infer_instance
  apply hn.not_ge
  refine le_trans ?_ (measure_union_le _ _)
  rw [← this.measure_univ]
  apply measure_mono
  intro A _
  by_cases he : X n A < b
  · exact Or.inr he
  · exact Or.inl (le_trans ((le_of_not_gt he).trans (by linarith only [h])) (le_abs_self (X n A - c)))

end OMA.R_arxiv_2506_17118_R1
