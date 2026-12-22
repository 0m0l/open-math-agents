import OMAStatements.S_arxiv_1901_02140
import Mathlib

/-!
From the first test-pair inequality, d ≤ D := (M + t s) / μ with M the sum of the multiplicities
and s = √(μ² - r). Cauchy–Schwarz gives ∑ mᵢ(mᵢ+1) ≥ r avg² + r avg. The quadratic expression is
exactly (D+2)(D+1) - r avg² - r avg - (t(t+1) - 4), which is positive by the dimension inequality.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_02140.main := by
  intro r d t m μ hr hμ hd ht htd hmain hmax avg
  have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have htt : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hdd : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have hM0 : (0:ℝ) ≤ ∑ i, (m i : ℝ) := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
  have hMa : (r:ℝ) * avg = ∑ i, (m i : ℝ) := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hr0.ne'
  have havg : 0 ≤ avg := div_nonneg hM0 hr0.le
  have hsr := Real.sqrt_nonneg (r:ℝ)
  have hsr2 := Real.sq_sqrt hr0.le
  have hμ0 : 0 < μ := lt_of_le_of_lt hsr hμ
  have hμr : 0 ≤ μ ^ 2 - r := by nlinarith
  have hs2 : Real.sqrt (μ ^ 2 - r) ^ 2 = μ ^ 2 - r := Real.sq_sqrt hμr
  have hs0 := Real.sqrt_nonneg (μ ^ 2 - r)
  have htpos : (0:ℝ) < t := by linarith
  have h1 : μ * d - ∑ i, (m i : ℝ) ≤ Real.sqrt (μ ^ 2 - r) * t := (div_le_iff₀ htpos).mp hmain
  have hdD : (d:ℝ) ≤ (r * avg + t * Real.sqrt (μ ^ 2 - r)) / μ := by
    rw [le_div_iff₀ hμ0]
    linarith
  have hprod : ((d:ℝ) + 2) * ((d:ℝ) + 1) ≤
      ((r * avg + t * Real.sqrt (μ ^ 2 - r)) / μ + 2) *
        ((r * avg + t * Real.sqrt (μ ^ 2 - r)) / μ + 1) := by
    nlinarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (m i : ℝ))
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  rw [← hMa] at hcs
  have hQ' : (r:ℝ) * (r * avg ^ 2) ≤ r * ∑ i, (m i : ℝ) ^ 2 := by
    have e : (r:ℝ) * (r * avg ^ 2) = (r * avg) ^ 2 := by ring
    rw [e]
    exact hcs
  have hQ := le_of_mul_le_mul_left hQ' hr0
  have hsplit : ∑ i, (m i : ℝ) * ((m i : ℝ) + 1) = ∑ i, (m i : ℝ) ^ 2 + ∑ i, (m i : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hinv : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ0.ne'
  have hkey : OMA.S_arxiv_1901_02140.quadratic r μ avg t =
      ((r * avg + t * Real.sqrt (μ ^ 2 - r)) / μ + 2) *
        ((r * avg + t * Real.sqrt (μ ^ 2 - r)) / μ + 1) - r * avg ^ 2 - r * avg -
        ((t:ℝ) * ((t:ℝ) + 1) - 4) := by
    unfold OMA.S_arxiv_1901_02140.quadratic
    linear_combination (-(t:ℝ) ^ 2 / μ ^ 2) * hs2 - (t:ℝ) ^ 2 * (1 + μ * μ⁻¹) * hinv
  have hml := le_max_left ((t:ℝ) * ((t:ℝ) + 1) - 4) 0
  refine ⟨htt, havg, ?_⟩
  rw [hkey]
  linarith
