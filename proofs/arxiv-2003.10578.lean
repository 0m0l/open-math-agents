import OMAStatements.S_arxiv_2003_10578
import Mathlib

open OMA.S_arxiv_2003_10578

namespace A2003

/-- If `γ_S(p, ν) ≥ 0` and `p ≥ 0` then `p ≤ p_S(ν)`. -/
lemma le_pS {ν p : ℝ} (hν : 1 < ν) (hp : 0 ≤ p)
    (hg : 0 ≤ 2 + (ν + 1) * p - (ν - 1) * p ^ 2) : p ≤ pS ν := by
  unfold pS
  have h1 : 0 < 2 * (ν - 1) := by linarith
  rw [le_div_iff₀ h1]
  have hD : 0 ≤ ν ^ 2 + 10 * ν - 7 := by nlinarith
  by_cases hX : 2 * (ν - 1) * p - (ν + 1) ≤ 0
  · have := Real.sqrt_nonneg (ν ^ 2 + 10 * ν - 7)
    nlinarith
  · push Not at hX
    have : 2 * (ν - 1) * p - (ν + 1) ≤ Real.sqrt (ν ^ 2 + 10 * ν - 7) := by
      rw [Real.le_sqrt hX.le hD]
      nlinarith
    nlinarith

/-- If `γ_S(p, ν) ≤ 0` and `p ≥ 0` then `p_S(ν) ≤ p`. -/
lemma pS_le {ν p : ℝ} (hν : 1 < ν) (hp : 0 ≤ p)
    (hg : 2 + (ν + 1) * p - (ν - 1) * p ^ 2 ≤ 0) : pS ν ≤ p := by
  unfold pS
  have h1 : 0 < 2 * (ν - 1) := by linarith
  rw [div_le_iff₀ h1]
  have hX : 0 ≤ 2 * (ν - 1) * p - (ν + 1) := by
    by_contra hc
    push Not at hc
    nlinarith
  have : Real.sqrt (ν ^ 2 + 10 * ν - 7) ≤ 2 * (ν - 1) * p - (ν + 1) := by
    rw [Real.sqrt_le_left hX]
    nlinarith
  nlinarith

end A2003

open A2003

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10578.main := by
  intro n μ hn hμ hν
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases h1 : μ < 1
  · have hm : max (-(μ - 1)) 0 = 1 - μ := by
      rw [max_eq_left (by linarith)]; ring
    have hlt : μ < ((n : ℝ) ^ 2 + n + 2) / (n + 2) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    rw [if_pos hlt, hm, max_eq_right]
    have e : (n : ℝ) - (1 - μ) = (n + μ) - 1 := by ring
    rw [e]
    have hpos : 0 < (n : ℝ) + μ - 1 := by linarith
    apply le_pS hν (by unfold pF; positivity)
    unfold pF
    have : 1 + 2 / ((n : ℝ) + μ - 1) = ((n : ℝ) + μ + 1) / ((n : ℝ) + μ - 1) := by
      field_simp; ring
    rw [this, div_pow]
    have : 2 + ((n : ℝ) + μ + 1) * (((n : ℝ) + μ + 1) / ((n : ℝ) + μ - 1)) -
        ((n : ℝ) + μ - 1) * (((n : ℝ) + μ + 1) ^ 2 / ((n : ℝ) + μ - 1) ^ 2) = 2 := by
      field_simp; ring
    rw [this]; norm_num
  · push Not at h1
    have hm : max (-(μ - 1)) 0 = 0 := max_eq_right (by linarith)
    rw [hm, sub_zero]
    have hp0 : (0 : ℝ) ≤ pF n := by unfold pF; positivity
    have key : 2 + ((n : ℝ) + μ + 1) * pF n - ((n : ℝ) + μ - 1) * pF n ^ 2 =
        2 * ((n : ℝ) ^ 2 + n + 2 - μ * (n + 2)) / (n : ℝ) ^ 2 := by
      unfold pF
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    split_ifs with h
    · rw [max_eq_right]
      apply le_pS hν hp0
      rw [key]
      have : μ * (n + 2) < (n : ℝ) ^ 2 + n + 2 := by
        rw [lt_div_iff₀ (by positivity)] at h; linarith
      apply div_nonneg _ (by positivity)
      linarith
    · rw [max_eq_left]
      apply pS_le hν hp0
      rw [key]
      push Not at h
      have : (n : ℝ) ^ 2 + n + 2 ≤ μ * (n + 2) := by
        rw [div_le_iff₀ (by positivity)] at h; linarith
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      linarith
