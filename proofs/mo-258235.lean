import OMAStatements.S_mo_258235
import Mathlib

/-!
The beta law gives no mass to `(1, ∞)`, so its cdf equals `1` at `1`. Hence for `t ≤ 1` the set
defining the quantile contains `1`, the quantile lies in `[0, 1]` and is monotone in `t`.
The product `f` of two such quantiles is monotone on `[0, 1]` with `0 ≤ f 0` and `f 1 ≤ 1`.
The rescaled function `x ↦ f (x / n)` is monotone on `[0, n]`, and the Mathlib comparison of sums
and integrals for monotone functions gives the two bounds; `R - L` telescopes to `(f 1 - f 0) / n`.
-/

open ProbabilityTheory MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_258235.main := by
  have hc1 : ∀ a b : ℝ, 0 < a → 0 < b → cdf (betaMeasure a b) 1 = 1 := by
    intro a b ha hb
    have := isProbabilityMeasureBeta ha hb
    rw [cdf_eq_real, measureReal_def]
    have h0 : betaMeasure a b (Iic 1)ᶜ = 0 := by
      rw [compl_Iic, betaMeasure, withDensity_apply _ measurableSet_Ioi]
      exact setLIntegral_eq_zero measurableSet_Ioi
        (fun x hx => betaPDF_eq_zero_of_one_le (le_of_lt hx))
    rw [(prob_compl_eq_zero_iff measurableSet_Iic).1 h0, ENNReal.toReal_one]
  have hq : ∀ a b : ℝ, 0 < a → 0 < b →
      (∀ t : ℝ, t ≤ 1 → OMA.S_mo_258235.quantile a b t ∈ Icc (0 : ℝ) 1) ∧
      ∀ s t : ℝ, s ≤ t → t ≤ 1 →
        OMA.S_mo_258235.quantile a b s ≤ OMA.S_mo_258235.quantile a b t := by
    intro a b ha hb
    have h1 : ∀ t : ℝ, t ≤ 1 →
        (1 : ℝ) ∈ {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ t ≤ cdf (betaMeasure a b) x} := by
      intro t ht
      refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [hc1 a b ha hb]
      exact ht
    have hbdd : ∀ t : ℝ, BddBelow {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ t ≤ cdf (betaMeasure a b) x} :=
      fun t => ⟨0, fun x hx => hx.1.1⟩
    refine ⟨fun t ht => ⟨le_csInf ⟨1, h1 t ht⟩ (fun x hx => hx.1.1), csInf_le (hbdd t) (h1 t ht)⟩,
      fun s t hst ht => csInf_le_csInf (hbdd s) ⟨1, h1 t ht⟩ (fun x hx => ⟨hx.1, hst.trans hx.2⟩)⟩
  intro a₁ b₁ a₂ b₂ n ha₁ hb₁ ha₂ hb₂ hn f L R
  obtain ⟨hr1, hm1⟩ := hq a₁ b₁ ha₁ hb₁
  obtain ⟨hr2, hm2⟩ := hq a₂ b₂ ha₂ hb₂
  have hfm : MonotoneOn f (Icc 0 1) := fun s hs t ht hst =>
    mul_le_mul (hm1 s t hst ht.2) (hm2 s t hst ht.2) (hr2 s hs.2).1 (hr1 t ht.2).1
  have hf0 : 0 ≤ f 0 := mul_nonneg (hr1 0 zero_le_one).1 (hr2 0 zero_le_one).1
  have hf1 : f 1 ≤ 1 :=
    (mul_le_mul (hr1 1 le_rfl).2 (hr2 1 le_rfl).2 (hr2 1 le_rfl).1 zero_le_one).trans
      (le_of_eq (one_mul 1))
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hgm : MonotoneOn (fun x : ℝ => f (x / n)) (Icc (0 : ℝ) (0 + ((n : ℕ) : ℝ))) :=
    fun x hx y hy hxy => hfm
      ⟨div_nonneg hx.1 hnR.le, (div_le_one hnR).2 (by linarith [hx.2])⟩
      ⟨div_nonneg hy.1 hnR.le, (div_le_one hnR).2 (by linarith [hy.2])⟩
      ((div_le_div_iff_of_pos_right hnR).2 hxy)
  have hS1 := hgm.sum_le_integral
  have hS2 := hgm.integral_le_sum
  simp only [zero_add] at hS1 hS2
  rw [intervalIntegral.integral_comp_div f hnR.ne', zero_div, div_self hnR.ne', smul_eq_mul]
    at hS1 hS2
  simp only [Nat.cast_add, Nat.cast_one] at hS2
  have hsub := Finset.sum_range_sub (fun i : ℕ => f ((i : ℝ) / n)) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, div_self hnR.ne',
    Finset.sum_sub_distrib] at hsub
  refine ⟨?_, ?_, ?_⟩
  · show (∑ i ∈ Finset.range n, f ((i : ℝ) / n)) / n ≤ ∫ t in (0 : ℝ)..1, f t
    rw [div_le_iff₀ hnR]
    linarith [hS1, mul_comm (n : ℝ) (∫ t in (0 : ℝ)..1, f t)]
  · show (∫ t in (0 : ℝ)..1, f t) ≤ (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) / n
    rw [le_div_iff₀ hnR]
    linarith [hS2, mul_comm (n : ℝ) (∫ t in (0 : ℝ)..1, f t)]
  · show (∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n)) / n
        - (∑ i ∈ Finset.range n, f ((i : ℝ) / n)) / n ≤ 1 / n
    rw [← sub_div, div_le_div_iff_of_pos_right hnR]
    linarith
