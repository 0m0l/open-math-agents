import OMAStatements.S_arxiv_2003_10911
import Mathlib

theorem OMA.key_10911 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  have he := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ 2 * x)
  have hpos := Real.exp_pos (2 * x)
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ) ≤ 1 - x),
    mul_nonneg h0 (by nlinarith : (0 : ℝ) ≤ 1 - 2 * x ^ 2)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10911.main := by
  intro n q hq
  refine ⟨?_, ?_, by exact_mod_cast Nat.descFactorial_le_pow n q⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Real.add_one_le_exp (-((q : ℝ) ^ 2 / n))]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : q = 0 := by omega
    subst this; simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcast : (n.descFactorial q : ℝ) = ∏ i ∈ Finset.range q, ((n : ℝ) - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [Nat.cast_sub (by simp at hi; omega)]
  have hsum : ∑ i ∈ Finset.range q, (2 * (i : ℝ) / n) ≤ (q : ℝ) ^ 2 / n := by
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ hnR.le
    have : ∀ m : ℕ, ∑ i ∈ Finset.range m, 2 * (i : ℝ) ≤ (m : ℝ) ^ 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ]; push_cast; nlinarith
    exact this q
  calc (n : ℝ) ^ q * Real.exp (-((q : ℝ) ^ 2 / n))
      ≤ (n : ℝ) ^ q * Real.exp (-∑ i ∈ Finset.range q, (2 * (i : ℝ) / n)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.exp_le_exp.mpr (by linarith)
    _ = ∏ i ∈ Finset.range q, ((n : ℝ) * Real.exp (-(2 * ((i : ℝ) / n)))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum,
          ← Finset.sum_neg_distrib]
        congr 2
        exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ ∏ i ∈ Finset.range q, ((n : ℝ) - i) := by
        apply Finset.prod_le_prod (fun i _ => by positivity)
        intro i hi
        simp only [Finset.mem_range] at hi
        have hx0 : 0 ≤ (i : ℝ) / n := by positivity
        have h2i : (2 * i : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * i ≤ n)
        have hx1 : (i : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hnR]; linarith
        have := OMA.key_10911 _ hx0 hx1
        calc (n : ℝ) * Real.exp (-(2 * ((i : ℝ) / n))) ≤ n * (1 - i / n) :=
              mul_le_mul_of_nonneg_left this hnR.le
          _ = n - i := by field_simp
    _ = _ := hcast.symm
