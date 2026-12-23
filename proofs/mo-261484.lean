import OMAStatements.S_mo_261484

/-!
Ludwig posed the problem on MathOverflow 261484. The previous formal proof
by AmitPinchasi, antigravity and gemini-4-carbon (PR #84868) bounds the weighted
numerator via factorial tails. Here every normalized truncation lies in
`[exp (-x), 1]`, giving a bound that works for any nonnegative weights.
-/

open Filter Finset OMA.S_mo_261484
open scoped Topology

private lemma partial_bounds {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : 0 < j) :
    1 ≤ expPartial x j ∧ expPartial x j ≤ Real.exp x := by
  unfold expPartial
  refine ⟨?_, ?_⟩
  · simpa using single_le_sum (f := fun k : ℕ => x ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) (mem_range.mpr hj)
  · rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial x).sum_le_tsum _ (fun k _ => by positivity)

private lemma ratio_bounds {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 0 < n) :
    0 ≤ numerator γ n / denominator γ n ∧
      numerator γ n / denominator γ n ≤ Real.exp (γ / n) - 1 := by
  let x := γ / (n : ℝ)
  let q (k : ℕ) := Real.exp (-x) * expPartial x (2 * k + 1)
  have hq (k : ℕ) : Real.exp (-x) ≤ q k ∧ q k ≤ 1 := by
    obtain ⟨h₁, h₂⟩ := partial_bounds (x := x) (by dsimp [x]; positivity) (j := 2*k+1) (by omega)
    refine ⟨?_, ?_⟩
    · simpa [q] using mul_le_mul_of_nonneg_left h₁ (Real.exp_nonneg (-x))
    · calc q k ≤ Real.exp (-x) * Real.exp x := mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hw (k : ℕ) : 0 < weight γ k := by
    unfold weight
    exact div_pos (by exact_mod_cast Nat.centralBinom_pos k) (by positivity)
  have hd : 0 < denominator γ n := sum_pos
    (fun k _ => mul_pos (hw k) ((Real.exp_pos _).trans_le (hq k).1))
    ⟨0, mem_range.mpr hn⟩
  refine ⟨div_nonneg (sum_nonneg fun k _ => mul_nonneg (hw k).le (sub_nonneg.mpr (hq k).2)) hd.le,
    (div_le_iff₀ hd).mpr ?_⟩
  change ∑ k ∈ range n, weight γ k * (1 - q k) ≤
    (Real.exp x - 1) * ∑ k ∈ range n, weight γ k * q k
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  have he : 1 ≤ Real.exp x * q k := by
    calc 1 = Real.exp x * Real.exp (-x) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp x * q k := mul_le_mul_of_nonneg_left (hq k).1 (Real.exp_nonneg _)
  nlinarith [mul_nonneg (hw k).le (sub_nonneg.mpr he)]

theorem OMA.solution : type_of% @OMA.S_mo_261484.main := by
  intro γ hγ
  have hdiv : Tendsto (fun n : ℕ => γ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => Real.exp (γ / (n : ℝ)) - 1) atTop (𝓝 0) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp hdiv).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hsmall := he.eventually (gt_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact pow_nonneg (ratio_bounds hγ hn).1 _
  · filter_upwards [eventually_gt_atTop 0, hsmall] with n hn ht
    obtain ⟨h₀, h₁⟩ := ratio_bounds hγ hn
    calc
      (numerator γ n / denominator γ n) ^ n ≤ (numerator γ n / denominator γ n) ^ 1 :=
        pow_le_pow_of_le_one h₀ (h₁.trans ht.le) (by omega)
      _ ≤ _ := by simpa using h₁
