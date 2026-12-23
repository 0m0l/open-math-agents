import OMAStatements.S_mo_124923

open OMA.S_mo_124923

private lemma e0_zero : e0 0 = 1 := by
  unfold e0
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

private lemma e0_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : e0 x = (1 - x)⁻¹ := by
  unfold e0
  exact tsum_geometric_of_abs_lt_one hx

theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have hf0 : e0 (x * (0 : ℝ) ^ 0) = (1 - x)⁻¹ := by
    simpa using e0_of_abs_lt_one hx
  have hfi : ∀ i : ℕ, i ≠ 0 → e0 (x * (0 : ℝ) ^ i) = 1 := by
    intro i hi
    rw [zero_pow hi, mul_zero]
    exact e0_zero
  rw [HasProd, ← hf0]
  refine tendsto_const_nhds.congr' ?_
  change ∀ᶠ s : Finset ℕ in Filter.atTop, e0 (x * (0 : ℝ) ^ 0) = ∏ b ∈ s, e0 (x * (0 : ℝ) ^ b)
  rw [Filter.eventually_atTop]
  refine ⟨{0}, fun s hs => ?_⟩
  symm
  apply Finset.prod_eq_single 0
  · intro i _ hi
    exact hfi i hi
  · intro h0
    exact absurd (hs (Finset.mem_singleton_self 0)) h0
