import OMAStatements.S_mo_321583

open scoped ArithmeticFunction.sigma

theorem OMA.solution : type_of% @OMA.S_mo_321583.main := by
  intro a q
  have key : ∀ x : ℝ, 0 < x → x < 1 →
      Summable (fun n : ℕ+ => (n : ℝ) ^ a * x ^ (n : ℕ) / (1 - x ^ (n : ℕ))) ∧
      (∑' n : ℕ+, (n : ℝ) ^ a * x ^ (n : ℕ) / (1 - x ^ (n : ℕ))) =
        ∑' n : ℕ+, (ArithmeticFunction.sigma a n : ℝ) * x ^ (n : ℕ) := by
    intro x hx0 hx1
    have hn : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
    refine ⟨?_, tsum_pow_div_one_sub_eq_tsum_sigma hn a⟩
    have := (summable_norm_pow_mul_geometric_div_one_sub a hn).comp_injective PNat.coe_injective
    exact this
  refine ⟨?_, ?_⟩
  · intro hq
    have hx0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
    have hx1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    obtain ⟨hs, ht⟩ := key q⁻¹ hx0 hx1
    have hterm : ∀ n : ℕ+, (n : ℝ) ^ a / (1 - q ^ (n : ℕ)) =
        -((n : ℝ) ^ a * q⁻¹ ^ (n : ℕ) / (1 - q⁻¹ ^ (n : ℕ))) := by
      intro n
      have h1 : 1 < q ^ (n : ℕ) := one_lt_pow₀ hq n.ne_zero
      have h2 : q ^ (n : ℕ) - 1 ≠ 0 := by linarith
      have h3 : 1 - q ^ (n : ℕ) ≠ 0 := by linarith
      have h4 : q ^ (n : ℕ) ≠ 0 := by positivity
      rw [inv_pow]
      field_simp
      ring
    simp_rw [hterm]
    exact ⟨hs.neg, by rw [tsum_neg, ht]⟩
  · intro hq0 hq1
    have hlt : ∀ n : ℕ+, q ^ (n : ℕ) < 1 := fun n => pow_lt_one₀ hq0.le hq1 n.ne_zero
    have hterm : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ a / (1 - q ^ n) =
        (n : ℝ) ^ a + (n : ℝ) ^ a * q ^ n / (1 - q ^ n) := by
      intro n hn
      have h3 : 1 - q ^ n ≠ 0 := by
        have := pow_lt_one₀ hq0.le hq1 (by omega : n ≠ 0); linarith
      field_simp
      ring
    obtain ⟨hs, ht⟩ := key q hq0 hq1
    refine ⟨?_, ?_, hs, ht⟩
    · intro hsum
      have h2 : Summable (fun n : ℕ+ => (n : ℝ) ^ a) := by
        refine (hsum.sub hs).congr (fun n => ?_)
        rw [hterm n n.pos]; ring
      have h3 : Summable (fun _ : ℕ+ => (1 : ℝ)) := by
        refine Summable.of_nonneg_of_le (fun _ => zero_le_one) (fun n => ?_) h2
        exact one_le_pow₀ (by exact_mod_cast n.pos)
      exact one_ne_zero ((summable_const_iff (1:ℝ)).mp h3)
    · intro N
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun n hn => hterm n (Finset.mem_Icc.mp hn).1)
