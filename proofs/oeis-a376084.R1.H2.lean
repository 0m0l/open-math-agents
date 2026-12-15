import OMAReductions.R_oeis_a376084_R1

-- Credit: @vavo
open Filter OMA.S_oeis_a376084

private theorem primeDensity :
    Tendsto (fun n : ℕ => (A006879 n : ℝ) / 10 ^ n) atTop (nhds 0) := by
  have count (n : ℕ) : A006879 n ≤ Nat.primeCounting (10 ^ n) := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨hp.2.2.le, hp.1⟩
  have grow : Tendsto (fun n : ℕ => (10 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (by positivity))
      _ ((Real.tendsto_log_atTop.comp grow).const_div_atTop (Real.log 4 + 1))
  filter_upwards [grow.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))] with n hn
  have floor_eq : ⌊(10 : ℝ) ^ n⌋₊ = (10 : ℕ) ^ n := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 10), ← Nat.cast_pow, Nat.floor_natCast]
  change (Nat.primeCounting ⌊(10 : ℝ) ^ n⌋₊ : ℝ) ≤ _ at hn
  rw [floor_eq] at hn
  have hp : 0 < (10 : ℝ) ^ n := by positivity
  apply (div_le_iff₀ hp).2
  calc
    (A006879 n : ℝ) ≤ Nat.primeCounting (10 ^ n) := by exact_mod_cast count n
    _ ≤ _ := hn
    _ = _ := by simp only [Function.comp_apply]; ring

theorem OMA.solution : OMA.R_oeis_a376084_R1.H2 := by
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (by positivity))
      _ primeDensity
  apply Eventually.of_forall
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.sub_le (A006879 n) (a n)
