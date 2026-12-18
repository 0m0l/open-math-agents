import OMAReductions.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R2

-- Credit: @bigdegenenergy

open Filter Asymptotics
open scoped Topology Asymptotics

namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R2_H1_R1

/-- The open number-theoretic input, sampled only at exponential cutoffs. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (sup_primeGap (Real.exp (n : ℝ)) : ℝ) / (n : ℝ) ^ 2)
    atTop (𝓝 1)

/-- Enlarging the cutoff can only increase the running maximum. -/
def H2 : Prop :=
  Monotone sup_primeGap

/-- Rounding down or moving to the next integer preserves the square scale. -/
def H3 : Prop :=
  Tendsto (fun t : ℝ => ((⌊t⌋₊ : ℝ) / t) ^ 2) atTop (𝓝 1) ∧
    Tendsto (fun t : ℝ => (((⌊t⌋₊ : ℝ) + 1) / t) ^ 2) atTop (𝓝 1)

theorem cutoff_mono : H2 := by
  intro x y hxy
  unfold sup_primeGap
  exact Finset.sup_mono (Finset.range_mono (Nat.monotone_primeCounting' (Nat.ceil_mono hxy)))

theorem floor_factors : H3 := by
  have hfloor : Tendsto (fun t : ℝ => (⌊t⌋₊ : ℝ) / t) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hnext : Tendsto (fun t : ℝ => ((⌊t⌋₊ : ℝ) + 1) / t) atTop (𝓝 1) := by
    simpa only [add_div, one_div, add_zero] using hfloor.add hinv
  exact ⟨by simpa only [one_pow] using hfloor.pow 2,
    by simpa only [one_pow] using hnext.pow 2⟩

private theorem rescale (a b t : ℝ) (hb : b ≠ 0) (ht : t ≠ 0) :
    a / b ^ 2 * (b / t) ^ 2 = a / t ^ 2 := by
  field_simp [hb, ht]

theorem main : H1 → H2 → H3 → OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R2.H1 := by
  intro hsample hmono hfactors
  let A := fun n : ℕ => (sup_primeGap (Real.exp (n : ℝ)) : ℝ) / (n : ℝ) ^ 2
  have hA : Tendsto A atTop (𝓝 1) := hsample
  have hf : Tendsto (fun t : ℝ => ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hs : Tendsto (fun t : ℝ => ⌊t⌋₊ + 1) atTop atTop :=
    tendsto_atTop.mpr fun n => (hf.eventually_ge_atTop n).mono fun _ hn =>
      hn.trans (Nat.le_succ _)
  have hlo : Tendsto (fun t : ℝ => A ⌊t⌋₊ * ((⌊t⌋₊ : ℝ) / t) ^ 2) atTop (𝓝 1) := by
    simpa only [one_mul, Function.comp_apply] using (hA.comp hf).mul hfactors.1
  have hhi : Tendsto (fun t : ℝ => A (⌊t⌋₊ + 1) * (((⌊t⌋₊ : ℝ) + 1) / t) ^ 2)
      atTop (𝓝 1) := by
    simpa only [one_mul, Function.comp_apply] using (hA.comp hs).mul hfactors.2
  have hpos : ∀ᶠ t : ℝ in atTop, 0 < t ∧ 0 < ⌊t⌋₊ :=
    (eventually_gt_atTop (0 : ℝ)).and (hf.eventually_gt_atTop 0)
  have hreal : Tendsto (fun t : ℝ => (sup_primeGap (Real.exp t) : ℝ) / t ^ 2)
      atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hpos] with t ht
      have hm : (⌊t⌋₊ : ℝ) ≠ 0 := by exact_mod_cast ht.2.ne'
      dsimp [A]
      rw [rescale _ _ _ hm ht.1.ne']
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (hmono (Real.exp_le_exp.mpr (Nat.floor_le ht.1.le)))) (sq_nonneg t)
    · filter_upwards [hpos] with t ht
      have hm : (⌊t⌋₊ : ℝ) + 1 ≠ 0 := by positivity
      dsimp [A]
      rw [Nat.cast_add, Nat.cast_one, rescale _ _ _ hm ht.1.ne']
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (hmono (Real.exp_le_exp.mpr (Nat.lt_floor_add_one t).le))) (sq_nonneg t)
  apply isEquivalent_of_tendsto_one
  refine (hreal.comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change (sup_primeGap (Real.exp (Real.log x)) : ℝ) / Real.log x ^ 2 =
    (sup_primeGap x : ℝ) / Real.log x ^ 2
  rw [Real.exp_log hx]

end OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R2_H1_R1
