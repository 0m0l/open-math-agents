import OMAStatements.S_mo_487279
import Mathlib

namespace OMA.P487279

open Filter MeasureTheory Topology OMA.S_mo_487279

lemma weight_toReal (i : ℕ) : (weight i).toReal = (1 / 2 : ℝ) ^ (i + 1) :=
  ENNReal.toReal_ofReal (by positivity)

lemma weight_ne_top (i : ℕ) : weight i ≠ ⊤ := ENNReal.ofReal_ne_top

lemma tsum_weight : ∑' i, weight i = 1 := by
  unfold weight
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)]
  · have : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) = 1 := by
      simp_rw [pow_succ, tsum_mul_right, tsum_geometric_two]; norm_num
    rw [this, ENNReal.ofReal_one]
  · simp_rw [pow_succ]
    exact (summable_geometric_two).mul_right _

lemma gcdMean_nonneg (i : ℕ) : 0 ≤ gcdMean i :=
  Finset.sum_nonneg (fun d _ => by positivity)

lemma gcdMean_le (i : ℕ) : gcdMean i ≤ (i + 1 : ℝ) := by
  unfold gcdMean
  calc ∑ d ∈ (i + 1).divisors, (d.totient : ℝ) / d ≤ ∑ d ∈ (i + 1).divisors, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
        rw [div_le_one (by exact_mod_cast hd0)]
        exact_mod_cast Nat.totient_le d
    _ = ((i + 1).divisors.card : ℝ) := by simp
    _ ≤ (i + 1 : ℝ) := by exact_mod_cast Nat.card_divisors_le_self (i + 1)

lemma summ_poly (C : ℝ) : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) * (C * (i + 1 : ℝ) ^ 2)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1 / 2) (by norm_num)
  have h2 := (summable_nat_add_iff 1).2 h
  have h3 := h2.mul_left C
  refine h3.congr (fun i => ?_)
  push_cast; ring

lemma integrable_of_bound (f : ℕ → ℝ) (C : ℝ) (hf : ∀ i, |f i| ≤ C * (i + 1 : ℝ) ^ 2) :
    Integrable f law := by
  unfold law
  apply integrable_sum_dirac (x := fun i => i) (fun i => weight_ne_top i)
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (summ_poly C)
  rw [weight_toReal, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf i) (by positivity)

lemma integral_of_bound (f : ℕ → ℝ) (C : ℝ) (hf : ∀ i, |f i| ≤ C * (i + 1 : ℝ) ^ 2) :
    ∫ i, f i ∂law = ∑' i, (weight i).toReal * f i := by
  unfold law
  rw [integral_sum_dirac (x := fun i => i) (fun i => weight_ne_top i)]
  rfl

lemma gcdMean_bound (i : ℕ) : |gcdMean i| ≤ 1 * (i + 1 : ℝ) ^ 2 := by
  rw [abs_of_nonneg (gcdMean_nonneg i), one_mul]
  have := gcdMean_le i
  nlinarith

lemma var_bound (i : ℕ) : |(gcdMean i - mean) ^ 2| ≤ (2 + 2 * mean ^ 2) * (i + 1 : ℝ) ^ 2 := by
  rw [abs_of_nonneg (by positivity)]
  have h1 := gcdMean_le i
  have h0 := gcdMean_nonneg i
  have hi : (1 : ℝ) ≤ (i + 1 : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ i + 1 := by have := (Nat.cast_nonneg i : (0:ℝ) ≤ i); linarith
    nlinarith
  have hsq : gcdMean i ^ 2 ≤ (i + 1 : ℝ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (gcdMean i + mean), sq_nonneg mean]

lemma gcd_sum (n m : ℕ) (hn : n ≠ 0) :
    Nat.gcd n m = ∑ d ∈ n.divisors, if d ∣ m then d.totient else 0 := by
  rw [← Finset.sum_filter]
  by_cases hm : m = 0
  · subst hm
    simp [Nat.sum_totient]
  conv_lhs => rw [← Nat.sum_totient (Nat.gcd n m)]
  congr 1
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨h.trans (Nat.gcd_dvd_left n m), hn⟩, h.trans (Nat.gcd_dvd_right n m)⟩
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨Nat.dvd_gcd h1 h2, Nat.gcd_ne_zero_left hn⟩

lemma sum_gcd (n k : ℕ) (hn : n ≠ 0) :
    ∑ j ∈ Finset.range k, Nat.gcd n (j + 1) = ∑ d ∈ n.divisors, d.totient * (k / d) := by
  simp_rw [gcd_sum n _ hn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.card_multiples, mul_comm]

lemma tendsto_div (d : ℕ) (hd : 0 < d) :
    Tendsto (fun k : ℕ => ((k / d : ℕ) : ℝ) / k) atTop (𝓝 (1 / d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) / d) atTop atTop :=
    (tendsto_natCast_atTop_atTop).atTop_div_const hd'
  have h2 := (tendsto_nat_floor_div_atTop (R := ℝ)).comp h1
  have h3 := h2.div_const (d : ℝ)
  rw [one_div]
  refine (h3.congr' ?_).trans ?_
  · filter_upwards [eventually_ne_atTop 0] with k hk
    simp only [Function.comp_apply]
    rw [Nat.floor_div_eq_div]
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    field_simp
  · rw [one_div]

lemma pointwise (i : ℕ) : Tendsto (fun k => averages k i) atTop (𝓝 (gcdMean i)) := by
  have hn : i + 1 ≠ 0 := Nat.succ_ne_zero i
  have heq : (fun k => averages k i) =
      fun k : ℕ => ∑ d ∈ (i + 1).divisors, (d.totient : ℝ) * (((k / d : ℕ) : ℝ) / k) := by
    funext k
    unfold averages
    have := congrArg (fun x : ℕ => (x : ℝ)) (sum_gcd (i + 1) k hn)
    push_cast at this
    rw [this, Finset.sum_div]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    ring
  rw [heq]
  unfold gcdMean
  apply tendsto_finsetSum
  intro d hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have := (tendsto_div d hd0).const_mul (d.totient : ℝ)
  simpa [div_eq_mul_inv] using this

instance : IsProbabilityMeasure law := by
  constructor
  unfold law
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact tsum_weight

end OMA.P487279

open OMA.P487279 in
theorem OMA.solution : type_of% @OMA.S_mo_487279.main := by
  refine ⟨inferInstance, ?_, ?_, integrable_of_bound _ 1 gcdMean_bound, ?_,
    integrable_of_bound _ _ var_bound, integral_of_bound _ _ var_bound⟩
  · apply MeasureTheory.tendstoInMeasure_of_tendsto_ae
    · intro k
      exact (measurable_of_countable _).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun i => pointwise i)
  · unfold OMA.S_mo_487279.law
    rw [MeasureTheory.Measure.map_sum (measurable_of_countable _).aemeasurable]
    congr 1
    funext i
    rw [MeasureTheory.Measure.map_smul, MeasureTheory.Measure.map_dirac' (measurable_of_countable _)]
  · rw [integral_of_bound _ 1 gcdMean_bound]
    rfl
