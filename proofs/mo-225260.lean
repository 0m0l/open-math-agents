import OMAStatements.S_mo_225260

open OMA.S_mo_225260
open MeasureTheory ProbabilityTheory Filter Topology Set

namespace OMA.P_mo_225260

def shift (x : ℕ → ℕ) : ℕ → ℕ := fun n => x (n + 1)

lemma shift_iter (n : ℕ) (x : ℕ → ℕ) (i : ℕ) :
    (shift^[n] x) i = x (i + n) := by
  induction n generalizing x i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [shift, Nat.add_assoc]

end OMA.P_mo_225260

open OMA.P_mo_225260

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225260.main) := by
  classical
  intro h
  let p : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
  have hp : p ≠ 0 := by
    intro e
    have e' := congrArg Subtype.val e
    norm_num [p] at e'
  let ν := geometricMeasure p
  let μ : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ => ν)
  have hν : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hμ : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hEval (i : ℕ) : MeasurePreserving (fun x : ℕ → ℕ => x i) μ ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i
  have hs : MeasurePreserving shift μ μ := by
    refine ⟨measurable_pi_iff.2 (fun i => measurable_pi_apply (i+1)), ?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν)
      (f := fun i : ℕ => i + 1) (by intro a b e; exact Nat.add_right_cancel e)
  let f : ℕ → ℝ := fun n => 2 ^ n
  have hf : Integrable f ν := by
    apply (integrable_geometricMeasure_iff hp).2
    have heq : (fun n : ℕ => (1 - (p : ℝ)) ^ n * (p : ℝ) * ‖f n‖) =
        (fun n : ℕ => (2 / 3 : ℝ) * (2 / 3)^n) := by
      funext n
      simp only [f, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^n)]
      change (1 - (2 / 3 : ℝ)) ^ n * (2 / 3) * 2 ^ n = _
      rw [show (1 - (2 / 3 : ℝ)) = 1 / 3 by norm_num]
      rw [mul_right_comm, ← mul_pow]
      norm_num <;> ring
    rw [heq]
    exact (summable_geometric_of_lt_one (r := 2 / 3) (by norm_num) (by norm_num)).mul_left (2 / 3)
  let F : (ℕ → ℕ) → ℝ := fun x => f (x 0)
  have hF : MemLp F (ENNReal.ofReal 1) μ := by
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact ((hEval 0).integrable_comp hf.aestronglyMeasurable).2 hf
  have hc := @h 1 (by norm_num) (ℕ → ℕ) _ μ hμ shift hs 1 1 F F hF hF
  let g (k : ℕ) : ℕ → ℝ := ({k} : Set ℕ).indicator (fun _ => (4 : ℝ)^k)
  have hg (k : ℕ) : Integrable (g k) ν :=
    (integrable_const _).indicator (measurableSet_singleton k)
  have hgval (k : ℕ) : ∫ n, g k n ∂ν = (2 / 3 : ℝ) * (4 / 3)^k := by
    rw [integral_indicator_const _ (measurableSet_singleton k)]
    change (geometricMeasure p).real {k} * 4^k = _
    rw [geometricMeasure_real_singleton hp]
    change (1 - (2 / 3 : ℝ)) ^ k * (2 / 3) * 4 ^ k = _
    rw [show (1 - (2 / 3 : ℝ)) = 1 / 3 by norm_num, mul_right_comm, ← mul_pow]
    norm_num <;> ring
  have hS (k : ℕ) : ∀ᵐ x ∂μ, Tendsto
      (fun N : ℕ => (∑ i ∈ Finset.range N, g k (x (i+1))) / (N : ℝ))
      atTop (𝓝 ((2 / 3 : ℝ) * (4 / 3)^k)) := by
    have hind : iIndepFun (fun i (x : ℕ → ℕ) => g k (x i)) μ :=
      iIndepFun_infinitePi (P := fun _ : ℕ => ν) (fun _ => measurable_of_countable _)
    have hi (i : ℕ) : IdentDistrib (fun x : ℕ → ℕ => x (i+1)) (fun x => x (0+1)) μ μ :=
      ⟨(hEval _).measurable.aemeasurable, (hEval _).measurable.aemeasurable,
        (hEval _).map_eq.trans (hEval _).map_eq.symm⟩
    have he : ∫ x, g k (x 1) ∂μ = (2 / 3 : ℝ) * (4 / 3)^k := by
      rw [← integral_map (hEval 1).measurable.aemeasurable
        ((measurable_of_countable (g k)).aestronglyMeasurable), (hEval 1).map_eq, hgval]
    rw [← he]
    exact strong_law_ae_real (μ := μ) (fun i (x : ℕ → ℕ) => g k (x (i+1)))
      (((hEval 1).integrable_comp (hg k).aestronglyMeasurable).2 (hg k))
      (fun i j hij => hind.indepFun (i := i+1) (j := j+1) (by omega))
      (fun i => (hi i).comp (measurable_of_countable (g k)))
  have hAll : ∀ᵐ x ∂μ, ∀ k : ℕ, Tendsto
      (fun N : ℕ => (∑ i ∈ Finset.range N, g k (x (i+1))) / (N : ℝ))
      atTop (𝓝 ((2 / 3 : ℝ) * (4 / 3)^k)) := ae_all_iff.2 hS
  obtain ⟨x, hx, hxs⟩ := (hc.and hAll).exists
  obtain ⟨l, hl⟩ := hx
  have hb (k : ℕ) : (2 / 3 : ℝ) * (4 / 3)^k ≤ l := by
    apply le_of_tendsto_of_tendsto' (hxs k) hl
    intro N
    unfold doubleAverage
    simp only [one_mul, F, shift_iter, zero_add]
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.add_comm 1]
    rw [div_eq_mul_inv, mul_comm (∑ i ∈ Finset.range N, g k (x (i+1))), one_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i hi
    by_cases e : x (i+1) = k
    · norm_num [g, e, f, ← mul_pow]
    · simp [g, e, f] <;> positivity
  have ht : Tendsto (fun k : ℕ => (2 / 3 : ℝ) * (4 / 3)^k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (4 / 3 : ℝ))).const_mul_atTop (by norm_num)
  obtain ⟨k, hk⟩ := (ht.eventually_ge_atTop (l+1)).exists
  linarith [hb k]
