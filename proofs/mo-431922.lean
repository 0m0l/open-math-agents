import OMAStatements.S_mo_431922

open OMA.S_mo_431922
open Set MeasureTheory Filter
open scoped Topology

namespace OMA

noncomputable def flatDen : ℝ → ℝ := fun _ => (1 : ℝ) / 2

lemma flatDen_density : Density flatDen := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _
    norm_num [flatDen]
  · exact continuous_const.intervalIntegrable _ _
  · norm_num [flatDen]

lemma flatDen_mean : mean flatDen = 0 := by
  norm_num [mean, flatDen, intervalIntegral.integral_mul_const, integral_id]

lemma flatDen_cdf {x : ℝ} (hx : x ∈ I) : cdf flatDen x = (x + 1) / 2 := by
  unfold cdf
  rw [min_eq_left hx.2, max_eq_right hx.1]
  simp [flatDen]
  ring

lemma flatDen_step {β x : ℝ} (hx : x ∈ I) :
    step β flatDen x = 1 - |x| := by
  have hneg : -x ∈ I := by
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simp only [step]
  rw [flatDen_mean]
  simp only [mul_zero, zero_sub]
  rcases le_total 0 x with hx0 | hx0
  · rw [min_eq_right (by linarith : -x ≤ x),
      max_eq_left (by linarith : -x ≤ x),
      flatDen_cdf hneg, flatDen_cdf hx, abs_of_nonneg hx0]
    simp only [flatDen]
    ring
  · rw [min_eq_left (by linarith : x ≤ -x),
      max_eq_right (by linarith : x ≤ -x),
      flatDen_cdf hx, flatDen_cdf hneg, abs_of_nonpos hx0]
    simp only [flatDen]
    ring

lemma integral_x_one_sub_abs :
    (∫ x in (-1 : ℝ)..1, x * (1 - |x|)) = 0 := by
  have hcont : Continuous (fun x : ℝ => x * (1 - |x|)) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (f := fun x : ℝ => x * (1 - |x|)) (a := -1) (b := 0) (c := 1)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hleft : (∫ x in (-1 : ℝ)..0, x * (1 - |x|)) =
      ∫ x in (-1 : ℝ)..0, (x + x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    change x * (1 - |x|) = x + x ^ 2
    rw [abs_of_nonpos hx.2]
    ring
  have hright : (∫ x in (0 : ℝ)..1, x * (1 - |x|)) =
      ∫ x in (0 : ℝ)..1, (x - x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    change x * (1 - |x|) = x - x ^ 2
    rw [abs_of_nonneg hx.1]
    ring
  have hadd : (∫ x in (-1 : ℝ)..0, (x + x ^ 2)) =
      (∫ x in (-1 : ℝ)..0, x) + ∫ x in (-1 : ℝ)..0, x ^ 2 := by
    apply intervalIntegral.integral_add
    · exact continuous_id.intervalIntegrable _ _
    · exact (continuous_id.pow 2).intervalIntegrable _ _
  have hsub : (∫ x in (0 : ℝ)..1, (x - x ^ 2)) =
      (∫ x in (0 : ℝ)..1, x) - ∫ x in (0 : ℝ)..1, x ^ 2 := by
    apply intervalIntegral.integral_sub
    · exact continuous_id.intervalIntegrable _ _
    · exact (continuous_id.pow 2).intervalIntegrable _ _
  rw [hleft, hright, hadd, hsub]
  norm_num [integral_id, integral_pow]

lemma flatDen_step_mean (β : ℝ) : mean (step β flatDen) = 0 := by
  unfold mean
  calc
    (∫ x in (-1 : ℝ)..1, x * step β flatDen x) =
        ∫ x in (-1 : ℝ)..1, x * (1 - |x|) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hxI : x ∈ I := by
        have hx' := hx
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx'
        exact hx'
      change x * step β flatDen x = x * (1 - |x|)
      rw [flatDen_step hxI]
    _ = 0 := integral_x_one_sub_abs

lemma iterate_eq_zero {β : ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hx : f x = 0) (n : ℕ) : (step β)^[n] f x = 0 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp only [step]
      rw [ih]
      ring

lemma not_weakLimit_of_forall_eq_zero
    {β : ℝ} {f : ℝ → ℝ} {a : ℝ} {φ : ℝ → ℝ}
    (hφa : φ a ≠ 0)
    (hzero : ∀ (n : ℕ) (x : ℝ), φ x * (step β)^[n] f x = 0)
    (hcont : ContinuousOn φ I)
    (hlim : WeakLimit β f a) : False := by
  have hseq :
      (fun n : ℕ => ∫ x in (-1 : ℝ)..1, φ x * (step β)^[n] f x) =
        (fun _ : ℕ => (0 : ℝ)) := by
    funext n
    have he : (fun x : ℝ => φ x * (step β)^[n] f x) = fun _ => 0 := by
      funext x
      exact hzero n x
    rw [he]
    simp
  have ht := hlim φ hcont
  rw [hseq] at ht
  have hconst : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds
  have heq : φ a = 0 := tendsto_nhds_unique ht hconst
  exact hφa heq

noncomputable def rightDen : ℝ → ℝ := fun x => 4 * max 0 (2 * x - 1)

lemma continuous_rightDen : Continuous rightDen := by
  unfold rightDen
  fun_prop

lemma rightDen_integral : (∫ x in (-1 : ℝ)..1, rightDen x) = 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (f := rightDen) (a := -1) (b := 1 / 2) (c := 1)
    (continuous_rightDen.intervalIntegrable _ _)
    (continuous_rightDen.intervalIntegrable _ _)]
  have hzero : (∫ x in (-1 : ℝ)..(1 / 2), rightDen x) = 0 := by
    calc
      _ = ∫ x in (-1 : ℝ)..(1 / 2), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1 / 2)] at hx
        unfold rightDen
        rw [max_eq_left (by linarith [hx.2] : 2 * x - 1 ≤ 0)]
        ring
      _ = 0 := by simp
  have hpoly : (∫ x in (1 / 2 : ℝ)..1, rightDen x) =
      ∫ x in (1 / 2 : ℝ)..1, (8 * x - 4) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    unfold rightDen
    rw [max_eq_right (by linarith [hx.1] : 0 ≤ 2 * x - 1)]
    ring
  have hsub : (∫ x in (1 / 2 : ℝ)..1, (8 * x - 4)) =
      (∫ x in (1 / 2 : ℝ)..1, 8 * x) -
        ∫ x in (1 / 2 : ℝ)..1, (4 : ℝ) := by
    apply intervalIntegral.integral_sub
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  rw [hzero, hpoly, zero_add, hsub, intervalIntegral.integral_const_mul]
  norm_num [integral_id, intervalIntegral.integral_const]

lemma rightDen_density : Density rightDen := by
  refine ⟨?_, ?_, rightDen_integral⟩
  · intro _ _
    unfold rightDen
    positivity
  · exact continuous_rightDen.intervalIntegrable _ _

noncomputable def rightTest : ℝ → ℝ := fun x => max 0 (1 - 2 * x)

lemma continuous_rightTest : Continuous rightTest := by
  unfold rightTest
  fun_prop

noncomputable def leftDen : ℝ → ℝ := fun x => 4 * max 0 (-2 * x - 1)

lemma continuous_leftDen : Continuous leftDen := by
  unfold leftDen
  fun_prop

lemma leftDen_integral : (∫ x in (-1 : ℝ)..1, leftDen x) = 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (f := leftDen) (a := -1) (b := -1 / 2) (c := 1)
    (continuous_leftDen.intervalIntegrable _ _)
    (continuous_leftDen.intervalIntegrable _ _)]
  have hpoly : (∫ x in (-1 : ℝ)..(-1 / 2), leftDen x) =
      ∫ x in (-1 : ℝ)..(-1 / 2), (-8 * x - 4) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ -1 / 2)] at hx
    unfold leftDen
    rw [max_eq_right (by linarith [hx.2] : 0 ≤ -2 * x - 1)]
    ring
  have hzero : (∫ x in (-1 / 2 : ℝ)..1, leftDen x) = 0 := by
    calc
      _ = ∫ x in (-1 / 2 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1)] at hx
        unfold leftDen
        rw [max_eq_left (by linarith [hx.1] : -2 * x - 1 ≤ 0)]
        ring
      _ = 0 := by simp
  have hsub : (∫ x in (-1 : ℝ)..(-1 / 2), (-8 * x - 4)) =
      (∫ x in (-1 : ℝ)..(-1 / 2), -8 * x) -
        ∫ x in (-1 : ℝ)..(-1 / 2), (4 : ℝ) := by
    apply intervalIntegral.integral_sub
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  rw [hpoly, hzero, hsub, add_zero, intervalIntegral.integral_const_mul]
  norm_num [integral_id, intervalIntegral.integral_const]

lemma leftDen_density : Density leftDen := by
  refine ⟨?_, ?_, leftDen_integral⟩
  · intro _ _
    unfold leftDen
    positivity
  · exact continuous_leftDen.intervalIntegrable _ _

noncomputable def leftTest : ℝ → ℝ := fun x => max 0 x

lemma continuous_leftTest : Continuous leftTest := by
  unfold leftTest
  fun_prop

end OMA

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_431922.main) := by
  intro h
  rcases h with h | h | h | h
  · have hm := h (1 / 2 : ℝ) (by norm_num) (by norm_num) flatDen flatDen_density
    rw [flatDen_step_mean, flatDen_mean] at hm
    exact lt_irrefl 0 hm
  · have hm := h (2 : ℝ) (by norm_num) flatDen flatDen_density
    rw [flatDen_step_mean, flatDen_mean] at hm
    exact lt_irrefl 0 hm
  · have hw := h (1 / 2 : ℝ) (by norm_num) (by norm_num) rightDen rightDen_density
    refine not_weakLimit_of_forall_eq_zero (φ := rightTest) (a := 0)
      (by norm_num [rightTest]) ?_ continuous_rightTest.continuousOn hw
    intro n x
    rcases le_total x (1 / 2) with hx | hx
    · have hz : rightDen x = 0 := by
        unfold rightDen
        rw [max_eq_left (by linarith : 2 * x - 1 ≤ 0)]
        ring
      rw [iterate_eq_zero hz n]
      ring
    · have hz : rightTest x = 0 := by
        unfold rightTest
        rw [max_eq_left (by linarith : 1 - 2 * x ≤ 0)]
      rw [hz, zero_mul]
  · have hw := h (2 : ℝ) (by norm_num) leftDen leftDen_density
    refine not_weakLimit_of_forall_eq_zero (φ := leftTest) (a := 1)
      (by norm_num [leftTest]) ?_ continuous_leftTest.continuousOn hw
    intro n x
    rcases le_total x 0 with hx | hx
    · have hz : leftTest x = 0 := by
        unfold leftTest
        rw [max_eq_left hx]
      rw [hz, zero_mul]
    · have hz : leftDen x = 0 := by
        unfold leftDen
        rw [max_eq_left (by linarith : -2 * x - 1 ≤ 0)]
        ring
      rw [iterate_eq_zero hz n]
      ring
