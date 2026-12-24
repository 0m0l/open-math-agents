import OMAStatements.S_mo_207449
import Mathlib

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_207449

namespace OMA.P_mo_207449

noncomputable section

/-- On the second half of the doubled interval, repeat the first half with the opposite sign. -/
private def signedStep : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun x =>
      if x ≤ (2 : ℝ) ^ n then signedStep n x else -signedStep n (x - 2 ^ n)

private theorem signedStep_values (n : ℕ) (x : ℝ) :
    signedStep n x = 1 ∨ signedStep n x = -1 := by
  induction n generalizing x with
  | zero => exact Or.inl rfl
  | succ n ih =>
    change (if x ≤ (2 : ℝ) ^ n then signedStep n x
      else -signedStep n (x - 2 ^ n)) = 1 ∨
        (if x ≤ (2 : ℝ) ^ n then signedStep n x
          else -signedStep n (x - 2 ^ n)) = -1
    split_ifs
    · exact ih x
    · rcases ih (x - 2 ^ n) with h | h <;> simp [h]

private theorem signedStep_measurable (n : ℕ) : Measurable (signedStep n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ih.ite measurableSet_Iic (ih.comp (measurable_id.sub_const _)).neg

private theorem integrable_mul_bounded {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) (a b : ℝ) :
    IntervalIntegrable (fun x => f x * g x) volume a b := by
  apply (hf.intervalIntegrable a b).mono_fun (hf.measurable.mul hg).aestronglyMeasurable
  filter_upwards [] with x
  change ‖f x * g x‖ ≤ ‖f x‖
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb x)

private theorem integrable_mul_step (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun x => f x * signedStep n x) volume a b := by
  apply integrable_mul_bounded hf (signedStep_measurable n) _ a b
  intro x
  rcases signedStep_values n x with h | h <;> simp [h]

private theorem shifted_moment (n i : ℕ) (d t : ℝ)
    (h : ∀ j < i, (∫ x in (0 : ℝ)..t, x ^ j * signedStep n x) = 0) :
    (∫ x in (0 : ℝ)..t, (x + d) ^ i * signedStep n x) =
      ∫ x in (0 : ℝ)..t, x ^ i * signedStep n x := by
  let term (j : ℕ) (x : ℝ) := (d ^ (i - j) * (i.choose j : ℝ)) * (x ^ j * signedStep n x)
  calc
    _ = ∫ x in (0 : ℝ)..t, ∑ j ∈ Finset.range (i + 1), term j x := by
      apply intervalIntegral.integral_congr
      intro x _
      change (x + d) ^ i * signedStep n x = ∑ j ∈ Finset.range (i + 1), term j x
      rw [add_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [term]
      ring
    _ = ∑ j ∈ Finset.range (i + 1), ∫ x in (0 : ℝ)..t, term j x := by
      apply intervalIntegral.integral_finsetSum
      intro j _
      exact (integrable_mul_step n (continuous_id.pow j) 0 t).const_mul _
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · simp [term]
      · intro j hj hji
        have hjlt : j < i := by
          have hle := Finset.mem_range.mp hj
          omega
        simp [term, intervalIntegral.integral_const_mul, h j hjlt]
      · simp

private theorem signed_moments (n i : ℕ) (hi : i < n) :
    (∫ x in (0 : ℝ)..(2 : ℝ) ^ n, x ^ i * signedStep n x) = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    let t : ℝ := 2 ^ n
    have ht : 0 < t := by dsimp [t]; positivity
    have hsplit : (2 : ℝ) ^ (n + 1) = t + t := by rw [pow_succ, mul_two]
    have hleft :
        (∫ x in (0 : ℝ)..t, x ^ i * signedStep (n + 1) x) =
          ∫ x in (0 : ℝ)..t, x ^ i * signedStep n x := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht.le
      intro x hx
      have hxt : x ≤ (2 : ℝ) ^ n := hx.2.le
      simp only [signedStep, if_pos hxt]
    have hright :
        (∫ x in t..t + t, x ^ i * signedStep (n + 1) x) =
          -(∫ x in (0 : ℝ)..t, (x + t) ^ i * signedStep n x) := by
      calc
        _ = ∫ x in t..t + t, -(x ^ i * signedStep n (x - t)) := by
          apply intervalIntegral.integral_congr_Ioo_of_le (le_add_of_nonneg_right ht.le)
          intro x hx
          have hxt : ¬ x ≤ (2 : ℝ) ^ n := not_le.mpr hx.1
          simp only [signedStep, if_neg hxt, mul_neg, t]
        _ = -(∫ x in t..t + t, x ^ i * signedStep n (x - t)) :=
          intervalIntegral.integral_neg
        _ = _ := by
          congr 1
          simpa only [zero_add, add_sub_cancel_right] using
            (intervalIntegral.integral_comp_add_right
              (fun x => x ^ i * signedStep n (x - t)) (a := 0) (b := t) t).symm
    have hfirst : IntervalIntegrable (fun x => x ^ i * signedStep (n + 1) x) volume 0 t :=
      integrable_mul_step (n + 1) (continuous_id.pow i) 0 t
    have hsecond : IntervalIntegrable (fun x => x ^ i * signedStep (n + 1) x) volume t (t + t) :=
      integrable_mul_step (n + 1) (continuous_id.pow i) t (t + t)
    rw [hsplit, ← intervalIntegral.integral_add_adjacent_intervals hfirst hsecond, hleft, hright,
      shifted_moment n i t t (fun j hj => ih j (by omega)), add_neg_cancel]

private def unitSign (n : ℕ) (x : ℝ) : ℝ := signedStep (n + 1) ((2 : ℝ) ^ (n + 1) * x)

private theorem unit_moment (n i : ℕ) (hi : i ≤ n) :
    (∫ x in (0 : ℝ)..1, x ^ i * unitSign n x) = 0 := by
  let t : ℝ := 2 ^ (n + 1)
  have ht : t ≠ 0 := by dsimp [t]; positivity
  have hscale := intervalIntegral.integral_comp_mul_left
    (fun x => x ^ i * signedStep (n + 1) x) (a := 0) (b := 1) ht
  have hzero : (∫ x in (0 : ℝ)..t, x ^ i * signedStep (n + 1) x) = 0 :=
    signed_moments (n + 1) i (by omega)
  rw [mul_zero, mul_one, hzero, smul_zero] at hscale
  have hmul : t ^ i * (∫ x in (0 : ℝ)..1, x ^ i * unitSign n x) = 0 := by
    simpa only [mul_pow, mul_assoc, intervalIntegral.integral_const_mul, unitSign, t]
      using hscale
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ ht)

private theorem profile_integrable (f : Profile) (i : ℕ) :
    IntervalIntegrable (fun x => x ^ i * f.val x) volume 0 1 := by
  apply integrable_mul_bounded (continuous_id.pow i) f.property.1 _ 0 1
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (f.property.2 x).1]
  exact (f.property.2 x).2

private theorem separated_profiles (n : ℕ) :
    ∃ f g : Profile, (∀ i ≤ n, moment f i = moment g i) ∧
      ∀ x, ‖f.val x - g.val x‖ = 1 := by
  have hm : Measurable (unitSign n) :=
    (signedStep_measurable (n + 1)).comp (measurable_const.mul measurable_id)
  have hv (x : ℝ) : unitSign n x = 1 ∨ unitSign n x = -1 := signedStep_values _ _
  let f : Profile := ⟨fun x => (1 + unitSign n x) / 2,
    (measurable_const.add hm).div_const _, fun x => by
      rcases hv x with h | h <;> norm_num [h]⟩
  let g : Profile := ⟨fun x => (1 - unitSign n x) / 2,
    (measurable_const.sub hm).div_const _, fun x => by
      rcases hv x with h | h <;> norm_num [h]⟩
  have hdiff (x : ℝ) : f.val x - g.val x = unitSign n x := by
    dsimp [f, g]
    ring
  refine ⟨f, g, ?_, fun x => ?_⟩
  · intro i hi
    apply sub_eq_zero.mp
    unfold moment
    rw [← intervalIntegral.integral_sub (profile_integrable f i) (profile_integrable g i)]
    simpa only [← mul_sub, hdiff] using unit_moment n i hi
  · rw [hdiff]
    rcases hv x with h | h <;> simp [h]

private abbrev unitMeasure := volume.restrict (Ioc (0 : ℝ) 1)

private theorem one_norm {p : ℝ≥0∞} (hp : p ≠ 0) :
    eLpNorm (fun _ : ℝ => (1 : ℝ)) p unitMeasure = 1 := by
  have hmass : unitMeasure univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  have hmeasure : unitMeasure ≠ 0 := by
    intro h
    simp [h] at hmass
  rw [eLpNorm_const 1 hp hmeasure, hmass]
  simp

private theorem diam_le_one (n : ℕ) {p : ℝ≥0∞} (hp : p ≠ 0)
    (s : Fin (n + 1) → ℝ) : diameter n p s ≤ 1 := by
  unfold diameter
  refine iSup_le fun f => iSup_le fun g => ?_
  rw [← one_norm hp]
  apply eLpNorm_mono_ae
  filter_upwards [] with x
  have hf := f.val.property.2 x
  have hg := g.val.property.2 x
  simp only [Real.norm_eq_abs, abs_one, abs_le]
  exact ⟨by linarith [hf.1, hg.2], by linarith [hf.2, hg.1]⟩

private def zeroProfile : Profile := ⟨fun _ => 0, measurable_const, by simp⟩

private theorem ae_zero_of_moment {f : Profile} (hf : moment f 0 = 0) :
    f.val =ᵐ[unitMeasure] 0 := by
  have hi : IntervalIntegrable f.val volume 0 1 := by
    simpa only [pow_zero, one_mul] using profile_integrable f 0
  have hnonneg : 0 ≤ᵐ[unitMeasure] f.val :=
    Filter.Eventually.of_forall fun x => (f.property.2 x).1
  apply (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one hnonneg hi).mp
  simpa [moment] using hf

theorem extrema (n : ℕ) (p : ℝ≥0∞) (hp : p ≠ 0) :
    (⨆ f : Profile, diameter n p (fun i => moment f i)) = 1 ∧
    (⨅ f : Profile, diameter n p (fun i => moment f i)) = 0 := by
  constructor
  · refine le_antisymm (iSup_le fun f => diam_le_one n hp _) ?_
    obtain ⟨f, g, hm, hd⟩ := separated_profiles n
    have hdia : 1 ≤ diameter n p (fun i => moment f i) := by
      unfold diameter
      refine le_iSup_of_le ⟨f, fun _ => rfl⟩ ?_
      refine le_iSup_of_le ⟨g, fun i => (hm i (Nat.le_of_lt_succ i.isLt)).symm⟩ ?_
      change 1 ≤ eLpNorm (fun x => f.val x - g.val x) p unitMeasure
      rw [eLpNorm_congr_norm_ae (g := fun _ => (1 : ℝ))
        (Filter.Eventually.of_forall (by simpa only [norm_one] using hd)), one_norm hp]
    exact hdia.trans (le_iSup (fun a : Profile => diameter n p (fun i => moment a i)) f)
  · refine le_antisymm ((iInf_le _ zeroProfile).trans ?_) bot_le
    unfold diameter
    refine iSup_le fun f => iSup_le fun g => ?_
    have hz : moment zeroProfile 0 = 0 := by simp [moment, zeroProfile]
    have hf := ae_zero_of_moment ((f.property ⟨0, Nat.zero_lt_succ n⟩).trans hz)
    have hg := ae_zero_of_moment ((g.property ⟨0, Nat.zero_lt_succ n⟩).trans hz)
    have heq : (fun x => f.val.val x - g.val.val x) =ᵐ[unitMeasure] 0 := by
      filter_upwards [hf, hg] with x hx hy
      simp [hx, hy]
    rw [eLpNorm_congr_ae heq, eLpNorm_zero]

end

end OMA.P_mo_207449

theorem OMA.solution : type_of% @OMA.S_mo_207449.main := by
  intro n p hp
  apply OMA.P_mo_207449.extrema n p
  rcases hp with rfl | rfl | rfl <;> norm_num
