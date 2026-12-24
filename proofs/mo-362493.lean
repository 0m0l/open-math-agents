import OMAStatements.S_mo_362493
import Mathlib.Tactic

open OMA.S_mo_362493
open scoped ENNReal

namespace OMA.P_mo_362493

abbrev L1 := lp (fun _ : ℕ => ℝ) 1
abbrev L2 := lp (fun _ : ℕ => ℝ) 2

lemma map_sq (x : ℝ) : ‖mazurMap x‖ ^ (2 : ℕ) = ‖x‖ := by
  simp only [Real.norm_eq_abs, sq_abs, mazurMap]
  split <;> simp [Real.sq_sqrt (abs_nonneg x)]

lemma inv_norm (x : ℝ) : ‖mazurInv x‖ = ‖x‖ ^ (2 : ℕ) := by
  simp [mazurInv, Real.norm_eq_abs, abs_mul, pow_two]

lemma inv_map (x : ℝ) : mazurInv (mazurMap x) = x := by
  have hs := Real.sqrt_nonneg |x|
  have hsq := Real.sq_sqrt (abs_nonneg x)
  by_cases hx : 0 ≤ x
  · simp only [mazurInv, mazurMap, if_pos hx, one_mul, abs_of_nonneg hs]
    nlinarith [abs_of_nonneg hx]
  · simp only [mazurInv, mazurMap, if_neg hx, neg_mul, one_mul, abs_neg, abs_of_nonneg hs]
    nlinarith [abs_of_neg (lt_of_not_ge hx)]

lemma map_inv (x : ℝ) : mazurMap (mazurInv x) = x := by
  have h : |mazurInv x| = x ^ (2 : ℕ) := by simp [mazurInv, abs_mul, ← pow_two]
  by_cases hx : 0 ≤ x
  · have hx' : 0 ≤ mazurInv x := mul_nonneg hx (abs_nonneg x)
    simp [mazurMap, hx', h, Real.sqrt_sq hx]
  · have hx' : ¬ 0 ≤ mazurInv x :=
      not_le.mpr (mul_neg_of_neg_of_pos (lt_of_not_ge hx) (abs_pos.mpr (ne_of_lt (lt_of_not_ge hx))))
    simp [mazurMap, hx', h, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hx)]

lemma sqrt_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ (2 : ℕ) ≤ |a - b| := by
  have hsa := Real.sqrt_nonneg a
  have hsb := Real.sqrt_nonneg b
  have hqa := Real.sq_sqrt ha
  have hqb := Real.sq_sqrt hb
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    have h := mul_nonneg hsa (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    have h := mul_nonneg hsb (sub_nonneg.mpr (Real.sqrt_le_sqrt hba))
    nlinarith

lemma map_bound (x y : ℝ) : ‖mazurMap x - mazurMap y‖ ^ (2 : ℕ) ≤ 2 * ‖x - y‖ := by
  have h₁ := Real.sq_sqrt (abs_nonneg x)
  have h₂ := Real.sq_sqrt (abs_nonneg y)
  have h₃ := sq_nonneg (Real.sqrt |x| - Real.sqrt |y|)
  have h₄ := sqrt_bound (abs_nonneg x) (abs_nonneg y)
  have h₅ := abs_abs_sub_abs_le_abs_sub x y
  have h₆ := abs_nonneg (x - y)
  simp only [Real.norm_eq_abs, sq_abs, mazurMap]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp only [hx, hy, if_true, if_false, one_mul, neg_mul]
  · nlinarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]
    rw [abs_of_nonneg hx] at *
    rw [abs_of_neg (lt_of_not_ge hy)] at *
    nlinarith
  · rw [abs_of_nonpos (by linarith : x - y ≤ 0)]
    rw [abs_of_neg (lt_of_not_ge hx)] at *
    rw [abs_of_nonneg hy] at *
    nlinarith
  · nlinarith

lemma inv_bound (x y : ℝ) :
    ‖mazurInv x - mazurInv y‖ ≤ ‖x - y‖ * ‖x‖ + ‖x - y‖ * ‖y‖ := by
  simp only [Real.norm_eq_abs, mazurInv]
  rw [show x * |x| - y * |y| = (|x| - |y|) * x + (x - y) * |y| by ring]
  exact (abs_add_le ..).trans (by
    rw [abs_mul, abs_mul, abs_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub x y) (abs_nonneg x)) le_rfl)

lemma twoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num

lemma summable_one (f : L1) : Summable (fun n => ‖f n‖) := by
  simpa using (lp.memℓp f).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)

lemma summable_two (f : L2) : Summable (fun n => ‖f n‖ ^ (2 : ℕ)) := by
  simpa [twoReal, Real.rpow_two] using (lp.memℓp f).summable (by simp [twoReal] : 0 < (2 : ℝ≥0∞).toReal)

lemma norm_one (f : L1) : ‖f‖ = ∑' n, ‖f n‖ := by
  simpa using lp.norm_rpow_eq_tsum (by simp : 0 < (1 : ℝ≥0∞).toReal) f

lemma norm_two (f : L2) : ‖f‖ ^ (2 : ℕ) = ∑' n, ‖f n‖ ^ (2 : ℕ) := by
  simpa [twoReal, Real.rpow_two] using lp.norm_rpow_eq_tsum (by simp [twoReal] : 0 < (2 : ℝ≥0∞).toReal) f

noncomputable def forward (f : L1) : L2 :=
  ⟨fun n => mazurMap (f n), memℓp_gen (by simpa only [twoReal, Real.rpow_two, map_sq] using summable_one f)⟩

def backward (f : L2) : L1 :=
  ⟨fun n => mazurInv (f n), memℓp_gen (by simpa only [ENNReal.toReal_one, Real.rpow_one, inv_norm] using summable_two f)⟩

lemma forward_bound (f g : L1) : ‖forward f - forward g‖ ^ (2 : ℕ) ≤ 2 * ‖f - g‖ := by
  rw [norm_two, norm_one, ← tsum_mul_left]
  exact (summable_two (forward f - forward g)).tsum_le_tsum
    (fun n => map_bound (f n) (g n)) ((summable_one (f - g)).mul_left 2)

lemma backward_bound (f g : L2) : ‖backward f - backward g‖ ≤ ‖f - g‖ * (‖f‖ + ‖g‖) := by
  have hc : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    simpa [twoReal] using Real.HolderConjugate.two_two
  obtain ⟨hf, hf'⟩ := lp.tsum_mul_le_mul_norm hc (f - g) f
  obtain ⟨hg, hg'⟩ := lp.tsum_mul_le_mul_norm hc (f - g) g
  rw [norm_one, mul_add]
  refine ((summable_one (backward f - backward g)).tsum_le_tsum
     (fun n => inv_bound (f n) (g n)) (hf.add hg)).trans ?_
  exact (hf.tsum_add hg).le.trans (add_le_add hf' hg')

lemma continuous_forward : Continuous forward := by
  refine Metric.continuous_iff.mpr fun b ε hε => ⟨ε ^ 2 / 2, by positivity, fun a ha => ?_⟩
  rw [dist_eq_norm] at ha ⊢
  nlinarith [forward_bound a b, norm_nonneg (forward a - forward b)]

lemma continuous_backward : Continuous backward := by
  have hC (b : L2) : 0 < 2 * ‖b‖ + 1 := by positivity
  refine Metric.continuous_iff.mpr fun b ε hε =>
    ⟨min 1 (ε / (2 * ‖b‖ + 1)), lt_min zero_lt_one (div_pos hε (hC b)), fun a ha => ?_⟩
  rw [dist_eq_norm, lt_min_iff] at ha
  rw [dist_eq_norm]
  have hab : ‖a‖ + ‖b‖ ≤ 2 * ‖b‖ + 1 := by linarith [norm_le_insert' a b]
  exact (backward_bound a b).trans_lt <|
    (mul_le_mul_of_nonneg_left hab (norm_nonneg _)).trans_lt ((lt_div_iff₀ (hC b)).mp ha.2)

end OMA.P_mo_362493

open OMA.P_mo_362493

theorem OMA.solution : type_of% @OMA.S_mo_362493.main := by
  refine ⟨⟨⟨forward, backward, ?_, ?_⟩, continuous_forward, continuous_backward⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact fun f => lp.ext (funext fun n => inv_map (f n))
  · exact fun f => lp.ext (funext fun n => map_inv (f n))
