import OMAStatements.S_mo_363924
import Mathlib
namespace OMA.M363924H

theorem hP (k : ℕ) (hk : 1 ≤ k) (y : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y) ^ (k + 1)) ((k + 1 : ℝ) * (max 0 y) ^ k) y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have hev : (fun y : ℝ => (max 0 y) ^ (k + 1)) =ᶠ[nhds y] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds hy] with z hz
      rw [max_eq_left hz.le, zero_pow (by omega)]
    rw [max_eq_left hy.le, zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq hev
  · subst hy
    rw [max_self, zero_pow (by omega), mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, zero_pow (show k + 1 ≠ 0 by omega), sub_zero, smul_zero]
    have h1 : (fun h : ℝ => h ^ (k + 1)) =o[nhds 0] (fun h : ℝ => h) :=
      Asymptotics.isLittleO_pow_id (by omega)
    refine Asymptotics.IsBigO.trans_isLittleO ?_ h1
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h => ?_)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rcases le_total 0 h with hh | hh
    · rw [max_eq_right hh]
    · rw [max_eq_left hh, abs_zero]; exact abs_nonneg _
  · have hev : (fun y : ℝ => (max 0 y) ^ (k + 1)) =ᶠ[nhds y] (fun y => y ^ (k + 1)) := by
      filter_upwards [lt_mem_nhds hy] with z hz
      rw [max_eq_right hz.le]
    rw [max_eq_right hy.le]
    have := hasDerivAt_pow (k + 1) y
    simp only [Nat.add_sub_cancel] at this
    push_cast at this
    exact this.congr_of_eventuallyEq hev

end OMA.M363924H

open OMA.S_mo_363924 OMA.M363924H in
theorem OMA.solution : type_of% @OMA.S_mo_363924.main := by
  refine ⟨⟨1, 1, one_pos, le_rfl, fun M p x N _ => ?_⟩, ?_⟩
  · simp only [F]; constructor <;> linarith
  intro K hK
  set c : ℝ := (3/4) ^ 3 / 12 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c / (K + 1), by positivity, ?_⟩
  set ε := c / (K + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hd1 : ∀ x : ℝ, HasDerivAt (u ε (1/4)) ((max 0 (x + 1/4)) ^ 2 / 4) x := by
    intro x
    have h := (hP 2 (by norm_num) (x + 1/4)).comp x ((hasDerivAt_id x).add_const (1/4 : ℝ))
    have h2 := (h.div_const 12).const_add ε
    refine h2.congr_deriv ?_
    push_cast
    ring
  have hd2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (max 0 (x + 1/4)) ^ 2 / 4) (max 0 (x + 1/4) / 2) x := by
    intro x
    have h := (hP 1 le_rfl (x + 1/4)).comp x ((hasDerivAt_id x).add_const (1/4 : ℝ))
    have h2 := h.div_const 4
    refine h2.congr_deriv ?_
    push_cast
    ring
  have e1 : deriv (u ε (1/4)) = fun x : ℝ => (max 0 (x + 1/4)) ^ 2 / 4 :=
    funext fun x => (hd1 x).deriv
  have e2 : deriv (deriv (u ε (1/4))) = fun x : ℝ => max 0 (x + 1/4) / 2 := by
    rw [e1]; exact funext fun x => (hd2 x).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h2 : (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) = 1 + 1 := by norm_num
    rw [h2, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hd1 x).differentiableAt, by simp, ?_⟩
    rw [e1, contDiff_one_iff_deriv]
    refine ⟨fun x => (hd2 x).differentiableAt, ?_⟩
    rw [funext fun x => (hd2 x).deriv]
    fun_prop
  · intro x _
    simp only [u]
    have : 0 ≤ (max 0 (x + 1/4)) ^ 3 / 12 := by positivity
    linarith
  · intro x
    rw [e2, e1]
    simp only [F]
    have hm : 0 ≤ max 0 (x + 1/4) := le_max_left _ _
    rw [abs_of_nonneg (by positivity)]
    rw [show (max 0 (x + 1/4)) ^ 2 / 4 = (max 0 (x + 1/4) / 2) ^ 2 by ring]
    rw [Real.sqrt_sq (by positivity)]
    ring
  · simp only [u]
    rw [max_eq_right (by norm_num : (0:ℝ) ≤ 1/2 + 1/4), max_eq_left (by norm_num : (-1/2:ℝ) + 1/4 ≤ 0)]
    have e3 : (1/2 + 1/4 : ℝ) = 3/4 := by norm_num
    rw [e3, ← hc, zero_pow (by norm_num), zero_div, add_zero]
    rw [lt_div_iff₀ hε0, hε]
    field_simp
    nlinarith
