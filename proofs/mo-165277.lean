import OMAStatements.S_mo_165277
import Mathlib

namespace OMA_H_S
open OMA.S_mo_165277 Filter

lemma htanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y := by
    funext y; exact Real.tanh_eq_sinh_div_cosh y
  rw [e]
  refine h.congr_deriv ?_
  field_simp

lemma hk (ε x : ℝ) : HasDerivAt (kink ε) ((1 - kink ε x ^ 2) * (Real.sqrt 2 * ε)⁻¹) x := by
  have h := (htanh (x / (Real.sqrt 2 * ε))).comp x ((hasDerivAt_id x).div_const (Real.sqrt 2 * ε))
  rw [one_div] at h
  exact h

lemma habs (x : ℝ) : |Real.tanh x| < 1 := by
  have hc := Real.cosh_pos x
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hc, div_lt_one hc, abs_lt]
  have h1 := Real.exp_pos x
  have h2 := Real.exp_pos (-x)
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> linarith

lemma htop : Tendsto Real.tanh atTop (nhds 1) := by
  have e : Real.tanh = fun x => 1 - 2 / (Real.exp (2*x) + 1) := by
    funext x
    have h1 := Real.exp_pos x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, two_mul, Real.exp_add, Real.exp_neg]
    field_simp
    ring
  rw [e]
  have h : Tendsto (fun x : ℝ => Real.exp (2*x) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
  have := (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (2:ℝ))).div_atTop h)
  simpa using this

lemma hbot : Tendsto Real.tanh atBot (nhds (-1)) := by
  have := (htop.comp tendsto_neg_atBot_atTop).neg
  refine this.congr (fun x => ?_)
  simp [Real.tanh_neg]

lemma heq (ε x : ℝ) (hε : 0 < ε) : (ε / 2) * (deriv (kink ε) x) ^ 2 = doubleWell (kink ε x) / ε := by
  rw [(hk ε x).deriv]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold doubleWell
  rw [mul_pow, inv_pow, mul_pow, h2]
  field_simp
  ring

end OMA_H_S

open OMA.S_mo_165277 Filter OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_165277.main := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro ε x hε
    have hc : 0 < Real.sqrt 2 * ε := by positivity
    have d1 : deriv (kink ε) = fun y => (1 - kink ε y ^ 2) * (Real.sqrt 2 * ε)⁻¹ :=
      funext fun y => (hk ε y).deriv
    have d2 : HasDerivAt (fun y => (1 - kink ε y ^ 2) * (Real.sqrt 2 * ε)⁻¹)
        (-(2 * kink ε x * ((1 - kink ε x ^ 2) * (Real.sqrt 2 * ε)⁻¹)) * (Real.sqrt 2 * ε)⁻¹) x := by
      have := (((hk ε x).pow 2).const_sub 1).mul_const (Real.sqrt 2 * ε)⁻¹
      refine this.congr_deriv ?_
      push_cast
      ring
    refine ⟨?_, habs _, ?_, ?_, ?_, ?_⟩
    · rw [d1, d2.deriv]
      field_simp
      rw [h2]
      push_cast
      ring
    · simp [kink]
    · simp [kink, neg_div, Real.tanh_neg]
    · exact htop.comp (tendsto_id.atTop_div_const hc)
    · exact hbot.comp (tendsto_id.atBot_div_const hc)
  · intro ε s x u hε
    refine ⟨⟨?_, ?_, ?_⟩, ?_, heq ε x hε⟩
    · unfold doubleWell; positivity
    · unfold doubleWell
      rw [div_eq_zero_iff, pow_eq_zero_iff two_ne_zero, sub_eq_zero, eq_comm (a := (1:ℝ)), sq_eq_one_iff]
      norm_num
    · have h : HasDerivAt doubleWell (s ^ 3 - s) s := by
        have := (((hasDerivAt_pow 2 s).const_sub 1).pow 2).div_const 4
        refine this.congr_deriv ?_
        push_cast
        ring
      exact h.deriv
    · unfold mmDensity
      have hW : 0 ≤ 2 * doubleWell (u x) := by unfold doubleWell; positivity
      have hr := Real.sq_sqrt hW
      generalize Real.sqrt (2 * doubleWell (u x)) = r at hr
      have hw : doubleWell (u x) = r ^ 2 / 2 := by linarith
      rw [hw, ← sq_abs (deriv u x)]
      generalize |deriv u x| = d
      have : ε / 2 * d ^ 2 + r ^ 2 / 2 / ε - d * r = (ε * d - r) ^ 2 / (2 * ε) := by
        field_simp
        ring
      have : 0 ≤ (ε * d - r) ^ 2 / (2 * ε) := by positivity
      linarith
  · intro ε L hε hL
    have key : ∀ δ : ℝ, 0 < δ → ∫ x in (-L)..L, mmDensity δ (kink δ) x
        = Real.sqrt 2 * (kink δ L - (kink δ L) ^ 3 / 3) := by
      intro δ hδ
      have hcont : Continuous (kink δ) :=
        continuous_iff_continuousAt.2 fun y => (hk δ y).continuousAt
      have e : mmDensity δ (kink δ) = fun x => (1 - kink δ x ^ 2) ^ 2 / (2 * δ) := by
        funext x
        unfold mmDensity
        rw [heq δ x hδ]
        unfold doubleWell
        field_simp
        ring
      have hF : ∀ x, HasDerivAt (fun y => Real.sqrt 2 / 2 * (kink δ y - kink δ y ^ 3 / 3))
          ((1 - kink δ x ^ 2) ^ 2 / (2 * δ)) x := by
        intro x
        have := ((hk δ x).sub (((hk δ x).pow 3).div_const 3)).const_mul (Real.sqrt 2 / 2)
        refine this.congr_deriv ?_
        push_cast
        field_simp
      rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hn : kink δ (-L) = -kink δ L := by simp [kink, neg_div, Real.tanh_neg]
      rw [hn]
      ring
    refine ⟨key ε hε, ?_, ?_⟩
    · have ht : Tendsto (fun δ => kink δ L) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have : Tendsto (fun δ : ℝ => L / Real.sqrt 2 * δ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
          tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
        refine (htop.comp this).congr (fun δ => ?_)
        simp only [Function.comp, kink]
        congr 1
        rw [div_mul_eq_div_div, div_eq_mul_inv (L / Real.sqrt 2)]
      have := (ht.sub ((ht.pow 3).div_const 3)).const_mul (Real.sqrt 2)
      have e : Real.sqrt 2 * (1 - 1 ^ 3 / 3) = 2 * Real.sqrt 2 / 3 := by ring
      rw [e] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (key δ hδ).symm
    · have e : Set.EqOn (fun s => Real.sqrt (2 * doubleWell s)) (fun s => Real.sqrt 2 / 2 * (1 - s ^ 2))
          (Set.uIcc (-1) 1) := by
        intro s hs
        rw [Set.uIcc_of_le (by norm_num)] at hs
        have h1 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        have : 2 * doubleWell s = (Real.sqrt 2 / 2 * (1 - s ^ 2)) ^ 2 := by
          unfold doubleWell
          rw [mul_pow, div_pow, h2]
          ring
        simp only []
        rw [this, Real.sqrt_sq (by positivity)]
      rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow]
      norm_num
      ring
