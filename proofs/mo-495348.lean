import OMAStatements.S_mo_495348
import Mathlib

namespace OMA_H_S
open scoped Matrix Topology

theorem locmin (n : ℕ) (f : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ)
    (hf : ContDiffAt ℝ (2 : ℕ) f u) (h0 : fderiv ℝ f u = 0)
    (c : ℝ) (hc : 0 < c) (hpos : ∀ v, c * ‖v‖^2 ≤ fderiv ℝ (fderiv ℝ f) u v v) :
    IsLocalMin f u := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) u := hf.fderiv_right (by norm_cast)
  have h2 := (h1.differentiableAt (by norm_num)).hasFDerivAt
  have h3 := h2.isLittleO.def hc
  have h4 : ∀ᶠ x in 𝓝 u, DifferentiableAt ℝ f x := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact hx.differentiableAt (by norm_num)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and h4)
  refine Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun x hx => ?_⟩
  set d := x - u with hd
  have hdr : ‖d‖ < r := by rwa [hd, ← dist_eq_norm]
  have hmem : ∀ t ∈ Set.Icc (0:ℝ) 1, u + t • d ∈ Metric.ball u r := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hdr
  have hg : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun s : ℝ => f (u + s • d)) (fderiv ℝ f (u + t • d) d) t := by
    intro t ht
    have hl : HasDerivAt (fun s : ℝ => u + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add u
    exact (hb _ (hmem t ht)).2.hasFDerivAt.comp_hasDerivAt t hl
  have hmono : MonotoneOn (fun s : ℝ => f (u + s • d)) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => fderiv ℝ f (u + t • d) d) (convex_Icc _ _)
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ?_)
    have ht' := interior_subset ht
    have e := (hb _ (hmem t ht')).1
    rw [h0, sub_zero, add_sub_cancel_left] at e
    have e2 := (ContinuousLinearMap.le_opNorm (fderiv ℝ f (u + t • d) - fderiv ℝ (fderiv ℝ f) u (t • d)) d).trans
      (mul_le_mul_of_nonneg_right e (norm_nonneg d))
    rw [ContinuousLinearMap.sub_apply, map_smul, ContinuousLinearMap.smul_apply, norm_smul,
      Real.norm_of_nonneg ht'.1, Real.norm_eq_abs, smul_eq_mul] at e2
    have := (abs_le.1 e2).1
    have := mul_le_mul_of_nonneg_left (hpos d) ht'.1
    nlinarith
  have := hmono (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simpa [hd] using this

end OMA_H_S

open scoped Matrix Topology

theorem OMA.solution : type_of% @OMA.S_mo_495348.main := by
  refine ⟨?_, ?_⟩
  · intro J
    have hJ : ∀ x, J x = 1/20 - (x-1)^4 * (4*x+1) / 20 := fun x => by simp only [J]; ring
    have hd : deriv J = fun x => x * (1-x)^3 := by
      funext x
      have : HasDerivAt J (x * (1-x)^3) x := by
        have := ((((hasDerivAt_pow 2 x).div_const 2).sub (hasDerivAt_pow 3 x)).add
          (((hasDerivAt_pow 4 x).const_mul 3).div_const 4)).sub ((hasDerivAt_pow 5 x).div_const 5)
        refine this.congr_deriv ?_
        push_cast; ring
      exact this.deriv
    have hdd : deriv (deriv J) 1 = 0 := by
      rw [hd]
      have := (hasDerivAt_id (1:ℝ)).mul (((hasDerivAt_id (1:ℝ)).const_sub 1).pow 3)
      exact (this.congr_deriv (by simp)).deriv
    have hc : Continuous J := by simp only [J]; fun_prop
    have hle : ∀ x, 0 ≤ x → J x ≤ 1/20 := fun x hx => by
      rw [hJ]
      have : 0 ≤ (x-1)^4 * (4*x+1) := mul_nonneg (by positivity) (by linarith)
      linarith
    refine ⟨by simp only [J]; fun_prop, by simp [J], by norm_num [J], ?_, ?_, ?_, ?_, by norm_num [J],
      by simp [hd], ?_, hdd, by simp [hdd]⟩
    · intro x hx
      rcases (abs_eq (zero_le_one' ℝ)).1 hx with h | h <;> subst h <;> norm_num [J]
    · intro γ hγ h0 h1
      have : (1:ℝ) ∈ γ '' Set.Icc 0 1 :=
        intermediate_value_Icc zero_le_one hγ (by rw [h0, h1]; constructor <;> norm_num)
      obtain ⟨t, ht, e⟩ := this
      exact ⟨t, ht, by rw [e]; norm_num [J]⟩
    · refine ⟨fun t => 2*t, by fun_prop, by simp, by simp, fun t ht => hle _ (by linarith [ht.1])⟩
    · intro s hs _
      have hb : ∀ᶠ n in Filter.atTop, s n ∈ Set.Icc (-3:ℝ) 3 := by
        filter_upwards [hs.eventually (Metric.ball_mem_nhds _ one_pos)] with n hn
        rw [Real.dist_eq, hJ, abs_lt] at hn
        by_contra h
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h
        · have a : (4:ℝ)^4 ≤ (s n - 1)^4 := by
            have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (by linarith : (4:ℝ) ≤ -(s n - 1)) 4
            rwa [Even.neg_pow (by decide)] at this
          have := mul_le_mul a (by linarith : (11:ℝ) ≤ -(4 * s n + 1)) (by norm_num) (by positivity)
          nlinarith [hn.1, hn.2]
        · have a : (2:ℝ)^4 ≤ (s n - 1)^4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
          have := mul_le_mul a (by linarith : (13:ℝ) ≤ 4 * s n + 1) (by norm_num) (by positivity)
          nlinarith [hn.1, hn.2]
      obtain ⟨a, _, φ, hφ, h⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
      exact ⟨a, φ, hφ, h⟩
    · intro h
      obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
      have := hb (1 + r/2) (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
      rw [hJ 1, hJ (1+r/2)] at this
      have : 0 < (1 + r/2 - 1)^4 * (4*(1+r/2)+1) := by
        rw [add_sub_cancel_left]; positivity
      norm_num at *
      linarith
  · intro n f u H hf h0 hs hdet hH hnm
    by_contra hcon
    push Not at hcon
    have hpsd : H.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hs) (fun v => ?_)
      by_cases hv : v = 0
      · simp [hv]
      · simpa using hcon v hv
    have hpd : H.PosDef := hpsd.posDef_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
    apply hnm
    by_cases hn : ∃ v : Fin n → ℝ, v ≠ 0
    swap
    · push Not at hn
      exact Filter.Eventually.of_forall (fun x => by
        have : x = u := by rw [hn x, hn u]
        rw [this])
    obtain ⟨w, hw⟩ := hn
    have hcont : Continuous (fun v : Fin n → ℝ => v ⬝ᵥ H.mulVec v) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    have hne : (Metric.sphere (0 : Fin n → ℝ) 1).Nonempty :=
      ⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hw⟩
    obtain ⟨m, hm, hmin⟩ := (isCompact_sphere _ _).exists_isMinOn hne hcont.continuousOn
    have hm0 : m ≠ 0 := by
      intro h; rw [h] at hm; simp at hm
    have hc : 0 < m ⬝ᵥ H.mulVec m := by simpa using hpd.dotProduct_mulVec_pos hm0
    refine OMA_H_S.locmin n f u hf h0 _ hc (fun v => ?_)
    rw [hH]
    by_cases hv : v = 0
    · simp [hv]
    have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hv
    have := isMinOn_iff.1 hmin _ hmem
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
    have hp : 0 < ‖v‖ := norm_pos_iff.2 hv
    have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖v‖)
    refine this.trans (le_of_eq ?_)
    field_simp
