import OMAStatements.S_mo_496816
import Mathlib

namespace OMA_H_S
open OMA.S_mo_496816

lemma d1 (c z : ℝ) (hc : 0 < c) : HasDerivAt (catenoid c) (Real.sinh (z / c)) z := by
  have h := (((hasDerivAt_id z).div_const c).cosh).const_mul c
  refine h.congr_deriv ?_
  simp only [id]; field_simp

lemma nd (ε z : ℝ) : HasDerivAt (neckProf ε) (6 * ε * z * (1 - z^2)^2) z := by
  have h := ((((hasDerivAt_pow 2 z).const_sub 1).pow 3).const_mul ε).const_sub 1
  refine h.congr_deriv ?_
  push_cast; ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_496816.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k r₀ t hk hr
    intro T
    have hT : 0 < T := by positivity
    have e : 2 * k * T = r₀^2 := by simp only [T]; field_simp
    refine ⟨hT, ?_, ?_⟩
    · simp [OMA.S_mo_496816.cylRad, e]
    · intro ht
      have hp : 0 < r₀^2 - 2 * k * t := by
        have := mul_lt_mul_of_pos_left ht (show (0:ℝ) < 2*k by positivity)
        linarith
      have hs : 0 < Real.sqrt (r₀^2 - 2 * k * t) := Real.sqrt_pos.2 hp
      refine ⟨hs, ?_⟩
      have h := (((hasDerivAt_id t).const_mul (2*k)).const_sub (r₀^2)).sqrt (ne_of_gt hp)
      refine h.congr_deriv ?_
      simp only [id, OMA.S_mo_496816.cylRad]; field_simp
  · intro r k t hk ht h
    have hd : ∀ s ∈ Set.Icc (0:ℝ) t, HasDerivAt (fun s => r s ^ 2 + 2 * k * s) (2 * r s * deriv r s + 2 * k) s := by
      intro s hs
      have := ((h s hs).1.hasDerivAt.pow 2).add ((hasDerivAt_id s).const_mul (2*k))
      refine this.congr_deriv ?_
      simp
    have anti : AntitoneOn (fun s => r s ^ 2 + 2 * k * s) (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' := interior_subset hs
        rw [(hd s hs').deriv]
        obtain ⟨_, hpos, hle⟩ := h s hs'
        have := mul_le_mul_of_nonneg_left hle hpos.le
        have e : r s * (-k / r s) = -k := by field_simp
        nlinarith
    have m := anti (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht) ht
    simp only [mul_zero, add_zero] at m
    refine ⟨by linarith, ?_⟩
    have := (h t (Set.right_mem_Icc.2 ht)).2.1
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [pow_pos this 2]
  · intro c z hc
    have e : deriv (OMA.S_mo_496816.catenoid c) = fun u => Real.sinh (u / c) :=
      funext fun u => (OMA_H_S.d1 c u hc).deriv
    have h2 : HasDerivAt (fun u : ℝ => deriv (OMA.S_mo_496816.catenoid c) u) (Real.cosh (z / c) / c) z := by
      rw [e]
      have h := ((hasDerivAt_id z).div_const c).sinh
      refine h.congr_deriv ?_
      simp only [id]; ring
    refine ⟨OMA_H_S.d1 c z hc, h2, ?_, ?_, ?_⟩
    · rw [h2.deriv, e]
      simp only [OMA.S_mo_496816.catenoid]
      have := Real.cosh_sq (z / c)
      field_simp
      linarith
    · have a : 1 / c < Real.sinh (1/c) := Real.self_lt_sinh_iff.2 (by positivity)
      have b := Real.sinh_lt_cosh (1/c)
      have := mul_lt_mul_of_pos_left (a.trans b) hc
      rwa [mul_one_div_cancel hc.ne'] at this
    · simp only [OMA.S_mo_496816.catenoid, neg_div, Real.cosh_neg]
  · intro ε hε
    have e : deriv (OMA.S_mo_496816.neckProf ε) = fun z => 6 * ε * z * (1 - z^2)^2 :=
      funext fun u => (OMA_H_S.nd ε u).deriv
    have h2 : deriv (fun s : ℝ => deriv (OMA.S_mo_496816.neckProf ε) s) 0 = 6 * ε := by
      rw [e]
      have h := ((hasDerivAt_id (0:ℝ)).const_mul (6*ε)).mul (((hasDerivAt_pow 2 (0:ℝ)).const_sub 1).pow 2)
      refine h.deriv.trans ?_
      simp
    refine ⟨by simp [OMA.S_mo_496816.neckProf], by simp [OMA.S_mo_496816.neckProf], by rw [e]; simp, by rw [e]; simp, h2, by rw [h2]; positivity⟩
