import OMAStatements.S_mo_503829
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.MonotoneConvergence

open OMA.S_mo_503829
open Filter

namespace OMA.P_mo_503829

lemma coth_limit (c : ℝ) (hc : 0 < c) :
    Tendsto (fun r : ℝ => Real.cosh (c * r) / Real.sinh (c * r)) atTop (nhds 1) := by
  have hexp : Tendsto (fun r : ℝ => Real.exp ((-2 * c) * r)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hratio : Tendsto
      (fun r : ℝ => (1 + Real.exp ((-2 * c) * r)) / (1 - Real.exp ((-2 * c) * r)))
      atTop (nhds 1) := by
    change Tendsto
      ((fun r : ℝ => 1 + Real.exp ((-2 * c) * r)) /
        (fun r : ℝ => 1 - Real.exp ((-2 * c) * r))) atTop (nhds 1)
    simpa only [add_zero, sub_zero, div_one] using
      (hexp.const_add 1).div (hexp.const_sub 1) (by norm_num)
  refine hratio.congr fun r => ?_
  have hfactor : Real.exp (c * r) * Real.exp ((-2 * c) * r) = Real.exp (-(c * r)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (c * r) * (1 + Real.exp ((-2 * c) * r))) /
          (Real.exp (c * r) * (1 - Real.exp ((-2 * c) * r))) :=
        (mul_div_mul_left _ _ (Real.exp_ne_zero _)).symm
    _ = _ := by
      rw [Real.cosh_eq, Real.sinh_eq, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp only [mul_add, mul_sub, mul_one, hfactor]

end OMA.P_mo_503829

open OMA.P_mo_503829

theorem OMA.solution : type_of% @OMA.S_mo_503829.main := by
  constructor
  · intro M inst γ hray
    have hlower (x : M) (t : ℝ) (ht : 0 ≤ t) :
        t ≤ dist x (γ 0) + dist x (γ t) := by
      have hd := dist_triangle_left (γ 0) (γ t) x
      rw [hray 0 t le_rfl ht, sub_zero, abs_of_nonneg ht] at hd
      exact hd
    have hlim (x : M) :
        Tendsto (fun t : ℝ => dist x (γ t) - t) atTop (nhds (busemann γ x)) := by
      unfold busemann
      apply tendsto_comp_val_Ici_atTop.mp
      apply tendsto_atTop_ciInf
      · intro s t hst
        have hst' : (s : ℝ) ≤ (t : ℝ) := hst
        have hd := dist_triangle x (γ s) (γ t)
        rw [hray s t s.property t.property, abs_of_nonneg (sub_nonneg.mpr hst')] at hd
        change dist x (γ t) - t ≤ dist x (γ s) - s
        linarith
      · refine ⟨-dist x (γ 0), ?_⟩
        rintro _ ⟨t, rfl⟩
        change -dist x (γ 0) ≤ dist x (γ t) - t
        linarith [hlower x t t.property]
    refine ⟨hlim, ?_, ?_⟩
    · intro x y
      refine le_of_tendsto_of_tendsto' ((hlim x).sub (hlim y)).abs tendsto_const_nhds ?_
      intro t
      change |(dist x (γ t) - t) - (dist y (γ t) - t)| ≤ dist x y
      rw [sub_sub_sub_cancel_right]
      exact abs_dist_sub_le x y (γ t)
    · intro x
      refine tendsto_atTop.2 fun a => ?_
      filter_upwards [eventually_ge_atTop (max 0 (a + dist x (γ 0)))] with t ht
      have h₀ : 0 ≤ t := le_trans (le_max_left _ _) ht
      have ha : a + dist x (γ 0) ≤ t := le_trans (le_max_right _ _) ht
      linarith [hlower x t h₀]
  · intro n K hK
    dsimp only
    let c := Real.sqrt (-K)
    let A : ℝ := ((n - 1 : ℕ) : ℝ) * c
    have hc : 0 < c := Real.sqrt_pos.2 (neg_pos.mpr hK)
    have hlimit :
        Tendsto (fun r : ℝ => A * (Real.cosh (c * r) / Real.sinh (c * r)))
          atTop (nhds A) := by
      simpa only [mul_one] using (coth_limit c hc).const_mul A
    refine ⟨hlimit, ?_, ?_⟩
    · simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.const_mul ((n - 1 : ℕ) : ℝ))
    · intro I r L C hI hr hle
      exact le_of_tendsto_of_tendsto hI ((hlimit.comp hr).mul_const C) hle
