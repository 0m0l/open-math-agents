import OMAStatements.S_mo_203109
import Mathlib

open MeasureTheory Set Filter
open scoped Topology

namespace OMA_Helpers

abbrev Vec := Fin 2 → ℝ

def controls : Set Vec :=
  Metric.closedBall 0 1 ∩ {v | v 0 ^ 2 + v 1 ^ 2 = 1}

noncomputable def runningCost (x _u : Vec) : ℝ := min ‖x‖ 1

def dynamics (_x u : Vec) : Vec := u

theorem controls_compact : IsCompact controls := by
  apply (isCompact_closedBall (0 : Vec) (1 : ℝ)).inter_right
  exact isClosed_eq (((continuous_apply (0 : Fin 2)).pow 2).add
    ((continuous_apply (1 : Fin 2)).pow 2)) continuous_const

theorem zero_not_mem_controls : (0 : Vec) ∉ controls := by
  intro h
  have he : (0 : Vec) 0 ^ 2 + (0 : Vec) 1 ^ 2 = (1 : ℝ) := h.2
  norm_num at he

theorem positive_cost {u x : ℝ → Vec}
    (h : OMA.S_mo_203109.Admissible 2 2 1 0 0 controls dynamics u x) :
    0 < OMA.S_mo_203109.cost 2 2 1 runningCost u x := by
  obtain ⟨_, hu, hint, hx, _⟩ := h
  change IntervalIntegrable u volume 0 1 at hint
  have hprim (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      x t = ∫ s in (0 : ℝ)..t, u s := by
    simpa [dynamics] using hx t ht
  have hc : ContinuousOn (fun t => min ‖x t‖ 1) (Icc (0 : ℝ) 1) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hp
    exact (continuous_id.min continuous_const).comp_continuousOn (hp.congr hprim).norm
  have hn (t : ℝ) : 0 ≤ min ‖x t‖ 1 := le_min (norm_nonneg _) zero_le_one
  have hex : ∃ t ∈ Icc (0 : ℝ) 1, 0 < min ‖x t‖ 1 := by
    by_contra! hz
    have hzero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x t = 0 := by
      by_contra hne
      exact (not_lt_of_ge (hz t ht)) (lt_min (norm_pos_iff.mpr hne) zero_lt_one)
    have hfreq : ∃ᵐ t : ℝ ∂volume, t ∈ Ioo (0 : ℝ) 1 := by
      apply frequently_ae_iff.mpr
      change volume (Ioo (0 : ℝ) 1) ≠ 0
      simp [Real.volume_Ioo]
    obtain ⟨t, ht, hdt⟩ := (hfreq.and_eventually hint.ae_hasDerivAt_integral).exists
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have ht'' : t ∈ uIcc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht'
    have heq : (fun y => ∫ s in (0 : ℝ)..y, u s) =ᶠ[𝓝 t] (fun _ => (0 : Vec)) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      rw [← hprim y (Ioo_subset_Icc_self hy), hzero y (Ioo_subset_Icc_self hy)]
    have hd0 := (hasDerivAt_const t (0 : Vec)).congr_of_eventuallyEq heq
    have huz := (hdt ht'' 0 left_mem_uIcc).unique hd0
    exact zero_not_mem_controls (huz ▸ hu t ht')
  change 0 < ∫ t in (0 : ℝ)..1, min ‖x t‖ 1
  calc
    0 = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by simp
    _ < ∫ t in (0 : ℝ)..1, min ‖x t‖ 1 :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        zero_lt_one continuousOn_const hc (fun t _ => hn t) hex

theorem competitors (n : ℕ) (hn : 0 < (n : ℝ)) :
    ∃ u x, OMA.S_mo_203109.Admissible 2 2 1 0 0 controls dynamics u x ∧
      OMA.S_mo_203109.cost 2 2 1 runningCost u x ≤ 2 / ((n : ℝ) * (2 * Real.pi)) := by
  let w : ℝ := (n : ℝ) * (2 * Real.pi)
  have hw : 0 < w := by dsimp [w]; positivity
  let u : ℝ → Vec := fun t => ![Real.cos (w * t), Real.sin (w * t)]
  let x : ℝ → Vec := fun t => ![Real.sin (w * t) / w, (1 - Real.cos (w * t)) / w]
  have harg (t : ℝ) : HasDerivAt (fun y : ℝ => w * y) w t := by
    simpa using (hasDerivAt_id t).const_mul w
  have hd (t : ℝ) : HasDerivAt x (u t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [x, u, mul_div_cancel_right₀, hw.ne'] using (harg t).sin.div_const w
    · simpa [x, u, neg_mul, mul_div_cancel_right₀, hw.ne'] using
        ((harg t).cos.const_sub (1 : ℝ)).div_const w
  have hcw : Continuous (fun t : ℝ => w * t) := continuous_const.mul continuous_id
  have hcu : Continuous u := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_cos.comp hcw
    · exact Real.continuous_sin.comp hcw
  have hcx : Continuous x := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hx0 : x 0 = 0 := by
    ext i
    fin_cases i <;> simp [x]
  have hsin : Real.sin w = 0 := by
    simpa [w, Nat.cast_mul, mul_assoc] using Real.sin_nat_mul_pi (n * 2)
  have hcos : Real.cos w = 1 := Real.cos_nat_mul_two_pi n
  have hx1 : x 1 = 0 := by
    ext i
    fin_cases i <;> simp [x, hsin, hcos]
  refine ⟨u, x, ⟨hcu.measurable, ?_, hcu.intervalIntegrable _ _, ?_, hx1⟩, ?_⟩
  · intro t _
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i
      · simpa [u, Real.norm_eq_abs] using Real.abs_cos_le_one (w * t)
      · simpa [u, Real.norm_eq_abs] using Real.abs_sin_le_one (w * t)
    · change Real.cos (w * t) ^ 2 + Real.sin (w * t) ^ 2 = 1
      rw [add_comm, Real.sin_sq_add_cos_sq]
  · intro t _
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hd y) (hcu.intervalIntegrable (0 : ℝ) t)
    simpa [dynamics, hx0] using hi.symm
  · change (∫ t in (0 : ℝ)..1, min ‖x t‖ 1) ≤ 2 / w
    have hb (t : ℝ) : ‖x t‖ ≤ 2 / w := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      fin_cases i
      · change |Real.sin (w * t) / w| ≤ 2 / w
        rw [abs_div, abs_of_pos hw]
        exact div_le_div_of_nonneg_right ((Real.abs_sin_le_one _).trans (by norm_num)) hw.le
      · change |(1 - Real.cos (w * t)) / w| ≤ 2 / w
        rw [abs_div, abs_of_pos hw, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
        exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (w * t)]) hw.le
    have hc : Continuous (fun t => min ‖x t‖ 1) := hcx.norm.min continuous_const
    calc
      (∫ t in (0 : ℝ)..1, min ‖x t‖ 1) ≤ ∫ _ in (0 : ℝ)..1, 2 / w :=
        intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun t _ => (min_le_left _ _).trans (hb t))
      _ = 2 / w := by simp [intervalIntegral.integral_const]

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203109.main) := by
  intro h
  have hbound : ∃ M : ℝ, ∀ x u, |runningCost x u| ≤ M := by
    refine ⟨1, fun x u => ?_⟩
    change |min ‖x‖ 1| ≤ (1 : ℝ)
    rw [abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have hlsc : LowerSemicontinuous (fun p : Vec × Vec => runningCost p.1 p.2) :=
    (continuous_fst.norm.min continuous_const).lowerSemicontinuous
  obtain ⟨u₁, x₁, h₁, _⟩ := competitors 1 (by norm_num)
  obtain ⟨u, x, hx, hmin⟩ :=
    h 2 2 1 0 0 runningCost dynamics controls zero_lt_one hbound hlsc contDiff_snd
      controls_compact ⟨u₁, x₁, h₁⟩
  let a := OMA.S_mo_203109.cost 2 2 1 runningCost u x
  have ha : 0 < a := positive_cost hx
  have hp : 0 < 2 * Real.pi := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / a / (2 * Real.pi))
  have hn' : 0 < (n : ℝ) := (by positivity : 0 < 2 / a / (2 * Real.pi)).trans hn
  obtain ⟨v, y, hy, hv⟩ := competitors n hn'
  have hsmall : 2 / ((n : ℝ) * (2 * Real.pi)) < a := by
    have hcross := (div_lt_iff₀ hp).mp hn
    have hcross' := (div_lt_iff₀ ha).mp hcross
    exact (div_lt_iff₀ (mul_pos hn' hp)).mpr (by simpa [mul_comm] using hcross')
  exact (not_lt_of_ge ((hmin v y hy).trans hv)) hsmall
