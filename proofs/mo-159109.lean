import OMAStatements.S_mo_159109
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187111 by xor2k.

open Set Filter MeasureTheory Asymptotics
open scoped Topology
open OMA.S_mo_159109

namespace OMA
namespace Collapse

noncomputable section

private def field (z : State 2) : State 2 :=
  ![z 0 - (z 1)^2 * Real.sqrt (max 0 (z 0)), -z 1]

private def amount (y t : ℝ) : ℝ :=
  y^2 * (1 - Real.exp (-(5*t/2))) / 5

private def first (x y t : ℝ) : ℝ :=
  Real.exp t * (min 0 x + (max 0 (Real.sqrt (max 0 x) - amount y t))^2)

private def flow (z : State 2) (t : ℝ) : State 2 :=
  ![first (z 0) (z 1) t, z 1 * Real.exp (-t)]

private theorem amount_nonneg (y : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ amount y t := by
  have he : Real.exp (-(5*t/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold amount
  positivity

private theorem first_neg {x y t : ℝ} (hx : x ≤ 0) (ht : 0 ≤ t) :
    first x y t = Real.exp t * x := by
  simp [first, min_eq_right hx, max_eq_left hx, max_eq_left (neg_nonpos.mpr (amount_nonneg y ht))]

private theorem first_pos {x y t : ℝ} (hx : 0 ≤ x) :
    first x y t = Real.exp t * (max 0 (Real.sqrt x - amount y t))^2 := by
  simp [first, min_eq_left hx, max_eq_right hx]

private theorem sqrt_first {x y t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (max 0 (first x y t)) =
      Real.exp (t/2) * max 0 (Real.sqrt (max 0 x) - amount y t) := by
  rcases le_total x 0 with hx | hx
  · rw [first_neg hx ht, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hx),
      max_eq_left hx]
    simp [max_eq_left (neg_nonpos.mpr (amount_nonneg y ht))]
  · rw [first_pos hx, max_eq_right hx, max_eq_right (by positivity : 0 ≤
      Real.exp t * (max 0 (Real.sqrt x - amount y t))^2), Real.sqrt_mul (Real.exp_pos _).le,
      Real.sqrt_sq (le_max_left _ _)]
    congr 1
    have he : (Real.exp (t/2))^2 = Real.exp t := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [← he, Real.sqrt_sq (Real.exp_pos _).le]

private theorem amount_add (y s t : ℝ) :
    amount y (s+t) = amount y s + Real.exp (-(s/2)) * amount (y * Real.exp (-s)) t := by
  have h₁ : Real.exp (-(5*(s+t)/2)) =
      Real.exp (-(5*s/2)) * Real.exp (-(5*t/2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h₂ : Real.exp (-(s/2)) * (Real.exp (-s))^2 = Real.exp (-(5*s/2)) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  unfold amount
  rw [h₁, mul_pow]
  calc
    _ = y^2 * (1 - Real.exp (-(5*s/2))) / 5 +
        (Real.exp (-(s/2)) * (Real.exp (-s))^2) *
          (y^2 * (1 - Real.exp (-(5*t/2))) / 5) := by rw [h₂]; ring
    _ = _ := by ring

private theorem max_scale (a u : ℝ) (ha : 0 ≤ a) : max 0 (a*u) = a * max 0 u := by
  rcases le_total u 0 with h | h
  · rw [max_eq_left h, max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha h), mul_zero]
  · rw [max_eq_right h, max_eq_right (mul_nonneg ha h)]

private theorem max_sub (u b : ℝ) (hb : 0 ≤ b) :
    max 0 (max 0 u - b) = max 0 (u - b) := by
  rcases le_total u 0 with h | h
  · rw [max_eq_left h, max_eq_left (by linarith : 0 - b ≤ 0),
      max_eq_left (by linarith : u - b ≤ 0)]
  · rw [max_eq_right h]

private theorem exp_half_square (s : ℝ) : (Real.exp (s/2))^2 = Real.exp s := by
  rw [pow_two, ← Real.exp_add]; congr 1; ring

private theorem first_add (x y s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    first (first x y s) (y * Real.exp (-s)) t = first x y (s+t) := by
  rcases le_total x 0 with hx | hx
  · rw [first_neg hx hs, first_neg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hx) ht,
      first_neg hx (add_nonneg hs ht), Real.exp_add]
    ring
  · have hpos : 0 ≤ first x y s := by rw [first_pos hx]; positivity
    have hl := sqrt_first (x := x) (y := y) hs
    rw [max_eq_right hpos, max_eq_right hx] at hl
    have hinv : Real.exp (s/2) * Real.exp (-(s/2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hfactor :
        Real.exp (s/2) * max 0 (Real.sqrt x - amount y s) -
            amount (y * Real.exp (-s)) t =
        Real.exp (s/2) * (max 0 (Real.sqrt x - amount y s) -
            Real.exp (-(s/2)) * amount (y * Real.exp (-s)) t) := by
      rw [mul_sub, ← mul_assoc, hinv, one_mul]
    rw [first_pos hpos, hl, hfactor, max_scale _ _ (Real.exp_pos _).le,
      max_sub _ _ (mul_nonneg (Real.exp_pos _).le (amount_nonneg _ ht)), mul_pow, exp_half_square,
      first_pos hx, amount_add, Real.exp_add, ← sub_sub]
    ring

private theorem flow_cont : Continuous (Function.uncurry flow) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : State 2 × ℝ => first (p.1 0) (p.1 1) p.2)
    unfold first amount
    fun_prop
  · change Continuous (fun p : State 2 × ℝ => p.1 1 * Real.exp (-p.2))
    fun_prop

private theorem flow_zero (z : State 2) : flow z 0 = z := by
  have h : Real.sqrt (max 0 (z 0))^2 = max 0 (z 0) :=
    Real.sq_sqrt (le_max_left _ _)
  have he : first (z 0) (z 1) 0 = z 0 := by
    simp [first, amount, h, min_add_max]
  ext i
  fin_cases i
  · exact he
  · simp [flow]

private theorem flow_add (z : State 2) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow (flow z s) t = flow z (s+t) := by
  ext i
  fin_cases i
  · exact first_add _ _ _ _ hs ht
  · change (z 1 * Real.exp (-s)) * Real.exp (-t) = z 1 * Real.exp (-(s+t))
    rw [neg_add, Real.exp_add, mul_assoc]

private theorem deriv_clamp (u : ℝ) :
    HasDerivAt (fun v : ℝ => (max 0 v)^2) (2 * max 0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [max_eq_left hu.le, mul_zero]
    apply (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hu] with v hv
    simp [max_eq_left hv.le]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    simp only [max_self, ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,
      sub_zero, smul_zero]
    refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by decide))
    apply IsBigO.of_bound'
    apply Eventually.of_forall
    intro v
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    rcases le_total v 0 with hv | hv
    · simpa [max_eq_left hv] using sq_nonneg v
    · rw [max_eq_right hv]
  · rw [max_eq_right hu.le]
    apply (show HasDerivAt (fun v : ℝ => v^2) (2*u) u by
      simpa using (hasDerivAt_pow 2 u : _)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hu] with v hv
    simp [max_eq_right hv.le]

private theorem deriv_amount (y t : ℝ) :
    HasDerivAt (amount y) (y^2 / 2 * Real.exp (-(5*t/2))) t := by
  have h : HasDerivAt (fun u : ℝ => -(5*u/2)) (-(5/2)) t := by
    simpa only [id_eq, mul_one, Pi.neg_def] using (((hasDerivAt_id t).const_mul 5).div_const 2).neg
  exact (((h.exp.const_sub 1).const_mul (y^2)).div_const 5).congr_deriv (by ring)

private theorem deriv_first (x y t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (first x y)
      (first x y t - (y * Real.exp (-t))^2 * Real.sqrt (max 0 (first x y t))) t := by
  have h := (deriv_clamp (Real.sqrt (max 0 x) - amount y t)).comp t
    ((deriv_amount y t).const_sub (Real.sqrt (max 0 x)))
  have hh := (Real.hasDerivAt_exp t).mul (h.const_add (min 0 x))
  rw [sqrt_first ht]
  have he : Real.exp t * Real.exp (-(5*t/2)) =
      (Real.exp (-t))^2 * Real.exp (t/2) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  apply hh.congr_deriv
  unfold first
  simp only [Function.comp_apply]
  rw [mul_pow]
  linear_combination
    -(y^2 * max 0 (Real.sqrt (max 0 x) - amount y t)) * he

private theorem flow_ode (z : State 2) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (flow z) (field (flow z t)) (Ici 0) t := by
  apply HasDerivAt.hasDerivWithinAt
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact deriv_first (z 0) (z 1) t ht
  · change HasDerivAt (fun u : ℝ => z 1 * Real.exp (-u)) (-(z 1 * Real.exp (-t))) t
    simpa [neg_mul, mul_neg] using ((hasDerivAt_id t).neg.exp).const_mul (z 1)

private def proj (i : Fin 2) : State 2 →L[ℝ] ℝ := ContinuousLinearMap.proj i

private theorem remainder :
    HasFDerivAt (fun z : State 2 => (z 1)^2 * Real.sqrt (max 0 (z 0))) (0 : State 2 →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO]
  simp only [Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), zero_mul,
    zero_apply, sub_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id (E' := State 2) (n := 2) (by decide))
  apply IsBigO.of_bound'
  have hn : ∀ᶠ z : State 2 in 𝓝 0, ‖z‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : State 2) (by norm_num : (0 : ℝ) < 1)] with z hz
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  filter_upwards [hn] with z hz
  have hcoord (i : Fin 2) : |z i| ≤ ‖z‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm z i
  have hx : Real.sqrt (max 0 (z 0)) ≤ 1 := by
    have h : max 0 (z 0) ≤ 1 := max_le (by norm_num)
      ((le_abs_self _).trans ((hcoord 0).trans hz.le))
    simpa using Real.sqrt_le_sqrt h
  have hy : (z 1)^2 ≤ ‖z‖^2 := by
    calc
      _ = |z 1|^2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_right (sq_nonneg _) hx).trans hy

private def linearization : State 2 →L[ℝ] State 2 :=
  ContinuousLinearMap.pi (fun i : Fin 2 => ![proj 0, -proj 1] i)

private theorem unstable : IsUnstableEquilibrium field (0 : State 2) := by
  refine ⟨?_, linearization, 1, 0, ![1, 0], 0, ?_, by norm_num, Or.inl ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [field]
  · apply hasFDerivAt_pi'.mpr
    intro i
    fin_cases i
    · change HasFDerivAt (fun z : State 2 => z 0 - (z 1)^2 * Real.sqrt (max 0 (z 0)))
        ((ContinuousLinearMap.proj 0).comp linearization) 0
      have h : ((ContinuousLinearMap.proj 0).comp linearization) = proj 0 := by
        ext z
        rfl
      rw [h]
      have hx : HasFDerivAt (fun z : State 2 => z 0) (proj 0) 0 := (proj 0).hasFDerivAt
      rw [← sub_zero (proj 0)]
      exact hx.sub remainder
    · change HasFDerivAt (fun z : State 2 => -z 1)
        ((ContinuousLinearMap.proj 1).comp linearization) 0
      have h : ((ContinuousLinearMap.proj 1).comp linearization) = -proj 1 := by
        ext z
        rfl
      rw [h]
      exact ((proj 1).hasFDerivAt (x := (0 : State 2))).neg
  · intro h
    have hz := congrFun h 0
    norm_num at hz
  · ext i
    fin_cases i <;> simp [linearization, proj]
  · simp

private def energy (z : State 2) : ℝ := -(z 0)^2 + (z 1)^8

private theorem lyapunov :
    ∃ V : State 2 → ℝ, ∀ z, ∃ dV : State 2 →L[ℝ] ℝ,
      HasFDerivAt V dV z ∧ (field z ≠ 0 → dV (field z) < 0) := by
  refine ⟨energy, fun z => ?_⟩
  have hx : HasFDerivAt (fun z : State 2 => z 0) (proj 0) z := (proj 0).hasFDerivAt
  have hy : HasFDerivAt (fun z : State 2 => z 1) (proj 1) z := (proj 1).hasFDerivAt
  refine ⟨_, (hx.pow 2).neg.add (hy.pow 8), fun hne => ?_⟩
  simp only [add_apply, neg_apply,
    smul_apply, nsmul_eq_mul, smul_eq_mul] 
  change -(2 * (z 0)^1 * (z 0 - (z 1)^2 * Real.sqrt (max 0 (z 0)))) +
    8 * (z 1)^7 * (-(z 1)) < 0
  by_cases hy0 : z 1 = 0
  · have hx0 : z 0 ≠ 0 := by
      intro hx0
      apply hne
      ext i
      fin_cases i <;> simp [field, hx0, hy0]
    have hsq := sq_pos_of_ne_zero hx0
    simp only [hy0, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 7 ≠ 0), zero_mul,
      sub_zero, pow_one]
    nlinarith
  · have hY : 0 < (z 1)^8 := by
      rw [show (8 : ℕ) = 2*4 by decide, pow_mul]
      exact pow_pos (sq_pos_of_ne_zero hy0) _
    have hbound : z 0 * (z 1)^2 * Real.sqrt (max 0 (z 0)) ≤ (z 0)^2 + (z 1)^8 := by
      rcases le_total (z 0) 0 with hz | hz
      · simp only [max_eq_left hz, Real.sqrt_zero, mul_zero]
        positivity
      · rw [max_eq_right hz]
        let r := Real.sqrt (z 0)
        have hr : 0 ≤ r := Real.sqrt_nonneg _
        have hr2 : r^2 = z 0 := Real.sq_sqrt hz
        change z 0 * (z 1)^2 * r ≤ (z 0)^2 + (z 1)^8
        rw [← hr2]
        rcases le_total ((z 1)^2) r with h | h
        · have hb := mul_le_mul_of_nonneg_left h (show 0 ≤ r^2 * r by positivity)
          nlinarith
        · have hb := pow_le_pow_left₀ hr h 3
          have hb' := mul_le_mul_of_nonneg_right hb (sq_nonneg (z 1))
          nlinarith [sq_nonneg (r^2)]
    linarith only [show
      -(2 * (z 0)^1 * (z 0 - (z 1)^2 * Real.sqrt (max 0 (z 0)))) +
      8 * (z 1)^7 * (-(z 1)) =
      -2 * (z 0)^2 + 2 * (z 0 * (z 1)^2 * Real.sqrt (max 0 (z 0))) - 8 * (z 1)^8 by ring,
      hbound, hY]

private def basinBox : Set (State 2) :=
  (fun z : State 2 => z 0) ⁻¹' Ioo 0 (1/100) ∩ (fun z : State 2 => z 1) ⁻¹' Ioo 1 2

private theorem box_open : IsOpen basinBox :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))

private theorem box_nonempty : basinBox.Nonempty := by
  refine ⟨![1/200, 3/2], ?_⟩
  change ((0 : ℝ) < 1/200 ∧ (1/200 : ℝ) < 1/100) ∧ ((1 : ℝ) < 3/2 ∧ (3/2 : ℝ) < 2)
  norm_num

private theorem box_limit {z : State 2} (hz : z ∈ basinBox) :
    IsOmegaLimitPoint (flow z) 0 := by
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, _⟩⟩ : (0 < z 0 ∧ z 0 < 1/100) ∧ (1 < z 1 ∧ z 1 < 2) := hz
  have hvanish (t : ℝ) (ht : 1 ≤ t) : first (z 0) (z 1) t = 0 := by
    have hs : Real.sqrt (z 0) ≤ 1/10 := by
      have hh := Real.sqrt_le_sqrt hx1.le
      have hc : Real.sqrt (1/100 : ℝ) = 1/10 := by
        have h : (1/100 : ℝ) = (1/10 : ℝ)^2 := by norm_num
        rw [h, Real.sqrt_sq (by norm_num)]
      rwa [hc] at hh
    have he : Real.exp (-(5*t/2)) ≤ 1/2 := by
      have hh := Real.add_one_le_exp (5*t/2)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1/2)]
      norm_num
      linarith
    have ha : 1/10 ≤ amount (z 1) t := by
      unfold amount
      have h := mul_le_mul (show (1 : ℝ) ≤ (z 1)^2 by nlinarith) (show (1 : ℝ)/2 ≤
        1 - Real.exp (-(5*t/2)) by linarith) (by norm_num) (sq_nonneg _)
      norm_num at h
      linarith
    rw [first_pos hx0.le, max_eq_left (sub_nonpos.mpr (hs.trans ha))]
    ring
  have hy : Tendsto (fun t : ℝ => z 1 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := z 1)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  have hlim : Tendsto (flow z) atTop (𝓝 (0 : State 2)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact (hvanish t ht).symm
    · exact hy
  intro T ε hε
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hlim ε hε
  exact ⟨max (max 0 T) S, le_max_left _ _, hS _ (le_max_right _ _)⟩

end
end Collapse
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159109.main) := by
  intro h
  open OMA.Collapse in
  have he := h 2 field flow flow_cont.continuousOn flow_zero flow_add flow_ode lyapunov
  open OMA.Collapse in
  apply box_open.measure_ne_zero volume box_nonempty
  have hsub : basinBox ⊆ {x : State 2 | ∃ p : State 2,
      IsUnstableEquilibrium field p ∧ IsOmegaLimitPoint (flow x) p} :=
    fun x hx => ⟨0, unstable, box_limit hx⟩
  exact le_antisymm ((measure_mono hsub).trans_eq he) bot_le
