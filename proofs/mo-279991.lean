import OMAStatements.S_mo_279991
import Mathlib

open OMA.S_mo_279991

private lemma sin_zero_iff_Ico (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 2 * Real.pi) :
    Real.sin x = 0 ↔ x = 0 ∨ x = Real.pi := by
  constructor
  · intro hs
    rw [Real.sin_eq_zero_iff] at hs
    obtain ⟨k, hk⟩ := hs
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by nlinarith
    have hk2 : (k : ℝ) < 2 := by nlinarith
    have hk0z : 0 ≤ k := by exact_mod_cast hk0
    have hk2z : k < 2 := by exact_mod_cast hk2
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl <;> [left; right] <;> simp at hk <;> linarith
  · rintro (rfl | rfl) <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_279991.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _; ring
  · have hpi : 0 < Real.pi := Real.pi_pos
    have hint1 : (∫ t in (0 : ℝ)..(2 * Real.pi), f1 t) = 0 := by
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -Real.cos (2 * s) / 2) (f1 t) t := fun t => by
        unfold f1
        have h := ((((hasDerivAt_id' t).const_mul 2).cos).fun_neg).div_const 2
        have hval : -(-Real.sin (2 * t) * (2 * 1)) / 2 = Real.sin (2 * t) := by ring
        rwa [hval] at h
      have hc : Continuous f1 := Real.continuous_sin.comp (continuous_const.mul continuous_id)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
      have h4 : 2 * (2 * Real.pi) = 2 * (2 * Real.pi) := rfl
      have hc4 : Real.cos (2 * (2 * Real.pi)) = 1 := by
        have : 2 * (2 * Real.pi) = (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
        rw [this, Real.cos_nat_mul_two_pi]
      simp [hc4]
    have hint_sin : (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t) = 0 := by
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -Real.cos s) (Real.sin t) t := fun t => by
        simpa using (Real.hasDerivAt_cos t).fun_neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (Real.continuous_sin.intervalIntegrable _ _)]
      simp [Real.cos_two_pi]
    have hint2 : (∫ t in (0 : ℝ)..(2 * Real.pi), f2 t) = 0 := by
      have hfn : f2 = fun t => -f1 t + Real.sin t := rfl
      have hc1 : Continuous f1 := Real.continuous_sin.comp (continuous_const.mul continuous_id)
      have hadd := intervalIntegral.integral_add
        (hc1.neg.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (2 * Real.pi))
        (Real.continuous_sin.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
      rw [hfn]
      change ∫ t in (0 : ℝ)..(2 * Real.pi), (-f1 t) + Real.sin t = 0
      change ∫ t in (0 : ℝ)..(2 * Real.pi), (-f1 t) + Real.sin t =
        (∫ t in (0 : ℝ)..(2 * Real.pi), -f1 t) + ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t at hadd
      rw [hadd, intervalIntegral.integral_neg, hint1, hint_sin]; ring
    have hr1 : ∀ x, 0 ≤ x → x < 2 * Real.pi →
        (f1 x = 0 ↔ x = 0 ∨ x = Real.pi / 2 ∨ x = Real.pi ∨ x = 3 * Real.pi / 2) := by
      intro x hx0 hx1
      unfold f1
      constructor
      · intro hs
        rw [Real.sin_eq_zero_iff] at hs
        obtain ⟨k, hk⟩ := hs
        have hk0z : 0 ≤ k := by exact_mod_cast (by nlinarith : (0 : ℝ) ≤ (k : ℝ))
        have hk4z : k < 4 := by exact_mod_cast (by nlinarith : (k : ℝ) < 4)
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · left; simp at hk; linarith
        · right; left; simp at hk; linarith
        · right; right; left; push_cast at hk; linarith
        · right; right; right; push_cast at hk; linarith
      · rintro (rfl | rfl | rfl | rfl)
        · simp
        · rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
        · rw [Real.sin_two_pi]
        · rw [show 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi by ring,
            Real.sin_add_two_pi, Real.sin_pi]
    have hd1_val : ∀ x : ℝ, deriv f1 x = 2 * Real.cos (2 * x) := fun x => by
      unfold f1
      have h := ((hasDerivAt_id' x).const_mul 2).sin
      have hval : Real.cos (2 * x) * (2 * 1) = 2 * Real.cos (2 * x) := by ring
      rwa [hval] at h |> HasDerivAt.deriv
    have htr1 : ∀ x ∈ ({0, Real.pi / 2, Real.pi, 3 * Real.pi / 2} : Finset ℝ), deriv f1 x ≠ 0 := by
      intro x hx
      rw [hd1_val x]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp
      · rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]; norm_num
      · rw [Real.cos_two_pi]; norm_num
      · rw [show 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_pi]; norm_num
    have hr2 : ∀ x, 0 ≤ x → x < 2 * Real.pi →
        (f2 x = 0 ↔ x = 0 ∨ x = Real.pi / 3 ∨ x = Real.pi ∨ x = 5 * Real.pi / 3) := by
      intro x hx0 hx1
      have hfac : f2 x = Real.sin x * (1 - 2 * Real.cos x) := by
        unfold f2; rw [Real.sin_two_mul]; ring
      rw [hfac, mul_eq_zero]
      constructor
      · rintro (hs | hc)
        · rcases (sin_zero_iff_Ico x hx0 hx1).mp hs with rfl | rfl
          · left; rfl
          · right; right; left; rfl
        · have hcos : Real.cos x = 1 / 2 := by linarith
          rcases le_or_gt x Real.pi with hle | hgt
          · have : x = Real.pi / 3 := by
              have h1 := congrArg Real.arccos hcos
              rw [Real.arccos_cos hx0 hle, show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three],
                Real.arccos_cos (by positivity) (by linarith)] at h1
              exact h1
            right; left; exact this
          · have : 2 * Real.pi - x = Real.pi / 3 := by
              have hcos' : Real.cos (2 * Real.pi - x) = Real.cos (Real.pi / 3) := by
                rw [Real.cos_two_pi_sub, hcos, Real.cos_pi_div_three]
              have h1 := congrArg Real.arccos hcos'
              rw [Real.arccos_cos (by linarith) (by linarith),
                Real.arccos_cos (by positivity) (by linarith)] at h1
              exact h1
            right; right; right; linarith
      · rintro (rfl | rfl | rfl | rfl)
        · left; exact Real.sin_zero
        · right; rw [Real.cos_pi_div_three]; norm_num
        · left; exact Real.sin_pi
        · right; rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
            Real.cos_two_pi_sub, Real.cos_pi_div_three]; norm_num
    have hd2_val : ∀ x : ℝ, deriv f2 x = -2 * Real.cos (2 * x) + Real.cos x := fun x => by
      have h1 : HasDerivAt f1 (2 * Real.cos (2 * x)) x := by
        unfold f1
        have h := ((hasDerivAt_id' x).const_mul 2).sin
        have hval : Real.cos (2 * x) * (2 * 1) = 2 * Real.cos (2 * x) := by ring
        rwa [hval] at h
      have h := h1.fun_neg.fun_add (Real.hasDerivAt_sin x)
      change HasDerivAt f2 (-(2 * Real.cos (2 * x)) + Real.cos x) x at h
      rw [show -(2 * Real.cos (2 * x)) + Real.cos x = -2 * Real.cos (2 * x) + Real.cos x by ring] at h
      exact h.deriv
    have htr2 : ∀ x ∈ ({0, Real.pi / 3, Real.pi, 5 * Real.pi / 3} : Finset ℝ), deriv f2 x ≠ 0 := by
      intro x hx
      rw [hd2_val x]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp; norm_num
      · rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
      · rw [Real.cos_two_pi, Real.cos_pi]; norm_num
      · rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
          show 2 * (2 * Real.pi - Real.pi / 3) = -(2 * (Real.pi / 3)) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_nat_mul_two_pi, Real.cos_neg,
          show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_two_pi_sub, Real.cos_pi_div_three]; norm_num
    have hcomp : ∀ p : ℝ × ℝ, vShear f1 (vShear f2 p) = vShear Real.sin p := fun p => by
      ext <;> simp [vShear, f1, f2] <;> ring
    have hds0 : deriv Real.sin 0 ≠ 0 := by rw [Real.deriv_sin]; simp
    have hdsp : deriv Real.sin Real.pi ≠ 0 := by rw [Real.deriv_sin, Real.cos_pi]; norm_num
    exact ⟨hint1, hint2, hr1, htr1, hr2, htr2, hcomp, sin_zero_iff_Ico, hds0, hdsp⟩
  · -- (3) Tight equator intersection with rotX90
    intro p
    constructor
    · rintro ⟨hunit, hp2, hrot⟩
      simp only [rotX90] at hrot
      have hp1 : p.2.1 = 0 := hrot
      rw [hp1, hp2] at hunit
      have hsq : p.1 ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hsq with hx | hx
      · left; exact Prod.ext hx (Prod.ext hp1 hp2)
      · right; exact Prod.ext hx (Prod.ext hp1 hp2)
    · rintro (rfl | rfl) <;> simp [rotX90]
  · -- (4) rotX90^2 = rotX180 maps equator onto itself (excessive)
    intro p hp; simp [rotX90, hp]
