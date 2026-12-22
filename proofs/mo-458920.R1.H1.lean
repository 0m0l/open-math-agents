import OMAReductions.R_mo_458920_R1
import Mathlib

/-! Credit: @bigdegenenergy. -/

open Set
open scoped RealInnerProductSpace
open OMA.S_mo_458920 (Plane HasBilliardOrbit direction reflect)

namespace DiskPolygon

private noncomputable def pos (a : ℝ) : Plane :=
  WithLp.toLp 2 ![Real.cos a, Real.sin a]

private noncomputable def tanVec (a : ℝ) : Plane :=
  WithLp.toLp 2 ![-Real.sin a, Real.cos a]

private noncomputable def curve (t : ℝ) : Plane := pos (2 * Real.pi * t)

private theorem dot (a b : ℝ) : ⟪pos a, pos b⟫ = Real.cos (a - b) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub, Real.inner_apply, Real.inner_apply]
  rfl

private theorem norm_posVec (a : ℝ) : ‖pos a‖ = 1 := by
  have h := dot a a
  rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at h
  nlinarith [norm_nonneg (pos a)]

private theorem tan_shift (a : ℝ) : tanVec a = pos (a + Real.pi / 2) := by
  simp [tanVec, pos, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private theorem tan_unit (a : ℝ) : ⟪tanVec a, tanVec a⟫ = 1 := by
  rw [tan_shift, dot, sub_self, Real.cos_zero]

private theorem ortho (a : ℝ) : ⟪pos a, tanVec a⟫ = 0 := by
  rw [tan_shift, dot, show a - (a + Real.pi / 2) = -(Real.pi / 2) by ring,
    Real.cos_neg, Real.cos_pi_div_two]

private theorem deriv_curve (t : ℝ) : deriv curve t = (2 * Real.pi) • tanVec (2 * Real.pi * t) := by
  have h₀ : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h₁ := h₀.cos
  have h₂ := h₀.sin
  let f : ℝ → Fin 2 → ℝ := fun s => ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)]
  let g : Fin 2 → ℝ := ![-Real.sin (2 * Real.pi * t) * (2 * Real.pi),
    Real.cos (2 * Real.pi * t) * (2 * Real.pi)]
  have hf : HasFDerivAt f (ContinuousLinearMap.pi (fun i =>
      (1 : ℝ →L[ℝ] ℝ).smulRight (g i))) t := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact h₁.hasFDerivAt
    · exact h₂.hasFDerivAt
  have hh := ((PiLp.hasFDerivAt_toLp (p := 2) (𝕜 := ℝ) (f t)).comp t hf).hasDerivAt
  change deriv (WithLp.toLp 2 ∘ f) t = _
  rw [hh.deriv]
  symm
  apply PiLp.ext
  intro i
  fin_cases i
  · change _ * (-Real.sin _) = 1 * (-Real.sin _ * _)
    ring
  · change _ * Real.cos _ = 1 * (Real.cos _ * _)
    ring

private theorem chord_sq (a b : ℝ) : ‖pos b - pos a‖ ^ 2 = 2 - 2 * Real.cos (b - a) := by
  rw [norm_sub_sq_real, dot, norm_posVec, norm_posVec]
  ring

private theorem chord_inside (a b : ℝ) (h : Real.cos (a - b) < 1) :
    openSegment ℝ (pos a) (pos b) ⊆ Metric.ball (0 : Plane) 1 := by
  rintro z ⟨r, s, hr, hs, hrs, rfl⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖r • pos a + s • pos b‖ ^ 2 = (r + s)^2 - 2 * (r * s * (1 - Real.cos (a - b))) := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, dot,
      norm_smul, norm_smul, norm_posVec, norm_posVec, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hr, abs_of_pos hs]
    ring
  rw [hrs] at hsq
  nlinarith [mul_pos (mul_pos hr hs) (sub_pos.mpr h), norm_nonneg (r • pos a + s • pos b)]

private theorem sum_chords (a d : ℝ) :
    (pos a - pos (a - d)) + (pos (a + d) - pos a) = (2 * Real.sin d) • tanVec a := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change (Real.cos a - Real.cos (a - d)) + (Real.cos (a + d) - Real.cos a) = _ * (-Real.sin a)
    rw [Real.cos_add, Real.cos_sub]
    ring
  · change (Real.sin a - Real.sin (a - d)) + (Real.sin (a + d) - Real.sin a) = _ * Real.cos a
    rw [Real.sin_add, Real.sin_sub]
    ring

private theorem bounce (a d q : ℝ) (hq : q ≠ 0) (hd : Real.cos d < 1) :
    (∀ c : ℝ, direction (pos (a - d)) (pos a) ≠ c • (q • tanVec a)) ∧
    direction (pos a) (pos (a + d)) = reflect (q • tanVec a) (direction (pos (a - d)) (pos a)) := by
  have hdiff : a - (a - d) = d := by ring
  have hadd : a + d - a = d := by ring
  have hsq := chord_sq (a - d) a
  rw [hdiff] at hsq
  have hlen : ‖pos (a + d) - pos a‖ = ‖pos a - pos (a - d)‖ := by
    have h := chord_sq a (a + d)
    rw [hadd, ← hsq] at h
    nlinarith [norm_nonneg (pos (a + d) - pos a), norm_nonneg (pos a - pos (a - d))]
  let L := ‖pos a - pos (a - d)‖
  have hL : 0 < L := by
    by_contra! h
    have hzero : L = 0 := le_antisymm h (norm_nonneg _)
    change L ^ 2 = _ at hsq
    rw [hzero] at hsq
    linarith
  have hn : ⟪tanVec a, pos a⟫ = 0 := by rw [real_inner_comm, ortho]
  have ht : ⟪pos (a - d), tanVec a⟫ = -Real.sin d := by
    rw [tan_shift, dot, show a - d - (a + Real.pi / 2) = -(d + Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_add_pi_div_two]
  constructor
  · intro c hc
    have h := congrArg (fun w : Plane => ⟪w, pos a⟫) hc
    simp only [direction, real_inner_smul_left, inner_sub_left, dot, sub_self,
      Real.cos_zero, show a - d - a = -d by ring, Real.cos_neg, hn, mul_zero] at h
    change L⁻¹ * (1 - Real.cos d) = 0 at h
    exact (mul_pos (inv_pos.mpr hL) (sub_pos.mpr hd)).ne' h
  · have hdenom : ‖q • tanVec a‖ ^ 2 = q ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, tan_unit]
      ring
    have hcoef : (2 * ⟪direction (pos (a - d)) (pos a), q • tanVec a⟫ / ‖q • tanVec a‖ ^ 2) * q =
        L⁻¹ * (2 * Real.sin d) := by
      simp only [hdenom, direction, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
        ortho, ht]
      change 2 * (q * (L⁻¹ * (0 - -Real.sin d))) / q ^ 2 * q = _
      field_simp [hq, hL.ne']
      <;> ring
    unfold reflect
    rw [smul_smul, hcoef, ← smul_smul, ← sum_chords]
    simp only [direction, hlen, smul_add]
    exact (add_sub_cancel_left _ _).symm

private theorem cos_lt_one_between {d : ℝ} (hp : 0 < d) (hl : d < 2 * Real.pi) :
    Real.cos d < 1 := by
  apply lt_of_le_of_ne (Real.cos_le_one d)
  intro he
  exact hp.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hl).mp he)

end DiskPolygon

open DiskPolygon

theorem OMA.solution : OMA.R_mo_458920_R1.H1 := by
  intro n hn
  change HasBilliardOrbit (Metric.ball (0 : Plane) 1) curve n
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnP : (0 : ℝ) < n := by linarith
  let d : ℝ := 2 * Real.pi / n
  have hdP : 0 < d := div_pos (by positivity) hnP
  have hdL : d < 2 * Real.pi := by
    exact div_lt_self (by positivity) hnR
  have hcos := cos_lt_one_between hdP hdL
  let t : ℕ → ℝ := fun i => (i : ℝ) / n
  let x : ℕ → Plane := fun i => pos (2 * Real.pi * t i)
  have step (i : ℕ) : 2 * Real.pi * t (i + 1) = 2 * Real.pi * t i + d := by
    simp only [t, Nat.cast_add, Nat.cast_one, add_div, mul_add, mul_one_div, d]
  refine ⟨x, t, ?_, ?_, ?_, ?_⟩
  · intro i
    have hp : 2 * Real.pi * t (i + n) = 2 * Real.pi * t i + 2 * Real.pi := by
      simp [t, Nat.cast_add, add_div, div_self hnP.ne', mul_add]
    simp [x, hp, pos, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro i
    let a := 2 * Real.pi * t i
    change x i = curve (t i) ∧ pos a ≠ pos (2 * Real.pi * t (i + 1)) ∧ _
    refine ⟨rfl, ?_, ?_⟩
    · rw [step]
      intro he
      have h := chord_sq a (a + d)
      rw [← he, sub_self, norm_zero, show a + d - a = d by ring] at h
      norm_num at h
      linarith
    · change openSegment ℝ (pos a) (pos (2 * Real.pi * t (i + 1))) ⊆ _
      rw [step]
      apply chord_inside
      rw [show a - (a + d) = -d by ring, Real.cos_neg]
      exact hcos
  · intro i
    let a := 2 * Real.pi * t (i + 1)
    have ha : 2 * Real.pi * t i = a - d := by dsimp [a]; rw [step]; ring
    have hb : 2 * Real.pi * t (i + 2) = a + d := step (i + 1)
    dsimp only
    rw [deriv_curve]
    simp only [x, ha, hb]
    exact bounce a d (2 * Real.pi) (by positivity) hcos
  · intro k hk hkn h
    have hkp : (0 : ℝ) < k := by exact_mod_cast hk
    have hkl : (k : ℝ) < n := by exact_mod_cast hkn
    have htP : 0 < t k := div_pos hkp hnP
    have htL : t k < 1 := (div_lt_one hnP).mpr hkl
    have haP : 0 < 2 * Real.pi * t k := by positivity
    have haL : 2 * Real.pi * t k < 2 * Real.pi := by nlinarith [Real.pi_pos]
    have hfirst := congrArg (fun w : Plane => w (0 : Fin 2)) h.1
    change Real.cos (2 * Real.pi * t k) = Real.cos (2 * Real.pi * t 0) at hfirst
    simp [t] at hfirst
    exact (cos_lt_one_between haP haL).ne hfirst
