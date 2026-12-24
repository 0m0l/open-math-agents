import OMAStatements.S_mo_486261
import Mathlib

namespace OMA_H_S
open OMA.S_mo_486261 Real

lemma dQ (ω r θ t : ℝ) : HasDerivAt (orbQ ω r θ) (ω * orbP ω r θ t) t := by
  have h := ((((hasDerivAt_id t).const_mul ω).const_add θ).cos).const_mul r
  refine h.congr_deriv ?_
  simp [orbP]; ring

lemma dP (ω r θ t : ℝ) : HasDerivAt (orbP ω r θ) (-ω * orbQ ω r θ t) t := by
  have h := ((((hasDerivAt_id t).const_mul ω).const_add θ).sin).const_mul (-r)
  refine h.congr_deriv ?_
  simp [orbQ]; ring

lemma act (ω r θ t : ℝ) : actionVar (orbQ ω r θ t) (orbP ω r θ t) = r ^ 2 / 2 := by
  unfold actionVar orbQ orbP
  linear_combination (r^2/2) * cos_sq_add_sin_sq (θ + ω * t)

lemma recover (r x y : ℝ) (hr : 0 < r) (hc : r * cos x = r * cos y) (hs : -r * sin x = -r * sin y) :
    ∃ k : ℤ, x - y = k * (2 * π) := by
  have h1 : cos x = cos y := mul_left_cancel₀ hr.ne' hc
  have h2 : sin x = sin y := mul_left_cancel₀ (neg_ne_zero.2 hr.ne') hs
  have h3 : cos (x - y) = 1 := by
    rw [cos_sub, h1, h2]
    linear_combination cos_sq_add_sin_sq y
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h3
  exact ⟨k, hk.symm⟩

lemma per (ω r θ T : ℝ) (k : ℤ) (h : ω * T = k * (2 * π)) (t : ℝ) :
    orbQ ω r θ (t + T) = orbQ ω r θ t ∧ orbP ω r θ (t + T) = orbP ω r θ t := by
  have e : θ + ω * (t + T) = (θ + ω * t) + k * (2 * π) := by rw [← h]; ring
  unfold orbQ orbP
  rw [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

end OMA_H_S

open OMA.S_mo_486261 Real OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_486261.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intros
    unfold pb2
    refine ⟨by ring, by ring, by ring⟩
  · intro ω₁ ω₂ r₁ r₂ θ₁ θ₂ t
    refine ⟨act _ _ _ _, ?_, dQ _ _ _ _, dP _ _ _ _⟩
    unfold hamOsc
    rw [act, act]
  · intro ω₁ ω₂ r₁ r₂ θ₁ θ₂ h1 h2 hr1 hr2
    constructor
    · rintro ⟨T, hT, h⟩
      obtain ⟨a, b, c, d⟩ := h 0
      unfold orbQ at a c
      unfold orbP at b d
      obtain ⟨m, hm⟩ := recover r₁ _ _ hr1 a b
      obtain ⟨n, hn⟩ := recover r₂ _ _ hr2 c d
      have hm' : ω₁ * T = m * (2 * π) := by linear_combination hm
      have hn' : ω₂ * T = n * (2 * π) := by linear_combination hn
      refine ⟨m / n, ?_⟩
      have : (n:ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hn'
        exact (mul_pos h2 hT).ne' hn'
      push_cast
      rw [div_eq_div_iff this h2.ne']
      have : (m : ℝ) * ω₂ * (2 * π) = ω₁ * n * (2 * π) := by
        linear_combination ω₁ * hn' - ω₂ * hm'
      exact mul_right_cancel₀ two_pi_pos.ne' this
    · rintro ⟨q, hq⟩
      have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
      have hw : ω₁ * q.den = q.num * ω₂ := by
        rw [Rat.cast_def, div_eq_div_iff hd.ne' h2.ne'] at hq
        linear_combination -hq
      refine ⟨2 * π * q.den / ω₂, by positivity, fun t => ?_⟩
      have e1 : ω₁ * (2 * π * q.den / ω₂) = (q.num : ℤ) * (2 * π) := by
        field_simp
        linear_combination hw
      have e2 : ω₂ * (2 * π * q.den / ω₂) = ((q.den : ℤ) : ℝ) * (2 * π) := by
        push_cast
        field_simp
      have A := per ω₁ r₁ θ₁ _ _ e1 t
      have B := per ω₂ r₂ θ₂ _ _ e2 t
      exact ⟨A.1, A.2, B.1, B.2⟩
  · intro ω₁ ω₂ r₁ r₂ θ₁ θ₂ T
    have : ∀ t : ℝ, (orbP ω₁ r₁ θ₁ t * deriv (orbQ ω₁ r₁ θ₁) t - orbQ ω₁ r₁ θ₁ t * deriv (orbP ω₁ r₁ θ₁) t + (orbP ω₂ r₂ θ₂ t * deriv (orbQ ω₂ r₂ θ₂) t - orbQ ω₂ r₂ θ₂ t * deriv (orbP ω₂ r₂ θ₂) t)) = ω₁ * r₁^2 + ω₂ * r₂^2 := by
      intro t
      rw [(dQ ω₁ r₁ θ₁ t).deriv, (dP ω₁ r₁ θ₁ t).deriv, (dQ ω₂ r₂ θ₂ t).deriv, (dP ω₂ r₂ θ₂ t).deriv]
      have a := act ω₁ r₁ θ₁ t
      have b := act ω₂ r₂ θ₂ t
      unfold actionVar at a b
      linear_combination (2*ω₁) * a + (2*ω₂) * b
    simp only [this, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  · rintro r₁ r₂ θ₁ θ₂ α t₁ t₂ hr1 hr2 hα ⟨a, b, c, d⟩
    unfold orbQ at a c
    unfold orbP at b d
    obtain ⟨m, hm⟩ := recover r₁ _ _ hr1 a b
    obtain ⟨n, hn⟩ := recover r₂ _ _ hr2 c d
    apply hα
    have : α = ((m - n : ℤ) : ℝ) * (2 * π) := by
      push_cast
      linear_combination hm - hn
    rw [this, cos_int_mul_two_pi]

