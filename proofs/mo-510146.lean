import OMAStatements.S_mo_510146
import Mathlib

theorem phase_add510146 (a b : ℝ) :
    OMA.S_mo_510146.phase (a + b) = OMA.S_mo_510146.phase a * OMA.S_mo_510146.phase b := by
  simp only [OMA.S_mo_510146.phase]
  rw [← Complex.exp_add]; push_cast; ring_nf

theorem phase_ne510146 (a : ℝ) : OMA.S_mo_510146.phase a ≠ 0 := Complex.exp_ne_zero _

theorem phase_one510146 (s : ℝ) :
    OMA.S_mo_510146.phase s = 1 ↔ ∃ k : ℤ, s = k * (2 * Real.pi) := by
  simp only [OMA.S_mo_510146.phase]
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (s : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hn]; push_cast; ring
    have := mul_right_cancel₀ Complex.I_ne_zero h2
    exact_mod_cast this
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]; push_cast; ring

theorem phase_pi510146 (a : ℝ) : OMA.S_mo_510146.phase (a + Real.pi) = -OMA.S_mo_510146.phase a := by
  rw [phase_add510146]
  have : OMA.S_mo_510146.phase Real.pi = -1 := by
    simp only [OMA.S_mo_510146.phase]; exact Complex.exp_pi_mul_I
  rw [this]; ring

theorem OMA.solution : type_of% @OMA.S_mo_510146.main := by
  refine ⟨fun θ φ ψ t => ⟨?_, ?_⟩, fun u ψ t hu => ?_, fun u ψ du dψ => ?_, fun p q => ?_⟩
  · have e1 : ((ψ + t) + φ) / 2 = (ψ + φ) / 2 + t / 2 := by ring
    have e2 : ((ψ + t) - φ) / 2 = (ψ - φ) / 2 + t / 2 := by ring
    have key : OMA.S_mo_510146.phase (t / 2) = 1 ↔ ∃ k : ℤ, t = k * (4 * Real.pi) := by
      rw [phase_one510146]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩; exact ⟨k, by linarith⟩
    rw [← key]
    simp only [OMA.S_mo_510146.euler, e1, e2, phase_add510146, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hc : Real.cos (θ / 2) = 0
      · have hs : Real.sin (θ / 2) ≠ 0 := by
          intro hs; have := Real.sin_sq_add_cos_sq (θ / 2); rw [hs, hc] at this; norm_num at this
        have hs' : ((Real.sin (θ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
        have h3 := phase_ne510146 ((ψ - φ) / 2)
        have : ((Real.sin (θ / 2) : ℂ) * OMA.S_mo_510146.phase ((ψ - φ) / 2)) *
            OMA.S_mo_510146.phase (t / 2) =
            ((Real.sin (θ / 2) : ℂ) * OMA.S_mo_510146.phase ((ψ - φ) / 2)) * 1 := by
          linear_combination h2
        exact mul_left_cancel₀ (mul_ne_zero hs' h3) this
      · have hc' : ((Real.cos (θ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
        have h3 := phase_ne510146 ((ψ + φ) / 2)
        have : ((Real.cos (θ / 2) : ℂ) * OMA.S_mo_510146.phase ((ψ + φ) / 2)) *
            OMA.S_mo_510146.phase (t / 2) =
            ((Real.cos (θ / 2) : ℂ) * OMA.S_mo_510146.phase ((ψ + φ) / 2)) * 1 := by
          linear_combination h1
        exact mul_left_cancel₀ (mul_ne_zero hc' h3) this
    · intro h
      rw [h, mul_one, mul_one]
      exact ⟨rfl, rfl⟩
  · have e1 : ((ψ + 2 * Real.pi) + φ) / 2 = (ψ + φ) / 2 + Real.pi := by ring
    have e2 : ((ψ + 2 * Real.pi) - φ) / 2 = (ψ - φ) / 2 + Real.pi := by ring
    simp only [OMA.S_mo_510146.euler, e1, e2, phase_pi510146, Prod.neg_mk, mul_neg]
  · have hu' : (((u / 2 : ℝ)) : ℂ) ≠ 0 := by
      have : u / 2 ≠ 0 := by positivity
      exact_mod_cast this
    rw [phase_add510146]
    constructor
    · intro h
      rw [← phase_one510146]
      have : ((u / 2 : ℝ) : ℂ) * OMA.S_mo_510146.phase ψ * OMA.S_mo_510146.phase t =
          ((u / 2 : ℝ) : ℂ) * OMA.S_mo_510146.phase ψ * 1 := by linear_combination h
      exact mul_left_cancel₀ (mul_ne_zero hu' (phase_ne510146 ψ)) this
    · intro h
      rw [(phase_one510146 t).mpr h, mul_one]
  · have := Real.sin_sq_add_cos_sq ψ
    linear_combination ((du ^ 2 + u ^ 2 * dψ ^ 2) / 4) * this
  · obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := q
    simp only [OMA.S_mo_510146.invMap, Prod.mk.injEq, Prod.neg_mk]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with hac | hac
      · by_cases hc : c = 0
        · subst hc
          have ha : a = 0 := by simpa using hac
          subst ha
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with hbd | hbd
          · left; exact ⟨rfl, hbd⟩
          · right; exact ⟨by simp, hbd⟩
        · subst hac
          left; exact ⟨rfl, mul_left_cancel₀ hc h2⟩
      · by_cases hc : c = 0
        · subst hc
          have ha : a = 0 := by simpa using hac
          subst ha
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp h3 with hbd | hbd
          · left; exact ⟨rfl, hbd⟩
          · right; exact ⟨by simp, hbd⟩
        · subst hac
          right
          refine ⟨rfl, ?_⟩
          have : c * (-b) = c * d := by rw [← h2]; ring
          have := mul_left_cancel₀ hc this
          linear_combination -this
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl, rfl⟩
      · refine ⟨by ring, by ring, by ring⟩
