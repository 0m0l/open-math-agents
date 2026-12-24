import OMAStatements.S_mo_486261
import Mathlib

open OMA.S_mo_486261

private lemma cos_sin_eq_iff (a b : ℝ) :
    (Real.cos a = Real.cos b ∧ Real.sin a = Real.sin b) ↔ ∃ k : ℤ, a - b = (k : ℝ) * (2 * Real.pi) := by
  constructor
  · rintro ⟨hc, hs⟩
    have hcos_sub : Real.cos (a - b) = 1 := by
      rw [Real.cos_sub, hc, hs]; nlinarith [Real.cos_sq_add_sin_sq b]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (a - b)).mp hcos_sub
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, hk⟩
    have ha : a = b + (k : ℝ) * (2 * Real.pi) := by linarith
    rw [ha]
    exact ⟨Real.cos_add_int_mul_two_pi b k, Real.sin_add_int_mul_two_pi b k⟩

theorem OMA.solution : type_of% @OMA.S_mo_486261.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Poisson involution of I1, I2, H
    intro ω₁ ω₂ q₁ p₁ q₂ p₂
    refine ⟨by unfold pb2; ring, by unfold pb2; ring, by unfold pb2; ring⟩
  · -- (2) Conservation and Hamilton's equations
    intro ω₁ ω₂ r₁ r₂ θ₁ θ₂ t
    have hact : ∀ ω r θ : ℝ, actionVar (orbQ ω r θ t) (orbP ω r θ t) = r ^ 2 / 2 := fun ω r θ => by
      unfold actionVar orbQ orbP
      have hsc := Real.cos_sq_add_sin_sq (θ + ω * t)
      nlinarith
    have hdq : HasDerivAt (orbQ ω₁ r₁ θ₁) (ω₁ * orbP ω₁ r₁ θ₁ t) t := by
      unfold orbQ orbP
      have hl : HasDerivAt (fun τ : ℝ => θ₁ + ω₁ * τ) ω₁ t := by
        simpa using ((hasDerivAt_id' t).const_mul ω₁).const_add θ₁
      have h := (hl.cos).const_mul r₁
      have hval : r₁ * (-Real.sin (θ₁ + ω₁ * t) * ω₁) = ω₁ * (-r₁ * Real.sin (θ₁ + ω₁ * t)) := by ring
      rwa [hval] at h
    have hdp : HasDerivAt (orbP ω₁ r₁ θ₁) (-ω₁ * orbQ ω₁ r₁ θ₁ t) t := by
      unfold orbQ orbP
      have hl : HasDerivAt (fun τ : ℝ => θ₁ + ω₁ * τ) ω₁ t := by
        simpa using ((hasDerivAt_id' t).const_mul ω₁).const_add θ₁
      have h := (hl.sin).const_mul (-r₁)
      have hval : -r₁ * (Real.cos (θ₁ + ω₁ * t) * ω₁) = -ω₁ * (r₁ * Real.cos (θ₁ + ω₁ * t)) := by ring
      rwa [hval] at h
    refine ⟨hact ω₁ r₁ θ₁, ?_, hdq, hdp⟩
    unfold hamOsc; rw [hact ω₁ r₁ θ₁, hact ω₂ r₂ θ₂]
  · -- (3) Rational/irrational periodicity dichotomy on Liouville 2-tori
    intro ω₁ ω₂ r₁ r₂ θ₁ θ₂ hω1 hω2 hr1 hr2
    constructor
    · rintro ⟨T, hT, hper⟩
      have h0 := hper 0
      rcases h0 with ⟨hc1, hs1, hc2, hs2⟩
      simp only [orbQ, orbP] at hc1 hs1 hc2 hs2
      have h1 : Real.cos (θ₁ + ω₁ * T) = Real.cos θ₁ ∧ Real.sin (θ₁ + ω₁ * T) = Real.sin θ₁ := by
        constructor
        · have := mul_left_cancel₀ hr1.ne' (by simpa using hc1); exact this
        · have := mul_left_cancel₀ (neg_ne_zero.mpr hr1.ne') (by simpa using hs1); exact this
      have h2 : Real.cos (θ₂ + ω₂ * T) = Real.cos θ₂ ∧ Real.sin (θ₂ + ω₂ * T) = Real.sin θ₂ := by
        constructor
        · have := mul_left_cancel₀ hr2.ne' (by simpa using hc2); exact this
        · have := mul_left_cancel₀ (neg_ne_zero.mpr hr2.ne') (by simpa using hs2); exact this
      obtain ⟨k₁, hk1⟩ := (cos_sin_eq_iff _ _).mp h1
      obtain ⟨k₂, hk2⟩ := (cos_sin_eq_iff _ _).mp h2
      have h1' : ω₁ * T = (k₁ : ℝ) * (2 * Real.pi) := by linarith
      have h2' : ω₂ * T = (k₂ : ℝ) * (2 * Real.pi) := by linarith
      have hk2_ne : k₂ ≠ 0 := by
        intro hz; subst hz; simp at h2'
        rcases h2' with hw0 | hT0 <;> linarith
      refine ⟨(k₁ : ℚ) / (k₂ : ℚ), ?_⟩
      push_cast
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hk2r : (k₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk2_ne
      field_simp
      have heq1 : (k₁ : ℝ) * (2 * Real.pi) * ω₂ = (ω₁ * T) * ω₂ := by rw [← h1']
      have heq2 : (k₂ : ℝ) * (2 * Real.pi) * ω₁ = (ω₂ * T) * ω₁ := by rw [← h2']
      have hmul : ((k₁ : ℝ) * ω₂) * (2 * Real.pi) = ((k₂ : ℝ) * ω₁) * (2 * Real.pi) := by linarith
      have hcross : (k₁ : ℝ) * ω₂ = (k₂ : ℝ) * ω₁ := mul_right_cancel₀ h2pi hmul
      linarith
    · rintro ⟨q, hq⟩
      have hq_pos : (0 : ℚ) < q := by
        have : (0 : ℝ) < (q : ℝ) := by rw [hq]; positivity
        exact_mod_cast this
      have hnum_pos : (0 : ℤ) < q.num := Rat.num_pos.mpr hq_pos
      have hden_pos : (0 : ℕ) < q.den := q.pos
      let T : ℝ := (q.den : ℝ) * (2 * Real.pi) / ω₂
      have hT_pos : 0 < T := by positivity
      have hω2T : ω₂ * T = (q.den : ℝ) * (2 * Real.pi) := by simp only [T]; field_simp
      have hω1T : ω₁ * T = (q.num : ℝ) * (2 * Real.pi) := by
        have hrel : ω₁ = (q : ℝ) * ω₂ := by rw [hq]; field_simp
        rw [hrel, mul_assoc, hω2T]
        have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
        rw [hq_eq]; field_simp
      refine ⟨T, hT_pos, fun t => ?_⟩
      have ha1 : θ₁ + ω₁ * (t + T) = (θ₁ + ω₁ * t) + (q.num : ℝ) * (2 * Real.pi) := by
        linarith
      have ha2 : θ₂ + ω₂ * (t + T) = (θ₂ + ω₂ * t) + ((q.den : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; linarith
      unfold orbQ orbP
      rw [ha1, ha2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · -- (4) Exact symplectic action integral
    intro ω₁ ω₂ r₁ r₂ θ₁ θ₂ T
    have hterm : ∀ ω r θ t : ℝ,
        orbP ω r θ t * deriv (orbQ ω r θ) t - orbQ ω r θ t * deriv (orbP ω r θ) t =
        ω * r ^ 2 := fun ω r θ t => by
      have hdq : deriv (orbQ ω r θ) t = ω * orbP ω r θ t := by
        unfold orbQ orbP
        have hl : HasDerivAt (fun τ : ℝ => θ + ω * τ) ω t := by
          simpa using ((hasDerivAt_id' t).const_mul ω).const_add θ
        have h := hl.cos.const_mul r
        rw [h.deriv]; ring
      have hdp : deriv (orbP ω r θ) t = -ω * orbQ ω r θ t := by
        unfold orbQ orbP
        have hl : HasDerivAt (fun τ : ℝ => θ + ω * τ) ω t := by
          simpa using ((hasDerivAt_id' t).const_mul ω).const_add θ
        have h := hl.sin.const_mul (-r)
        rw [h.deriv]; ring
      rw [hdq, hdp]
      simp only [orbQ, orbP]
      have hsc := Real.sin_sq_add_cos_sq (θ + ω * t)
      have heq : -r * Real.sin (θ + ω * t) * (ω * (-r * Real.sin (θ + ω * t))) -
          r * Real.cos (θ + ω * t) * (-ω * (r * Real.cos (θ + ω * t))) =
          ω * r ^ 2 * (Real.sin (θ + ω * t) ^ 2 + Real.cos (θ + ω * t) ^ 2) := by ring
      rw [heq, hsc, mul_one]
    simp_rw [hterm]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  · -- (5) Disjoint S^1-family of closed orbits for ω1 = ω2 = 1
    intro r₁ r₂ θ₁ θ₂ α t₁ t₂ hr1 hr2 hcos ⟨hc1, hs1, hc2, hs2⟩
    simp only [orbQ, orbP] at hc1 hs1 hc2 hs2
    have h1 : Real.cos (θ₁ + α + 1 * t₁) = Real.cos (θ₁ + 1 * t₂) ∧
        Real.sin (θ₁ + α + 1 * t₁) = Real.sin (θ₁ + 1 * t₂) :=
      ⟨mul_left_cancel₀ hr1.ne' hc1, mul_left_cancel₀ (neg_ne_zero.mpr hr1.ne') hs1⟩
    have h2 : Real.cos (θ₂ + 1 * t₁) = Real.cos (θ₂ + 1 * t₂) ∧
        Real.sin (θ₂ + 1 * t₁) = Real.sin (θ₂ + 1 * t₂) :=
      ⟨mul_left_cancel₀ hr2.ne' hc2, mul_left_cancel₀ (neg_ne_zero.mpr hr2.ne') hs2⟩
    obtain ⟨k₁, hk1⟩ := (cos_sin_eq_iff _ _).mp h1
    obtain ⟨k₂, hk2⟩ := (cos_sin_eq_iff _ _).mp h2
    have hα : α = ((k₁ - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
    have : Real.cos α = 1 := (Real.cos_eq_one_iff α).mpr ⟨k₁ - k₂, by linarith⟩
    exact hcos this
