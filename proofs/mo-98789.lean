import OMAStatements.S_mo_98789
import Mathlib

namespace OMA_H_S

lemma key (g : ℝ → ℝ) (d c : ℝ) (hd : HasDerivAt g d 0) (hg : ∀ t, g t ^ 2 = c * t ^ 2) : d ^ 2 = c := by
  have h0 : g 0 = 0 := by
    have := hg 0
    simpa using this
  have h1 := hd.tendsto_slope_zero.pow 2
  have h2 : Filter.Tendsto (fun t : ℝ => (t⁻¹ • (g (0+t) - g 0)) ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [h0, zero_add, sub_zero, smul_eq_mul, mul_pow, hg]
    field_simp
  exact tendsto_nhds_unique h1 h2

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_98789.main := by
  intro S₂ S₁ Sgen
  have det2 : ∀ x y μ : ℝ, (S₂ x y - μ • 1).det = μ ^ 2 - x ^ 2 - y ^ 2 := by
    intro x y μ
    simp [S₂, Matrix.det_fin_two]
    ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, contDiff_id, contDiff_neg, ?_⟩, ?_, ?_⟩
  · intro x y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S₂]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [S₂]
    · exact contDiff_fst
    · exact contDiff_snd
    · exact contDiff_snd
    · exact contDiff_fst.neg
  · intro x y μ
    rw [det2]
    constructor <;> intro h <;> linarith
  · rintro ⟨lam, hl, h⟩
    have hs : ∀ p : ℝ × ℝ, lam p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      intro p
      have := h p
      rw [det2] at this
      linarith
    have line : ∀ v : ℝ × ℝ, (fderiv ℝ lam (0,0) v) ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
      intro v
      have hc : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).smul_const v
      have hf : HasFDerivAt lam (fderiv ℝ lam (0,0)) ((fun t : ℝ => t • v) 0) := by
        have e : (fun t : ℝ => t • v) 0 = (0,0) := by simp [Prod.zero_eq_mk]
        rw [e]
        exact hl.hasFDerivAt
      refine OMA_H_S.key _ _ _ (hf.comp_hasDerivAt 0 hc) ?_
      intro t
      simp only [Function.comp, hs, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have a := line (1,0)
    have b := line (0,1)
    have c := line (1,1)
    have e : ((1,1) : ℝ × ℝ) = (1,0) + (0,1) := by simp
    rw [e, map_add] at c
    simp at a b c
    set u := fderiv ℝ lam (0,0) (1,0)
    set w := fderiv ℝ lam (0,0) (0,1)
    rcases a with a | a <;> rcases b with b | b <;> rw [a, b] at c <;> norm_num at c
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S₁]
  · intro t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [S₁, Matrix.mulVec, dotProduct]
    · ext i; fin_cases i <;> simp [S₁, Matrix.mulVec, dotProduct]
    all_goals simp [dotProduct]
  · intro a b c ha hb hc hpos
    have hD : ContDiff ℝ (⊤ : ℕ∞) (fun t => Real.sqrt ((a t - c t) ^ 2 + 4 * (b t) ^ 2)) :=
      (((ha.sub hc).pow 2).add (contDiff_const.mul (hb.pow 2))).sqrt (fun t => (hpos t).ne')
    refine ⟨fun t => (a t + c t - Real.sqrt ((a t - c t) ^ 2 + 4 * (b t) ^ 2)) / 2,
      fun t => (a t + c t + Real.sqrt ((a t - c t) ^ 2 + 4 * (b t) ^ 2)) / 2,
      ((ha.add hc).sub hD).div_const 2, ((ha.add hc).add hD).div_const 2, ?_, ?_⟩
    · intro t
      have := Real.sqrt_pos.2 (hpos t)
      dsimp only
      linarith
    · intro t μ
      have hsq := Real.sq_sqrt (hpos t).le
      set s := Real.sqrt ((a t - c t) ^ 2 + 4 * (b t) ^ 2)
      have : (Sgen a b c t - μ • 1).det = (μ - (a t + c t - s) / 2) * (μ - (a t + c t + s) / 2) := by
        simp [Sgen, Matrix.det_fin_two]
        linear_combination (1/4 : ℝ) * hsq
      rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · intro R k hR hpos hk lam phi
    have hR1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => R p.1) := hR.comp contDiff_fst
    refine ⟨(contDiff_const.div hR (fun e => (hpos e).ne')).pow 2, ?_, ?_⟩
    · exact ((contDiff_const.div hR1 (fun p => (hpos p.1).ne')).sqrt
        (fun p => (div_pos two_pos (hpos p.1)).ne')).mul
        ((contDiff_const.mul contDiff_snd).div hR1 (fun p => (hpos p.1).ne')).sin
    intro e
    have hr := hpos e
    have hr' := hr.ne'
    have hk' : (k:ℝ) ≠ 0 := by
      have : k ≠ 0 := by omega
      exact_mod_cast this
    set w : ℝ := (k:ℝ) * Real.pi / R e with hw
    have hw0 : w ≠ 0 := div_ne_zero (mul_ne_zero hk' Real.pi_ne_zero) hr'
    have hphi : ∀ y, phi (e, y) = Real.sqrt (2 / R e) * Real.sin (w * y) := by
      intro y
      simp only [phi, hw]
      congr 2
      ring
    have hwr : w * R e = (k:ℝ) * Real.pi := by
      rw [hw]; field_simp
    refine ⟨by simp [hphi], by rw [hphi, hwr, Real.sin_nat_mul_pi, mul_zero], ?_, ?_⟩
    · intro x
      have hl : lam e = w ^ 2 := rfl
      have d1 : deriv (fun y => phi (e, y)) = fun y => Real.sqrt (2 / R e) * (Real.cos (w * y) * w) := by
        funext y
        simp only [hphi]
        exact ((((hasDerivAt_id y).const_mul w).sin).const_mul _).deriv.trans (by simp)
      have d2 : HasDerivAt (fun y => Real.sqrt (2 / R e) * (Real.cos (w * y) * w))
          (Real.sqrt (2 / R e) * (-Real.sin (w * x) * w * w)) x := by
        have := ((((hasDerivAt_id x).const_mul w).cos).mul_const w).const_mul (Real.sqrt (2 / R e))
        simpa using this
      rw [d1, d2.deriv, hphi, hl]
      ring
    · simp only [hphi, mul_pow]
      rw [Real.sq_sqrt (div_pos two_pos hr).le, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun y => Real.sin y ^ 2) hw0, integral_sin_sq,
        mul_zero, hwr, Real.sin_nat_mul_pi]
      simp only [Real.sin_zero, zero_mul, sub_zero, zero_add, smul_eq_mul, hw]
      field_simp
