import OMAStatements.S_mse_5112273
import Mathlib

-- Original proof by @Genbox, Left to Solve PR #36178.

namespace OMA.SineRatio

open Complex

private noncomputable def phase (p : ℚ) : ℂ :=
  Complex.exp ((p : ℂ) * (Real.pi : ℂ) * I)

private noncomputable def chord (p : ℚ) : ℂ :=
  phase p - phase (-p)

private theorem phase_period (p : ℚ) : (phase p) ^ (2 * p.den) = 1 := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  have hd : (p.den : ℂ) ≠ 0 := by exact_mod_cast p.den_nz
  convert Complex.exp_int_mul_two_pi_mul_I p.num using 2
  rw [Rat.cast_def]
  push_cast
  field_simp

private theorem phase_integral (p : ℚ) : IsIntegral ℤ (phase p) := by
  apply IsIntegral.of_pow (n := 2 * p.den)
  · have := p.den_pos
    omega
  · rw [phase_period]
    exact isIntegral_one

private theorem chord_integral (p : ℚ) : IsIntegral ℤ (chord p) :=
  (phase_integral p).sub (phase_integral (-p))

private theorem chord_eq_sine (p : ℚ) :
    chord p = 2 * ((Real.sin ((p : ℝ) * Real.pi) : ℝ) : ℂ) * I := by
  unfold chord phase
  rw [Rat.cast_neg, neg_mul, neg_mul, ← Complex.two_sinh, Complex.sinh_mul_I,
    ← mul_assoc, Complex.ofReal_sin]
  push_cast
  rfl

private theorem bezout_integral {u v : ℂ} (hu : IsIntegral ℤ u) (hv : IsIntegral ℤ v)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (h : (b : ℂ) * u = (a : ℂ) * v) :
    IsIntegral ℤ (u / (a : ℂ)) ∧ IsIntegral ℤ (v / (b : ℂ)) := by
  let c := Nat.gcdA a b
  let d := Nat.gcdB a b
  have hi : (a : ℤ)*c + (b : ℤ)*d = 1 := by
    simpa only [c, d, hab.gcd_eq_one, Int.natCast_one] using (Nat.gcd_eq_gcd_ab a b).symm
  have hiC : (a : ℂ)*(c : ℂ) + (b : ℂ)*(d : ℂ) = 1 := by exact_mod_cast hi
  have hic : IsIntegral ℤ (c : ℂ) := isIntegral_algebraMap
  have hid : IsIntegral ℤ (d : ℂ) := isIntegral_algebraMap
  have hsum := (hic.mul hu).add (hid.mul hv)
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hx : u / (a : ℂ) = (c : ℂ)*u + (d : ℂ)*v := by
    rw [div_eq_iff haC]
    linear_combination -u * hiC + d * h
  have hy : v / (b : ℂ) = (c : ℂ)*u + (d : ℂ)*v := by
    rw [div_eq_iff hbC]
    linear_combination -v * hiC - c * h
  exact ⟨hx ▸ hsum, hy ▸ hsum⟩

/-- If a positive integer divides the chord of an acute rational angle as an algebraic
integer, it is one. Kronecker's theorem applies because every embedding sends the
phase to a root of unity and the chosen chord has length strictly below two. -/
private theorem denominator_one (p : ℚ) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1 / 2) {a : ℕ} (ha : 0 < a)
    (hi : IsIntegral ℤ (chord p / (a : ℂ))) : a = 1 := by
  by_contra hne
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have ha₂ : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {phase p}
  letI : NumberField K :=
    { to_charZero := inferInstance
      to_finiteDimensional := by
        apply IntermediateField.finiteDimensional_adjoin
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact (phase_integral p).tower_top }
  let w : K := IntermediateField.AdjoinSimple.gen ℚ (phase p)
  let z : K := (w - w⁻¹) / (a : K)
  have he : phase (-p) = (phase p)⁻¹ := by
    simp only [phase, Rat.cast_neg, neg_mul, Complex.exp_neg]
  have hmap : algebraMap K ℂ z = chord p / (a : ℂ) := by
    simp [z, w, K, chord, he]
  have hpθ : 0 < (p : ℝ) * Real.pi := mul_pos hp Real.pi_pos
  have hpθ' : (p : ℝ) * Real.pi < Real.pi / 2 := by
    nlinarith [mul_lt_mul_of_pos_right hp' Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hpθ (by linarith [Real.pi_pos])
  have hs' : Real.sin ((p : ℝ) * Real.pi) < 1 := by
    simpa using Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hpθ'
  have htwo : ‖(2 : ℂ)‖ = 2 := by simpa [Real.norm_eq_abs] using Complex.norm_real (2 : ℝ)
  have hzNorm : ‖algebraMap K ℂ z‖ = 2 * Real.sin ((p : ℝ) * Real.pi) / a := by
    rw [hmap, chord_eq_sine, norm_div, Complex.norm_natCast, norm_mul, norm_mul,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, htwo, mul_one]
  have hz0 : z ≠ 0 := by
    have hzPos : 0 < ‖algebraMap K ℂ z‖ := by rw [hzNorm]; positivity
    intro hz
    simp [hz] at hzPos
  have hzSmall : ‖algebraMap K ℂ z‖ < 1 := by
    rw [hzNorm, div_lt_iff₀ haR, one_mul]
    linarith
  have hzi : IsIntegral ℤ z := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ K ℂ) (algebraMap K ℂ).injective).mp
    change IsIntegral ℤ (algebraMap K ℂ z)
    rwa [hmap]
  have hw : w ^ (2 * p.den) = 1 := by
    apply (algebraMap K ℂ).injective
    simpa [w, K] using phase_period p
  have hden : 2 * p.den ≠ 0 := by have := p.den_pos; omega
  have hconj (f : K →+* ℂ) : ‖f z‖ ≤ 1 := by
    have hpow : ‖f w‖ ^ (2 * p.den) = 1 := by
      simpa only [map_pow, norm_pow, map_one, norm_one] using congrArg (fun x : K => ‖f x‖) hw
    have hf := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hden).mp hpow
    rw [show f z = (f w - (f w)⁻¹) / (a : ℂ) by simp [z],
      norm_div, Complex.norm_natCast, div_le_iff₀ haR, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_inv, hf, inv_one]
    linarith
  obtain ⟨n, hn, hroot⟩ :=
    NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hz0 hzi hconj
  have hrootNorm : ‖algebraMap K ℂ z‖ ^ n = 1 := by
    simpa only [map_pow, norm_pow, map_one, norm_one] using
      congrArg (fun x : K => ‖algebraMap K ℂ x‖) hroot
  exact ((pow_lt_one_iff_of_nonneg (norm_nonneg _) hn.ne').2 hzSmall).ne hrootNorm
end OMA.SineRatio

open OMA.SineRatio in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_5112273.main) := by
  rintro ⟨p,q,hp,hp',hq,hq',hne,r,hr⟩
  have hpθ : 0 < (p : ℝ) * Real.pi := mul_pos hp Real.pi_pos
  have hqθ : 0 < (q : ℝ) * Real.pi := mul_pos hq Real.pi_pos
  have hpθ' : (p : ℝ) * Real.pi < Real.pi/2 := by nlinarith [mul_lt_mul_of_pos_right hp' Real.pi_pos]
  have hqθ' : (q : ℝ) * Real.pi < Real.pi/2 := by nlinarith [mul_lt_mul_of_pos_right hq' Real.pi_pos]
  have hsP := Real.sin_pos_of_pos_of_lt_pi hpθ (by linarith [Real.pi_pos])
  have hsQ := Real.sin_pos_of_pos_of_lt_pi hqθ (by linarith [Real.pi_pos])
  have hrpos : (0 : ℝ) < r := hr ▸ div_pos hsP hsQ
  let a := r.num.natAbs
  let b := r.den
  have hnump : 0 < r.num := by
    rw [Rat.cast_def] at hrpos
    have hb : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    exact_mod_cast ((div_pos_iff_of_pos_right hb).mp hrpos)
  have ha : 0 < a := by
    dsimp [a]
    omega
  have hb : 0 < b := r.den_pos
  have hab : a.Coprime b := r.reduced
  have hac : (a : ℤ) = r.num := Int.natAbs_of_nonneg hnump.le
  have hra : (r : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, ← hac]
    rfl
  rw [hra] at hr
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hs := (div_eq_div_iff hsQ.ne' hbR).mp hr
  have hsc : ((b : ℂ) * (Real.sin ((p : ℝ) * Real.pi) : ℂ)) =
      ((a : ℂ) * (Real.sin ((q : ℝ) * Real.pi) : ℂ)) := by
    exact_mod_cast (by simpa [mul_comm] using hs :
      (b : ℝ) * Real.sin ((p : ℝ) * Real.pi) = (a : ℝ) * Real.sin ((q : ℝ) * Real.pi))
  have hch : (b : ℂ) * chord p = (a : ℂ) * chord q := by
    rw [chord_eq_sine, chord_eq_sine]
    linear_combination 2 * Complex.I * hsc
  obtain ⟨h₁,h₂⟩ := bezout_integral (chord_integral p) (chord_integral q) a b ha hb hab hch
  have ha1 := denominator_one p hp hp' ha h₁
  have hb1 := denominator_one q hq hq' hb h₂
  rw [ha1,hb1] at hs
  simp only [Nat.cast_one, mul_one, one_mul] at hs
  have hang := Real.strictMonoOn_sin.injOn
    (show (p : ℝ) * Real.pi ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos], hpθ'.le⟩)
    (show (q : ℝ) * Real.pi ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos], hqθ'.le⟩) hs
  exact hne (by exact_mod_cast (mul_right_cancel₀ Real.pi_ne_zero hang))
