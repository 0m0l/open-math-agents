import OMAStatements.S_mo_468250
import Mathlib

/-! Credit: @bigdegenenergy

The quadratic range has the stronger bound `1 / H`: the squared root gap
multiplied by the squared leading coefficient is the norm of a nonzero
integer discriminant. The complementary hypothesis concerns degrees at
least three only. Increasing either exponent constant to their maximum
can only decrease the proposed lower bound.
-/

namespace OMA.R_mo_468250_R2

/-- The separation bound in degrees at most two, with constant one. -/
def H1 : Prop :=
  ∀ (d H : ℕ) (p : Polynomial ℤ), 0 < H →
    p.natDegree ≤ d → p.natDegree ≤ 2 →
    (∀ i : ℕ, (p.coeff i).natAbs ≤ H) →
    Irreducible (p.map (Int.castRingHom ℚ)) →
    ∀ z w : ℂ, z ≠ w →
      p.eval₂ (Int.castRingHom ℂ) z = 0 →
      p.eval₂ (Int.castRingHom ℂ) w = 0 →
      Real.rpow (2 * (H : ℝ)) (-(1 * (d : ℝ))) < ‖z - w‖

/-- The uniform separation problem restricted to actual degree at least three. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d H : ℕ) (p : Polynomial ℤ), 0 < H →
      p.natDegree ≤ d → 3 ≤ p.natDegree →
      (∀ i : ℕ, (p.coeff i).natAbs ≤ H) →
      Irreducible (p.map (Int.castRingHom ℚ)) →
      ∀ z w : ℂ, z ≠ w →
        p.eval₂ (Int.castRingHom ℂ) z = 0 →
        p.eval₂ (Int.castRingHom ℂ) w = 0 →
        Real.rpow (2 * (H : ℝ)) (-(C * (d : ℝ))) < ‖z - w‖

open Polynomial

private lemma quadratic_gap (p : Polynomial ℤ) (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ 2) (z w : ℂ) (hzw : z ≠ w)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0)
    (hw : p.eval₂ (Int.castRingHom ℂ) w = 0) :
    p.natDegree = 2 ∧ 1 ≤ (p.coeff 2).natAbs * ‖z - w‖ := by
  let a := p.coeff 2
  let b := p.coeff 1
  let c := p.coeff 0
  have hpform : p = C a * X ^ 2 + C b * X + C c := by
    ext i
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    by_cases hi : i ≤ 2
    · interval_cases i <;> simp [a, b, c]
    · have hpi : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hi0 : i ≠ 0 := by omega
      have hi1 : i ≠ 1 := by omega
      have hi2 : i ≠ 2 := by omega
      simp [hpi, hi0, hi1, hi2, Ne.symm hi0, Ne.symm hi1, Ne.symm hi2]
  have hz' : (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 := by
    simpa only [hpform, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      Int.coe_castRingHom] using hz
  have hw' : (a : ℂ) * w ^ 2 + (b : ℂ) * w + (c : ℂ) = 0 := by
    simpa only [hpform, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      Int.coe_castRingHom] using hw
  have hsum : (a : ℂ) * (z + w) + (b : ℂ) = 0 := by
    have hfactor : (z - w) * ((a : ℂ) * (z + w) + (b : ℂ)) = 0 := by
      linear_combination hz' - hw'
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hzw)
  have ha : a ≠ 0 := by
    intro ha0
    have hb : (b : ℂ) = 0 := by simpa [ha0] using hsum
    have hc : (c : ℂ) = 0 := by simpa [ha0, hb] using hz'
    have hb0 : b = 0 := by exact_mod_cast hb
    have hc0 : c = 0 := by exact_mod_cast hc
    exact hp (by simp [hpform, ha0, hb0, hc0])
  have hprod : (c : ℂ) - (a : ℂ) * z * w = 0 := by
    linear_combination hz' - z * hsum
  let D : ℤ := b ^ 2 - 4 * a * c
  have hD : (D : ℂ) = ((a : ℂ) * (z - w)) ^ 2 := by
    push_cast [D]
    linear_combination ((b : ℂ) - (a : ℂ) * (z + w)) * hsum - 4 * (a : ℂ) * hprod
  have hD0 : D ≠ 0 := by
    intro h
    have han : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    rw [h, Int.cast_zero] at hD
    exact (pow_ne_zero 2 (mul_ne_zero han (sub_ne_zero.mpr hzw))) hD.symm
  have hDone : 1 ≤ (D.natAbs : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hD0))
  have hnorm := congrArg (fun u : ℂ => ‖u‖) hD
  change ‖(D : ℂ)‖ = ‖((a : ℂ) * (z - w)) ^ 2‖ at hnorm
  have norm_cast (n : ℤ) : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
    rw [← norm_intCast_abs, ← Int.natCast_natAbs, Int.cast_natCast, Complex.norm_natCast]
  rw [norm_cast, norm_pow, norm_mul, norm_cast] at hnorm
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero hdeg ha, ?_⟩
  change 1 ≤ (a.natAbs : ℝ) * ‖z - w‖
  have hnonneg : 0 ≤ (a.natAbs : ℝ) * ‖z - w‖ := by positivity
  rw [hnorm] at hDone
  by_contra! hlt
  nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hlt.le)]

theorem quadratic_case : H1 := by
  intro d H p hH hpd hp2 hcoeff hirr z w hzw hz hw
  have hp : p ≠ 0 := by
    intro h
    exact hirr.ne_zero (by simp [h])
  obtain ⟨hdeg, hgap⟩ := quadratic_gap p hp hp2 z w hzw hz hw
  have hd : (2 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show 2 ≤ d by omega)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hHone : (1 : ℝ) ≤ H := by exact_mod_cast (Nat.succ_le_of_lt hH)
  have haH : ((p.coeff 2).natAbs : ℝ) ≤ H := by exact_mod_cast hcoeff 2
  have hrecip : 1 / (H : ℝ) ≤ ‖z - w‖ :=
    (div_le_iff₀ hHpos).2 (by
      rw [mul_comm]
      exact hgap.trans (mul_le_mul_of_nonneg_right haH (norm_nonneg _)))
  calc
    Real.rpow (2 * (H : ℝ)) (-(1 * (d : ℝ))) ≤
        Real.rpow (2 * (H : ℝ)) (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = 1 / (2 * (H : ℝ)) := by
      exact (Real.rpow_neg_one _).trans (one_div _).symm
    _ < 1 / (H : ℝ) := one_div_lt_one_div_of_lt hHpos (by linarith)
    _ ≤ ‖z - w‖ := hrecip

theorem main : H1 → H2 → type_of% @OMA.S_mo_468250.main := by
  intro hsmall hlarge
  obtain ⟨C, hC, hbound⟩ := hlarge
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro d H p hH hdeg hcoeff hirr z w hzw hz hw
  have hHone : (1 : ℝ) ≤ H := by exact_mod_cast (Nat.succ_le_of_lt hH)
  have hbase : (1 : ℝ) ≤ 2 * (H : ℝ) := by linarith
  have weaken (c : ℝ) (hc : c ≤ max 1 C) :
      Real.rpow (2 * (H : ℝ)) (-(max 1 C * (d : ℝ))) ≤
        Real.rpow (2 * (H : ℝ)) (-(c * (d : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hbase
      (neg_le_neg (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d)))
  by_cases hs : p.natDegree ≤ 2
  · exact (weaken 1 (le_max_left _ _)).trans_lt
      (hsmall d H p hH hdeg hs hcoeff hirr z w hzw hz hw)
  · exact (weaken C (le_max_right _ _)).trans_lt
      (hbound d H p hH hdeg (by omega) hcoeff hirr z w hzw hz hw)

end OMA.R_mo_468250_R2
