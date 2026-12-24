import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

open Polynomial
open OMA.S_arxiv_2009_08622

/-- The discriminant `4 A³ + 27 B²` is nonzero when the curve is nonsingular. -/
theorem disc_ne (P : Model) (hP : (genericCurve P).Δ ≠ 0) :
    (4 * P.1 ^ 3 + 27 * P.2 ^ 2 : ℤ[X]) ≠ 0 := by
  intro h0
  apply hP
  have key : (genericCurve P).Δ = algebraMap ℚ[X] (RatFunc ℚ)
      ((-16 : ℚ[X]) * (4 * (P.1.map (Int.castRingHom ℚ)) ^ 3 +
        27 * (P.2.map (Int.castRingHom ℚ)) ^ 2)) := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, genericCurve,
      map_sub, map_mul, map_neg, map_pow, map_ofNat, map_add]
    ring
  have h1 : (4 * (P.1.map (Int.castRingHom ℚ)) ^ 3 + 27 * (P.2.map (Int.castRingHom ℚ)) ^ 2) =
      (4 * P.1 ^ 3 + 27 * P.2 ^ 2 : ℤ[X]).map (Int.castRingHom ℚ) := by
    rw [← Polynomial.coe_mapRingHom]
    simp only [map_add, map_mul, map_pow, map_ofNat]
  rw [key, h1, h0, Polynomial.map_zero, mul_zero, map_zero]

/-- Case `m = 0`: if `n(0)` and `n(1)` vanish then the discriminant vanishes. -/
theorem core0 {R : Type*} [CommRing R] [IsDomain R] (a b D x y : R) (hD : D ≠ 0)
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hcur : D * y ^ 2 = x ^ 3 + a * D ^ 2 * x + b * D ^ 3)
    (h0 : D * y = 0) (h1 : a * D ^ 2 + D * y + 3 * x ^ 2 + 3 * x * y + y ^ 2 = 0) : False := by
  have hy : y = 0 := (mul_eq_zero.mp h0).resolve_left hD
  subst hy
  have h6 : D ^ 6 * (4 * a ^ 3 + 27 * b ^ 2) = 0 := by
    linear_combination (4 * (a * D ^ 2 + 3 * x ^ 2) ^ 2 - 9 * (a * D ^ 2 + 3 * x ^ 2) * x ^ 2) * h1 -
      (27 * (x ^ 3 + a * D ^ 2 * x + b * D ^ 3) - 54 * (a * D ^ 2 + 3 * x ^ 2) * x + 108 * x ^ 3) * hcur
  rcases mul_eq_zero.mp h6 with h | h
  · exact hD (pow_eq_zero_iff (by norm_num) |>.mp h)
  · exact hdisc h

/-- Case `m > 0`: if `n(1) = y²` vanishes then `x = 0`. -/
theorem core1 {R : Type*} [CommRing R] [IsDomain R] (D x y : R) (hx : x ≠ 0)
    (hcur : D * y ^ 2 = x ^ 3) (h1 : y ^ 2 = 0) : False := by
  have hy : y = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
  subst hy
  have : x ^ 3 = 0 := by linear_combination -hcur
  exact hx (pow_eq_zero_iff (by norm_num) |>.mp this)

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

open OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro P hP
  have hDz := disc_ne P hP
  refine ⟨(4 * P.1 ^ 3 + 27 * P.2 ^ 2 : Polynomial ℤ).leadingCoeff.natAbs,
    Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hDz), ?_⟩
  intro p hp hpN m X₀ Y₀ d hd hm hcur
  haveI : Fact p.Prime := ⟨hp⟩
  have hDp : (4 * P.1 ^ 3 + 27 * P.2 ^ 2 : Polynomial ℤ).map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h
    apply hpN
    have hc := congrArg (fun q => q.coeff (4 * P.1 ^ 3 + 27 * P.2 ^ 2 : Polynomial ℤ).natDegree) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
    exact Int.ofNat_dvd_left.mp hc
  by_contra hall
  push_neg at hall
  have h0 := hall 0
  have h1 := hall 1
  have hcur' := congrArg (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) hcur
  rw [← Polynomial.coe_mapRingHom] at h0 h1 hd hm hDp
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_intCast, Int.cast_zero,
    Int.cast_one, map_zero, map_one] at h0 h1 hcur' hDp
  have hp0 : ((p : ℕ) : Polynomial (ZMod p)) = 0 := by
    rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, map_zero]
  set f := Polynomial.mapRingHom (Int.castRingHom (ZMod p)) with hf
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    simp only [pow_zero, one_pow] at h0 h1 hcur'
    exact core0 (f P.1) (f P.2) (f d) (f X₀) (f Y₀) hd hDp
      (by linear_combination hcur') (by linear_combination h0) (by linear_combination h1)
  · have hq : ((p : Polynomial (ZMod p))) ^ m = 0 := by
      rw [hp0]; exact zero_pow (Nat.pos_iff_ne_zero.mp hmpos)
    rw [hq] at h1 hcur'
    have hX : f X₀ ≠ 0 := hm.resolve_left (Nat.pos_iff_ne_zero.mp hmpos)
    exact core1 (f d) (f X₀) (f Y₀) hX (by linear_combination hcur') (by linear_combination h1)
