import OMAReductions.R_oeis_a376562_R1
import Mathlib

/-!
# Proof of oeis-a376562.R1.H1

Proves Fermat's theorem on `26`: the only natural-number solution to `x ^ 2 + 2 = y ^ 3` is
`(x, y) = (5, 3)`, via Euclidean division and unique factorization in `ℤ[√-2]`.
-/

namespace OEIS_A376562_H1

open Zsqrtd

private theorem norm_nonneg (a : Zsqrtd (-2)) : 0 ≤ a.norm := by
  rw [Zsqrtd.norm_def]
  have h1 : 0 ≤ a.re * a.re := mul_self_nonneg a.re
  have h2 : 0 ≤ a.im * a.im := mul_self_nonneg a.im
  linarith

private theorem eq_zero_of_norm_zero (a : Zsqrtd (-2)) (h : a.norm = 0) : a = 0 := by
  rw [Zsqrtd.norm_def] at h
  have h1 : 0 ≤ a.re * a.re := mul_self_nonneg a.re
  have h2 : 0 ≤ a.im * a.im := mul_self_nonneg a.im
  have hre2 : a.re * a.re = 0 := by linarith
  have him2 : a.im * a.im = 0 := by linarith
  exact Zsqrtd.ext (mul_self_eq_zero.mp hre2) (mul_self_eq_zero.mp him2)

private theorem mul_star_eq_norm (a : Zsqrtd (-2)) : a * star a = (a.norm : Zsqrtd (-2)) := by
  apply Zsqrtd.ext
  · simp [Zsqrtd.norm_def, Zsqrtd.re_mul]
  · simp [Zsqrtd.im_mul]
    ring

private theorem norm_star (a : Zsqrtd (-2)) : (star a).norm = a.norm := by
  simp [Zsqrtd.norm_def]

private def roundDiv (u n : ℤ) : ℤ := (2 * u + n) / (2 * n)

private theorem four_mul_round_err_sq (u n : ℤ) (hn : 0 < n) :
    4 * (u - n * roundDiv u n) ^ 2 ≤ n ^ 2 := by
  dsimp [roundDiv]
  have hdiv : (2 * n) * ((2 * u + n) / (2 * n)) = 2 * u + n - (2 * u + n) % (2 * n) := by
    rw [Int.emod_def]
    ring
  have hmod0 : 0 ≤ (2 * u + n) % (2 * n) := Int.emod_nonneg _ (by omega)
  have hmod1 : (2 * u + n) % (2 * n) < 2 * n := Int.emod_lt_of_pos _ (by omega)
  have h1 : 0 ≤ n + 2 * (u - n * ((2 * u + n) / (2 * n))) := by linarith
  have h2 : 0 ≤ n - 2 * (u - n * ((2 * u + n) / (2 * n))) := by linarith
  have hp : 0 ≤ (n + 2 * (u - n * ((2 * u + n) / (2 * n)))) *
      (n - 2 * (u - n * ((2 * u + n) / (2 * n)))) := mul_nonneg h1 h2
  linarith

private def z2Quot (a b : Zsqrtd (-2)) : Zsqrtd (-2) :=
  if b = 0 then 0
  else
    let c := a * star b
    let n := b.norm
    ⟨roundDiv c.re n, roundDiv c.im n⟩

private theorem norm_rem_lt (a b : Zsqrtd (-2)) (hb : b ≠ 0) :
    (a - b * z2Quot a b).norm.natAbs < b.norm.natAbs := by
  have hbn0 : b.norm ≠ 0 := fun h => hb (eq_zero_of_norm_zero b h)
  have hbn_pos : 0 < b.norm := lt_of_le_of_ne (norm_nonneg b) hbn0.symm
  have hq : z2Quot a b = ⟨roundDiv (a * star b).re b.norm, roundDiv (a * star b).im b.norm⟩ := by
    simp [z2Quot, hb]
  have hf : (a - b * z2Quot a b) * star b =
      a * star b - (b.norm : Zsqrtd (-2)) * z2Quot a b := by
    rw [sub_mul, mul_assoc, mul_comm (z2Quot a b) (star b), ← mul_assoc, mul_star_eq_norm]
  have hnm := congrArg Zsqrtd.norm hf
  rw [Zsqrtd.norm_mul, norm_star] at hnm
  have hexp : (a * star b - (b.norm : Zsqrtd (-2)) * z2Quot a b).norm =
      ((a * star b).re - b.norm * roundDiv (a * star b).re b.norm) ^ 2 +
      2 * ((a * star b).im - b.norm * roundDiv (a * star b).im b.norm) ^ 2 := by
    rw [hq, Zsqrtd.norm_def]
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  rw [hexp] at hnm
  have hre := four_mul_round_err_sq (a * star b).re b.norm hbn_pos
  have him := four_mul_round_err_sq (a * star b).im b.norm hbn_pos
  have hlt_z : (a - b * z2Quot a b).norm * b.norm < b.norm * b.norm := by nlinarith
  have hrn : (a - b * z2Quot a b).norm < b.norm := by nlinarith
  have hr0 := norm_nonneg (a - b * z2Quot a b)
  omega

private noncomputable instance instEuclideanDomain : EuclideanDomain (Zsqrtd (-2)) where
  quotient := z2Quot
  quotient_zero x := by simp [z2Quot]
  remainder x y := x - y * z2Quot x y
  quotient_mul_add_remainder_eq x y := by ring
  r x y := x.norm.natAbs < y.norm.natAbs
  r_wellFounded := (measure fun x : Zsqrtd (-2) => x.norm.natAbs).wf
  remainder_lt x y hy := norm_rem_lt x y hy
  mul_left_not_lt x y hy := by
    rw [Zsqrtd.norm_mul, Int.natAbs_mul]
    have hyn : 0 < y.norm.natAbs :=
      Int.natAbs_pos.mpr (fun h => hy (eq_zero_of_norm_zero y h))
    nlinarith [Nat.mul_le_mul_left x.norm.natAbs hyn]

private theorem isUnit_eq_one_or_neg_one (u : (Zsqrtd (-2))ˣ) :
    (u : Zsqrtd (-2)) = 1 ∨ (u : Zsqrtd (-2)) = -1 := by
  have hm := congrArg Zsqrtd.norm u.val_inv
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at hm
  change (u : Zsqrtd (-2)).norm * ((u⁻¹ : (Zsqrtd (-2))ˣ) : Zsqrtd (-2)).norm = 1 at hm
  have h0 := norm_nonneg (u : Zsqrtd (-2))
  have h1 := norm_nonneg ((u⁻¹ : (Zsqrtd (-2))ˣ) : Zsqrtd (-2))
  have hnu : (u : Zsqrtd (-2)).norm = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hm with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
  rw [Zsqrtd.norm_def] at hnu
  have hsq1 : 0 ≤ (u : Zsqrtd (-2)).re * (u : Zsqrtd (-2)).re := mul_self_nonneg _
  have hsq2 : 0 ≤ (u : Zsqrtd (-2)).im * (u : Zsqrtd (-2)).im := mul_self_nonneg _
  have him : (u : Zsqrtd (-2)).im = 0 := by nlinarith
  have hre : (u : Zsqrtd (-2)).re = 1 ∨ (u : Zsqrtd (-2)).re = -1 := by
    have : (u : Zsqrtd (-2)).re ^ 2 = 1 := by nlinarith
    have hsq : ((u : Zsqrtd (-2)).re - 1) * ((u : Zsqrtd (-2)).re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hsq with h | h <;> [left; right] <;> linarith
  rcases hre with h | h <;> [left; right] <;> exact Zsqrtd.ext h (by simpa using him)

end OEIS_A376562_H1

theorem OMA.solution : OMA.R_oeis_a376562_R1.H1 := by
  classical
  let _ := OEIS_A376562_H1.instEuclideanDomain
  intro x y hxy
  have hx_odd : Odd x := by
    by_contra hx_even
    have hx2 : 2 ∣ x := (Nat.not_odd_iff_even.mp hx_even).two_dvd
    obtain ⟨k, rfl⟩ := hx2
    have hy_even : Even (y ^ 3) := by
      refine ⟨2 * k ^ 2 + 1, ?_⟩
      rw [← hxy]
      ring
    have hy2 : 2 ∣ y := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (Even.two_dvd hy_even)
    obtain ⟨m, rfl⟩ := hy2
    have hmod : (4 * k ^ 2 + 2) % 4 = (8 * m ^ 3) % 4 := by
      have heq : 4 * k ^ 2 + 2 = 8 * m ^ 3 := by
        linarith [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, show (2 * m) ^ 3 = 8 * m ^ 3 by ring]
      rw [heq]
    omega
  have hy_odd : Odd y := by
    by_contra hy_even
    have hy2 : 2 ∣ y := (Nat.not_odd_iff_even.mp hy_even).two_dvd
    obtain ⟨m, rfl⟩ := hy2
    obtain ⟨k, rfl⟩ := hx_odd
    have hmod : (4 * k ^ 2 + 4 * k + 3) % 2 = (8 * m ^ 3) % 2 := by
      have heq : 4 * k ^ 2 + 4 * k + 3 = 8 * m ^ 3 := by
        linarith [show (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 by ring,
          show (2 * m) ^ 3 = 8 * m ^ 3 by ring]
      rw [heq]
    omega
  have hy_cop2 : IsCoprime (y : ℤ) 2 := by
    apply IsCoprime.symm
    apply Int.prime_two.irreducible.coprime_iff_not_dvd.mpr
    rintro ⟨t, ht⟩
    obtain ⟨m, rfl⟩ := hy_odd
    omega
  have hicp : IsCoprime (((y : ℤ) : Zsqrtd (-2)) ^ 3) ((2 : Zsqrtd (-2)) ^ 3) := by
    have h := ((hy_cop2.pow_left (m := 3)).pow_right (n := 3)).map (Int.castRingHom (Zsqrtd (-2)))
    simpa only [eq_intCast, Int.cast_pow, Int.cast_ofNat] using h
  let α : Zsqrtd (-2) := ⟨(x : ℤ), 1⟩
  let β : Zsqrtd (-2) := ⟨(x : ℤ), -1⟩
  have hprod : α * β = ((y : ℤ) : Zsqrtd (-2)) ^ 3 := by
    apply Zsqrtd.ext
    · simp only [α, β, Zsqrtd.re_mul]
      have hz : (((y : ℤ) : Zsqrtd (-2)) ^ 3).re = (y : ℤ) ^ 3 := by
        norm_cast
      rw [hz]
      have : (x : ℤ) ^ 2 + 2 = (y : ℤ) ^ 3 := by exact_mod_cast hxy
      linarith
    · simp only [α, β, Zsqrtd.im_mul]
      have hz : (((y : ℤ) : Zsqrtd (-2)) ^ 3).im = 0 := by
        norm_cast
      rw [hz]
      ring
  have hdiff : (α - β) ^ 2 = -(2 : Zsqrtd (-2)) ^ 3 := by
    apply Zsqrtd.ext <;> simp [α, β, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have hrel : IsRelPrime α β := by
    intro d hd1 hd2
    apply hicp.isRelPrime
    · rw [← hprod]
      exact hd1.trans (dvd_mul_right _ _)
    · have hsq : d ∣ (α - β) ^ 2 := (dvd_sub hd1 hd2).trans (dvd_pow_self _ (by decide))
      rw [hdiff] at hsq
      exact hsq.trans (dvd_neg.mpr dvd_rfl)
  let _ := IsBezout.toGCDDomain (Zsqrtd (-2))
  obtain ⟨w, u, hw⟩ :=
    exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr hrel) hprod
  let w' : Zsqrtd (-2) := w * (u : Zsqrtd (-2))
  have hα : α = w' ^ 3 := by
    rcases OEIS_A376562_H1.isUnit_eq_one_or_neg_one u with hu | hu
    · have : w' = w := by simp [w', hu]
      rw [this, ← hw, hu, mul_one]
    · have : w' ^ 3 = w ^ 3 * (u : Zsqrtd (-2)) := by
        dsimp [w']
        rw [hu]
        ring
      rw [this, hw]
  have him := congrArg Zsqrtd.im hα
  simp only [α, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at him
  have him' : (1 : ℤ) = w'.im * (3 * w'.re ^ 2 - 2 * w'.im ^ 2) := by linarith
  have hdvd : w'.im ∣ 1 := ⟨3 * w'.re ^ 2 - 2 * w'.im ^ 2, him'⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with him1 | himm1
  · have hre_sq : w'.re ^ 2 = 1 := by
      rw [him1] at him'
      linarith
    have hre_cases : w'.re = 1 ∨ w'.re = -1 := by
      have : (w'.re - 1) * (w'.re + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    have hre := congrArg Zsqrtd.re hα
    simp only [α, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul] at hre
    have hre' : (x : ℤ) = w'.re * (w'.re ^ 2 - 6 * w'.im ^ 2) := by linarith
    rw [him1, hre_sq] at hre'
    have hx5 : x = 5 := by
      rcases hre_cases with h | h <;> rw [h] at hre' <;> omega
    refine ⟨hx5, ?_⟩
    subst hx5
    have hy3 : y ^ 3 = 27 := by linarith
    by_contra hyne
    rcases lt_or_gt_of_ne hyne with hlt | hgt
    · have : y ≤ 2 := by omega
      have : y ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left this 3
      omega
    · have : 4 ≤ y := by omega
      have : 4 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left this 3
      omega
  · rw [himm1] at him'
    have h3 : 3 * w'.re ^ 2 = 1 := by linarith
    have : (1 : ℤ) % 3 = 1 := rfl
    have : (3 * w'.re ^ 2) % 3 = 0 := by omega
    omega
