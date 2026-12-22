import OMAReductions.R_Hall_weak_hall_conjecture_R3_H2_R1
import Mathlib

/-! A primitive negative square gap is the imaginary part of a Gaussian cube. -/

open Zsqrtd

private theorem gaussian_unit_pow_four (u : GaussianIntˣ) : (u : GaussianInt)^4 = 1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) (u : GaussianInt)).2 u.isUnit
  have h : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    simpa [Zsqrtd.norm_def, pow_two] using hn
  have hr : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := by
    constructor <;> by_contra! hh <;> nlinarith [sq_nonneg (u : GaussianInt).im]
  have hi : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := by
    constructor <;> by_contra! hh <;> nlinarith [sq_nonneg (u : GaussianInt).re]
  obtain ⟨hrl,hru⟩ := hr
  obtain ⟨hil,hiu⟩ := hi
  ext <;> simp only [pow_succ, pow_zero, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one, Zsqrtd.im_one]
  all_goals
    interval_cases hr' : (u : GaussianInt).re <;>
      interval_cases hi' : (u : GaussianInt).im <;>
      norm_num [hr', hi'] at *

private theorem odd_base {x y z : ℕ} (hxy : x.Coprime y)
    (he : y^2 + z^2 = x^3) : Odd x := by
  by_contra ho
  have hx2 : 2 ∣ x := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
  have hyodd : Odd y := Nat.coprime_two_left.mp (hxy.of_dvd_left hx2)
  obtain ⟨k,hk⟩ := hx2
  obtain ⟨l,hl⟩ := hyodd
  have hxres : x % 4 = 0 ∨ x % 4 = 2 := by omega
  have hyres : y % 4 = 1 ∨ y % 4 = 3 := by omega
  have hm := congrArg (fun k : ℕ => k % 4) he
  change (y^2+z^2)%4 = x^3%4 at hm
  rw [Nat.add_mod, Nat.pow_mod y 2 4, Nat.pow_mod z 2 4, Nat.pow_mod x 3 4] at hm
  have hzres : z % 4 < 4 := Nat.mod_lt _ (by decide)
  rcases hxres with hxres | hxres <;> rcases hyres with hyres | hyres <;>
    interval_cases hz' : z % 4 <;> norm_num [hxres, hyres, hz'] at hm

private theorem gaussian_cube {x y z : ℕ} (hxy : x.Coprime y)
    (he : y^2+z^2=x^3) : ∃ u : GaussianInt,
    (⟨(y : ℤ), (z : ℤ)⟩ : GaussianInt) = u^3 := by
  letI : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  let A : GaussianInt := ⟨y,z⟩
  let B : GaussianInt := ⟨y,-(z : ℤ)⟩
  have hprod : A * B = (x : GaussianInt)^3 := by
    ext <;> simp [A,B,pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul]
    · simp only [pow_succ, pow_zero, one_mul] at he
      exact_mod_cast he
    · ring
  have hsum : A+B = ((2*y : ℕ) : GaussianInt) := by
    ext <;> simp [A,B] <;> ring
  have hc : (x^3).Coprime (2*y) :=
    ((odd_base hxy he).coprime_two_right.mul_right hxy).pow_left 3
  have hcG : IsCoprime ((x^3 : ℕ) : GaussianInt) ((2*y : ℕ) : GaussianInt) := by
    simpa only [map_natCast] using (Nat.Coprime.isCoprime hc).map (Int.castRingHom GaussianInt)
  have hdvd1 : gcd A B ∣ ((x^3 : ℕ) : GaussianInt) := by
    rw [Nat.cast_pow, ← hprod]
    exact dvd_mul_of_dvd_left (gcd_dvd_left A B) B
  have hdvd2 : gcd A B ∣ ((2*y : ℕ) : GaussianInt) := by
    rw [← hsum]
    exact dvd_add (gcd_dvd_left A B) (gcd_dvd_right A B)
  have hg := hcG.isUnit_of_dvd' hdvd1 hdvd2
  obtain ⟨d,e,he'⟩ := exists_associated_pow_of_mul_eq_pow hg hprod
  have hfour := gaussian_unit_pow_four e
  refine ⟨d*(e : GaussianInt)^3, ?_⟩
  change A = _
  rw [← he', mul_pow, ← pow_mul]
  rw [show 3*3=4*2+1 by decide, pow_add, pow_mul, hfour]
  simp

theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R3_H2_R1.H1 := by
  intro x y z hxy hz he
  obtain ⟨u,hu⟩ := gaussian_cube hxy he
  let a := u.re
  let b := u.im
  have hnormPow : (u^3).norm = u.norm^3 := by
    exact map_pow Zsqrtd.normMonoidHom u 3
  have hxpow : (x : ℤ)^3 = (u.norm)^3 := by
    rw [← hnormPow]
    rw [← hu]
    simp only [Zsqrtd.norm_def]
    have he' : (y : ℤ)^2+(z : ℤ)^2=(x : ℤ)^3 := by exact_mod_cast he
    nlinarith only [he']
  have hx : (x : ℤ) = a^2+b^2 := by
    have h := (Odd.pow_injective (by decide : Odd 3)) hxpow
    simpa [a,b,Zsqrtd.norm_def,pow_two] using h
  have hzi := congrArg Zsqrtd.im hu
  have hzform : (z : ℤ) = b*(3*a^2-b^2) := by
    change _ = _ at hzi
    simp only [pow_succ,pow_zero,Zsqrtd.re_mul,Zsqrtd.im_mul, Zsqrtd.re_one,Zsqrtd.im_one] at hzi
    dsimp [a,b]
    nlinarith only [hzi]
  let t := 3*a^2-b^2
  have hzt : (z : ℤ) = b*t := hzform
  have hzp : 0 < (z : ℤ) := by exact_mod_cast hz
  have hb1 : 1 ≤ b^2 := by
    have hbn : b ≠ 0 := by intro h; simp [h] at hzt; omega
    have hb : b ≤ -1 ∨ 1 ≤ b := by omega
    rcases hb with hb | hb <;> nlinarith
  have htne : t ≠ 0 := by intro h; simp [h] at hzt; omega
  have hzsq : (z : ℤ)^2 = b^2*t^2 := by rw [hzt]; ring
  suffices h : 3*(x : ℤ)+1 ≤ 4*(z : ℤ)^2 by exact_mod_cast h
  have hrel : 3*(x:ℤ) = t+4*b^2 := by dsimp [t]; linarith
  by_cases ht : t < 0
  · have ht1 : 1 ≤ t^2 := by nlinarith
    have hge : b^2 ≤ b^2*t^2 := by
      simpa using mul_le_mul_of_nonneg_left ht1 (sq_nonneg b)
    linarith
  · have ht1 : 1 ≤ t := by omega
    have hnot : t ≠ 1 := by
      intro ht'
      have hbmod : b^2+1 = 3*a^2 := by dsimp [t] at ht'; linarith
      have hm := congrArg (fun k : ℤ => k%3) hbmod
      change (b^2+1)%3 = (3*a^2)%3 at hm
      rw [Int.add_emod, pow_two, Int.mul_emod b b 3, Int.mul_emod_right] at hm
      have h0 : 0 ≤ b%3 := Int.emod_nonneg _ (by decide)
      have h3 : b%3 < 3 := Int.emod_lt_of_pos _ (by decide)
      interval_cases hb' : b%3 <;> norm_num [hb'] at hm
    have ht2 : 2 ≤ t := by omega
    have hstep : t+1 ≤ 4*(t^2-1) := by nlinarith
    have hmul : 4*(t^2-1) ≤ b^2*(4*(t^2-1)) := by
      simpa using mul_le_mul_of_nonneg_right hb1 (by nlinarith : 0 ≤ 4*(t^2-1))
    nlinarith only [hrel,hzsq,hstep,hmul]
