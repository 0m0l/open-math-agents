import OMAReductions.R_oeis_a397789_R1

/-!
For consecutive odd primes with a gap of at most ten, no prime cube lies in the
window above the square of their midpoint. Gaps six, eight and ten are handled without
a bound on the primes. At a half-gap of at least six the two remaining cases
restrict the positive displacement from the midpoint square by parity and by its
residue modulo three or nine.

The offset nineteen classification is a special case of J. H. E. Cohn,
The diophantine equation x² + 19 = yⁿ (1992), https://doi.org/10.4064/aa-61-2-193-197.
Here a discriminant -19 binary quadratic form descent and an explicit comparison
of cube coordinates give the required prime-cube case.
-/

/-
Copyright (c) 2026 Barinder S. Banwait. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Barinder S. Banwait
Adapted from RamanujanNagell/Helpers.lean, commit a09a05ba7cfc3b671a91bc1de8fb8576e442055d.
https://github.com/BarinderBanwait/ramanujan_nagell
-/
namespace PrimeCubeSeven
open QuadraticAlgebra





lemma norm_eq (x y : ℤ) : QuadraticAlgebra.norm (⟨x, y⟩ : (QuadraticAlgebra ℤ (-2) 1)) = x ^ 2 + x * y + 2 * y ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

/-- The completing-the-square identity. -/
lemma four_norm_eq (z : (QuadraticAlgebra ℤ (-2) 1)) :
    4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 + 7 * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

lemma norm_nonneg (z : (QuadraticAlgebra ℤ (-2) 1)) : 0 ≤ QuadraticAlgebra.norm z := by
  nlinarith [four_norm_eq z, sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

lemma norm_eq_zero_iff (z : (QuadraticAlgebra ℤ (-2) 1)) : QuadraticAlgebra.norm z = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ QuadraticAlgebra.norm_zero⟩
  have h4 := four_norm_eq z
  rw [h] at h4
  have hv : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
  have hu : z.re = 0 := by nlinarith [h4, hv, sq_nonneg z.re]
  exact QuadraticAlgebra.ext hu hv

lemma norm_pos {z : (QuadraticAlgebra ℤ (-2) 1)} (hz : z ≠ 0) : 0 < QuadraticAlgebra.norm z :=
  (norm_nonneg z).lt_of_ne' (mt (norm_eq_zero_iff z).mp hz)

/-! ## Units are ±1 -/

lemma units_pm_one (u : (QuadraticAlgebra ℤ (-2) 1)ˣ) : u = 1 ∨ u = -1 := by
  have hunit : IsUnit (QuadraticAlgebra.norm (u : (QuadraticAlgebra ℤ (-2) 1))) :=
    QuadraticAlgebra.isUnit_iff_norm_isUnit.mp u.isUnit
  rcases Int.isUnit_iff.mp hunit with hn | hn
  · set x := (u : (QuadraticAlgebra ℤ (-2) 1)).re
    set y := (u : (QuadraticAlgebra ℤ (-2) 1)).im
    have hcoord : (u : (QuadraticAlgebra ℤ (-2) 1)) = ⟨x, y⟩ := by apply QuadraticAlgebra.ext <;> rfl
    have hn' : x ^ 2 + x * y + 2 * y ^ 2 = 1 := by
      rw [← norm_eq, ← hcoord]; exact hn
    have h_csq : (2 * x + y) ^ 2 + 7 * y ^ 2 = 4 := by linarith
    have hy : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg (2 * x + y)]
    have hx2 : x ^ 2 = 1 := by nlinarith
    have hx : x = 1 ∨ x = -1 := by
      have hfact : (x - 1) * (x + 1) = 0 := by linarith [hx2]
      rcases mul_eq_zero.mp hfact with h | h <;> omega
    rcases hx with hx1 | hx1
    · exact Or.inl (Units.ext (by rw [hcoord, hx1, hy]; rfl))
    · exact Or.inr (Units.ext (by rw [hcoord, hx1, hy]; rfl))
  · exfalso
    have := norm_nonneg (u : (QuadraticAlgebra ℤ (-2) 1))
    omega

private lemma b_mul_star_eq_norm (b : (QuadraticAlgebra ℤ (-2) 1)) :
    b * star b = ((QuadraticAlgebra.norm b : ℤ) : (QuadraticAlgebra ℤ (-2) 1)) := by
  apply QuadraticAlgebra.ext
  · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.norm_def, Int.cast_id]
    ring
  · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
      QuadraticAlgebra.im_intCast]
    ring

private lemma N_mul_rem_eq (a b q : (QuadraticAlgebra ℤ (-2) 1)) :
    ((QuadraticAlgebra.norm b : ℤ) : (QuadraticAlgebra ℤ (-2) 1)) * (a - b * q) =
      b * (a * star b - ((QuadraticAlgebra.norm b : ℤ) : (QuadraticAlgebra ℤ (-2) 1)) * q) := by
  have hbs := b_mul_star_eq_norm b
  calc ((QuadraticAlgebra.norm b : ℤ) : (QuadraticAlgebra ℤ (-2) 1)) * (a - b * q)
      = (b * star b) * (a - b * q) := by rw [← hbs]
    _ = b * (a * star b - (b * star b) * q) := by ring
    _ = b * (a * star b - ((QuadraticAlgebra.norm b : ℤ) : (QuadraticAlgebra ℤ (-2) 1)) * q) := by rw [hbs]

private lemma N_mul_norm_rem_eq (a b q : (QuadraticAlgebra ℤ (-2) 1)) (hb : b ≠ 0) :
    QuadraticAlgebra.norm b * QuadraticAlgebra.norm (a - b * q) =
      QuadraticAlgebra.norm (a * star b - ((QuadraticAlgebra.norm b : ℤ) : (QuadraticAlgebra ℤ (-2) 1)) * q) := by
  have hN_pos : 0 < QuadraticAlgebra.norm b := norm_pos hb
  have hN_ne : QuadraticAlgebra.norm b ≠ 0 := hN_pos.ne'
  have h_key := N_mul_rem_eq a b q
  have h_norm : QuadraticAlgebra.norm
      (((QuadraticAlgebra.norm b : ℤ) : (QuadraticAlgebra ℤ (-2) 1)) * (a - b * q)) =
      QuadraticAlgebra.norm
      (b * (a * star b - ((QuadraticAlgebra.norm b : ℤ) : (QuadraticAlgebra ℤ (-2) 1)) * q)) := by
    rw [h_key]
  rw [map_mul, map_mul, QuadraticAlgebra.norm_intCast] at h_norm
  have h_sq : (QuadraticAlgebra.norm b) ^ 2 =
              QuadraticAlgebra.norm b * QuadraticAlgebra.norm b := sq _
  have : QuadraticAlgebra.norm b *
         (QuadraticAlgebra.norm b * QuadraticAlgebra.norm (a - b * q)) =
         QuadraticAlgebra.norm b *
         QuadraticAlgebra.norm (a * star b - ((QuadraticAlgebra.norm b : ℤ) : (QuadraticAlgebra ℤ (-2) 1)) * q) := by
    rw [← mul_assoc, ← h_sq]
    exact h_norm
  exact mul_left_cancel₀ hN_ne this

private theorem arithmetic_structure : IsDomain (QuadraticAlgebra ℤ (-2) 1) ∧ IsPrincipalIdealRing (QuadraticAlgebra ℤ (-2) 1) := by
  let quot (a b : (QuadraticAlgebra ℤ (-2) 1)) : (QuadraticAlgebra ℤ (-2) 1) :=
    let N : ℤ := QuadraticAlgebra.norm b
    if N = 0 then 0
    else
      let s : (QuadraticAlgebra ℤ (-2) 1) := a * star b
      let n : ℤ := round ((s.im : ℚ) / N)
      let m : ℤ := round ((2 * (s.re : ℚ) + s.im - N * n) / (2 * N))
      ⟨m, n⟩

  let rem (a b : (QuadraticAlgebra ℤ (-2) 1)) : (QuadraticAlgebra ℤ (-2) 1) := a - b * quot a b

  have quot_zero (a : (QuadraticAlgebra ℤ (-2) 1)) : quot a 0 = 0 := by unfold quot; simp

  have quot_mul_add_rem_eq (a b : (QuadraticAlgebra ℤ (-2) 1)) : b * quot a b + rem a b = a := by
    unfold rem; ring

  have sixteen_norm_rem_le (a b : (QuadraticAlgebra ℤ (-2) 1)) (hb : b ≠ 0) :
      16 * QuadraticAlgebra.norm (rem a b) ≤ 11 * QuadraticAlgebra.norm b := by
    set N := QuadraticAlgebra.norm b with hN_def
    have hN_pos : 0 < N := norm_pos hb
    have hN_ne : N ≠ 0 := hN_pos.ne'
    set s : (QuadraticAlgebra ℤ (-2) 1) := a * star b with hs_def
    set n : ℤ := round ((s.im : ℚ) / N) with hn_def
    set m : ℤ := round ((2 * (s.re : ℚ) + s.im - N * n) / (2 * N)) with hm_def
    have hquot : quot a b = (⟨m, n⟩ : (QuadraticAlgebra ℤ (-2) 1)) := by
      change (if QuadraticAlgebra.norm b = 0 then (0 : (QuadraticAlgebra ℤ (-2) 1)) else _) = _
      rw [if_neg hN_ne]
    set u : ℤ := s.re - N * m with hu_def
    set v : ℤ := s.im - N * n with hv_def
    have hNq_pos : (0 : ℚ) < N := by exact_mod_cast hN_pos
    have hNq : (N : ℚ) ≠ 0 := hNq_pos.ne'
    have h2Nq_pos : (0 : ℚ) < 2 * N := by linarith
    have hv_bd : (2 * v) ^ 2 ≤ N ^ 2 := by
      have habs : |(s.im : ℚ) / N - n| ≤ 1 / 2 := abs_sub_round _
      have heq : ((s.im : ℚ) / N - n) * (2 * N) = ((2 * v : ℤ) : ℚ) := by
        push_cast [hv_def]; field_simp
      have h_abs_2v : |((2 * v : ℤ) : ℚ)| ≤ N := by
        rw [← heq, abs_mul, abs_of_pos h2Nq_pos]
        have := mul_le_mul_of_nonneg_right habs h2Nq_pos.le
        linarith
      have h_sq : ((2 * v : ℤ) : ℚ) ^ 2 ≤ (N : ℚ) ^ 2 := by
        have hsa : ((2 * v : ℤ) : ℚ) ^ 2 = |((2 * v : ℤ) : ℚ)| ^ 2 := (sq_abs _).symm
        rw [hsa]
        exact sq_le_sq' (by linarith [abs_nonneg ((2 * v : ℤ) : ℚ)]) h_abs_2v
      exact_mod_cast h_sq
    have huv_bd : (2 * u + v) ^ 2 ≤ N ^ 2 := by
      have habs : |(2 * (s.re : ℚ) + s.im - N * n) / (2 * N) - m| ≤ 1 / 2 := abs_sub_round _
      have heq : ((2 * (s.re : ℚ) + s.im - N * n) / (2 * N) - m) * (2 * N) =
                 ((2 * u + v : ℤ) : ℚ) := by
        push_cast [hu_def, hv_def]; field_simp; ring
      have h_abs : |((2 * u + v : ℤ) : ℚ)| ≤ N := by
        rw [← heq, abs_mul, abs_of_pos h2Nq_pos]
        have := mul_le_mul_of_nonneg_right habs h2Nq_pos.le
        linarith
      have h_sq : ((2 * u + v : ℤ) : ℚ) ^ 2 ≤ (N : ℚ) ^ 2 := by
        have hsa : ((2 * u + v : ℤ) : ℚ) ^ 2 = |((2 * u + v : ℤ) : ℚ)| ^ 2 := (sq_abs _).symm
        rw [hsa]
        exact sq_le_sq' (by linarith [abs_nonneg ((2 * u + v : ℤ) : ℚ)]) h_abs
      exact_mod_cast h_sq
    have h_chain : N * QuadraticAlgebra.norm (rem a b) = u ^ 2 + u * v + 2 * v ^ 2 := by
      unfold rem
      rw [hquot]
      have h := N_mul_norm_rem_eq a b (⟨m, n⟩ : (QuadraticAlgebra ℤ (-2) 1)) hb
      rw [h]
      have hre : (a * star b - ((N : ℤ) : (QuadraticAlgebra ℤ (-2) 1)) * (⟨m, n⟩ : (QuadraticAlgebra ℤ (-2) 1))).re = u := by
        change s.re - (((N : ℤ) : (QuadraticAlgebra ℤ (-2) 1)) * (⟨m, n⟩ : (QuadraticAlgebra ℤ (-2) 1))).re = u
        push_cast [hu_def]
        change s.re - (N * m + (-2) * 0 * n) = s.re - N * m
        ring
      have him : (a * star b - ((N : ℤ) : (QuadraticAlgebra ℤ (-2) 1)) * (⟨m, n⟩ : (QuadraticAlgebra ℤ (-2) 1))).im = v := by
        change s.im - (((N : ℤ) : (QuadraticAlgebra ℤ (-2) 1)) * (⟨m, n⟩ : (QuadraticAlgebra ℤ (-2) 1))).im = v
        push_cast [hv_def]
        change s.im - (N * n + 0 * m + 1 * 0 * n) = s.im - N * n
        ring
      rw [QuadraticAlgebra.norm_def, hre, him]; ring
    have h_alg : 16 * (u ^ 2 + u * v + 2 * v ^ 2) = 4 * (2 * u + v) ^ 2 + 7 * (2 * v) ^ 2 := by
      ring
    have h_bd : 16 * (u ^ 2 + u * v + 2 * v ^ 2) ≤ 11 * N ^ 2 := by
      rw [h_alg]; nlinarith [hv_bd, huv_bd]
    have hN_sq : N ^ 2 = N * N := sq N
    nlinarith [h_chain, h_bd, hN_pos]

  let normMeasure (a : (QuadraticAlgebra ℤ (-2) 1)) : ℕ := Int.natAbs (QuadraticAlgebra.norm a)

  have natAbs_norm_rem_lt (a : (QuadraticAlgebra ℤ (-2) 1)) {b : (QuadraticAlgebra ℤ (-2) 1)} (hb : b ≠ 0) :
      normMeasure (rem a b) < normMeasure b := by
    unfold normMeasure
    have hN_pos : 0 < QuadraticAlgebra.norm b := norm_pos hb
    have hr_nn : 0 ≤ QuadraticAlgebra.norm (rem a b) := norm_nonneg _
    have h_bd := sixteen_norm_rem_le a b hb
    have hr_lt : QuadraticAlgebra.norm (rem a b) < QuadraticAlgebra.norm b := by linarith
    zify
    rw [abs_of_nonneg hr_nn, abs_of_nonneg hN_pos.le]
    exact hr_lt

  have norm_mul_left_not_lt (a : (QuadraticAlgebra ℤ (-2) 1)) {b : (QuadraticAlgebra ℤ (-2) 1)} (hb : b ≠ 0) :
      ¬ normMeasure (a * b) < normMeasure a := by
    unfold normMeasure
    have hN_pos : 0 < QuadraticAlgebra.norm b := norm_pos hb
    have ha_nn : 0 ≤ QuadraticAlgebra.norm a := norm_nonneg a
    have hab : QuadraticAlgebra.norm (a * b) =
               QuadraticAlgebra.norm a * QuadraticAlgebra.norm b := map_mul _ _ _
    have hab_nn : 0 ≤ QuadraticAlgebra.norm (a * b) := hab ▸ mul_nonneg ha_nn hN_pos.le
    intro h
    zify at h
    rw [abs_of_nonneg hab_nn, abs_of_nonneg ha_nn, hab] at h
    nlinarith [ha_nn, hN_pos]
  let : EuclideanDomain (QuadraticAlgebra ℤ (-2) 1) := {
    quotient := quot
    quotient_zero := quot_zero
    remainder := rem
    quotient_mul_add_remainder_eq := quot_mul_add_rem_eq
    r := fun a b => normMeasure a < normMeasure b
    r_wellFounded := (measure normMeasure).wf
    remainder_lt := natAbs_norm_rem_lt
    mul_left_not_lt := norm_mul_left_not_lt }
  exact ⟨inferInstance, EuclideanDomain.to_principal_ideal_domain⟩
end PrimeCubeSeven

namespace PrimeCubeSeven
open QuadraticAlgebra

private lemma cube_im_ne_two (d : (QuadraticAlgebra ℤ (-2) 1)) : (d ^ 3).im ≠ 2 := by
  rcases d with ⟨a, b⟩
  have e : ((⟨a,b⟩ : (QuadraticAlgebra ℤ (-2) 1)) ^ 3).im = b * (3*a^2 + 3*a*b - b^2) := by
    simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_mul]
    ring
  rw [e]
  intro h
  have hd : b ∣ (2 : ℤ) := ⟨_, h.symm⟩
  have hb := Int.natAbs_le_iff_sq_le.mp (Int.natAbs_le_of_dvd_ne_zero hd (by decide))
  have blo : -2 ≤ b := by nlinarith
  have bhi : b ≤ 2 := by nlinarith
  interval_cases b <;> norm_num at h
  all_goals try omega
  all_goals
    have alo : -4 ≤ a := by nlinarith
    have ahi : a ≤ 4 := by nlinarith
    interval_cases a <;> norm_num at h

private lemma cube_seven_coprime (m q : ℕ) (hc : q.Coprime 28)
    (he : m^2 + 7 = q^3) : False := by
  let : IsDomain (QuadraticAlgebra ℤ (-2) 1) := arithmetic_structure.1
  let : IsPrincipalIdealRing (QuadraticAlgebra ℤ (-2) 1) := arithmetic_structure.2
  let s7 : (QuadraticAlgebra ℤ (-2) 1) := ⟨-1,2⟩
  have s7_sq : s7 ^ 2 = -7 := by decide
  let a : (QuadraticAlgebra ℤ (-2) 1) := (m : (QuadraticAlgebra ℤ (-2) 1)) + s7
  let b : (QuadraticAlgebra ℤ (-2) 1) := (m : (QuadraticAlgebra ℤ (-2) 1)) - s7
  have hprod : a*b = (q : (QuadraticAlgebra ℤ (-2) 1))^3 := by
    have hh : (m : (QuadraticAlgebra ℤ (-2) 1))^2 + 7 = (q : (QuadraticAlgebra ℤ (-2) 1))^3 := by exact_mod_cast he
    dsimp only [a,b]
    linear_combination hh - s7_sq
  have hdiff : -((a-b)^2) = (28 : (QuadraticAlgebra ℤ (-2) 1)) := by
    dsimp only [a,b]
    linear_combination -4*s7_sq
  have hco : IsCoprime ((q : (QuadraticAlgebra ℤ (-2) 1))^3) (28 : (QuadraticAlgebra ℤ (-2) 1)) := by
    have h := (hc.pow_left 3).isCoprime.map (Int.castRingHom (QuadraticAlgebra ℤ (-2) 1))
    simpa using h
  have hab : IsCoprime a b := by
    apply IsRelPrime.isCoprime
    intro d ha hb
    apply hco.isUnit_of_dvd'
    · rw [← hprod]
      exact dvd_mul_of_dvd_left ha b
    · rw [← hdiff]
      exact dvd_neg.mpr (dvd_pow (dvd_sub ha hb) (by decide : 2 ≠ 0))
  obtain ⟨d,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hab hprod
  rcases units_pm_one u with rfl | rfl
  · have h : d^3 = a := by simpa using hu
    exact cube_im_ne_two d (by rw [h]; simp [a,s7])
  · have h : (-d)^3 = a := by
      calc (-d)^3 = -(d^3) := by ring
           _ = a := by simpa using hu
    exact cube_im_ne_two (-d) (by rw [h]; simp [a,s7])

theorem even_square_add_seven_ne_prime_cube (m q : ℕ) (hm : m % 2 = 0)
    (hq : q.Prime) : m^2 + 7 ≠ q^3 := by
  intro h
  by_cases h₂ : q = 2
  · subst q
    have : m ≤ 1 := by nlinarith
    interval_cases m <;> norm_num at *
  by_cases h₇ : q = 7
  · subst q
    have lo : 18 < m := by nlinarith
    have hi : m < 19 := by nlinarith
    omega
  apply cube_seven_coprime m q _ h
  apply hq.coprime_iff_not_dvd.mpr
  intro hd
  have bound := Nat.le_of_dvd (by decide : 0 < 28) hd
  interval_cases q <;> norm_num at *

end PrimeCubeSeven



namespace PrimeGapSix

private theorem cube_mod_three (q : ℕ) : q ^ 3 % 3 = q % 3 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt q (by decide : 0 < 3)
  interval_cases q % 3 <;> decide

private theorem sq_mod_three {m : ℕ} (hm : m % 3 ≠ 0) : m ^ 2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt m (by decide : 0 < 3)
  interval_cases m % 3 <;> first | contradiction | decide

private theorem offset_one {m q : ℕ} (hm : m % 3 ≠ 0) (hq : 2 ≤ q) :
    q ^ 3 ≠ m ^ 2 + 1 := by
  intro h
  have hc := congrArg (fun t : ℕ => t % 3) h
  change q ^ 3 % 3 = (m ^ 2 + 1) % 3 at hc
  rw [cube_mod_three, Nat.add_mod, sq_mod_three hm] at hc
  have ht : q = (q - 1) + 1 := by omega
  let t := q - 1
  have hqt : q = t + 1 := ht
  have ht3 : ¬ 3 ∣ t := by dsimp [t]; omega
  have hf : q ^ 2 + q + 1 = 3 + t * (t + 3) := by rw [hqt]; ring
  have hcop : (q ^ 2 + q + 1).Coprime t := by
    rw [hf, Nat.add_coprime_iff_left (dvd_mul_right t (t+3))]
    exact Nat.prime_three.coprime_iff_not_dvd.mpr ht3
  have hmul : (q ^ 2 + q + 1) * t = m ^ 2 := by rw [hqt] at h ⊢; nlinarith
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (a := q ^ 2 + q + 1) (b := t)
    (Nat.isUnit_iff.mpr (show Nat.gcd (q ^ 2 + q + 1) t = 1 from hcop)) hmul
  have lower : q < s := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  have := Nat.pow_le_pow_left (show q + 1 ≤ s by omega) 2
  nlinarith

theorem mod_four_ne_three_of_dvd_sq_add_one {f k : ℕ} (hdvd : f ∣ k^2+1) : f%4 ≠ 3 := by
  intro hf
  have hs := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime
    (n := k^2+1) (x := k) (y := 1) (by simp) (by simp)
  obtain ⟨x,y,hxy⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (ZMod.isSquare_neg_one_of_dvd hdvd hs)
  have e := congrArg (fun t : ℕ => t % 4) hxy
  change f%4 = (x^2+y^2)%4 at e
  rw [hf, Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y] at e
  have hx := Nat.mod_lt x (by decide : 0 < 4)
  have hy := Nat.mod_lt y (by decide : 0 < 4)
  interval_cases x%4 <;> interval_cases y%4 <;> norm_num at e

private theorem offset_three {m q : ℕ} (hm : Even m) : q ^ 3 ≠ m ^ 2 + 3 := by
  intro h
  obtain ⟨k, rfl⟩ := hm
  have hc := congrArg (fun t : ℕ => t % 4) h
  change q ^ 3 % 4 = ((k+k)^2 + 3) % 4 at hc
  have hsq : (k+k)^2 = 4*k^2 := by ring
  rw [hsq, Nat.add_mod, Nat.mul_mod_right, Nat.pow_mod] at hc
  have hq4 : q % 4 = 3 := by
    have := Nat.mod_lt q (by decide : 0 < 4)
    interval_cases q % 4 <;> first | rfl | norm_num at hc
  let a := q / 4
  have eq : q = 4*a+3 := by dsimp [a]; omega
  let f := 16*a^2+20*a+7
  have hdvd : f ∣ k^2+1 := by
    refine ⟨a+1, ?_⟩
    rw [eq] at h
    dsimp [f]
    nlinarith only [h]
  exact mod_four_ne_three_of_dvd_sq_add_one hdvd (by dsimp [f]; omega)

private theorem offset_five {m q : ℕ} (hm : m % 3 ≠ 0) (hq : q.Prime) :
    q ^ 3 ≠ m ^ 2 + 5 := by
  intro h
  have hc := congrArg (fun t : ℕ => t % 3) h
  change q ^ 3 % 3 = (m ^ 2 + 5) % 3 at hc
  rw [cube_mod_three, Nat.add_mod, sq_mod_three hm] at hc
  have h3 : 3 ∣ q := by omega
  have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3
  have hsmall : m < 5 := by
    by_contra! hm5
    have := Nat.pow_le_pow_left hm5 2
    subst q
    omega
  subst q
  interval_cases m <;> norm_num at h

theorem only_seven {p q : ℕ} (hp : p.Prime) (hr : (p+6).Prime) (hq : q.Prime)
    (hpodd : p % 2 = 1) (h : (p+3)^2 < q^3 ∧ q^3 < (p+3)^2+9) :
    q^3 = (p+3)^2+7 := by
  have hm : (p+3)%3 ≠ 0 := by
    intro hh
    have hd : 3 ∣ p := by omega
    have ep := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    subst p
    exact (by decide : ¬ Nat.Prime 9) hr
  have he : Even (p+3) := ⟨(p+3)/2, by omega⟩
  have hqodd : Odd q := hq.eq_two_or_odd'.resolve_left (by
    rintro rfl
    have := hp.two_le
    nlinarith [h.1])
  have hodd := hqodd.pow (n := 3)
  have hev := he.pow_of_ne_zero (by decide : 2 ≠ 0)
  obtain ⟨t, ht⟩ := hodd
  obtain ⟨s, hs⟩ := hev
  have a := offset_one hm hq.two_le
  have b := offset_three (q := q) he
  have c := offset_five hm hq
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a397790.R1.H1.R1.lean (gap-four argument).
private theorem cube_mod_nine (q : ℕ) : q^3 % 9 ≠ 2 := by
  rw [Nat.pow_mod]
  have hh := Nat.mod_lt q (by decide : 0 < 9)
  interval_cases q % 9 <;> decide

theorem gap_four (a q : ℕ) (ha : a.Prime) (hb : (a+4).Prime) (hq : q.Prime)
    (adj : ∀ p : ℕ, p.Prime → p ≤ a ∨ a+4 ≤ p) :
    ¬ ((a+2)^2 < q^3 ∧ q^3 < (a+2)^2+4) := by
  intro ⟨hl,hr⟩
  have ha3 : 3 < a := by
    have ha2 := ha.two_le
    by_contra! ht
    interval_cases a
    · norm_num at hb
    · have := adj 5 (by decide); omega
  have nd₁ := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp
  have nd₂ := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hb).mp
  have h3 : 3 ∣ a+2 := by omega
  obtain ⟨v,hv⟩ := h3
  have h9 : (a+2)^2 % 9 = 0 := by
    rw [hv, mul_pow]; simp
  have ho := ha.eq_two_or_odd'
  have hqo := hq.eq_two_or_odd'
  obtain ⟨i,hi⟩ : Odd a := ho.resolve_left (by omega)
  obtain ⟨j,hj⟩ : Odd q := hqo.resolve_left (by rintro rfl; nlinarith)
  have he : q^3=(a+2)^2+2 := by
    have hp : Odd (q^3) := (show Odd q from ⟨j,hj⟩).pow
    have hm : Odd ((a+2)^2) := (show Odd (a+2) from ⟨i+1,by omega⟩).pow
    rcases hp with ⟨x,hx⟩; rcases hm with ⟨y,hy⟩; omega
  exact cube_mod_nine q (by rw [he, Nat.add_mod, h9])

/-- For a gap below eight, the only remaining candidate is the gap-six offset seven. -/
theorem small_gaps {p g q : ℕ} (hp : p.Prime) (hr : (p+2*g).Prime) (hq : q.Prime)
    (hpodd : p % 2 = 1) (hg : 0 < g) (hsmall : g < 4)
    (adj : ¬ ∃ s : ℕ, s.Prime ∧ p < s ∧ s < p+2*g)
    (hw : (p+g)^2 < q^3 ∧ q^3 < (p+g)^2+g^2) :
    g = 3 ∧ q^3 = (p+3)^2+7 := by
  have cases : g = 1 ∨ g = 2 ∨ g = 3 := by omega
  rcases cases with rfl | rfl | rfl
  · norm_num at hw
    omega
  · exfalso
    apply gap_four p q hp (by simpa using hr) hq
    · intro s hs
      by_contra! h
      exact adj ⟨s, hs, h.1, by omega⟩
    · simpa using hw
  · exact ⟨rfl, only_seven hp (by simpa using hr) hq hpodd (by simpa using hw)⟩

end PrimeGapSix

namespace PrimeGapEight

private lemma impossible_eight (m q : ℕ) (hm3 : m%3=0) (hm2 : m%2=1)
    (e : q^3=m^2+8) : False := by
  let k := m/3
  have m3 : m=3*k := by dsimp [k]; omega
  have red3 := congrArg (fun n : ℕ => n%3) e
  change q^3%3=(m^2+8)%3 at red3
  rw [Nat.pow_mod, Nat.add_mod, Nat.pow_mod m, hm3] at red3
  have q3 : q%3=2 := by
    have := Nat.mod_lt q (by decide : 0<3)
    interval_cases q%3 <;> norm_num at *
  have m8 : m^2%8=1 := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt m (by decide : 0<8)
    have odd8 : m%8%2=1 := (Nat.mod_mod_of_dvd m (by decide : 2∣8)).trans hm2
    interval_cases m%8 <;> first | decide | norm_num at odd8
  have red8 := congrArg (fun n : ℕ => n%8) e
  change q^3%8=(m^2+8)%8 at red8
  rw [Nat.pow_mod, Nat.add_mod, m8] at red8
  have q8 : q%8=1 := by
    have := Nat.mod_lt q (by decide : 0<8)
    interval_cases q%8 <;> norm_num at *
  let t := q/3
  have qt : q=3*t+2 := by dsimp [t]; omega
  let f := 3*t^2+6*t+4
  have prod : t*f=k^2 := by
    rw [qt,m3] at e
    dsimp [f]
    nlinarith only [e]
  have co2 : Nat.Coprime 2 t := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have cof : Nat.Coprime t f := by
    have hf : f=4+t*(3*t+6) := by dsimp [f]; ring
    rw [hf, Nat.coprime_add_iff_left (dvd_mul_right t (3*t+6))]
    exact (co2.pow_left 2).symm
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (a := t) (b := f)
    (show IsUnit (gcd t f) by exact Nat.isUnit_iff.mpr cof) prod
  have ts : t%8=5 := by omega
  rw [hv, Nat.pow_mod] at ts
  have := Nat.mod_lt v (by decide : 0<8)
  interval_cases v%8 <;> norm_num at ts

private lemma impossible_ten (m q : ℕ) (hm3 : m%3=0) (hm2 : m%2=1)
    (e : q^3=m^2+10) : False := by
  let k := m/3
  have m3 : m=3*k := by dsimp [k]; omega
  have red3 := congrArg (fun n : ℕ => n%3) e
  change q^3%3=(m^2+10)%3 at red3
  rw [Nat.pow_mod, Nat.add_mod, Nat.pow_mod m, hm3] at red3
  have q3 : q%3=1 := by
    have := Nat.mod_lt q (by decide : 0<3)
    interval_cases q%3 <;> norm_num at *
  have m4 : m^2%4=1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt m (by decide : 0<4)
    have odd4 : m%4%2=1 := (Nat.mod_mod_of_dvd m (by decide : 2∣4)).trans hm2
    interval_cases m%4 <;> first | decide | norm_num at odd4
  have red4 := congrArg (fun n : ℕ => n%4) e
  change q^3%4=(m^2+10)%4 at red4
  rw [Nat.pow_mod, Nat.add_mod, m4] at red4
  have q4 : q%4=3 := by
    have := Nat.mod_lt q (by decide : 0<4)
    interval_cases q%4 <;> norm_num at *
  let a := q/3
  have qa : q=3*a+1 := by dsimp [a]; omega
  apply PrimeGapSix.mod_four_ne_three_of_dvd_sq_add_one (f:=3*a^2+3*a+1) (k:=k)
  · use a
    rw [qa,m3] at e
    nlinarith only [e]
  · obtain ⟨w,hw⟩ : ∃ w, a=4*w+2 := ⟨a/4, by omega⟩
    rw [hw]
    ring_nf
    omega

theorem gap_eight (p q : ℕ) (hp : p.Prime) (hr : (p+8).Prime)
    (hq : q.Prime) (ho : p%2=1)
    (hs : ¬ ∃ s : ℕ, s.Prime ∧ p<s ∧ s<p+8) :
    ¬ ((p+4)^2<q^3 ∧ q^3<(p+4)^2+16) := by
  intro hw
  let m := p+4
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact hs ⟨5,by decide,by decide,by decide⟩
  have hr3 : p+8 ≠ 3 := by omega
  have hm3 : m%3=0 := by
    have h1 : ¬ 3∣p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    have h2 : ¬ 3∣p+8 := fun h => hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h).symm
    rw [Nat.dvd_iff_mod_eq_zero] at h1 h2
    rw [Nat.add_mod] at h2
    dsimp [m]
    rw [Nat.add_mod]
    have h := Nat.mod_lt p (by decide : 0<3)
    interval_cases p%3 <;> norm_num at *
  have hm2 : m%2=1 := by dsimp [m]; omega
  have ms : m^2%9=0 := by
    obtain ⟨k,hk⟩ : ∃ k, m=3*k := ⟨m/3, by omega⟩
    rw [hk, mul_pow]
    simp
  have qtwo : q≠2 := by rintro rfl; have := hp.two_le; nlinarith [hw.1]
  have qodd := hq.eq_two_or_odd'.resolve_left qtwo
  have hodd := qodd.pow (n:=3)
  have mOdd : Odd m := ⟨m/2, by omega⟩
  have m2odd := mOdd.pow (n:=2)
  have q3 : q^3%9=0 ∨ q^3%9=1 ∨ q^3%9=8 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt q (by decide : 0<9)
    interval_cases q%9 <;> decide
  have ww : m^2 < q^3 ∧ q^3 < m^2+16 := hw
  obtain ⟨u,hu⟩ := hodd
  obtain ⟨v,hv⟩ := m2odd
  have e : q^3=m^2+8 ∨ q^3=m^2+10 := by omega
  exact e.elim (impossible_eight m q hm3 hm2) (impossible_ten m q hm3 hm2)

end PrimeGapEight


namespace PrimeGapTen

-- The Gaussian unit exponent computation also appears in the accepted
-- proof of oeis-a397790.R1.H2: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a397790.R1.H2.lean
lemma unitFourth (e : GaussianInt) (he : IsUnit e) : e ^ 4 = 1 := by
  obtain ⟨x, y⟩ := e
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mpr he
  change x * x - (-1) * y * y = 1 at hn
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> by_contra! hc <;> nlinarith [sq_nonneg y, sq_nonneg (x + 1), sq_nonneg (x - 1)]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> by_contra! hc <;> nlinarith [sq_nonneg x, sq_nonneg (y + 1), sq_nonneg (y - 1)]
  obtain ⟨xl, xh⟩ := hx
  obtain ⟨yl, yh⟩ := hy
  interval_cases x <;> interval_cases y <;> norm_num at hn <;> decide



theorem odd_cube_not_sq_add_one (m q : ℕ) (hq : q.Prime) (ho : q%2=1) :
    m^2+1 ≠ q^3 := by
  intro h
  let z : GaussianInt := ⟨m,1⟩
  have hn : z.norm = (q : ℤ)^3 := by
    have eq : (m : ℤ)^2+1 = (q : ℤ)^3 := by exact_mod_cast h
    change (m : ℤ)*(m : ℤ)-(-1)*1*1=(q:ℤ)^3
    nlinarith only [eq]
  have prod : z * star z = (q : GaussianInt)^3 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn]
    push_cast
    rfl
  have cop : IsCoprime z (star z) := by
    apply IsRelPrime.isCoprime
    intro d hd hc
    have diff : (z-star z)*(Zsqrtd.sqrtd : GaussianInt) = -2 := by
      ext <;> simp [z, sub_eq_add_neg]
    have d2 : d ∣ (2 : GaussianInt) := by
      apply dvd_neg.mp
      rw [←diff]
      exact dvd_mul_of_dvd_left (dvd_sub hd hc) _
    have co : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have cop2 : IsCoprime (2 : GaussianInt) (q : GaussianInt) := by
      simpa using co.cast (R := GaussianInt)
    apply (cop2.pow_right (n := 3)).isUnit_of_dvd' d2
    rw [←prod]
    exact dvd_mul_of_dvd_left hd _
  obtain ⟨w,e,he⟩ := exists_associated_pow_of_mul_eq_pow' cop prod
  have hu := unitFourth (e : GaussianInt) e.isUnit
  let c := w * (e : GaussianInt)^3
  have cube : c^3=z := calc
    _ = w^3*((e : GaussianInt)^4)^2*e := by dsimp [c]; ring
    _ = z := by simpa [hu] using he
  have ci := congrArg Zsqrtd.im cube
  have cr := congrArg Zsqrtd.re cube
  have ci' : c.im*(3*c.re^2-c.im^2)=1 := by
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.im_mul, Zsqrtd.re_mul] at ci
    change _ = (1 : ℤ) at ci
    linear_combination ci
  have dvd : c.im ∣ (1 : ℤ) := ⟨_,ci'.symm⟩
  have hcabs := Int.natAbs_le_of_dvd_ne_zero dvd (by decide)
  have hy : c.im = 1 ∨ c.im = -1 := by
    have := Int.natAbs_le_iff_sq_le.mp hcabs
    have nzero : c.im ≠ 0 := by intro e; rw [e] at ci'; norm_num at ci'
    omega
  rcases hy with hy|hy
  · rw [hy] at ci'
    omega
  · have hz : c.re=0 := by rw [hy] at ci'; nlinarith
    simp only [pow_succ, pow_zero, one_mul, Zsqrtd.im_mul, Zsqrtd.re_mul] at cr
    change _ = (m : ℤ) at cr
    rw [hz, hy] at cr
    norm_num at cr
    have two := hq.two_le
    nlinarith [Nat.pow_le_pow_left two 3]

theorem offset_seventeen {m q : ℕ} (hm : m%2=0) (he : q^3=m^2+17) : False := by
  have em : m=2*(m/2) := by omega
  have hmod : m^2%4=0 := by
    have h : m^2=4*(m/2)^2 := by
      conv_lhs => rw [em, mul_pow]
      norm_num
    rw [h]; omega
  have eq := congrArg (fun t : ℕ => t%4) he
  change q^3%4=(m^2+17)%4 at eq
  rw [Nat.pow_mod, Nat.add_mod, hmod] at eq
  have hq : q%4=1 := by
    have := Nat.mod_lt q (by decide : 0<4)
    interval_cases q%4 <;> first | rfl | norm_num at eq
  let a := q/4
  have hqa : q=4*a+1 := by dsimp [a]; omega
  let f := q^2+q+1
  have fd : f ∣ m^2+16 := by
    refine ⟨4*a,?_⟩
    dsimp [f]
    rw [hqa] at he ⊢
    nlinarith only [he]
  have f4 : f%4=3 := by
    dsimp [f]
    have ee : q^2+q+1=16*a^2+12*a+3 := by rw [hqa]; ring
    rw [ee]; omega
  let j := (f+1)/4
  have hj : 4*j=f+1 := by dsimp [j]; omega
  have ee : (m^2+16)*j^2 = ((m*j)^2+1) + f*(f+2) := by
    have eqj := congrArg (fun x : ℕ => x^2) hj
    change (4*j)^2=(f+1)^2 at eqj
    nlinarith only [eqj]
  have hd := dvd_mul_of_dvd_left fd (j^2)
  rw [ee] at hd
  exact PrimeGapSix.mod_four_ne_three_of_dvd_sq_add_one
    ((Nat.dvd_add_iff_left (dvd_mul_right f (f+2))).mpr hd) f4

end PrimeGapTen

namespace PrimeGapTen

private theorem reduced_form_represents {A B C x y : ℤ} (hA : 0 < A)
    (hdisc : 4*A*C-B^2=19) :
    ∃ u v : ℤ, A*x^2+B*x*y+C*y^2=u^2+u*v+5*v^2 := by
  induction h : A.natAbs using Nat.strong_induction_on generalizing A B C x y with
  | h n ih =>
    let k := (B+A)/(2*A)
    let b := B-2*k*A
    let c := C-k*B+k^2*A
    have h2 : 0 < 2*A := by omega
    have rem_nonneg := Int.emod_nonneg (B+A) h2.ne'
    have rem_lt := Int.emod_lt_of_pos (B+A) h2
    have hrem := Int.emod_add_ediv_mul (B+A) (2*A)
    have hl : -A ≤ b := by dsimp [b,k]; nlinarith only [rem_nonneg,hrem]
    have hu : b < A := by dsimp [b,k]; nlinarith only [rem_lt,hrem]
    have dis : 4*A*c-b^2=19 := by dsimp [b,c]; linear_combination hdisc
    have pos : 0 < c := by
      by_contra! hc
      have := mul_nonpos_of_nonneg_of_nonpos hA.le hc
      nlinarith [sq_nonneg b]
    let X := x+k*y
    have same : A*x^2+B*x*y+C*y^2 = A*X^2+b*X*y+c*y^2 := by
      dsimp [X,b,c]; ring
    by_cases small : A≤2
    · have one : A=1 := by
        by_contra h1
        have htwo : A=2 := by omega
        subst A
        interval_cases b <;> norm_num at dis <;> omega
      subst A
      have ben : b=-1 := by
        interval_cases b <;> norm_num at dis <;> omega
      have c5 : c=5 := by rw [ben] at dis; omega
      refine ⟨X,-y,?_⟩
      rw [same, ben,c5]; ring
    · have bb : b^2 ≤ A^2 := by
        nlinarith [mul_nonneg (by omega : 0 ≤ A-b) (by omega : 0 ≤ A+b)]
      have c_lt : c<A := by
        by_contra! hc
        have hb : 3≤A := by omega
        have h9 := mul_nonneg (show 0≤A-3 by omega) (show 0≤A+3 by omega)
        have hh := mul_nonneg hA.le (show 0≤c-A by omega)
        nlinarith only [h9,hh,bb,dis]
      have hn : c.natAbs<n := by omega
      obtain ⟨u,v,e⟩ := ih c.natAbs hn (A := c) (B := b) (C := A)
        (x := y) (y := X) pos (by linear_combination dis) rfl
      refine ⟨u,v,same.trans ?_⟩
      linear_combination e

/-- The prime in an integral solution of the Mordell equation for −19 is
represented by the principal form of discriminant −19. -/
theorem norm19_representation (m q : ℕ) (hq : q.Prime) (ho : q%2=1)
    (hm : m%2=0) (he : m^2+19=q^3) :
    ∃ u v : ℤ, (q : ℤ)=u^2+u*v+5*v^2 := by
  let Q : ℤ := q
  let M : ℤ := m
  let B := M+Q
  have Qpos : 0<Q := by dsimp [Q]; exact_mod_cast hq.pos
  have hEq : M^2+19=Q^3 := by dsimp [M,Q]; exact_mod_cast he
  have Bodd : Odd B := by
    have o1 : Odd (q : ℤ) := by exact_mod_cast (show Odd q from ⟨q/2,by omega⟩)
    have e1 : Even (m : ℤ) := by exact_mod_cast (show Even m from ⟨m/2,by omega⟩)
    exact e1.add_odd o1
  have d4 : (4 : ℤ) ∣ B^2+19 := by
    obtain ⟨j,hj⟩ := Bodd
    refine ⟨j^2+j+5,?_⟩
    rw [hj]; ring
  have dQ : Q ∣ B^2+19 := by
    refine ⟨Q^2+2*M+Q,?_⟩
    dsimp [B]
    linear_combination hEq
  have cQ : IsCoprime (4 : ℤ) Q := by
    have hc : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have h4 := (hc.pow_left 2).isCoprime
    simpa [Q] using h4
  obtain ⟨C,hC⟩ := cQ.mul_dvd d4 dQ
  have disc : 4*Q*C-B^2=19 := by linarith only [hC]
  simpa [Q] using reduced_form_represents (A := Q) (B := B) (C := C)
    (x := 1) (y := 0) Qpos disc

end PrimeGapTen

namespace PrimeGapTen

private lemma no_small_multiple {n a : ℤ} (hn : 0 < n) (hd : n ∣ a)
    (h : 19*a^2 ≤ 4*n^2) : a=0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  apply Int.natAbs_lt_iff_sq_lt.mpr
  nlinarith [sq_pos_of_pos hn]

private lemma bounded_coefficients (u v : ℤ) (hbig : 11 ≤ u^2+u*v+5*v^2)
    (y : v*(3*u^2+3*u*v-4*v^2)=2 ∨ v*(3*u^2+3*u*v-4*v^2)= -2) : False := by
  have vdiv2 : v∣(2:ℤ) := by
    have vv := dvd_mul_right v (3*u^2+3*u*v-4*v^2)
    rcases y with h|h <;> simpa [h] using vv
  have bound := Int.natAbs_le_iff_sq_le.mp (Int.natAbs_le_of_dvd_ne_zero vdiv2 (by decide))
  have vlo : -2 ≤ v := by nlinarith
  have vhi : v ≤ 2 := by nlinarith
  interval_cases v <;> rcases y with y|y <;> norm_num at y
  all_goals
    have ulo : -6 ≤ u := by nlinarith
    have uhi : u ≤ 6 := by nlinarith
    interval_cases u <;> try norm_num at y
    all_goals norm_num at hbig

private lemma cube_coordinates (Q M u v : ℤ) (hQ : Prime Q) (hbig : 11≤Q)
    (h76 : ¬ Q ∣ 76) (he : M^2+19=Q^3)
    (hnorm : Q=u^2+u*v+5*v^2) : False := by
  let Y := v*(3*u^2+3*u*v-4*v^2)
  let X := 2*u^3+3*u^2*v-27*u*v^2-14*v^3
  have norm : X^2+19*Y^2=4*Q^3 := by
    rw [hnorm]
    dsimp [X,Y]
    ring
  have imag : 4*Y = 12*Q*v-76*v^3 := by rw [hnorm]; dsimp [Y]; ring
  have nv : ¬ Q ∣ v := by
    intro hv
    have du2 : Q ∣ u^2 := by
      have eq : u^2=Q-v*(u+5*v) := by linarith only [hnorm]
      rw [eq]
      exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_left hv _)
    have du : Q ∣ u := hQ.dvd_of_dvd_pow du2
    obtain ⟨r,hr⟩ := du
    obtain ⟨s,hs⟩ := hv
    rw [hr,hs] at hnorm
    have h : Q*1 = Q*(Q*(r^2+r*s+5*s^2)) := by linear_combination hnorm
    exact hQ.not_isUnit (isUnit_of_dvd_one ⟨_,mul_left_cancel₀ hQ.ne_zero h⟩)
  have ny : ¬ Q ∣ Y := by
    intro hy
    have eq : 76*v^3=Q*(12*v)-4*Y := by linarith only [imag]
    have z : Q ∣ 76*v^3 := eq ▸ (dvd_sub (dvd_mul_right Q (12*v)) (dvd_mul_of_dvd_right hy 4))
    exact nv (hQ.dvd_of_dvd_pow ((hQ.dvd_mul.mp z).resolve_left h76))
  have nm : ¬ Q ∣ M := by
    intro hm
    have eq : (19:ℤ)=Q^3-M^2 := by linarith only [he]
    have d19 : Q∣(19:ℤ) := by
      rw [eq]
      exact dvd_sub (dvd_pow (dvd_refl _) (by decide : 3≠0)) (dvd_pow hm (by decide : 2≠0))
    exact h76 (dvd_trans d19 (by decide : (19:ℤ)∣76))
  have n2 : ¬ Q∣(2:ℤ) := fun h => h76 (dvd_trans h (by decide))
  have notboth (l : Q∣X-M*Y) (r : Q∣X+M*Y) : False := by
    have w : Q∣2*(M*Y) := by
      rw [show 2*(M*Y)=(X+M*Y)-(X-M*Y) by ring]
      exact dvd_sub r l
    exact ((hQ.dvd_mul.mp ((hQ.dvd_mul.mp w).resolve_left n2)).resolve_left nm |> ny)
  have fac : Q^3 ∣ (X-M*Y)*(X+M*Y) := by
    use 4-Y^2
    linear_combination norm - Y^2*he
  have hpower : 0 < Q^3 := by positivity
  have smallMinus : 19*(X-M*Y)^2 ≤ 4*(Q^3)^2 := by
    have e : 4*(Q^3)^2-19*(X-M*Y)^2=(M*X+19*Y)^2 := by
      linear_combination -(Q^3)*norm -(X^2+19*Y^2)*he
    nlinarith only [e,sq_nonneg (M*X+19*Y)]
  have smallPlus : 19*(X+M*Y)^2 ≤ 4*(Q^3)^2 := by
    have e : 4*(Q^3)^2-19*(X+M*Y)^2=(M*X-19*Y)^2 := by
      linear_combination -(Q^3)*norm -(X^2+19*Y^2)*he
    nlinarith only [e,sq_nonneg (M*X-19*Y)]
  have elim : X-M*Y=0 ∨ X+M*Y=0 := by
    by_cases h : Q∣X-M*Y
    · left
      have co : IsCoprime (Q^3) (X+M*Y) := (hQ.coprime_iff_not_dvd.mpr (notboth h)).pow_left
      exact no_small_multiple hpower (co.dvd_of_dvd_mul_right fac) smallMinus
    · right
      have co : IsCoprime (Q^3) (X-M*Y) := (hQ.coprime_iff_not_dvd.mpr h).pow_left
      exact no_small_multiple hpower (co.dvd_of_dvd_mul_left fac) smallPlus
  have e : Q^3*(Y^2-4)=0 := by
    rcases elim with e|e
    · linear_combination norm-Y^2*he-(X+M*Y)*e
    · linear_combination norm-Y^2*he-(X-M*Y)*e
  have yy := (mul_eq_zero.mp e).resolve_left hpower.ne'
  have y : Y=2 ∨ Y= -2 := by
    have : (Y-2)*(Y+2)=0 := by nlinarith only [yy]
    rcases mul_eq_zero.mp this with h|h <;> omega
  exact bounded_coefficients u v (hnorm ▸ hbig) y

theorem no_large_nineteen (m q : ℕ) (hq : q.Prime) (big : 11≤q)
    (he : m^2+19=q^3) (rep : ∃ u v : ℤ, (q : ℤ)=u^2+u*v+5*v^2) : False := by
  by_cases q19 : q=19
  · subst q
    have lo : 82 < m := by nlinarith
    have hi : m < 83 := by nlinarith
    omega
  obtain ⟨u,v,h⟩ := rep
  have hnd : ¬ q ∣ 76 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0<76) hd
    interval_cases q <;> norm_num at *
  apply cube_coordinates (q:ℤ) (m:ℤ) u v (Nat.prime_iff_prime_int.mp hq) (by exact_mod_cast big)
  · exact_mod_cast hnd
  · exact_mod_cast he
  · exact h

end PrimeGapTen

namespace PrimeGapTen

private theorem middle_multiple {p : ℕ} (h : ¬3∣p) (h' : ¬3∣p+10) : 3∣p+5 := by
  have pr : p%3=1 ∨ p%3=2 := by omega
  have e : ((p%3)+10%3)%3 ≠ 0 := by rw [←Nat.add_mod]; omega
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod]
  rcases pr with pr|pr <;> simp_all only [Nat.reduceMod,Nat.reduceAdd,ne_eq,not_true_eq_false]

private theorem odd_offsets {d : ℕ} (h : 0<d ∧ d<25) (h2 : d%2=1)
    (h9 : d%9=1 ∨ d%9=8) : d=1 ∨ d=17 ∨ d=19 := by omega

private theorem q_cube_res {q : ℕ} (hnq : ¬ 3∣q) : q^3%9=1 ∨ q^3%9=8 := by
  have hh := Nat.mod_lt q (by decide : 0<9)
  have hn : q%9≠0 ∧ q%9≠3 ∧ q%9≠6 := by omega
  rw [Nat.pow_mod]
  interval_cases q%9 <;> first | decide | omega

theorem gap_ten_of_nineteen
    (classify : ∀ m q : ℕ, q.Prime → q%2=1 → m%2=0 → m^2+19=q^3 → q=7) :
    ∀ p q : ℕ, p.Prime → (p+10).Prime → q.Prime → p%2=1 →
    (¬ ∃ s : ℕ, s.Prime ∧ p<s ∧ s<p+10) →
    ¬ ((p+5)^2<q^3 ∧ q^3<(p+5)^2+25) := by
  intro p q hp hr hq hpodd adj hw
  have h3 : 3∣p+5 := by
    have hnp : ¬ 3∣p := by
      intro hd
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
      exact adj ⟨5,by decide,by omega,by omega⟩
    have hnr : ¬ 3∣p+10 := by
      intro hd
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd
      omega
    exact middle_multiple hnp hnr
  have hq4 : 3<q := by
    by_contra! bad
    have h1 := Nat.pow_le_pow_left bad 3
    have h2 := Nat.pow_le_pow_left (show 7≤p+5 by have := hp.two_le; omega) 2
    omega
  have ho : q%2=1 := by
    rcases hq.eq_two_or_odd' with rfl|⟨u,h⟩ <;> omega
  have hm : (p+5)%2=0 := by omega
  let d := q^3-(p+5)^2
  have he : q^3=(p+5)^2+d := by dsimp [d]; omega
  have hsmall : 0<d ∧ d<25 := by omega
  have res9 : (p+5)^2%9=0 := by
    obtain ⟨i,hi⟩ := h3
    rw [hi,mul_pow]; simp
  have res2 : (p+5)^2%2=0 := by rw [Nat.pow_mod,hm]
  have q2 : q^3%2=1 := by rw [Nat.pow_mod,ho]
  have h2 := congrArg (fun t : ℕ => t%2) he
  change q^3%2=((p+5)^2+d)%2 at h2
  rw [q2,Nat.add_mod,res2] at h2
  have h9 := congrArg (fun t : ℕ => t%9) he
  change q^3%9=((p+5)^2+d)%9 at h9
  rw [Nat.add_mod,res9] at h9
  have hnq : ¬ 3∣q := fun h => (by omega : 3 ≠ q)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h)
  have hc := odd_offsets hsmall (show d%2=1 by omega) (show d%9=1 ∨ d%9=8 by
    rcases q_cube_res hnq with h|h <;> omega)
  rcases hc with hd|hd|hd <;> rw [hd] at he
  · exact odd_cube_not_sq_add_one _ _ hq ho he.symm
  · exact offset_seventeen hm he
  · have h7 := classify (p+5) q hq ho hm he.symm
    subst q
    have lo : 13≤p := by
      by_contra! h
      have := Nat.pow_le_pow_left (show p+5≤17 by omega) 2
      omega
    have hi : p≤13 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 19≤p+5 by omega) 2
      omega
    exact adj ⟨17,by decide,by omega,by omega⟩

end PrimeGapTen

namespace PrimeGapTen

theorem nineteen_prime (m q : ℕ) (hq : q.Prime) (ho : q%2=1) (hm : m%2=0)
    (he : m^2+19=q^3) : q=7 := by
  by_cases hl : 11≤q
  · exact False.elim (no_large_nineteen m q hq hl he (norm19_representation m q hq ho hm he))
  have poss : q=3 ∨ q=5 ∨ q=7 := by
    have h2 := hq.two_le
    interval_cases q <;> norm_num at *
  rcases poss with rfl | rfl | eq
  · have lo : 2 < m := by nlinarith
    have hi : m < 3 := by nlinarith
    omega
  · have lo : 10 < m := by nlinarith
    have hi : m < 11 := by nlinarith
    omega
  · exact eq

theorem gap_ten (p q : ℕ) (hp : p.Prime) (hr : (p+10).Prime) (hq : q.Prime) (hpodd : p%2=1)
    (adj : ¬ ∃ s : ℕ, s.Prime ∧ p<s ∧ s<p+10) :
    ¬ ((p+5)^2<q^3 ∧ q^3<(p+5)^2+25) :=
  gap_ten_of_nineteen nineteen_prime p q hp hr hq hpodd adj

end PrimeGapTen



namespace OMA.R_oeis_a397789_R1_H2_R1

private theorem cube_residues {q : ℕ} (h3 : ¬ 3 ∣ q) :
    q^3%9 = 1 ∨ q^3%9 = 8 := by
  have ht := Nat.mod_lt q (by decide : 0 < 9)
  have hn : q % 9 ≠ 0 ∧ q % 9 ≠ 3 ∧ q % 9 ≠ 6 := by omega
  rw [Nat.pow_mod]
  interval_cases q % 9 <;> first | decide | omega

private theorem remainder_parity {p g q d : ℕ} (hp : p%2=1) (hq : q%2=1)
    (he : q^3=(p+g)^2+d) : d%2=g%2 := by
  have eq := congrArg (fun n : ℕ => n%2) he
  change q^3%2=((p+g)^2+d)%2 at eq
  have eqp : q^3%2=1 := by rw [Nat.pow_mod,hq]
  have eqm : (p+g)^2%2=(p+g)%2 := by
    rw [Nat.pow_mod]
    have bound := Nat.mod_lt (p+g) (by decide : 0<2)
    interval_cases (p+g)%2 <;> decide
  rw [eqp,Nat.add_mod,eqm] at eq
  omega

private theorem small_four (p g q : ℕ) (hp : p.Prime) (hr : (p+2*g).Prime) (hq : q.Prime)
    (hpodd : p%2=1) (hg : 0<g) (hs : g≤4)
    (adj : ¬ ∃ s : ℕ, s.Prime ∧ p<s ∧ s<p+2*g) :
    ¬ ((p+g)^2 < q^3 ∧ q^3 < (p+g)^2+g^2) := by
  intro hw
  by_cases e : g=4
  · subst g
    exact PrimeGapEight.gap_eight p q hp (by simpa using hr) hq hpodd
      (by simpa using adj) (by simpa using hw)
  · obtain ⟨rfl, h⟩ := PrimeGapSix.small_gaps hp hr hq hpodd hg (by omega) adj hw
    exact PrimeCubeSeven.even_square_add_seven_ne_prime_cube (p+3) q (by omega) hq h.symm

private theorem small (p g q : ℕ) (hp : p.Prime) (hr : (p+2*g).Prime) (hq : q.Prime)
    (hpodd : p%2=1) (hg : 0<g) (hs : g≤5)
    (adj : ¬ ∃ s : ℕ, s.Prime ∧ p<s ∧ s<p+2*g) :
    ¬ ((p+g)^2 < q^3 ∧ q^3 < (p+g)^2+g^2) := by
  by_cases h : g=5
  · subst g
    exact PrimeGapTen.gap_ten p q hp
      (by simpa using hr) hq hpodd (by simpa using adj)
  · exact small_four p g q hp hr hq hpodd hg (by omega) adj

/-- When three does not divide the half-gap, the midpoint is a multiple of
three. The positive cube remainder is therefore 1 or 8 modulo nine. -/
def H1 : Prop := ∀ p g q d : ℕ, p.Prime → (p+2*g).Prime → q.Prime →
    p%2=1 → 6≤g → ¬ 3 ∣ g →
    (¬ ∃ s : ℕ, s.Prime ∧ p<s ∧ s<p+2*g) →
    0<d → d<g^2 → d%2=g%2 → (d%9=1 ∨ d%9=8) →
    q^3 ≠ (p+g)^2+d

/-- When three divides the half-gap, the midpoint is a unit modulo three.
The positive cube remainder is then 0 or 1 modulo three. -/
def H2 : Prop := ∀ p g q d : ℕ, p.Prime → (p+2*g).Prime → q.Prime →
    p%2=1 → 6≤g → 3 ∣ g →
    (¬ ∃ s : ℕ, s.Prime ∧ p<s ∧ s<p+2*g) →
    0<d → d<g^2 → d%2=g%2 → (d%3=0 ∨ d%3=1) →
    q^3 ≠ (p+g)^2+d

theorem main : H1 → H2 → OMA.R_oeis_a397789_R1.H2 := by
  intro away atThree p g q hp hr hq hpodd hg adj hw
  by_cases hs : g≤5
  · exact small p g q hp hr hq hpodd hg hs adj hw
  have hq4 : 3 < q := by
    by_contra! h
    have hl := hw.1
    have hp2 := hp.two_le
    have := Nat.pow_le_pow_left h 3
    have := Nat.pow_le_pow_left (show 7 ≤ p+g by omega) 2
    omega
  have hpne : p ≠ 3 := by
    rintro rfl
    exact adj ⟨5, by decide, by decide, by omega⟩
  have hnq : ¬ 3 ∣ q := fun h => (by omega : 3 ≠ q)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h)
  have hnp : ¬ 3 ∣ p := fun h => hpne
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hnr : ¬ 3 ∣ p+2*g := by
    intro h
    have hf := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h
    omega
  let d := q^3-(p+g)^2
  have he : q^3=(p+g)^2+d := by dsimp [d]; omega
  have hd : 0<d ∧ d<g^2 := by omega
  have hodd : q%2=1 := by
    rcases hq.eq_two_or_odd' with rfl | ⟨u, hu⟩ <;> omega
  have hpar := remainder_parity hpodd hodd he
  by_cases h3 : 3 ∣ g
  · have hm : (p+g)%3 ≠ 0 := by omega
    have eqm : (p+g)^2%3=1 := by
      rw [Nat.pow_mod]
      have := Nat.mod_lt (p+g) (by decide : 0<3)
      interval_cases (p+g)%3 <;> first | decide | omega
    have eq := congrArg (fun n : ℕ => n%3) he
    change q^3%3=((p+g)^2+d)%3 at eq
    rw [Nat.add_mod,eqm] at eq
    obtain h | h := cube_residues hnq <;>
      apply atThree p g q d hp hr hq hpodd (by omega) h3 adj hd.1 hd.2 hpar
        (by omega) he
  · have hm : 3 ∣ p+g := by
      have hp' : p%3=1 ∨ p%3=2 := by omega
      have hg' : g%3=1 ∨ g%3=2 := by omega
      have hr' : ((p%3) + (2*(g%3))%3)%3 ≠ 0 := by
        have h : (p+2*g)%3 ≠ 0 := by omega
        rwa [Nat.add_mod, Nat.mul_mod] at h
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      rcases hp' with hp'|hp' <;> rcases hg' with hg'|hg' <;>
        simp_all only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, ne_eq, not_true_eq_false]
    have eqm : (p+g)^2%9=0 := by
      obtain ⟨i, hi⟩ := hm
      rw [hi, mul_pow]
      simp
    have eq := congrArg (fun n : ℕ => n%9) he
    change q^3%9=((p+g)^2+d)%9 at eq
    rw [Nat.add_mod,eqm] at eq
    obtain h | h := cube_residues hnq <;>
      apply away p g q d hp hr hq hpodd (by omega) h3 adj hd.1 hd.2 hpar
        (by omega) he

end OMA.R_oeis_a397789_R1_H2_R1
