import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2.H1.R1.H2.R1 of step BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H2.R2.H1.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Reduces the second Poonen R1 curve wall (Phi5(x,y) = 5*b^3 or Phi5(x,y) = 25*b^3 with gcd(|x|,|y|) = 1
-- -> x + y = 0 or x = 0 or y = 0):
-- unconditionally eliminates the entire second disjunct Phi5(x,y) = 25*b^3 (since 25 never divides Phi5(x,y)
-- for coprime x, y), proves 0 < b : N via the exact sum-of-squares identity
-- 4*Phi5(x,y) = (2*x^2 - x*y)^2 + (x*y - 2*y^2)^2 + 2*(x*y)^2, normalizes 0 < x + y and y < x
-- (hence 0 < x, -x < y < x, y != 0), proves (5 : Z) | x + y, not (5 : Z) | x, not (5 : Z) | y,
-- ((b : Z)^3 - x^4) % 5 = 0, b % 5 = 1, not 5 | b, b % 2 = 1, b % 10 = 1, eliminates b = 1
-- (via |x*y| <= 3 forcing x + y <= 4 against 5 | x + y), proves coprimality (|x|,b) = (|y|,b) = (|x+y|,b) = 1
-- and the cyclotomic prime-divisor theorem (forall p prime, p | b -> p % 5 = 1), and splits the exact
-- 3-adic dichotomy on x + y:
--   H1: (3 : Z) | x + y (forcing b % 30 = 1 and 31 <= b).
--   H2: not (3 : Z) | x + y (forcing b % 30 = 11 and 11 <= b).

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1

private theorem equal_or_split {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    {x y : ZMod q} (hy : y ≠ 0) (he : x ^ p = y ^ p) : x = y ∨ p ∣ q - 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at he
    exact pow_ne_zero _ hy he.symm
  have h1 : (x / y) ^ p = 1 := by
    rw [div_pow, he, div_self (pow_ne_zero _ hy)]
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1) with h | h
  · left
    have hh := pow_orderOf_eq_one (x / y)
    rw [h, pow_one] at hh
    exact (div_eq_one_iff_eq hy).mp hh
  · right
    simpa [h] using ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx hy)

private theorem zmod2_phi : ∀ X Y : ZMod 2, ¬ (X = 0 ∧ Y = 0) →
    X ^ 4 - X ^ 3 * Y + X ^ 2 * Y ^ 2 - X * Y ^ 3 + Y ^ 4 = 1 := by decide

private theorem zmod5_phi_zero : ∀ X Y : ZMod 5,
    X ^ 4 - X ^ 3 * Y + X ^ 2 * Y ^ 2 - X * Y ^ 3 + Y ^ 4 = 0 → X + Y = 0 := by decide

private theorem zmod5_pow4_one : ∀ X : ZMod 5, X ≠ 0 → X ^ 4 = 1 := by decide

private theorem zmod5_cube_one : ∀ B : ZMod 5, B ^ 3 = 1 → B = 1 := by decide

private theorem zmod3_dvd3 : ∀ X B : ZMod 3, X ≠ 0 →
    X ^ 4 - X ^ 3 * (-X) + X ^ 2 * (-X) ^ 2 - X * (-X) ^ 3 + (-X) ^ 4 = 5 * B ^ 3 →
    B.val = 1 := by decide

private theorem zmod3_ndvd3 : ∀ X Y B : ZMod 3, X + Y ≠ 0 →
    X ^ 4 - X ^ 3 * Y + X ^ 2 * Y ^ 2 - X * Y ^ 3 + Y ^ 4 = 5 * B ^ 3 →
    B.val = 2 := by decide

private theorem dvd5_sum_of_dvd5_phi {x y : ℤ}
    (h5 : (5 : ℤ) ∣ x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4) :
    (5 : ℤ) ∣ x + y := by
  have hZ0 : (((x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 : ℤ)) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow] at hZ0
  have hsum0 : (x : ZMod 5) + (y : ZMod 5) = 0 := zmod5_phi_zero (x : ZMod 5) (y : ZMod 5) hZ0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y) 5).mp (by simpa only [Int.cast_add] using hsum0)

private theorem not_dvd25_phi {x y : ℤ} (hxy : x.natAbs.Coprime y.natAbs)
    (h5 : (5 : ℤ) ∣ x + y) :
    ¬ (25 : ℤ) ∣ x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 := by
  intro h25
  obtain ⟨k, hk⟩ := h5
  have hy : y = 5 * k - x := eq_sub_of_add_eq' hk
  have hexp : x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 =
      5 * x ^ 4 + 25 * (25 * k ^ 4 - 25 * k ^ 3 * x + 10 * k ^ 2 * x ^ 2 - 2 * k * x ^ 3) := by
    rw [hy]
    ring
  rw [hexp] at h25
  have h25x4 : (25 : ℤ) ∣ 5 * x ^ 4 := (dvd_add_left (dvd_mul_right 25 _)).mp h25
  obtain ⟨m, hm⟩ := h25x4
  have h5x4 : ((5 : ℕ) : ℤ) ∣ x ^ 4 := ⟨m, by omega⟩
  have h5x4N : 5 ∣ x.natAbs ^ 4 := by
    simpa only [Int.natAbs_pow] using Int.natCast_dvd.mp h5x4
  have h5xN : 5 ∣ x.natAbs := Nat.prime_five.dvd_of_dvd_pow h5x4N
  have h5x : (5 : ℤ) ∣ x := Int.natCast_dvd.mpr h5xN
  have h5y : ((5 : ℕ) : ℤ) ∣ y := by
    rw [hy]
    exact dvd_sub (dvd_mul_right 5 k) h5x
  have h5yN : 5 ∣ y.natAbs := Int.natCast_dvd.mp h5y
  have h5g : 5 ∣ x.natAbs.gcd y.natAbs := Nat.dvd_gcd h5xN h5yN
  rw [hxy.gcd_eq_one] at h5g
  exact (by decide : ¬ 5 ∣ 1) h5g

private theorem pos_b_of_5phi_eq {x y b : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hphi : x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 = 5 * b ^ 3) : 0 < b := by
  have hsos : 4 * (5 * b ^ 3) =
      (2 * x ^ 2 - x * y) ^ 2 + (x * y - 2 * y ^ 2) ^ 2 + 2 * (x * y) ^ 2 := by
    rw [← hphi]; ring
  have hsq1 : 0 ≤ (2 * x ^ 2 - x * y) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (x * y - 2 * y ^ 2) ^ 2 := sq_nonneg _
  have hxypos : 0 < (x * y) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hx hy)
  have hb3pos : 0 < b ^ 3 := by omega
  by_contra hle
  have hb0 : b ≤ 0 := by omega
  have hb3le : b ^ 3 ≤ 0 := by
    rw [pow_succ]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hb0
  omega

private theorem not_dvd5_u {u v : ℤ} (huv : u.natAbs.Coprime v.natAbs)
    (h5sum : (5 : ℤ) ∣ u + v) : ¬ (5 : ℤ) ∣ u := by
  intro h5u'
  have h5uZ : ((5 : ℕ) : ℤ) ∣ u := h5u'
  have h5vZ : ((5 : ℕ) : ℤ) ∣ v := by
    have : v = (u + v) - u := by ring
    rw [this]
    exact dvd_sub h5sum h5uZ
  have h5g : 5 ∣ u.natAbs.gcd v.natAbs :=
    Nat.dvd_gcd (Int.natCast_dvd.mp h5uZ) (Int.natCast_dvd.mp h5vZ)
  rw [huv.gcd_eq_one] at h5g
  exact (by decide : ¬ 5 ∣ 1) h5g

private theorem cong5_of_5phi {u v : ℤ} {b : ℕ} (h5sum : (5 : ℤ) ∣ u + v)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3) :
    ((b : ℤ) ^ 3 - u ^ 4) % 5 = 0 := by
  obtain ⟨k, hk⟩ := h5sum
  have hv_eq : v = 5 * k - u := eq_sub_of_add_eq' hk
  have h5mul : 5 * (b : ℤ) ^ 3 =
      5 * (u ^ 4 + 5 * (25 * k ^ 4 - 25 * k ^ 3 * u + 10 * k ^ 2 * u ^ 2 - 2 * k * u ^ 3)) := by
    rw [← hphi, hv_eq]
    ring
  have hcancel : (b : ℤ) ^ 3 =
      u ^ 4 + 5 * (25 * k ^ 4 - 25 * k ^ 3 * u + 10 * k ^ 2 * u ^ 2 - 2 * k * u ^ 3) :=
    mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0) h5mul
  omega

private theorem b_mod5_of_5phi {u : ℤ} {b : ℕ} (h5u : ¬ (5 : ℤ) ∣ u)
    (h5cong : ((b : ℤ) ^ 3 - u ^ 4) % 5 = 0) : b % 5 = 1 := by
  have huZ_ne : (u : ZMod 5) ≠ 0 := by
    intro h0
    exact h5u ((ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mp h0)
  have hu4 : (u : ZMod 5) ^ 4 = 1 := zmod5_pow4_one (u : ZMod 5) huZ_ne
  have h5div : ((5 : ℕ) : ℤ) ∣ (b : ℤ) ^ 3 - u ^ 4 := ⟨((b : ℤ) ^ 3 - u ^ 4) / 5, by omega⟩
  have hZ0 : (((b : ℤ) ^ 3 - u ^ 4 : ℤ) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h5div
  have hb3Z : (b : ZMod 5) ^ 3 = 1 := by
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] at hZ0
    rw [hu4] at hZ0
    exact sub_eq_zero.mp hZ0
  have hb1Z : (b : ZMod 5) = 1 := zmod5_cube_one (b : ZMod 5) hb3Z
  have hval := congrArg ZMod.val hb1Z
  rw [ZMod.val_natCast] at hval
  exact hval

private theorem b_odd_of_5phi {u v : ℤ} {b : ℕ} (huv : u.natAbs.Coprime v.natAbs)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3) :
    b % 2 = 1 := by
  have hnot2 : ¬ ((u : ZMod 2) = 0 ∧ (v : ZMod 2) = 0) := by
    rintro ⟨hu0, hv0⟩
    have h2u : 2 ∣ u.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd u 2).mp hu0)
    have h2v : 2 ∣ v.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mp hv0)
    have h2g : 2 ∣ u.natAbs.gcd v.natAbs := Nat.dvd_gcd h2u h2v
    rw [huv.gcd_eq_one] at h2g
    exact (by decide : ¬ 2 ∣ 1) h2g
  have hphi2 := zmod2_phi (u : ZMod 2) (v : ZMod 2) hnot2
  have hcast := congrArg (fun t : ℤ => (t : ZMod 2)) hphi
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat] at hcast
  rw [hphi2] at hcast
  by_contra hbe
  have hb0' : b % 2 = 0 := by omega
  have hbZ0 : (b : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff b 2).mpr (Nat.dvd_of_mod_eq_zero hb0')
  rw [hbZ0, zero_pow (by decide : 3 ≠ 0), mul_zero] at hcast
  exact (by decide : (1 : ZMod 2) ≠ 0) hcast

private theorem b_ne_one_of_5phi {u v : ℤ} (hupos : 0 < u) (hvlt : v < u) (hnegv : -u < v)
    (hvne : v ≠ 0) (h5sum : (5 : ℤ) ∣ u + v)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * ((1 : ℕ) : ℤ) ^ 3) :
    False := by
  have hsos : 4 * (5 : ℤ) =
      (2 * u ^ 2 - u * v) ^ 2 + (u * v - 2 * v ^ 2) ^ 2 + 2 * (u * v) ^ 2 := by
    calc 4 * (5 : ℤ) = 4 * (5 * ((1 : ℕ) : ℤ) ^ 3) := by ring
      _ = 4 * (u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4) := by rw [← hphi]
      _ = (2 * u ^ 2 - u * v) ^ 2 + (u * v - 2 * v ^ 2) ^ 2 + 2 * (u * v) ^ 2 := by ring
  have hsq1 : 0 ≤ (2 * u ^ 2 - u * v) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (u * v - 2 * v ^ 2) ^ 2 := sq_nonneg _
  have huvsq : (u * v) ^ 2 ≤ 10 := by omega
  have huvabs : (u * v).natAbs ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ (u * v).natAbs := by omega
    have h16N : 16 ≤ (u * v).natAbs ^ 2 := by
      calc 16 = 4 ^ 2 := by decide
        _ ≤ (u * v).natAbs ^ 2 := Nat.pow_le_pow_left h4 2
    have h16 : (16 : ℤ) ≤ (u * v) ^ 2 := by
      rw [← Int.natAbs_sq (u * v)]
      exact_mod_cast h16N
    omega
  rw [Int.natAbs_mul] at huvabs
  have hposv : 0 < v.natAbs := by omega
  have hu_le : u.natAbs ≤ 3 := le_trans (Nat.le_mul_of_pos_right u.natAbs hposv) huvabs
  have hsum_le : u + v ≤ 4 := by
    by_cases hu3 : u.natAbs = 3
    · rw [hu3] at huvabs
      omega
    · omega
  obtain ⟨k, hk⟩ := h5sum
  omega

private theorem coprime_u_b {u v : ℤ} {b : ℕ} (huv : u.natAbs.Coprime v.natAbs)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3) :
    u.natAbs.Coprime b := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hpu hpb
  have hpuZ : (p : ℤ) ∣ u := Int.natCast_dvd.mpr hpu
  have hp5b3Z : (p : ℤ) ∣ 5 * (b : ℤ) ^ 3 :=
    dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hpb) (by decide : 3 ≠ 0)) 5
  have hpv4 : (p : ℤ) ∣ v ^ 4 := by
    have hid : v ^ 4 = 5 * (b : ℤ) ^ 3 - u * (u ^ 3 - u ^ 2 * v + u * v ^ 2 - v ^ 3) := by
      rw [← hphi]; ring
    rw [hid]
    exact dvd_sub hp5b3Z (dvd_mul_of_dvd_left hpuZ _)
  have hpv4N : p ∣ v.natAbs ^ 4 := by
    simpa only [Int.natAbs_pow] using Int.natCast_dvd.mp hpv4
  have hpv : p ∣ v.natAbs := hp.dvd_of_dvd_pow hpv4N
  have hpg : p ∣ u.natAbs.gcd v.natAbs := Nat.dvd_gcd hpu hpv
  rw [huv.gcd_eq_one] at hpg
  exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)

private theorem coprime_sum_b {u v : ℤ} {b : ℕ} (h5b : ¬ 5 ∣ b) (hub : u.natAbs.Coprime b)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3) :
    (u + v).natAbs.Coprime b := by
  refine Nat.coprime_of_dvd ?_
  intro p hp hps hpb
  have hpne5 : p ≠ 5 := by
    rintro rfl
    exact h5b hpb
  have hpsum : (p : ℤ) ∣ u + v := Int.natCast_dvd.mpr hps
  have hp5b3Z : (p : ℤ) ∣ 5 * (b : ℤ) ^ 3 :=
    dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hpb) (by decide : 3 ≠ 0)) 5
  have hp5u4 : (p : ℤ) ∣ 5 * u ^ 4 := by
    obtain ⟨k, hk⟩ := hpsum
    have hv_eq : v = (p : ℤ) * k - u := eq_sub_of_add_eq' hk
    have hid : 5 * u ^ 4 = 5 * (b : ℤ) ^ 3 - (p : ℤ) * k *
        ((p : ℤ) ^ 3 * k ^ 3 - 5 * (p : ℤ) ^ 2 * k ^ 2 * u + 10 * (p : ℤ) * k * u ^ 2 - 10 * u ^ 3) := by
      rw [← hphi, hv_eq]
      ring
    rw [hid]
    exact dvd_sub hp5b3Z (dvd_mul_of_dvd_left (dvd_mul_right (p : ℤ) k) _)
  have hp5u4N : p ∣ 5 * u.natAbs ^ 4 := by
    have h1 := Int.natCast_dvd.mp hp5u4
    simpa only [Int.natAbs_mul, Int.natAbs_pow, show (5 : ℤ).natAbs = 5 by decide] using h1
  have hpu4N : p ∣ u.natAbs ^ 4 :=
    (hp.dvd_mul.mp hp5u4N).resolve_left
      (fun h => hpne5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h))
  have hpu : p ∣ u.natAbs := hp.dvd_of_dvd_pow hpu4N
  have hpg : p ∣ u.natAbs.gcd b := Nat.dvd_gcd hpu hpb
  rw [hub.gcd_eq_one] at hpg
  exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)

private theorem prime_dvd_b_mod5 {u v : ℤ} {b p : ℕ} (hp : p.Prime) (hpb : p ∣ b)
    (hpv : ¬ p ∣ v.natAbs) (hpsum : ¬ p ∣ (u + v).natAbs)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3) :
    p % 5 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow5 : u ^ 5 + v ^ 5 = (u + v) * (5 * (b : ℤ) ^ 3) := by
    calc u ^ 5 + v ^ 5 = (u + v) * (u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4) := by ring
      _ = (u + v) * (5 * (b : ℤ) ^ 3) := by rw [hphi]
  have hbZ : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).mpr hpb
  have hpowZ : (u : ZMod p) ^ 5 = (-(v : ZMod p)) ^ 5 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod p)) hpow5
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hbZ,
      zero_pow (by decide : 3 ≠ 0), mul_zero] at hcast
    have hneg5 : (-(v : ZMod p)) ^ 5 = -((v : ZMod p) ^ 5) := by ring
    rw [hneg5]
    exact eq_neg_of_add_eq_zero_left hcast
  have hvZ : -(v : ZMod p) ≠ 0 := by
    intro h
    have hv0 : (v : ZMod p) = 0 := neg_eq_zero.mp h
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv0
    exact hpv (Int.natCast_dvd.mp hpvZ)
  rcases equal_or_split Nat.prime_five hvZ hpowZ with heqZ | h5p
  · exfalso
    have hsumZ : ((u + v : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_add, heqZ, neg_add_cancel]
    have hpZ : ((p : ℕ) : ℤ) ∣ u + v := (ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) p).mp hsumZ
    exact hpsum (Int.natCast_dvd.mp hpZ)
  · obtain ⟨k, hk⟩ := h5p
    have hp2 := hp.two_le
    omega

private theorem b_mod3_dvd3 {u v : ℤ} {b : ℕ} (huv : u.natAbs.Coprime v.natAbs)
    (h3sum : (3 : ℤ) ∣ u + v)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3) :
    b % 3 = 1 := by
  have hu3_ne : (u : ZMod 3) ≠ 0 := by
    intro h0
    have h3uZ : ((3 : ℕ) : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp h0
    have h3vZ : ((3 : ℕ) : ℤ) ∣ v := by
      have : v = (u + v) - u := by ring
      rw [this]
      exact dvd_sub h3sum h3uZ
    have h3g : 3 ∣ u.natAbs.gcd v.natAbs :=
      Nat.dvd_gcd (Int.natCast_dvd.mp h3uZ) (Int.natCast_dvd.mp h3vZ)
    rw [huv.gcd_eq_one] at h3g
    exact (by decide : ¬ 3 ∣ 1) h3g
  have hv3 : (v : ZMod 3) = -(u : ZMod 3) := by
    have hsumZ : ((u + v : ℤ) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 3).mpr h3sum
    rw [Int.cast_add] at hsumZ
    exact eq_neg_of_add_eq_zero_right hsumZ
  have hphi3 : (u : ZMod 3) ^ 4 - (u : ZMod 3) ^ 3 * (-(u : ZMod 3)) +
      (u : ZMod 3) ^ 2 * (-(u : ZMod 3)) ^ 2 - (u : ZMod 3) * (-(u : ZMod 3)) ^ 3 +
      (-(u : ZMod 3)) ^ 4 = 5 * (b : ZMod 3) ^ 3 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 3)) hphi
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat] at hcast
    rw [hv3] at hcast
    exact hcast
  have hval := zmod3_dvd3 (u : ZMod 3) (b : ZMod 3) hu3_ne hphi3
  rw [ZMod.val_natCast] at hval
  exact hval

private theorem b_mod3_ndvd3 {u v : ℤ} {b : ℕ} (h3sum : ¬ (3 : ℤ) ∣ u + v)
    (hphi : u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3) :
    b % 3 = 2 := by
  have hsum3_ne : (u : ZMod 3) + (v : ZMod 3) ≠ 0 := by
    intro h0
    have hsumZ : ((u + v : ℤ) : ZMod 3) = 0 := by simpa only [Int.cast_add] using h0
    exact h3sum ((ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 3).mp hsumZ)
  have hphi3 : (u : ZMod 3) ^ 4 - (u : ZMod 3) ^ 3 * (v : ZMod 3) +
      (u : ZMod 3) ^ 2 * (v : ZMod 3) ^ 2 - (u : ZMod 3) * (v : ZMod 3) ^ 3 +
      (v : ZMod 3) ^ 4 = 5 * (b : ZMod 3) ^ 3 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod 3)) hphi
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat] at hcast
    exact hcast
  have hval := zmod3_ndvd3 (u : ZMod 3) (v : ZMod 3) (b : ZMod 3) hsum3_ne hphi3
  rw [ZMod.val_natCast] at hval
  exact hval

def H1 : Prop :=
  ∀ (x y : ℤ) (b : ℕ), 0 < x → y < x → -x < y → y ≠ 0 →
    (3 : ℤ) ∣ x + y → (5 : ℤ) ∣ x + y → ¬ (5 : ℤ) ∣ x → ¬ (5 : ℤ) ∣ y →
    31 ≤ b → ¬ 5 ∣ b → b % 30 = 1 → ((b : ℤ) ^ 3 - x ^ 4) % 5 = 0 →
    x.natAbs.Coprime y.natAbs → x.natAbs.Coprime b → y.natAbs.Coprime b →
    (x + y).natAbs.Coprime b →
    (∀ p : ℕ, p.Prime → p ∣ b → p % 5 = 1) →
    x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 ≠ 5 * (b : ℤ) ^ 3

def H2 : Prop :=
  ∀ (x y : ℤ) (b : ℕ), 0 < x → y < x → -x < y → y ≠ 0 →
    ¬ (3 : ℤ) ∣ x + y → (5 : ℤ) ∣ x + y → ¬ (5 : ℤ) ∣ x → ¬ (5 : ℤ) ∣ y →
    11 ≤ b → ¬ 5 ∣ b → b % 30 = 11 → ((b : ℤ) ^ 3 - x ^ 4) % 5 = 0 →
    x.natAbs.Coprime y.natAbs → x.natAbs.Coprime b → y.natAbs.Coprime b →
    (x + y).natAbs.Coprime b →
    (∀ p : ℕ, p.Prime → p ∣ b → p % 5 = 1) →
    x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 ≠ 5 * (b : ℤ) ^ 3

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 x0 y0 b0 hcop0 hdisj
  by_contra htriv
  have hxy0 : x0 + y0 ≠ 0 := fun h => htriv (Or.inl h)
  have hx0 : x0 ≠ 0 := fun h => htriv (Or.inr (Or.inl h))
  have hy0 : y0 ≠ 0 := fun h => htriv (Or.inr (Or.inr h))
  have hphi0 : x0 ^ 4 - x0 ^ 3 * y0 + x0 ^ 2 * y0 ^ 2 - x0 * y0 ^ 3 + y0 ^ 4 = 5 * b0 ^ 3 := by
    rcases hdisj with h5 | h25
    · exact h5
    · exfalso
      have h25dvd : (25 : ℤ) ∣ x0 ^ 4 - x0 ^ 3 * y0 + x0 ^ 2 * y0 ^ 2 - x0 * y0 ^ 3 + y0 ^ 4 :=
        ⟨b0 ^ 3, h25⟩
      have h5dvd : (5 : ℤ) ∣ x0 ^ 4 - x0 ^ 3 * y0 + x0 ^ 2 * y0 ^ 2 - x0 * y0 ^ 3 + y0 ^ 4 :=
        dvd_trans (by decide : (5 : ℤ) ∣ 25) h25dvd
      exact not_dvd25_phi hcop0 (dvd5_sum_of_dvd5_phi h5dvd) h25dvd
  have hcore_pos_sum : ∀ (x y : ℤ), x ≠ 0 → y ≠ 0 → 0 < x + y →
      x.natAbs.Coprime y.natAbs →
      x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 = 5 * b0 ^ 3 → False := by
    intro x y hx hy hsumpos hxy hphi
    have hbposZ : 0 < b0 := pos_b_of_5phi_eq hx hy hphi
    set b : ℕ := b0.toNat
    have hb_eq : (b : ℤ) = b0 := Int.toNat_of_nonneg (le_of_lt hbposZ)
    rw [← hb_eq] at hphi
    have hcore_ord : ∀ (u v : ℤ), 0 < u → v < u → -u < v → v ≠ 0 →
        u.natAbs.Coprime v.natAbs →
        u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4 = 5 * (b : ℤ) ^ 3 → False := by
      intro u v hupos hvlt hnegv hvne huv hphi_uv
      have h5sum : (5 : ℤ) ∣ u + v := dvd5_sum_of_dvd5_phi ⟨(b : ℤ) ^ 3, hphi_uv⟩
      have h5u : ¬ (5 : ℤ) ∣ u := not_dvd5_u huv h5sum
      have h5v : ¬ (5 : ℤ) ∣ v := not_dvd5_u huv.symm (by rw [add_comm]; exact h5sum)
      have h5cong : ((b : ℤ) ^ 3 - u ^ 4) % 5 = 0 := cong5_of_5phi h5sum hphi_uv
      have hb_mod5 : b % 5 = 1 := b_mod5_of_5phi h5u h5cong
      have h5b : ¬ 5 ∣ b := fun h => by
        have := Nat.mod_eq_zero_of_dvd h
        omega
      have hb_odd : b % 2 = 1 := b_odd_of_5phi huv hphi_uv
      have hbne1 : b ≠ 1 := by
        intro hb1
        rw [hb1] at hphi_uv
        exact b_ne_one_of_5phi hupos hvlt hnegv hvne h5sum hphi_uv
      have hb11 : 11 ≤ b := by omega
      have hub : u.natAbs.Coprime b := coprime_u_b huv hphi_uv
      have hvb : v.natAbs.Coprime b := coprime_u_b huv.symm (by rw [← hphi_uv]; ring)
      have hsb : (u + v).natAbs.Coprime b := coprime_sum_b h5b hub hphi_uv
      have hp5 : ∀ p : ℕ, p.Prime → p ∣ b → p % 5 = 1 := by
        intro p hp hpb
        have hpv : ¬ p ∣ v.natAbs := fun h =>
          hp.ne_one (Nat.eq_one_of_dvd_one (hvb.gcd_eq_one ▸ Nat.dvd_gcd h hpb))
        have hpsum : ¬ p ∣ (u + v).natAbs := fun h =>
          hp.ne_one (Nat.eq_one_of_dvd_one (hsb.gcd_eq_one ▸ Nat.dvd_gcd h hpb))
        exact prime_dvd_b_mod5 hp hpb hpv hpsum hphi_uv
      by_cases h3sum : (3 : ℤ) ∣ u + v
      · have hb3 : b % 3 = 1 := b_mod3_dvd3 huv h3sum hphi_uv
        have hb30 : b % 30 = 1 := by omega
        have hb31 : 31 ≤ b := by omega
        exact h1 u v b hupos hvlt hnegv hvne h3sum h5sum h5u h5v hb31 h5b hb30 h5cong
          huv hub hvb hsb hp5 hphi_uv
      · have hb3 : b % 3 = 2 := b_mod3_ndvd3 h3sum hphi_uv
        have hb30 : b % 30 = 11 := by omega
        exact h2 u v b hupos hvlt hnegv hvne h3sum h5sum h5u h5v hb11 h5b hb30 h5cong
          huv hub hvb hsb hp5 hphi_uv
    rcases lt_trichotomy y x with hlt | heq_yx | hgt
    · exact hcore_ord x y (by omega) hlt (by omega) hy hxy hphi
    · subst heq_yx
      have hx1 : y.natAbs = 1 := by simpa using hxy
      have hy_eq : y = 1 := by omega
      rw [hy_eq] at hphi
      omega
    · exact hcore_ord y x (by omega) hgt (by omega) hx hxy.symm (by rw [← hphi]; ring)
  rcases lt_or_gt_of_ne hxy0 with hneg | hpos
  · apply hcore_pos_sum (-x0) (-y0) (by omega) (by omega) (by omega)
    · simpa only [Int.natAbs_neg] using hcop0
    · linear_combination hphi0
  · exact hcore_pos_sum x0 y0 hx0 hy0 hpos hcop0 hphi0

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1
