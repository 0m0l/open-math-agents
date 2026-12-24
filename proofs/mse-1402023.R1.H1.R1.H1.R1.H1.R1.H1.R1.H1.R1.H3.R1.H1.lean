import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

private def geom (p t : ℕ) : ℕ := ∑ i ∈ Finset.range (2 * t + 1), p ^ i

private theorem small_val_bound (s : ℕ) : s + 10 < (2 : ℕ) ^ (s + 5) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show s + 1 + 5 = (s + 5) + 1 by omega, pow_succ]
    omega

private theorem val_nine (n : ℕ) (hn : n ≠ 0) :
    padicValNat 2 (9 ^ n - 1) = 3 + padicValNat 2 n := by
  have h := Int.two_pow_sub_pow' (x := 9) (y := 1) n (by decide) (by decide)
  have hpos : 1 ≤ (9 : ℕ) ^ n := one_le_pow₀ (by decide)
  have hne : (9 : ℕ) ^ n - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hn)
  have h8 : emultiplicity (2 : ℤ) 8 = 3 := by
    apply emultiplicity_eq_coe.mpr
    constructor <;> decide
  rw [one_pow, show (9 : ℤ) - 1 = 8 by decide, h8] at h
  have hcast : (9 : ℤ) ^ n - 1 = ((9 ^ n - 1 : ℕ) : ℤ) := by
    rw [Int.ofNat_sub hpos]
    push_cast
    rfl
  have h' : emultiplicity (2 : ℕ) (9 ^ n - 1) = 3 + emultiplicity (2 : ℕ) n := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity, ← hcast]
    exact h
  exact_mod_cast
    (show (padicValNat 2 (9 ^ n - 1) : ℕ∞) = 3 + (padicValNat 2 n : ℕ∞) by
      rw [padicValNat_eq_emultiplicity hne, padicValNat_eq_emultiplicity hn]
      exact h')

private theorem val_gap (t : ℕ) (ht : 9 ≤ t) (htodd : Odd t) :
    ¬ (2 : ℕ) ^ (t + 2) ∣ (9 ^ (t + 1) - 1) * (9 ^ t - 1) := by
  intro h
  have hne (n : ℕ) (hn : n ≠ 0) : (9 : ℕ) ^ n - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) hn)
  have ht0 : t ≠ 0 := by omega
  have hle := (padicValNat_dvd_iff_le
    (mul_ne_zero (hne _ (by omega)) (hne _ ht0))).mp h
  rw [padicValNat.mul (hne _ (by omega)) (hne _ ht0),
    val_nine _ (by omega), val_nine _ ht0,
    padicValNat.eq_zero_of_not_dvd (Nat.not_even_iff_odd.mpr htodd ∘ even_iff_two_dvd.mpr)] at hle
  have hdiv : (2 : ℕ) ^ (t - 4) ∣ t + 1 :=
    (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
  have hlt : t + 1 < (2 : ℕ) ^ (t - 4) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    simpa only [show 9 + s + 1 = s + 10 by omega, show 9 + s - 4 = s + 5 by omega]
      using small_val_bound s
  exact hlt.not_ge (Nat.le_of_dvd (by omega) hdiv)

private theorem geom_neg_one (R : Type*) [CommRing R] (t : ℕ) :
    (∑ i ∈ Finset.range (2 * t + 1), (-1 : R) ^ i) = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem reflect_geom (R : Type*) [CommRing R] (p q : R)
    (hpq : p * q = 1) (n : ℕ) :
    p ^ n * (∑ i ∈ Finset.range (n + 1), q ^ i) =
      ∑ i ∈ Finset.range (n + 1), p ^ i := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun i => p ^ i)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using Finset.mem_range.mp hi
  calc
    p ^ n * q ^ i = p ^ (n - i) * (p * q) ^ i := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi']
    _ = p ^ (n + 1 - 1 - i) := by simp [hpq]

/-- Modulo 2 ^ t, the two smaller bases are the inverse of 3 and negative one.
The resulting congruence forces too much divisibility in the product of two powers of 9 minus one. -/
private theorem no_geom_congruence (t p q : ℕ) (ht : 9 ≤ t) (htodd : Odd t)
    (hp : 3 * p = 2 ^ t + 1) (hq : q + 1 = 2 ^ t) :
    (geom 3 t * geom p t * geom q t) % 2 ^ (2 * t + 1) ≠ 1 := by
  intro h
  have hmod : 2 ^ t ∣ (2 : ℕ) ^ (2 * t + 1) := by
    exact pow_dvd_pow _ (by omega)
  have he : (geom 3 t * geom p t * geom q t : ZMod (2 ^ t)) = 1 := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_one]
    rw [ZMod.natCast_eq_natCast_iff]
    apply Nat.ModEq.of_dvd hmod
    exact h.trans (Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))).symm
  have hz : ((2 ^ t : ℕ) : ZMod (2 ^ t)) = 0 := ZMod.natCast_self _
  have hpz : (3 : ZMod (2 ^ t)) * p = 1 := by
    have h' := congrArg (fun n : ℕ => (n : ZMod (2 ^ t))) hp
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, hz, zero_add] at h'
    exact h'
  have hqz : (q : ZMod (2 ^ t)) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have h' := congrArg (fun n : ℕ => (n : ZMod (2 ^ t))) hq
    simpa only [Nat.cast_add, Nat.cast_one, hz] using h'
  have hqg : ((geom q t : ℕ) : ZMod (2 ^ t)) = 1 := by
    simp only [geom, Nat.cast_sum, Nat.cast_pow, hqz]
    exact geom_neg_one _ _
  have hpg : (3 : ZMod (2 ^ t)) ^ (2 * t) * (geom p t : ℕ) = (geom 3 t : ℕ) := by
    simpa only [geom, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
      using reflect_geom _ 3 (p : ZMod (2 ^ t)) hpz (2 * t)
  have he' : ((geom 3 t : ℕ) : ZMod (2 ^ t)) * (geom p t : ℕ) = 1 := by
    simpa only [Nat.cast_mul, hqg, mul_one] using he
  have hg : ((geom 3 t : ℕ) : ZMod (2 ^ t)) ^ 2 = (3 : ZMod (2 ^ t)) ^ (2 * t) := by
    calc
      _ = (3 : ZMod (2 ^ t)) ^ (2 * t) *
          (((geom 3 t : ℕ) : ZMod (2 ^ t)) * (geom p t : ℕ)) := by rw [← hpg]; ring
      _ = _ := by rw [he', mul_one]
  have hgeom : geom 3 t * 2 + 1 = 3 ^ (2 * t + 1) := by
    simpa [geom] using geom_sum_mul_add (2 : ℕ) (2 * t + 1)
  let A : ℕ := 9 ^ (t + 1)
  let B : ℕ := 9 ^ t
  have hA : 1 ≤ A := one_le_pow₀ (by decide)
  have hB : 1 ≤ B := one_le_pow₀ (by decide)
  have hAB : A = 9 * B := by simp [A, B, pow_succ']
  have hB3 : B = 3 ^ (2 * t) := by rw [pow_mul]; rfl
  have hg' : (((geom 3 t ^ 2 : ℕ) : ZMod (2 ^ t))) = (B : ℕ) := by
    rw [hB3]
    push_cast
    exact hg
  have hG : 2 * geom 3 t + 1 = 3 * B := by
    rw [hB3, ← pow_succ', ← hgeom, mul_comm 2]
  have hGle : B ≤ geom 3 t := by omega
  have hGsq : B ≤ geom 3 t ^ 2 := by nlinarith
  have hdvd : 2 ^ t ∣ geom 3 t ^ 2 - B := by
    have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mp hg'
    have hz' := h'.sub hGsq (le_refl B) (Nat.ModEq.refl B)
    exact Nat.modEq_zero_iff_dvd.mp (by simpa only [Nat.sub_self] using hz')
  have hmul : (A - 1) * (B - 1) = 4 * (geom 3 t ^ 2 - B) := by
    zify [hA, hB, hGsq] at hAB hG ⊢
    linear_combination
      (B - 1) * hAB - (2 * geom 3 t + 3 * B - 1) * hG
  apply val_gap t ht htodd
  change 2 ^ (t + 2) ∣ (A - 1) * (B - 1)
  rw [hmul, pow_add, mul_comm (2 ^ t)]
  exact Nat.mul_dvd_mul_left _ hdvd

private theorem prime_case (t p q : ℕ) (ht : 5 ≤ t) (htodd : Odd t)
    (hp : 3 * p = 2 ^ t + 1) (hq : q + 1 = 2 ^ t) :
    (geom 3 t * geom p t * geom q t) % 2 ^ (2 * t + 1) ≠ 1 := by
  by_cases ht9 : 9 ≤ t
  · exact no_geom_congruence t p q ht9 htodd hp hq
  · obtain ⟨j, hj⟩ := htodd
    have ht' : t = 5 ∨ t = 7 := by omega
    rcases ht' with rfl | rfl <;> norm_num at hp hq
    · obtain rfl : p = 11 := by omega
      obtain rfl : q = 31 := by omega
      exact by decide +kernel
    · obtain rfl : p = 43 := by omega
      obtain rfl : q = 127 := by omega
      exact by decide +kernel


theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := prime_case
