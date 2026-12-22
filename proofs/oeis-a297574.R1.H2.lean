import OMAReductions.R_oeis_a297574_R1
import Mathlib

namespace OMAa297574R1H2

open OMA.S_oeis_a297574

lemma u_ss (A B : ℤ) (n : ℕ) : u A B (n + 2) = A * u A B (n + 1) - B * u A B n := by
  rw [u]

lemma v_ss (A B : ℤ) (n : ℕ) : v A B (n + 2) = A * v A B (n + 1) - B * v A B n := by
  rw [v]

/-- Binet formulas for both Lucas sequences in a commutative ring. -/
lemma binet {R : Type*} [CommRing R] (A B : ℤ) (a b s : R) (hab : a + b = A)
    (hmul : a * b = B) (hs : a - b = s) (n : ℕ) :
    s * (u A B n : R) = a ^ n - b ^ n ∧ (v A B n : R) = a ^ n + b ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [u, v]; norm_num
  | one => simp [u, v, hab, hs]
  | more n h0 h1 =>
    rw [u_ss, v_ss]
    push_cast
    constructor
    · linear_combination (A : R) * h1.1 - (B : R) * h0.1 - (a ^ (n + 1) - b ^ (n + 1)) * hab
        + (a ^ n - b ^ n) * hmul
    · linear_combination (A : R) * h1.2 - (B : R) * h0.2 - (a ^ (n + 1) + b ^ (n + 1)) * hab
        + (a ^ n + b ^ n) * hmul

lemma two_ne_zero' (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := (Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h2
  exact hp this

end OMAa297574R1H2

open OMAa297574R1H2 OMA.S_oeis_a297574

theorem OMA.solution : OMA.R_oeis_a297574_R1.H2 := by
  unfold OMA.R_oeis_a297574_R1.H2
  intro A B hD
  have hD0 : A ^ 2 - 4 * B ≠ 0 := sub_ne_zero.mpr hD
  have hDpos : 0 < (A ^ 2 - 4 * B).natAbs := Int.natAbs_pos.mpr hD0
  refine ⟨4 * (A ^ 2 - 4 * B).natAbs, by omega, ?_⟩
  intro p hp hpK n
  have := Fact.mk hp
  set D : ℤ := A ^ 2 - 4 * B with hDdef
  set K : ℕ := 4 * D.natAbs with hK
  have hK4 : 4 ≤ K := by omega
  have hp1 : p % K = 1 := by
    have := hpK
    unfold Nat.ModEq at this
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  have hp4 : p % 4 = 1 := by
    have h := Nat.mod_mod_of_dvd p (dvd_mul_right 4 D.natAbs)
    rw [← hK, hp1] at h
    omega
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hpK1 : K + 1 ≤ p := by
    have h := Nat.div_add_mod p K
    rw [hp1] at h
    rcases Nat.eq_zero_or_pos (p / K) with h0 | h0
    · rw [h0] at h
      have := hp.two_le
      omega
    · have : K ≤ K * (p / K) := Nat.le_mul_of_pos_right K h0
      omega
  have hJ : jacobiSym D p = 1 := by
    rw [jacobiSym.mod_right D hodd, ← hK, hp1, jacobiSym.one_right]
  have hDne : (D : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have h' := Int.natAbs_dvd_natAbs.mpr h
    simp only [Int.natAbs_natCast] at h'
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hD0) h'
    omega
  have hsq : IsSquare (D : ZMod p) :=
    (legendreSym.eq_one_iff p hDne).mp (by rw [jacobiSym.legendreSym.to_jacobiSym]; exact hJ)
  obtain ⟨s, hs⟩ := hsq
  have hp2 : p ≠ 2 := by omega
  have h2 := two_ne_zero' p hp2
  have hsne : s ≠ 0 := by
    rintro rfl
    apply hDne
    rw [hs, mul_zero]
  set a : ZMod p := ((A : ZMod p) + s) / 2 with ha
  set b : ZMod p := ((A : ZMod p) - s) / 2 with hb
  have hab : a + b = (A : ZMod p) := by
    rw [ha, hb]; field_simp; ring
  have hsub : a - b = s := by
    rw [ha, hb]; field_simp; ring
  have hmul : a * b = (B : ZMod p) := by
    have hD' : (D : ZMod p) = (A : ZMod p) ^ 2 - 4 * (B : ZMod p) := by
      rw [hDdef]; push_cast; ring
    rw [ha, hb]
    field_simp
    linear_combination hs - hD'
  obtain ⟨bu1, bv1⟩ := binet A B a b s hab hmul hsub (n * p)
  obtain ⟨bu2, bv2⟩ := binet A B a b s hab hmul hsub n
  have hpa : a ^ (n * p) = a ^ n := by rw [pow_mul, ZMod.pow_card]
  have hpb : b ^ (n * p) = b ^ n := by rw [pow_mul, ZMod.pow_card]
  constructor
  · rw [← ZMod.intCast_eq_intCast_iff]
    apply mul_left_cancel₀ hsne
    rw [bu1, bu2, hpa, hpb]
  · rw [← ZMod.intCast_eq_intCast_iff]
    rw [bv1, bv2, hpa, hpb]
