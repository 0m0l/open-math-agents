import OMAReductions.R_Erdos479_erdos_479_R1_H2_R2
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187111 by xor2k.

/-!
# Infinitely many solutions for the seed residues

Lehmer's seed recurrence and a geometric sum give infinitely many moduli for each residue.
-/

namespace OMA.Erdos479SeedResidues

private def IsSeed (L : ℕ) : Prop :=
  L % 4 = 2 ∧ L ∣ 2 ^ L + 2 ∧ L - 1 ∣ 2 ^ L + 1

private lemma two_pow_mod_four {L : ℕ} (hL : 2 ≤ L) : (2 : ℕ) ^ L % 4 = 0 :=
  Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hL)

private lemma odd_seed_quotient {L : ℕ} (hmod : L % 4 = 2) (hdiv : L ∣ 2 ^ L + 2) :
    ∃ t : ℕ, Odd t ∧ 2 ^ L + 2 = L * t := by
  obtain ⟨t, ht⟩ := hdiv
  refine ⟨t, Nat.odd_iff.mpr ?_, ht⟩
  have hp := two_pow_mod_four (show 2 ≤ L by omega)
  have hm := Nat.mul_mod L t 4
  rw [← ht, hmod] at hm
  omega

private lemma seed_square {L : ℕ} (hmod : L % 4 = 2) (hdiv : L ∣ 2 ^ L + 2) :
    ∃ q : ℕ, Odd q ∧ 2 ^ (2 * L) = 4 + (2 * L) * q := by
  obtain ⟨t, htodd, ht⟩ := odd_seed_quotient hmod hdiv
  let y : ℕ := (2 ^ L - 2) / 2
  have hp := two_pow_mod_four (show 2 ≤ L by omega)
  have hpos : 0 < (2 : ℕ) ^ L := by positivity
  have hy : 2 ^ L = 2 * y + 2 := by
    dsimp [y]
    omega
  have hyodd : Odd y := by
    rw [Nat.odd_iff]
    dsimp [y]
    omega
  refine ⟨t * y, htodd.mul hyodd, ?_⟩
  calc
    2 ^ (2 * L) = (2 ^ L) ^ 2 := by rw [mul_comm 2 L, pow_mul]
    _ = 4 + 2 * (2 ^ L + 2) * y := by rw [hy]; ring
    _ = 4 + (2 * L) * (t * y) := by rw [ht]; ring

/-- If `D ∣ x + 1`, the geometric sum with bases `x` and `-1` has `D` equal terms modulo `D`. -/
private lemma mul_dvd_odd_pow_add_one {x : ℤ} {D : ℕ} (hodd : Odd D)
    (hD : (D : ℤ) ∣ x + 1) : (x + 1) * (D : ℤ) ∣ x ^ D + 1 := by
  have hsub : (D : ℤ) ∣ x - (-1) := by simpa only [sub_neg_eq_add] using hD
  have h := mul_dvd_mul (dvd_geom_sum₂_self hsub) (dvd_refl (x - (-1)))
  rw [geom_sum₂_mul] at h
  simpa only [hodd.neg_pow, one_pow, sub_neg_eq_add, mul_comm (D : ℤ)] using h

private lemma two_pow_add_one_dvd {a t : ℕ} (ht : Odd t) :
    2 ^ a + 1 ∣ 2 ^ (a * t) + 1 := by
  rw [pow_mul]
  simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (2 ^ a) 1

-- Seed preservation uses Lehmer's step from @ivillar's proof `Erdos479.erdos_479.R1.H1`.
private lemma seed_step {L : ℕ} (hL : IsSeed L) :
    IsSeed (2 ^ L + 2) ∧ (2 ^ (2 * L) + 1 ∣ 2 ^ (2 * (2 ^ L + 2)) + 1) := by
  obtain ⟨hmod, hdiv, hprev⟩ := hL
  obtain ⟨t, htodd, ht⟩ := odd_seed_quotient hmod hdiv
  have hp := two_pow_mod_four (show 2 ≤ L by omega)
  have hindex : 2 ^ L + 2 - 1 = 2 ^ L + 1 := by omega
  have hfactor (a : ℕ) (ha : 1 ≤ a) : 2 ^ a + 2 = 2 * (2 ^ (a - 1) + 1) := by
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  refine ⟨⟨by omega, ?_, ?_⟩, ?_⟩
  · obtain ⟨s, hs⟩ := hprev
    have hproduct : Odd ((L - 1) * s) := by
      rw [← hs, Nat.odd_iff]
      omega
    have hsodd := (Nat.odd_mul.mp hproduct).2
    rw [hfactor (2 ^ L + 2) (by omega), hindex, hfactor L (by omega), hs]
    exact mul_dvd_mul_left 2 (two_pow_add_one_dvd hsodd)
  · rw [hindex, ht]
    exact two_pow_add_one_dvd htodd
  · have hindex' : 2 * (2 ^ L + 2) = (2 * L) * t := by
      rw [ht]
      ring
    rw [hindex']
    exact two_pow_add_one_dvd htodd

private lemma seed_congruence {L D : ℕ} (hL : IsSeed L) (hDodd : Odd D)
    (hD : D ∣ 2 ^ (2 * L) + 1) :
    let m := D * (2 ^ (2 * L) + 1)
    (2 : ℤ) ^ m ≡ -(2 ^ (5 * D)) [ZMOD (m : ℤ)] := by
  intro m
  obtain ⟨q, hqodd, hq⟩ := seed_square hL.1 hL.2.1
  let x := (2 : ℤ) ^ (2 * L)
  have hDx : (D : ℤ) ∣ x + 1 := by
    dsimp [x]
    exact_mod_cast hD
  have hm : m = 5 * D + ((2 * L) * D) * q := by
    dsimp [m]
    rw [hq]
    ring
  have hmcast : (m : ℤ) = (x + 1) * D := by
    dsimp [m, x]
    ring
  have hpow : (2 : ℤ) ^ m + 2 ^ (5 * D) = 2 ^ (5 * D) * ((x ^ D) ^ q + 1) := by
    rw [hm, pow_add, pow_mul _ (2 * L * D) q, pow_mul _ (2 * L) D, mul_add, mul_one]
  apply Int.modEq_iff_dvd.mpr
  rw [dvd_sub_comm, sub_neg_eq_add, hpow, hmcast]
  calc
    (x + 1) * (D : ℤ) ∣ x ^ D + 1 := mul_dvd_odd_pow_add_one hDodd hDx
    _ ∣ (x ^ D) ^ q + 1 := by
      simpa only [one_pow] using hqodd.add_dvd_pow_add_pow (x ^ D) 1
    _ ∣ 2 ^ (5 * D) * ((x ^ D) ^ q + 1) := dvd_mul_left _ _

end OMA.Erdos479SeedResidues

open OMA.Erdos479SeedResidues in
theorem OMA.solution : OMA.R_Erdos479_erdos_479_R1_H2_R2.H1 := by
  intro L D hLmod hLdiv hLprev hDmod hD
  have hDodd : Odd D := Nat.odd_iff.mpr hDmod
  have large_seed (a : ℕ) : ∃ s, a < s ∧ IsSeed s ∧ D ∣ 2 ^ (2 * s) + 1 := by
    induction a with
    | zero => exact ⟨L, by omega, ⟨hLmod, hLdiv, hLprev⟩, hD⟩
    | succ a ih =>
      obtain ⟨s, hsa, hs, hsD⟩ := ih
      obtain ⟨hs', hstep⟩ := seed_step hs
      have hgt : s < 2 ^ s := Nat.lt_two_pow_self
      exact ⟨2 ^ s + 2, by omega, hs', hsD.trans hstep⟩
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨s, hsa, hs, hsD⟩ := large_seed a
  refine ⟨D * (2 ^ (2 * s) + 1), seed_congruence hs hDodd hsD, ?_⟩
  have hp : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
  have hm : 2 ^ (2 * s) + 1 ≤ D * (2 ^ (2 * s) + 1) :=
    Nat.le_mul_of_pos_left _ hDodd.pos
  omega
