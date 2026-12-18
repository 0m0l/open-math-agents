import OMAReductions.R_oeis_a227864_R1_H2_R1_H2_R1
import Mathlib

/-! Standalone proof of oeis-a227864.R1.H2.R1.H2.R1.H1:
excludes j ≡ 8 (mod 11) via 47 ∣ p_j, j ≡ 4 (mod 83232) via 257 ∣ Q_4 and p_4 ∣ p_j,
and j ≡ 20 (mod 260) via 81619 ∣ p_j, forcing j ≥ 24 across all three surviving classes mod 20. -/

namespace A227864.DyadicPellIndex

open Pell Pell.Solution₁
open scoped QuadraticAlgebra

private def u : Solution₁ 2 := .mk 3 2 (by decide)

private theorem binary_pow_eq {G : Type*} [Monoid G] (x : G) (k : ℕ) :
    npowBinRec k x = x ^ k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem grows : StrictMono (fun n : ℕ => (u ^ n).y) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have px := x_pow_pos (a := u) (by decide) n
  have py : 0 ≤ (u ^ n).y := by
    cases n with
    | zero => simp
    | succ k => exact (y_pow_succ_pos (a := u) (by decide) (by decide) k).le
  rw [pow_succ, y_mul]
  change (u ^ n).y < (u ^ n).x * 2 + (u ^ n).y * 3
  omega

private theorem y_nonneg (n : ℕ) : 0 ≤ (u ^ n).y := by
  cases n with
  | zero => simp
  | succ k => exact (y_pow_succ_pos (a := u) (by decide) (by decide) k).le

private theorem y_ge_four {j : ℕ} (hj : 4 ≤ j) : 627013566048 ≤ (u ^ (2 ^ j)).y.toNat := by
  have hle : (u ^ (2 ^ 4)).y ≤ (u ^ (2 ^ j)).y :=
    grows.monotone (Nat.pow_le_pow_right (by decide) hj)
  have h4 : (u ^ (2 ^ 4)).y = 627013566048 := by decide
  omega

private def modRing (m : ℕ) : Solution₁ 2 →* QuadraticAlgebra (ZMod m) 2 0 where
  toFun z := ⟨z.x, z.y⟩
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext <;> simp [x_mul, y_mul]
    ring

/-! ### Part 1: 47 ∣ p_j for j ≡ 8 (mod 11) -/

private def seed47 : QuadraticAlgebra (ZMod 47) 2 0 := ⟨5, 23⟩

private theorem at_8_mod47 : modRing 47 (u ^ (2 ^ 8)) = seed47 := by
  rw [map_pow, ← binary_pow_eq]
  decide +kernel

private theorem ord_seed47 : seed47 ^ 23 = 1 := by
  rw [← binary_pow_eq]
  decide +kernel

private theorem cycle47 (k : ℕ) : modRing 47 (u ^ (2 ^ (8 + 11 * k))) = seed47 := by
  induction k with
  | zero => simpa using at_8_mod47
  | succ k ih =>
    rw [show 8 + 11 * (k + 1) = (8 + 11 * k) + 11 by omega, pow_add, pow_mul, map_pow, ih]
    exact (pow_eq_pow_of_modEq (by decide : 2 ^ 11 ≡ 1 [MOD 23]) ord_seed47).trans (pow_one _)

private theorem ne_eight_mod11 {j : ℕ} (hj : 4 ≤ j) (hp : (2 * (u ^ (2 ^ j)).y.toNat + 1).Prime) :
    j % 11 ≠ 8 := by
  intro hres
  have hidx : j = 8 + 11 * (j / 11) := by omega
  have hc := congrArg QuadraticAlgebra.im (cycle47 (j / 11))
  rw [← hidx] at hc
  change ((u ^ (2 ^ j)).y : ZMod 47) = 23 at hc
  have hdvd : 47 ∣ 2 * (u ^ (2 ^ j)).y.toNat + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ 47).mp
    push_cast
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (y_nonneg _), hc]
    decide
  have hlt : 47 < 2 * (u ^ (2 ^ j)).y.toNat + 1 := by
    have := y_ge_four hj
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd (by decide) hlt hp

/-! ### Part 2: j ≡ 4 (mod 83232) via 257 ∣ Q_4 and p_4 ∣ p_j -/

private abbrev p4Mod : ℕ := 1254027132097
private def seedP4 : QuadraticAlgebra (ZMod p4Mod) 2 0 := ⟨886731088897, 627013566048⟩

private theorem at_4_modP4 : modRing p4Mod (u ^ (2 ^ 4)) = seedP4 := by
  rw [map_pow, ← binary_pow_eq]
  decide +kernel

private theorem ord_seedP4 : seedP4 ^ 6531391313 = 1 := by
  rw [← binary_pow_eq]
  decide +kernel

private theorem per_P4 : 2 ^ 83232 ≡ 1 [MOD 6531391313] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [← binary_pow_eq]
  decide +kernel

private theorem cycleP4 (k : ℕ) : modRing p4Mod (u ^ (2 ^ (4 + 83232 * k))) = seedP4 := by
  induction k with
  | zero => simpa using at_4_modP4
  | succ k ih =>
    rw [show 4 + 83232 * (k + 1) = (4 + 83232 * k) + 83232 by omega, pow_add, pow_mul, map_pow, ih]
    exact (pow_eq_pow_of_modEq per_P4 ord_seedP4).trans (pow_one _)

private theorem ne_four_mod83232 {j : ℕ} (hq : (u ^ (2 ^ j)).x.toNat.Prime)
    (hp : (2 * (u ^ (2 ^ j)).y.toNat + 1).Prime) : j % 83232 ≠ 4 := by
  intro hres
  have hidx : j = 4 + 83232 * (j / 83232) := by omega
  by_cases hk0 : j / 83232 = 0
  · have hj4 : j = 4 := by omega
    subst hj4
    exact (Nat.not_prime_of_dvd_of_lt (m := 257) (by decide) (by decide) (by decide)) hq
  · have hstrict : (u ^ (2 ^ 4)).y < (u ^ (2 ^ j)).y :=
      grows (Nat.pow_lt_pow_right (by decide) (by omega : 4 < j))
    have h4 : (u ^ (2 ^ 4)).y = 627013566048 := by decide
    have hc := congrArg QuadraticAlgebra.im (cycleP4 (j / 83232))
    rw [← hidx] at hc
    change ((u ^ (2 ^ j)).y : ZMod p4Mod) = 627013566048 at hc
    have hdvd : p4Mod ∣ 2 * (u ^ (2 ^ j)).y.toNat + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ p4Mod).mp
      push_cast
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (y_nonneg _), hc]
      decide +kernel
    have hlt : p4Mod < 2 * (u ^ (2 ^ j)).y.toNat + 1 := by
      change 1254027132097 < _
      omega
    exact Nat.not_prime_of_dvd_of_lt hdvd (by decide) hlt hp

/-! ### Part 3: 81619 ∣ p_j for j ≡ 20 (mod 260) -/

private def seed81619 : QuadraticAlgebra (ZMod 81619) 2 0 := ⟨52295, 40809⟩

private theorem at_20_mod81619 : modRing 81619 (u ^ (2 ^ 20)) = seed81619 := by
  rw [map_pow, ← binary_pow_eq]
  decide +kernel

private theorem ord_seed81619 : seed81619 ^ 2915 = 1 := by
  rw [← binary_pow_eq]
  decide +kernel

private theorem per_81619 : 2 ^ 260 ≡ 1 [MOD 2915] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [← binary_pow_eq]
  decide +kernel

private theorem cycle81619 (k : ℕ) : modRing 81619 (u ^ (2 ^ (20 + 260 * k))) = seed81619 := by
  induction k with
  | zero => simpa using at_20_mod81619
  | succ k ih =>
    rw [show 20 + 260 * (k + 1) = (20 + 260 * k) + 260 by omega, pow_add, pow_mul, map_pow, ih]
    exact (pow_eq_pow_of_modEq per_81619 ord_seed81619).trans (pow_one _)

private theorem ne_twenty_mod260 {j : ℕ} (hj : 4 ≤ j) (hp : (2 * (u ^ (2 ^ j)).y.toNat + 1).Prime) :
    j % 260 ≠ 20 := by
  intro hres
  have hidx : j = 20 + 260 * (j / 260) := by omega
  have hc := congrArg QuadraticAlgebra.im (cycle81619 (j / 260))
  rw [← hidx] at hc
  change ((u ^ (2 ^ j)).y : ZMod 81619) = 40809 at hc
  have hdvd : 81619 ∣ 2 * (u ^ (2 ^ j)).y.toNat + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ 81619).mp
    push_cast
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (y_nonneg _), hc]
    decide +kernel
  have hlt : 81619 < 2 * (u ^ (2 ^ j)).y.toNat + 1 := by
    have := y_ge_four hj
    linarith
  exact Nat.not_prime_of_dvd_of_lt hdvd (by decide) hlt hp

end A227864.DyadicPellIndex

theorem OMA.solution : OMA.R_oeis_a227864_R1_H2_R1_H2_R1.H1 := by
  intro j hj hmod
  dsimp only
  intro hqp hpp
  have h11 := A227864.DyadicPellIndex.ne_eight_mod11 hj hpp
  have h83232 := A227864.DyadicPellIndex.ne_four_mod83232 hqp hpp
  have h260 := A227864.DyadicPellIndex.ne_twenty_mod260 hj hpp
  exact ⟨by omega, h11, h83232, h260⟩
-- Post-merge submission for merged reduction PR 152881.
