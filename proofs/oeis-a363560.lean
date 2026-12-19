import OMAStatements.S_oeis_a363560
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open PowerSeries

namespace OeisA363560Proof

open OMA.S_oeis_a363560

private lemma three_eq_zero_ps3 : (3 : PowerSeries (ZMod 3)) = 0 := by
  ext k; rw [show (3 : PowerSeries (ZMod 3)) = C 3 from rfl, coeff_C]
  split_ifs <;> simp [show (3 : ZMod 3) = 0 by decide]

private lemma coeff_X_mul_ps {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    coeff n (X * f) = if n = 0 then 0 else coeff (n - 1) f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (X : PowerSeries R) * coeff j f)]
  cases n with
  | zero => simp [coeff_X]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_eq_single 1]
    · simp [coeff_X]
    · intro i _ hne; simp [coeff_X, hne]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma cancel_coeff0_one (U F G : PowerSeries (ZMod 3))
    (hU0 : coeff 0 U = 1) (h : U * F = U * G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := congrArg (coeff n) h
    rw [coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i U * coeff j F),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i U * coeff j G)] at hn
    conv at hn => lhs; rw [Finset.sum_range_succ']
    conv at hn => rhs; rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, hU0, one_mul] at hn
    have htail :
        ∑ k ∈ Finset.range n, coeff (k + 1) U * coeff (n - (k + 1)) F =
        ∑ k ∈ Finset.range n, coeff (k + 1) U * coeff (n - (k + 1)) G := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ih (n - (k + 1)) (by omega)]
    rw [htail] at hn
    exact add_left_cancel hn

private lemma cancel_X_pow (k : ℕ) (F G : PowerSeries (ZMod 3))
    (h : X ^ k * F = X ^ k * G) : F = G := by
  ext n
  have hn := congrArg (coeff (n + k)) h
  rw [coeff_X_pow_mul', coeff_X_pow_mul'] at hn
  simpa [show k ≤ n + k by omega] using hn

private lemma coeff_one_A {A : PowerSeries ℤ} (hA : IsA363560 A) :
    coeff 1 A = 1 := by
  have h1 := congrArg (coeff 1) hA.2
  rw [map_add, coeff_one, if_neg (by decide : (1 : ℕ) ≠ 0), zero_add,
    coeff_X_mul_ps, if_neg (by decide : (1 : ℕ) ≠ 0)] at h1
  simp only [Nat.sub_self, map_add] at h1
  have h0 : coeff 0 A = 1 := hA.1
  have hA20 : coeff 0 (A ^ 2) = 1 := by
    rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, h0]
    norm_num
  have hA90 : coeff 0 (A ^ 9) = 1 := by
    rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, h0]
    norm_num
  have hA31 : coeff 1 (A ^ 3) = 3 * coeff 1 A := by
    rw [show A ^ 3 = A * (A * A) by ring, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i A * coeff j (A * A))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, h0, one_mul]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i A * coeff j A),
      coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, h0]
    ring
  rw [hA31, h0, hA20, hA90] at h1
  omega

private lemma coeff_pow_zero_of_not_seven_dvd (z : PowerSeries (ZMod 3))
    {N : ℕ} (hz : ∀ j < N, ¬ (7 ∣ j) → coeff j z = 0) :
    ∀ r : ℕ, ∀ m < N, ¬ (7 ∣ m) → coeff m (z ^ r) = 0 := by
  intro r
  induction r with
  | zero =>
    intro m _ hnd
    rw [pow_zero, coeff_one, if_neg]
    intro hm; subst hm; exact hnd (dvd_zero 7)
  | succ r ih =>
    intro m hm hnd
    rw [pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (z ^ r) * coeff j z)]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hi7 : 7 ∣ i
    · have hmi7 : ¬ (7 ∣ m - i) := by
        intro h
        apply hnd
        have : i + (m - i) = m := by omega
        rw [← this]
        exact dvd_add hi7 h
      rw [hz (m - i) (by omega) hmi7, mul_zero]
    · rw [ih i (by omega) hi7, zero_mul]

private lemma z_eq_one_add_X7_z7 {A : PowerSeries ℤ} (hA : IsA363560 A) :
    let Z : PowerSeries (ZMod 3) :=
      mk fun n => ((coeff (n + 1) A : ℤ) : ZMod 3)
    Z = 1 + X ^ 7 * Z ^ 7 := by
  intro Z
  let phi : PowerSeries ℤ →+* PowerSeries (ZMod 3) := map (Int.castRingHom (ZMod 3))
  have hA3_eq : phi A = 1 + X * Z := by
    ext n
    cases n with
    | zero =>
      simp [phi, hA.1]
    | succ n =>
      simp [phi, Z]
  have hcube : ∀ f : PowerSeries (ZMod 3), (1 + f) ^ 3 = 1 + f ^ 3 := by
    intro f
    calc (1 + f) ^ 3 = 1 + f ^ 3 + 3 * (f + f ^ 2) := by ring
      _ = 1 + f ^ 3 := by rw [three_eq_zero_ps3, zero_mul, add_zero]
  have hpow9 : ∀ f : PowerSeries (ZMod 3), (1 + f) ^ 9 = 1 + f ^ 9 := by
    intro f
    rw [show (1 + f) ^ 9 = ((1 + f) ^ 3) ^ 3 by ring, hcube, hcube]
    ring
  have hphi_eq : (phi A) ^ 3 = 1 + X * (phi A + (phi A) ^ 2 + (phi A) ^ 9) := by
    have h := congrArg phi hA.2
    simp only [map_pow, map_add, map_one, map_mul] at h
    dsimp only [phi] at h
    rw [map_X] at h
    exact h
  rw [hA3_eq] at hphi_eq
  set Y : PowerSeries (ZMod 3) := X * Z
  rw [hcube Y, hpow9 Y] at hphi_eq
  have hsum_id : (1 + Y) + (1 + Y) ^ 2 + (1 + Y ^ 9) = Y ^ 2 + Y ^ 9 := by
    calc (1 + Y) + (1 + Y) ^ 2 + (1 + Y ^ 9)
        = Y ^ 2 + Y ^ 9 + 3 * (1 + Y) := by ring
      _ = Y ^ 2 + Y ^ 9 := by rw [three_eq_zero_ps3, zero_mul, add_zero]
  rw [hsum_id] at hphi_eq
  have hY3 : Y ^ 3 = X * (Y ^ 2 + Y ^ 9) := add_left_cancel hphi_eq
  have hZ0 : coeff 0 Z = 1 := by
    simp [Z, coeff_one_A hA]
  have hZ20 : coeff 0 (Z ^ 2) = 1 := by
    rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, hZ0]
    norm_num
  have hX3Z2 : X ^ 3 * (Z ^ 2 * Z) =
      X ^ 3 * (Z ^ 2 * (1 + X ^ 7 * Z ^ 7)) := by
    calc X ^ 3 * (Z ^ 2 * Z) = Y ^ 3 := by dsimp only [Y]; ring
      _ = X * (Y ^ 2 + Y ^ 9) := hY3
      _ = X ^ 3 * (Z ^ 2 * (1 + X ^ 7 * Z ^ 7)) := by dsimp only [Y]; ring
  have hZ2 : Z ^ 2 * Z = Z ^ 2 * (1 + X ^ 7 * Z ^ 7) :=
    cancel_X_pow 3 _ _ hX3Z2
  exact cancel_coeff0_one (Z ^ 2) _ _ hZ20 hZ2

private lemma coeff_Z_zero_of_not_seven_dvd {A : PowerSeries ℤ} (hA : IsA363560 A) :
    ∀ m : ℕ, ¬ (7 ∣ m) → ((coeff (m + 1) A : ℤ) : ZMod 3) = 0 := by
  let Z : PowerSeries (ZMod 3) :=
    mk fun n => ((coeff (n + 1) A : ℤ) : ZMod 3)
  have hZeq : Z = 1 + X ^ 7 * Z ^ 7 := z_eq_one_add_X7_z7 hA
  intro m
  suffices h : ¬ (7 ∣ m) → coeff m Z = 0 by simpa [Z] using h
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hnd
    rw [hZeq, map_add, coeff_one, coeff_X_pow_mul']
    have hm0 : m ≠ 0 := fun h => hnd (h ▸ dvd_zero 7)
    rw [if_neg hm0, zero_add]
    by_cases h7 : 7 ≤ m
    · rw [if_pos h7]
      have hnd' : ¬ (7 ∣ m - 7) := by
        intro h; apply hnd
        have : m = (m - 7) + 7 := by omega
        rw [this]; exact dvd_add h (dvd_refl 7)
      exact coeff_pow_zero_of_not_seven_dvd Z (fun j hj => ih j hj) 7 (m - 7) (by omega) hnd'
    · rw [if_neg h7]

end OeisA363560Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a363560.main := by
  intro A hA n hn hmod7
  change coeff n A ≡ 0 [ZMOD ((3 : ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  have hnd : ¬ (7 ∣ n - 1) := by omega
  have h := OeisA363560Proof.coeff_Z_zero_of_not_seven_dvd hA (n - 1) hnd
  rwa [show n - 1 + 1 = n by omega] at h
