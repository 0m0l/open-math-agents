import OMAReductions.R_mo_144208_R1_H4_R1
import Mathlib

-- Reduction mo-144208.R1.H4.R1.H1.R1 of step mo-144208.R1.H4.R1.H1
-- Credit: @vikrant1998

namespace PowerSumModThree

open Finset
open OMA.R_mo_144208_R1_H4_R1



private theorem three_blocks (M d : ℕ) :
    (∑ k ∈ range (3 * M), (k : ℤ) ^ d) = (∑ k ∈ range M, (k : ℤ) ^ d) +
      (∑ k ∈ range M, ((k : ℤ) + M) ^ d) +
      (∑ k ∈ range M, ((k : ℤ) + 2 * M) ^ d) := by

  rw [show 3 * M = (M + M) + M by omega, sum_range_add, sum_range_add]
  simp only [Nat.cast_add]
  have h (k : ℕ) : (M : ℤ) + M + k = k + 2 * M := by ring
  simp_rw [h, add_comm (M : ℤ)]

private theorem pointwise_three (M d k : ℕ) (hM : (3 : ℤ) ∣ M) :
    (3 : ℤ) * M ∣ ((k : ℤ) + M) ^ d + ((k : ℤ) + 2 * M) ^ d - 2 * (k : ℤ) ^ d := by
  have h1 := sq_dvd_add_pow_sub_sub (M : ℤ) (k : ℤ) d
  have h2 := sq_dvd_add_pow_sub_sub (2 * (M : ℤ)) (k : ℤ) d
  obtain ⟨u, hu⟩ := hM
  have hm1 : (3 : ℤ) * M ∣ (M : ℤ) ^ 2 := ⟨u, by rw [hu]; ring⟩
  have hm2 : (3 : ℤ) * M ∣ (2 * (M : ℤ)) ^ 2 := ⟨4 * u, by rw [hu]; ring⟩
  apply dvd_of_eq _ _ _ (dvd_add (dvd_add (hm1.trans h1) (hm2.trans h2))
    (dvd_mul_right ((3 : ℤ) * M) ((k : ℤ) ^ (d - 1) * d)))
  ring

private theorem three_block_lift (M d : ℕ) (hM : (3 : ℤ) ∣ M) :
    (3 : ℤ) * M ∣ (∑ k ∈ range (3 * M), (k : ℤ) ^ d) - 3 * (∑ k ∈ range M, (k : ℤ) ^ d) := by
  have h := Finset.dvd_sum (s := range M) fun k _ => pointwise_three M d k hM
  apply dvd_of_eq _ _ _ h
  rw [three_blocks, sum_sub_distrib, sum_add_distrib, ← mul_sum]

  ring

theorem base_block (t d : ℕ) (hd : Even d) (hd0 : d ≠ 0) :
    (3 : ℤ) ^ (t + 1) ∣ (∑ k ∈ range (3 ^ (t + 1)), (k : ℤ) ^ d) + 3 ^ t := by
  induction t with
  | zero =>
      simp only [zero_add, pow_one, pow_zero]

      rw [show (3 : ℕ) = 2 + 1 by decide, sum_range_succ, sum_range_succ, sum_range_succ,
        sum_range_zero]
      norm_num [zero_pow hd0]
      obtain ⟨j, hj⟩ := hd
      rw [hj, ← two_mul, pow_mul]
      have hh : (3 : ℤ) ∣ (4 : ℤ) ^ j - 1 :=
        (show (3 : ℤ) ∣ 4 - 1 by norm_num).trans
          (by simpa using sub_dvd_pow_sub_pow (4 : ℤ) 1 j)
      exact dvd_of_eq _ _ _ (dvd_add hh (show (3 : ℤ) ∣ 3 by simp)) (by ring)
  | succ t ih =>
      have h := three_block_lift (3 ^ (t + 1)) d
        (by push_cast; exact pow_dvd_pow 3 (by omega : 1 ≤ t + 1))
      push_cast at h
      rw [← pow_succ', ← pow_succ'] at h
      have hh := mul_dvd_mul_left (3 : ℤ) ih
      rw [← pow_succ'] at hh
      exact dvd_of_eq _ _ _ (dvd_add h hh) (by
        rw [pow_succ']
        ring)

theorem translated_blocks (M d u : ℕ) :
    (M : ℤ) ∣ (∑ k ∈ range (M * u), (k : ℤ) ^ d) - u * (∑ k ∈ range M, (k : ℤ) ^ d) := by
  induction u with
  | zero => simp
  | succ u ih =>
      have hs : (∑ k ∈ range (M * (u + 1)), (k : ℤ) ^ d) = (∑ k ∈ range (M * u), (k : ℤ) ^ d) +
          ∑ k ∈ range M, ((k : ℤ) + M * u) ^ d := by

        rw [Nat.mul_succ, sum_range_add]
        congr 1
        apply sum_congr rfl
        intro k hk
        push_cast
        ring
      have ht : (M : ℤ) ∣ (∑ k ∈ range M, ((k : ℤ) + M * u) ^ d) - (∑ k ∈ range M, (k : ℤ) ^ d) := by

        rw [← sum_sub_distrib]
        apply dvd_sum
        intro k hk
        exact (dvd_mul_right _ _).trans (shift_dvd ((M : ℤ) * u) k d)
      apply dvd_of_eq _ _ _ (dvd_add ih ht)
      rw [hs]
      push_cast
      ring

theorem even_blocks (t d u : ℕ) (hd : Even d) (hd0 : d ≠ 0) :
    (3 : ℤ) ^ (t + 1) ∣ (∑ k ∈ range (3 ^ (t + 1) * u), (k : ℤ) ^ d) + u * 3 ^ t := by
  have h := translated_blocks (3 ^ (t + 1)) d u
  push_cast at h
  exact dvd_of_eq _ _ _ (dvd_add h (dvd_mul_of_dvd_right (base_block t d hd hd0) (u : ℤ)))
    (by ring)

private theorem linear_block (t u : ℕ) :
    (3 : ℤ) ^ (t + 1) ∣ (∑ k ∈ range (3 ^ (t + 1) * u), (k : ℤ) ^ 1) := by
  let M : ℕ := 3 ^ (t + 1) * u
  have hd : (3 : ℤ) ^ (t + 1) ∣ (M : ℤ) := by
    dsimp [M]
    exact dvd_mul_right _ _
  have hsum := congrArg (fun x : ℕ => (x : ℤ)) (sum_range_id_mul_two M)
  push_cast at hsum
  have he : (∑ k ∈ range M, (k : ℤ) ^ 1) * 2 = (M : ℤ) * (M - 1 : ℕ) := by
    simpa using hsum
  have htwo : (3 : ℤ) ^ (t + 1) ∣ (∑ k ∈ range M, (k : ℤ) ^ 1) * 2 := he ▸ dvd_mul_of_dvd_left hd ((M - 1 : ℕ) : ℤ)
  have ho : Odd ((3 : ℤ) ^ (t + 1)) := (by decide : Odd (3 : ℤ)).pow
  obtain ⟨k, hk⟩ := ho
  exact dvd_of_eq _ _ _ (dvd_sub (dvd_mul_of_dvd_right htwo (k + 1))
    (dvd_mul_right ((3 : ℤ) ^ (t + 1)) ((∑ k ∈ range M, (k : ℤ) ^ 1)))) (by rw [hk]; ring)

private theorem pow_eq_one (z : ℤ) (b : ℕ) (h : z ∣ b) (d : ℕ) :
    z ∣ ((b : ℤ) + 1) ^ d - 1 := by
  have hh := shift_dvd (b : ℤ) 1 d
  rw [one_pow, add_comm 1] at hh
  exact h.trans hh

theorem linear_even_impossible (b c n : ℕ) (hb : 0 < b) (hc0 : 0 < c) (hc : Even c)
    (hn : 2 ≤ n) :
    (∑ k ∈ Icc 1 n, k ^ 1) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro he
  have hz := congrArg (fun x : ℕ => (x : ℤ)) he
  simp only [Nat.cast_pow] at hz
  rw [icc_eq_P _ _ (by decide), icc_eq_P _ _ hc0] at hz
  change (∑ k ∈ range (n + 1), (k : ℤ) ^ 1) ^ b = (∑ k ∈ range (n + 1), (k : ℤ) ^ c) at hz
  let N := if n % 3 = 0 then n else if n % 3 = 1 then n - 1 else n + 1
  have hN0 : N ≠ 0 := by dsimp [N]; split <;> (first | omega | split <;> omega)
  have hN3 : 3 ∣ N := by dsimp [N]; split <;> (first | omega | split <;> omega)
  have hPos : n + 1 = N ∨ n + 1 = N + 1 ∨ n + 1 = N + 2 := by
    dsimp [N]
    split <;> (first | omega | split <;> omega)
  obtain ⟨t, u, hu, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 3 (by decide)
  cases t with
  | zero =>
      simp only [pow_zero, one_mul] at hN
      exact hu (hN ▸ hN3)
  | succ t =>
      let D : ℤ := 3 ^ (t + 1)
      have hD : D ∣ (N : ℤ) := by
        rw [hN]
        push_cast
        exact dvd_mul_right _ _
      have hl : D ∣ (∑ k ∈ range N, (k : ℤ) ^ 1) := by
        rw [hN]
        exact linear_block t u
      have hr : D ∣ (∑ k ∈ range N, (k : ℤ) ^ c) + (u : ℤ) * 3 ^ t := by
        rw [hN]
        exact even_blocks t c u hc hc0.ne'
      have hNu : ¬ D ∣ (u : ℤ) * 3 ^ t := by
        intro hh
        dsimp [D] at hh
        rw [pow_succ, mul_comm (u : ℤ)] at hh
        have h3 := (mul_dvd_mul_iff_left (pow_ne_zero t (by decide : (3 : ℤ) ≠ 0))).mp hh
        exact hu (by exact_mod_cast h3)
      have hzN (d : ℕ) (hd : d ≠ 0) : D ∣ (N : ℤ) ^ d :=
        hD.trans (dvd_pow_self _ hd)
      have hshift (d : ℕ) : D ∣ ((N : ℤ) + 1) ^ d - 1 := pow_eq_one D N hD d
      have hp (d : ℕ) (hd : d ≠ 0) : D ∣ (∑ k ∈ range (N + 1), (k : ℤ) ^ d) - (∑ k ∈ range N, (k : ℤ) ^ d) := by

        rw [sum_range_succ, add_sub_cancel_left]
        exact hzN d hd
      have hpp (d : ℕ) (hd : d ≠ 0) : D ∣ (∑ k ∈ range (N + 2), (k : ℤ) ^ d) - (∑ k ∈ range N, (k : ℤ) ^ d) - 1 := by
        have h := dvd_add (hp d hd) (hshift d)
        apply dvd_of_eq _ _ _ h
        have e : (∑ k ∈ range (N + 2), (k : ℤ) ^ d) = (∑ k ∈ range (N + 1), (k : ℤ) ^ d) + ((N : ℤ) + 1) ^ d := by

          rw [show N + 2 = (N + 1) + 1 by omega, sum_range_succ, Nat.cast_add, Nat.cast_one]
        rw [e]
        ring
      rcases hPos with hpos | hpos | hpos
      · rw [hpos] at hz
        have hh := hl.trans (dvd_pow_self _ hb.ne')
        rw [hz] at hh
        exact hNu (dvd_of_eq _ _ _ (dvd_sub hr hh) (by ring))
      · rw [hpos] at hz
        have hL : D ∣ (∑ k ∈ range (N + 1), (k : ℤ) ^ 1) :=
          dvd_of_eq _ _ _ (dvd_add (hp 1 (by decide)) hl) (by ring)
        have hh := hL.trans (dvd_pow_self _ hb.ne')
        rw [hz] at hh
        exact hNu (dvd_of_eq _ _ _ (dvd_add (dvd_sub hr hh) (hp c hc0.ne')) (by ring))
      · rw [hpos] at hz
        have hL : D ∣ (∑ k ∈ range (N + 2), (k : ℤ) ^ 1) - 1 :=
          dvd_of_eq _ _ _ (dvd_add (hpp 1 (by decide)) hl) (by ring)
        have hh := hL.trans (sub_dvd_pow_sub_pow ((∑ k ∈ range (N + 2), (k : ℤ) ^ 1)) 1 b)
        rw [hz, one_pow] at hh
        exact hNu (dvd_of_eq _ _ _ (dvd_add (dvd_sub hr hh) (hpp c hc0.ne')) (by ring))


end PowerSumModThree

namespace PowerSumLinearOdd

open Finset
open OMA.R_mo_144208_R1_H4_R1

private theorem triangular_residue (i m : ℕ) :
    (∑ k ∈ Icc 1 (2 ^ (i + 3) * m + 1), k ^ 1) =
      1 + 2 ^ (i + 2) * m * (2 ^ (i + 3) * m + 3) := by
  have h := sum_one (2 ^ (i + 3) * m + 1)
  have e : (2 ^ (i + 3) * m + 1) * (2 ^ (i + 3) * m + 1 + 1) =
      (1 + 2 ^ (i + 2) * m * (2 ^ (i + 3) * m + 3)) * 2 := by
    rw [show i + 3 = (i + 2) + 1 by omega, pow_succ]
    ring
  omega

theorem linear_odd_excluded_one_mod_eight (b c n : ℕ)
    (hb : Odd b) (hc : Odd c) (hc3 : 3 ≤ c) (hn : 5 ≤ n) (hmod : n % 8 = 1) :
    (∑ k ∈ Icc 1 n, k ^ 1) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c := by
  intro h
  obtain ⟨i, m, hm, rfl⟩ := decomp8 n hn hmod
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
  simp only [Nat.cast_pow] at hZ
  rw [triangular_residue, icc_eq_P _ _ (by omega), P_succ c (2 ^ (i + 3) * m + 1)] at hZ
  push_cast at hZ
  let N : ℤ := 2 ^ (i + 3) * m
  let U : ℤ := (m : ℤ) * (N + 3)
  let X : ℤ := 2 ^ (i + 2) * U
  let D : ℤ := 2 ^ (i + 3)
  let Y : ℤ := ∑ k ∈ range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ c
  have he : (1 + X) ^ b = Y + (N + 1) ^ c := by
    change (1 + 2 ^ (i + 2) * ((m : ℤ) * (N + 3))) ^ b = Y + (N + 1) ^ c
    simpa [N, Y, mul_assoc] using hZ
  have hY : D ∣ Y :=
    (pow_dvd_pow 2 (by omega)).trans (F3 i c m hc hc3)
  have hN : D ∣ N := dvd_mul_right _ _
  have hE : D ∣ (N + 1) ^ c - 1 := by
    have hh := shift_dvd N 1 c
    rw [one_pow, add_comm 1] at hh
    exact hN.trans hh
  have hR : D ∣ (1 + X) ^ b - 1 := by
    rw [he]
    simpa [add_sub_assoc] using dvd_add hY hE
  have hQ : D ∣ X ^ 2 := by
    have hh : (2 : ℤ) ^ (i + 2) ∣ X := dvd_mul_right _ _
    have hv := mul_dvd_mul hh hh
    rw [← pow_add, ← sq] at hv
    exact (pow_dvd_pow 2 (by omega)).trans hv
  have hP := hQ.trans (sq_dvd_add_pow_sub_sub X (1 : ℤ) b)
  rw [one_pow, one_mul, one_pow] at hP
  have hL : D ∣ (X * b) := by
    have hh := dvd_sub hR hP
    exact dvd_of_eq _ _ _ hh (by ring)
  have hmz : Odd (m : ℤ) := by exact_mod_cast hm
  have hbz : Odd (b : ℤ) := by exact_mod_cast hb
  have hU : Odd U := by
    have hN2 : (2 : ℤ) ∣ N := (pow_dvd_pow 2 (by omega : 1 ≤ i + 3)).trans hN
    obtain ⟨k, hk⟩ := hN2
    exact hmz.mul ⟨k + 1, by rw [hk]; ring⟩
  have hOdd := hU.mul hbz
  have hZ0 : D ∣ (U * (b : ℤ)) * 2 ^ (i + 2) := dvd_of_eq _ _ _ hL (by
    dsimp [X]
    ring)
  exact (not_dvd_of (i + 2) _ _ hOdd (by simp)) hZ0


end PowerSumLinearOdd

namespace OMA.R_mo_144208_R1_H4_R1_H1_R1

open Finset
open OMA.R_mo_144208_R1_H4_R1

lemma endpoint_residue (i m a : ℕ) :
    (2 : ℤ) ^ (i + 3) ∣ ((2 : ℤ) ^ (i + 3) * m + 1) ^ a - 1 := by
  have h := shift_dvd ((2 : ℤ) ^ (i + 3) * m) 1 a
  rw [one_pow, add_comm 1] at h
  exact (dvd_mul_right _ _).trans h

lemma sum_residue (i m a : ℕ) (ha : 2 ≤ a) :
    (2 : ℤ) ^ (i + 3) ∣
      (∑ k ∈ range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ a) -
        (if Even a then (m : ℤ) * 2 ^ (i + 2) else 0) := by
  rcases Nat.even_or_odd a with he | ho
  · simpa [he, show i + 1 + 2 = i + 3 by omega, show i + 1 + 1 = i + 2 by omega]
      using YE (i + 1) a m he (by omega)
  · have hne : ¬ Even a := by
      obtain ⟨j, hj⟩ := ho
      rintro ⟨k, hk⟩
      omega
    rw [if_neg hne, sub_zero]
    exact (pow_dvd_pow 2 (by omega)).trans (F3 i a m ho (by
      obtain ⟨k, hk⟩ := ho
      omega))

lemma power_residue (i b : ℕ) (z : ℤ) (hz : (2 : ℤ) ^ (i + 2) ∣ z - 1) :
    (2 : ℤ) ^ (i + 3) ∣ (z ^ b - 1) - (z - 1) * b := by
  have h := sq_dvd_add_pow_sub_sub (z - 1) 1 b
  have h' : (2 : ℤ) ^ (i + 3) ∣ (z - 1)^2 := by
    have hh := mul_dvd_mul hz hz
    rw [← pow_add, ← sq] at hh
    exact (pow_dvd_pow 2 (by omega)).trans hh
  apply dvd_of_eq _ _ _ (h'.trans h)
  simp
  ring

lemma parity_obstruction (a b c i m : ℕ) (hm : Odd m) (ha : 0 < a) (hc : 2 ≤ c)
    (h : (∑ k ∈ Icc 1 (2 ^ (i + 3) * m + 1), k ^ a) ^ b =
      ∑ k ∈ Icc 1 (2 ^ (i + 3) * m + 1), k ^ c) :
    (Even b → Odd c) ∧ (Odd b → 2 ≤ a → (Even a ↔ Even c)) := by
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
  simp only [Nat.cast_pow] at hZ
  rw [icc_eq_P _ _ ha, icc_eq_P _ _ (by omega),
    P_succ a (2 ^ (i + 3) * m + 1), P_succ c (2 ^ (i + 3) * m + 1)] at hZ
  have hn : ((2 ^ (i + 3) * m + 1 : ℕ) : ℤ) = (2 : ℤ) ^ (i + 3) * m + 1 := by
    push_cast
    ring
  rw [hn] at hZ
  let X : ℤ := ∑ k ∈ range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ a
  let Y : ℤ := ∑ k ∈ range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ c
  let A : ℤ := ((2 : ℤ) ^ (i + 3) * m + 1) ^ a
  let C : ℤ := ((2 : ℤ) ^ (i + 3) * m + 1) ^ c
  change (X + A) ^ b = Y + C at hZ
  have hA : (2 : ℤ) ^ (i + 3) ∣ A - 1 := endpoint_residue i m a
  have hC : (2 : ℤ) ^ (i + 3) ∣ C - 1 := endpoint_residue i m c
  have hX : (2 : ℤ) ^ (i + 2) ∣ X := F1 i a m ha
  have hZ0 : (2 : ℤ) ^ (i + 2) ∣ X + A - 1 := by
    have hh := dvd_add hX ((pow_dvd_pow 2 (by omega)).trans hA)
    simpa [add_sub_assoc] using hh
  have hP := power_residue i b (X + A) hZ0
  rw [hZ] at hP
  have hCombined : (2 : ℤ) ^ (i + 3) ∣ Y - X * b := by
    have hh := dvd_sub hP (dvd_sub hC (dvd_mul_of_dvd_left hA (b : ℤ)))
    exact dvd_of_eq _ _ _ hh (by ring)
  have hmz : Odd (m : ℤ) := by exact_mod_cast hm
  have hUnit : ¬ (2 : ℤ) ^ (i + 3) ∣ (m : ℤ) * 2 ^ (i + 2) :=
    not_dvd_of (i + 2) _ _ hmz (by simp)
  constructor
  · intro hb
    rcases Nat.even_or_odd c with he | ho
    · exfalso
      obtain ⟨k, hk⟩ := hb
      have hx : (2 : ℤ) ^ (i + 3) ∣ X * (b : ℤ) := by
        obtain ⟨r, hr⟩ := hX
        refine ⟨r * k, ?_⟩
        rw [hk, hr]
        push_cast
        ring
      have hy : (2 : ℤ) ^ (i + 3) ∣ Y := by
        have hh := dvd_add hCombined hx
        exact dvd_of_eq _ _ _ hh (by ring)
      have hh := sum_residue i m c hc
      rw [if_pos he] at hh
      exact hUnit (dvd_of_eq _ _ _ (dvd_sub hy hh) (by ring))
    · exact ho
  · intro hb ha2
    obtain ⟨k, hk⟩ := hb
    have hx : (2 : ℤ) ^ (i + 3) ∣ X * ((b : ℤ) - 1) := by
      obtain ⟨r, hr⟩ := hX
      refine ⟨r * k, ?_⟩
      rw [hk, hr]
      push_cast
      ring
    have heq : (2 : ℤ) ^ (i + 3) ∣ Y - X :=
      dvd_of_eq _ _ _ (dvd_add hCombined hx) (by ring)
    have hu : (2 : ℤ) ^ (i + 3) ∣
        (if Even c then (m : ℤ) * 2 ^ (i + 2) else 0) -
        (if Even a then (m : ℤ) * 2 ^ (i + 2) else 0) :=
      dvd_of_eq _ _ _ (dvd_add (dvd_sub heq (sum_residue i m c hc))
        (sum_residue i m a ha2)) (by ring)
    by_cases hae : Even a <;> by_cases hce : Even c
    · simp [hae, hce]
    · exfalso
      exact hUnit (by simpa [hae, hce] using hu)
    · exfalso
      exact hUnit (by simpa [hae, hce] using hu)
    · simp [hae, hce]

/-- Odd (b) with the surviving parity restriction. -/
def H1 : Prop := ∀ a b c n : ℕ, 2 ≤ a → 4 ≤ b → Odd b →
  (Even a ↔ Even c) →
  a * b < c → c + 2 ≤ a * b + b → n % 8 = 1 → 5 ≤ n →
  (∑ k ∈ Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c

/-- Even (b) and odd (c), with four not dividing b. -/
def H2 : Prop := ∀ a b c n : ℕ, 0 < a → 4 ≤ b → Even b → ¬ 4 ∣ b →
  (a = 1 ∨ Even a) → Odd c →
  a * b < c → c + 2 ≤ a * b + b → n % 8 = 1 → 5 ≤ n →
  (∑ k ∈ Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c

theorem main : H1 → H2 → OMA.R_mo_144208_R1_H4_R1.H1 := by
  intro h1 h2 a b c n ha hb h4 hba hc hgap hn hn5 heq
  have hab : 0 < a * b := Nat.mul_pos ha (by omega)
  have hc2 : 2 ≤ c := by omega
  obtain ⟨i, m, hm, he⟩ := decomp8 n hn5 hn
  have hp := parity_obstruction a b c i m hm ha hc2 (he ▸ heq)
  rcases Nat.even_or_odd b with hev | hod
  · exact h2 a b c n ha hb hev h4 (hba hev) (hp.1 hev) hc hgap hn hn5 heq
  · by_cases ha2 : 2 ≤ a
    · exact h1 a b c n ha2 hb hod (hp.2 hod ha2) hc hgap hn hn5 heq
    · obtain rfl : a = 1 := by omega
      rcases Nat.even_or_odd c with hce | hco
      · exact PowerSumModThree.linear_even_impossible b c n (by omega) (by omega)
          hce (by omega) heq
      · have hc3 : 3 ≤ c := by simp at hc; omega
        exact PowerSumLinearOdd.linear_odd_excluded_one_mod_eight b c n hod hco hc3 hn5 hn heq


end OMA.R_mo_144208_R1_H4_R1_H1_R1
