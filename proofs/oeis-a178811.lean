/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 462622cbb4e99fd69f53fa90c533544297a24db2).
Proof from @MBMMurad (PR #106375, commit 3a8c7e35ea66d5a9e4d4b30314dff211d5c55e8a).
Source: https://github.com/MBMMurad/open-math-agents/blob/3a8c7e35ea66d5a9e4d4b30314dff211d5c55e8a/proofs/oeis-a178811.lean
Changes: added source attribution, normalized line endings, and removed unused simp arguments and tactics.
-/

import OMAStatements.S_oeis_a178811

open OMA.S_oeis_a178811

private theorem a178811_bits (p : ℕ) (a : ZMod p) (bs : List Bool) (e : ℕ) :
    bs.foldl (fun z b => if b then z * z * a else z * z) (a ^ e) =
      a ^ (bs.foldl (fun k b => if b then k + k + 1 else k + k) e) := by
  induction bs generalizing e with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      change bs.foldl (fun z b => if b then z * z * a else z * z) (a ^ e * a ^ e) =
        a ^ (bs.foldl (fun k b => if b then k + k + 1 else k + k) (e + e))
      simpa only [pow_add] using ih (e + e)
    | true =>
      change bs.foldl (fun z b => if b then z * z * a else z * z) (a ^ e * a ^ e * a) =
        a ^ (bs.foldl (fun k b => if b then k + k + 1 else k + k) (e + e + 1))
      simpa only [pow_add, pow_one] using ih (e + e + 1)

private theorem a178811_pow (p : ℕ) (a : ZMod p) (bs : List Bool) (e : ℕ) (r : ZMod p)
    (he : bs.foldl (fun k b => if b then k + k + 1 else k + k) 0 = e)
    (hr : bs.foldl (fun z b => if b then z * z * a else z * z) 1 = r) :
    a ^ e = r := by
  have h := a178811_bits p a bs 0
  rw [pow_zero, he, hr] at h
  exact h.symm

private theorem a178811_p2 : Nat.Prime 2 := by norm_num

private theorem a178811_p3 : Nat.Prime 3 := by norm_num

private theorem a178811_p5 : Nat.Prime 5 := by norm_num

private theorem a178811_p7 : Nat.Prime 7 := by norm_num

private theorem a178811_p11 : Nat.Prime 11 := by norm_num

private theorem a178811_p23 : Nat.Prime 23 := by norm_num

private theorem a178811_p17 : Nat.Prime 17 := by norm_num

set_option maxHeartbeats 4000000 in
private theorem a178811_p1361 : Nat.Prime 1361 := by
  apply lucas_primality 1361 (3 : ZMod 1361)
  · exact a178811_pow 1361 3 [true, false, true, false, true, false, true, false, false, false, false] (1361 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (1361 : ℕ) - 1 = 2 ^ 4 * (5 ^ 1 * (17 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 1361 3 [true, false, true, false, true, false, true, false, false, false] ((1361 - 1) / 2) 1360
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p5 hd
      subst q
      rw [a178811_pow 1361 3 [true, false, false, false, true, false, false, false, false] ((1361 - 1) / 5) 211
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 17 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p17 hd
      subst q
      rw [a178811_pow 1361 3 [true, false, true, false, false, false, false] ((1361 - 1) / 17) 260
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem a178811_p617 : Nat.Prime 617 := by norm_num

private theorem a178811_p661 : Nat.Prime 661 := by norm_num

set_option maxHeartbeats 4000000 in
private theorem a178811_p7933 : Nat.Prime 7933 := by
  apply lucas_primality 7933 (2 : ZMod 7933)
  · exact a178811_pow 7933 2 [true, true, true, true, false, true, true, true, true, true, true, false, false] (7933 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (7933 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (661 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 7933 2 [true, true, true, true, false, true, true, true, true, true, true, false] ((7933 - 1) / 2) 7932
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p3 hd
      subst q
      rw [a178811_pow 7933 2 [true, false, true, false, false, true, false, true, false, true, false, false] ((7933 - 1) / 3) 5927
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 661 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p661 hd
      subst q
      rw [a178811_pow 7933 2 [true, true, false, false] ((7933 - 1) / 661) 4096
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxHeartbeats 4000000 in
private theorem a178811_p39157289 : Nat.Prime 39157289 := by
  apply lucas_primality 39157289 (3 : ZMod 39157289)
  · exact a178811_pow 39157289 3 [true, false, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, false, false, false, true, false, true, false, false, false] (39157289 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (39157289 : ℕ) - 1 = 2 ^ 3 * (617 ^ 1 * (7933 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 39157289 3 [true, false, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, false, false, false, true, false, true, false, false] ((39157289 - 1) / 2) 39157288
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 617 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p617 hd
      subst q
      rw [a178811_pow 39157289 3 [true, true, true, true, false, true, true, true, true, true, true, false, true, false, false, false] ((39157289 - 1) / 617) 32849200
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 7933 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p7933 hd
      subst q
      rw [a178811_pow 39157289 3 [true, false, false, true, true, false, true, false, false, true, false, false, false] ((39157289 - 1) / 7933) 24440956
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem a178811_p59 : Nat.Prime 59 := by norm_num

private theorem a178811_p727 : Nat.Prime 727 := by norm_num

set_option maxHeartbeats 4000000 in
private theorem a178811_p33027611 : Nat.Prime 33027611 := by
  apply lucas_primality 33027611 (2 : ZMod 33027611)
  · exact a178811_pow 33027611 2 [true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, false, false, false, false, true, true, false, true, false] (33027611 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (33027611 : ℕ) - 1 = 2 ^ 1 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1 * (59 ^ 1 * (727 ^ 1))))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 33027611 2 [true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, false, false, false, false, true, true, false, true] ((33027611 - 1) / 2) 33027610
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p5 hd
      subst q
      rw [a178811_pow 33027611 2 [true, true, false, false, true, false, false, true, true, false, false, true, false, true, false, true, true, false, true, false, false, true, false] ((33027611 - 1) / 5) 18234717
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 7 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p7 hd
      subst q
      rw [a178811_pow 33027611 2 [true, false, false, false, true, true, true, true, true, true, true, true, true, true, false, true, false, false, true, false, true, true, false] ((33027611 - 1) / 7) 11040270
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 11 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p11 hd
      subst q
      rw [a178811_pow 33027611 2 [true, false, true, true, false, true, true, true, false, true, false, false, false, false, true, false, false, false, true, true, true, false] ((33027611 - 1) / 11) 6520641
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 59 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p59 hd
      subst q
      rw [a178811_pow 33027611 2 [true, false, false, false, true, false, false, false, true, false, true, false, true, false, true, false, true, true, true, false] ((33027611 - 1) / 59) 23149290
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 727 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p727 hd
      subst q
      rw [a178811_pow 33027611 2 [true, false, true, true, false, false, false, true, false, true, true, true, false, true, true, false] ((33027611 - 1) / 727) 13325602
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxHeartbeats 4000000 in
private theorem a178811_p13475265289 : Nat.Prime 13475265289 := by
  apply lucas_primality 13475265289 (7 : ZMod 13475265289)
  · exact a178811_pow 13475265289 7 [true, true, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, true, false, false, false] (13475265289 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (13475265289 : ℕ) - 1 = 2 ^ 3 * (3 ^ 1 * (17 ^ 1 * (33027611 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 13475265289 7 [true, true, false, false, true, false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, true, true, true, false, true, true, false, false, false, false, true, false, false] ((13475265289 - 1) / 2) 13475265288
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p3 hd
      subst q
      rw [a178811_pow 13475265289 7 [true, false, false, false, false, true, false, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, false, false, true, false, true, true, false, false, false] ((13475265289 - 1) / 3) 3653733429
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 17 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p17 hd
      subst q
      rw [a178811_pow 13475265289 7 [true, false, true, true, true, true, false, false, true, true, true, true, true, true, false, false, false, true, false, false, true, false, true, false, false, false, true, false, false, false] ((13475265289 - 1) / 17) 93570325
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 33027611 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p33027611 hd
      subst q
      rw [a178811_pow 13475265289 7 [true, true, false, false, true, true, false, false, false] ((13475265289 - 1) / 33027611) 12382842573
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem a178811_p599 : Nat.Prime 599 := by norm_num

private theorem a178811_p467 : Nat.Prime 467 := by norm_num

set_option maxHeartbeats 4000000 in
private theorem a178811_p39229 : Nat.Prime 39229 := by
  apply lucas_primality 39229 (2 : ZMod 39229)
  · exact a178811_pow 39229 2 [true, false, false, true, true, false, false, true, false, false, true, true, true, true, false, false] (39229 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (39229 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (7 ^ 1 * (467 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 39229 2 [true, false, false, true, true, false, false, true, false, false, true, true, true, true, false] ((39229 - 1) / 2) 39228
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p3 hd
      subst q
      rw [a178811_pow 39229 2 [true, true, false, false, true, true, false, false, false, true, false, true, false, false] ((39229 - 1) / 3) 32603
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 7 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p7 hd
      subst q
      rw [a178811_pow 39229 2 [true, false, true, false, true, true, true, true, false, false, true, false, false] ((39229 - 1) / 7) 12656
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 467 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p467 hd
      subst q
      rw [a178811_pow 39229 2 [true, false, true, false, true, false, false] ((39229 - 1) / 467) 21646
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxHeartbeats 4000000 in
private theorem a178811_p640688029 : Nat.Prime 640688029 := by
  apply lucas_primality 640688029 (2 : ZMod 640688029)
  · exact a178811_pow 640688029 2 [true, false, false, true, true, false, false, false, true, true, false, false, false, false, false, false, false, true, true, true, true, true, true, false, false, true, true, true, false, false] (640688029 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (640688029 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (1361 ^ 1 * (39229 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 640688029 2 [true, false, false, true, true, false, false, false, true, true, false, false, false, false, false, false, false, true, true, true, true, true, true, false, false, true, true, true, false] ((640688029 - 1) / 2) 640688028
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p3 hd
      subst q
      rw [a178811_pow 640688029 2 [true, true, false, false, true, false, true, true, true, false, true, false, true, false, true, true, false, true, false, true, false, false, true, true, false, true, false, false] ((640688029 - 1) / 3) 272125252
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 1361 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p1361 hd
      subst q
      rw [a178811_pow 640688029 2 [true, true, true, false, false, true, false, true, true, true, false, true, true, false, true, true, true, false, false] ((640688029 - 1) / 1361) 487404920
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 39229 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p39229 hd
      subst q
      rw [a178811_pow 640688029 2 [true, true, true, true, true, true, true, true, false, false, true, true, false, false] ((640688029 - 1) / 39229) 467459955
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxHeartbeats 4000000 in
private theorem a178811_p43842128059343041 : Nat.Prime 43842128059343041 := by
  apply lucas_primality 43842128059343041 (19 : ZMod 43842128059343041)
  · exact a178811_pow 43842128059343041 19 [true, false, false, true, true, false, true, true, true, true, false, false, false, false, true, false, false, false, true, false, true, true, true, false, true, true, true, false, false, true, false, true, false, false, true, false, true, true, false, false, true, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false] (43842128059343041 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (43842128059343041 : ℕ) - 1 = 2 ^ 6 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (17 ^ 1 * (599 ^ 1 * (640688029 ^ 1)))))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 43842128059343041 19 [true, false, false, true, true, false, true, true, true, true, false, false, false, false, true, false, false, false, true, false, true, true, true, false, true, true, true, false, false, true, false, true, false, false, true, false, true, true, false, false, true, false, true, false, false, false, false, false, true, true, false, false, false, false, false] ((43842128059343041 - 1) / 2) 43842128059343040
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p3 hd
      subst q
      rw [a178811_pow 43842128059343041 19 [true, true, false, false, true, true, true, true, true, false, true, false, true, true, false, true, true, false, false, true, false, false, true, true, true, true, false, true, true, true, false, false, false, false, true, true, true, false, true, true, true, false, false, false, false, false, false, true, false, false, false, false, false, false] ((43842128059343041 - 1) / 3) 18897294411848752
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p5 hd
      subst q
      rw [a178811_pow 43842128059343041 19 [true, true, true, true, true, false, false, true, false, false, true, true, false, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false, false, true, true, true, false, false, false, false, false, false] ((43842128059343041 - 1) / 5) 16991452488127300
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 7 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p7 hd
      subst q
      rw [a178811_pow 43842128059343041 19 [true, false, true, true, false, false, true, false, false, false, false, false, false, false, true, false, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, false, true, true, false, false, false, true, false, true, false, true, false, false, true, false, true, false, false, false, false, false, false] ((43842128059343041 - 1) / 7) 17228089665167407
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 17 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p17 hd
      subst q
      rw [a178811_pow 43842128059343041 19 [true, false, false, true, false, false, true, false, true, false, false, true, true, false, false, false, true, false, true, false, false, true, false, false, true, false, false, true, true, false, true, true, false, true, true, true, false, true, false, true, false, true, false, false, true, true, false, false, false, false, false, false] ((43842128059343041 - 1) / 17) 14887974037155625
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 599 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p599 hd
      subst q
      rw [a178811_pow 43842128059343041 19 [true, false, false, false, false, true, false, true, false, false, true, false, false, false, true, false, true, true, false, false, false, true, true, false, false, false, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, false, false, false, false, false, false] ((43842128059343041 - 1) / 599) 34357418811657648
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 640688029 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p640688029 hd
      subst q
      rw [a178811_pow 43842128059343041 19 [true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, true, true, true, true, true, false, false, false, false, false, false] ((43842128059343041 - 1) / 640688029) 35907393553138401
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem a178811_p13 : Nat.Prime 13 := by norm_num

private theorem a178811_p509 : Nat.Prime 509 := by norm_num

private theorem a178811_p79 : Nat.Prime 79 := by norm_num

set_option maxHeartbeats 4000000 in
private theorem a178811_p33181 : Nat.Prime 33181 := by
  apply lucas_primality 33181 (6 : ZMod 33181)
  · exact a178811_pow 33181 6 [true, false, false, false, false, false, false, true, true, false, false, true, true, true, false, false] (33181 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (33181 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (79 ^ 1)))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 33181 6 [true, false, false, false, false, false, false, true, true, false, false, true, true, true, false] ((33181 - 1) / 2) 33180
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p3 hd
      subst q
      rw [a178811_pow 33181 6 [true, false, true, false, true, true, false, false, true, true, false, true, false, false] ((33181 - 1) / 3) 16987
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p5 hd
      subst q
      rw [a178811_pow 33181 6 [true, true, false, false, true, true, true, true, false, true, true, false, false] ((33181 - 1) / 5) 26638
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 7 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p7 hd
      subst q
      rw [a178811_pow 33181 6 [true, false, false, true, false, true, false, false, false, false, true, false, false] ((33181 - 1) / 7) 29554
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 79 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p79 hd
      subst q
      rw [a178811_pow 33181 6 [true, true, false, true, false, false, true, false, false] ((33181 - 1) / 79) 29744
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem a178811_p251 : Nat.Prime 251 := by norm_num

private theorem a178811_p137 : Nat.Prime 137 := by norm_num

set_option maxHeartbeats 4000000 in
private theorem a178811_p1097 : Nat.Prime 1097 := by
  apply lucas_primality 1097 (3 : ZMod 1097)
  · exact a178811_pow 1097 3 [true, false, false, false, true, false, false, true, false, false, false] (1097 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (1097 : ℕ) - 1 = 2 ^ 3 * (137 ^ 1) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 1097 3 [true, false, false, false, true, false, false, true, false, false] ((1097 - 1) / 2) 1096
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 137 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p137 hd
      subst q
      rw [a178811_pow 1097 3 [true, false, false, false] ((1097 - 1) / 137) 1076
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxHeartbeats 4000000 in
private theorem a178811_p242305361 : Nat.Prime 242305361 := by
  apply lucas_primality 242305361 (6 : ZMod 242305361)
  · exact a178811_pow 242305361 6 [true, true, true, false, false, true, true, true, false, false, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, false, false] (242305361 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (242305361 : ℕ) - 1 = 2 ^ 4 * (5 ^ 1 * (11 ^ 1 * (251 ^ 1 * (1097 ^ 1)))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 242305361 6 [true, true, true, false, false, true, true, true, false, false, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, false] ((242305361 - 1) / 2) 242305360
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p5 hd
      subst q
      rw [a178811_pow 242305361 6 [true, false, true, true, true, false, false, false, true, true, false, true, true, true, false, true, false, true, false, false, false, true, false, false, false, false] ((242305361 - 1) / 5) 187217411
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 11 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p11 hd
      subst q
      rw [a178811_pow 242305361 6 [true, false, true, false, true, false, false, false, false, false, false, false, true, true, true, false, true, true, true, true, true, false, false, false, false] ((242305361 - 1) / 11) 100883735
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 251 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p251 hd
      subst q
      rw [a178811_pow 242305361 6 [true, true, true, false, true, false, true, true, true, false, true, false, true, true, true, true, false, false, false, false] ((242305361 - 1) / 251) 57195421
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 1097 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p1097 hd
      subst q
      rw [a178811_pow 242305361 6 [true, true, false, true, false, true, true, true, true, false, true, true, false, true, false, false, false, false] ((242305361 - 1) / 1097) 22020278
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxHeartbeats 4000000 in
private theorem a178811_p1453832167 : Nat.Prime 1453832167 := by
  apply lucas_primality 1453832167 (5 : ZMod 1453832167)
  · exact a178811_pow 1453832167 5 [true, false, true, false, true, true, false, true, false, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, false, true, true, false] (1453832167 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (1453832167 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (242305361 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 1453832167 5 [true, false, true, false, true, true, false, true, false, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, false, true, true] ((1453832167 - 1) / 2) 1453832166
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p3 hd
      subst q
      rw [a178811_pow 1453832167 5 [true, true, true, false, false, true, true, true, false, false, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, false, true, false] ((1453832167 - 1) / 3) 732325755
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 242305361 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p242305361 hd
      subst q
      rw [a178811_pow 1453832167 5 [true, true, false] ((1453832167 - 1) / 242305361) 15625
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxHeartbeats 4000000 in
private theorem a178811_p130844895031 : Nat.Prime 130844895031 := by
  apply lucas_primality 130844895031 (7 : ZMod 130844895031)
  · exact a178811_pow 130844895031 7 [true, true, true, true, false, false, true, true, true, false, true, true, false, true, true, true, true, false, true, true, false, true, false, true, false, false, true, true, true, false, false, true, true, false, true, true, false] (130844895031 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (130844895031 : ℕ) - 1 = 2 ^ 1 * (3 ^ 2 * (5 ^ 1 * (1453832167 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 130844895031 7 [true, true, true, true, false, false, true, true, true, false, true, true, false, true, true, true, true, false, true, true, false, true, false, true, false, false, true, true, true, false, false, true, true, false, true, true] ((130844895031 - 1) / 2) 130844895030
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p3 hd
      subst q
      rw [a178811_pow 130844895031 7 [true, false, true, false, false, false, true, false, false, true, true, true, true, false, true, false, false, true, true, true, true, false, false, false, true, true, false, true, false, false, false, true, false, false, true, false] ((130844895031 - 1) / 3) 20703656004
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p5 hd
      subst q
      rw [a178811_pow 130844895031 7 [true, true, false, false, false, false, true, false, true, true, true, true, true, false, false, true, false, true, false, true, true, true, false, true, true, true, false, false, false, true, true, true, true, true, false] ((130844895031 - 1) / 5) 71407629618
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 1453832167 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p1453832167 hd
      subst q
      rw [a178811_pow 130844895031 7 [true, false, true, true, false, true, false] ((130844895031 - 1) / 1453832167) 122225045556
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxHeartbeats 4000000 in
private theorem a178811_p1151 : Nat.Prime 1151 := by
  apply lucas_primality 1151 (17 : ZMod 1151)
  · exact a178811_pow 1151 17 [true, false, false, false, true, true, true, true, true, true, false] (1151 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (1151 : ℕ) - 1 = 2 ^ 1 * (5 ^ 2 * (23 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 1151 17 [true, false, false, false, true, true, true, true, true, true] ((1151 - 1) / 2) 1150
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p5 hd
      subst q
      rw [a178811_pow 1151 17 [true, true, true, false, false, true, true, false] ((1151 - 1) / 5) 224
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 23 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p23 hd
      subst q
      rw [a178811_pow 1151 17 [true, true, false, false, true, false] ((1151 - 1) / 23) 937
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem a178811_p127 : Nat.Prime 127 := by norm_num

set_option maxHeartbeats 4000000 in
private theorem a178811_p19051 : Nat.Prime 19051 := by
  apply lucas_primality 19051 (2 : ZMod 19051)
  · exact a178811_pow 19051 2 [true, false, false, true, false, true, false, false, true, true, false, true, false, true, false] (19051 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (19051 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (5 ^ 2 * (127 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 19051 2 [true, false, false, true, false, true, false, false, true, true, false, true, false, true] ((19051 - 1) / 2) 19050
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p3 hd
      subst q
      rw [a178811_pow 19051 2 [true, true, false, false, false, true, true, false, false, true, true, true, false] ((19051 - 1) / 3) 2995
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p5 hd
      subst q
      rw [a178811_pow 19051 2 [true, true, true, false, true, true, true, false, false, false, true, false] ((19051 - 1) / 5) 5635
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 127 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p127 hd
      subst q
      rw [a178811_pow 19051 2 [true, false, false, true, false, true, true, false] ((19051 - 1) / 127) 16352
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem a178811_p797 : Nat.Prime 797 := by norm_num

private theorem a178811_p199 : Nat.Prime 199 := by norm_num

set_option maxHeartbeats 4000000 in
private theorem a178811_p3583 : Nat.Prime 3583 := by
  apply lucas_primality 3583 (3 : ZMod 3583)
  · exact a178811_pow 3583 3 [true, true, false, true, true, true, true, true, true, true, true, false] (3583 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (3583 : ℕ) - 1 = 2 ^ 1 * (3 ^ 2 * (199 ^ 1)) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 3583 3 [true, true, false, true, true, true, true, true, true, true, true] ((3583 - 1) / 2) 3582
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p3 hd
      subst q
      rw [a178811_pow 3583 3 [true, false, false, true, false, true, false, true, false, true, false] ((3583 - 1) / 3) 1038
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 199 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p199 hd
      subst q
      rw [a178811_pow 3583 3 [true, false, false, true, false] ((3583 - 1) / 199) 1448
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxHeartbeats 4000000 in
private theorem a178811_p6767892871 : Nat.Prime 6767892871 := by
  apply lucas_primality 6767892871 (3 : ZMod 6767892871)
  · exact a178811_pow 6767892871 3 [true, true, false, false, true, false, false, true, true, false, true, true, false, false, true, false, true, true, true, false, true, true, false, false, true, true, false, false, false, false, true, true, false] (6767892871 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (6767892871 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (5 ^ 1 * (79 ^ 1 * (797 ^ 1 * (3583 ^ 1))))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 6767892871 3 [true, true, false, false, true, false, false, true, true, false, true, true, false, false, true, false, true, true, true, false, true, true, false, false, true, true, false, false, false, false, true, true] ((6767892871 - 1) / 2) 6767892870
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p3 hd
      subst q
      rw [a178811_pow 6767892871 3 [true, false, false, false, false, true, true, false, false, true, true, true, false, true, true, true, false, true, false, false, true, false, false, false, true, false, false, false, false, false, true, false] ((6767892871 - 1) / 3) 928443271
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 5 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p5 hd
      subst q
      rw [a178811_pow 6767892871 3 [true, false, true, false, false, false, false, true, false, true, false, true, true, false, true, true, true, true, true, true, false, false, false, false, true, false, false, true, true, true, false] ((6767892871 - 1) / 5) 5428334493
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 79 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p79 hd
      subst q
      rw [a178811_pow 6767892871 3 [true, false, true, false, false, false, true, true, false, true, true, false, false, true, true, false, true, true, false, true, false, false, true, true, false, true, false] ((6767892871 - 1) / 79) 2836442808
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 797 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p797 hd
      subst q
      rw [a178811_pow 6767892871 3 [true, false, false, false, false, false, false, true, true, false, false, true, false, false, true, false, true, false, true, true, true, true, true, false] ((6767892871 - 1) / 797) 5244178957
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 3583 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p3583 hd
      subst q
      rw [a178811_pow 6767892871 3 [true, true, true, false, false, true, true, false, true, false, false, true, false, false, true, true, true, true, false, true, false] ((6767892871 - 1) / 3583) 6365769083
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxHeartbeats 4000000 in
private theorem a178811_p1187234650202556569 : Nat.Prime 1187234650202556569 := by
  apply lucas_primality 1187234650202556569 (3 : ZMod 1187234650202556569)
  · exact a178811_pow 1187234650202556569 3 [true, false, false, false, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, false, false, false, true, true, false, false, true, false, true, true, false, true, true, true, true, false, false, true, false, false, false, true, false, false, true, true, false, false, false] (1187234650202556569 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (1187234650202556569 : ℕ) - 1 = 2 ^ 3 * (1151 ^ 1 * (19051 ^ 1 * (6767892871 ^ 1))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 1187234650202556569 3 [true, false, false, false, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, true, true, true, true, false, false, false, true, true, false, false, true, false, true, true, false, true, true, true, true, false, false, true, false, false, false, true, false, false, true, true, false, false] ((1187234650202556569 - 1) / 2) 1187234650202556568
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 1151 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p1151 hd
      subst q
      rw [a178811_pow 1187234650202556569 3 [true, true, true, false, true, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, true, true, true, false, false, true, false, true, true, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, false, false] ((1187234650202556569 - 1) / 1151) 1029710727861890492
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 19051 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p19051 hd
      subst q
      rw [a178811_pow 1187234650202556569 3 [true, true, true, false, false, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, true, false, true, true, false, true, false, false, false, false, false, true, false, true, true, true, true, true, true, false, false, true, false, false, false] ((1187234650202556569 - 1) / 19051) 509996848907818918
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 6767892871 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p6767892871 hd
      subst q
      rw [a178811_pow 1187234650202556569 3 [true, false, true, false, false, true, true, true, false, true, false, false, true, false, true, true, true, false, false, false, true, false, true, false, true, false, false, false] ((1187234650202556569 - 1) / 6767892871) 282844401958357570
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxHeartbeats 4000000 in
private theorem a178811_p61853469184829429986091801293807909 : Nat.Prime 61853469184829429986091801293807909 := by
  apply lucas_primality 61853469184829429986091801293807909 (2 : ZMod 61853469184829429986091801293807909)
  · exact a178811_pow 61853469184829429986091801293807909 2 [true, false, true, true, true, true, true, false, true, false, false, true, true, false, false, true, true, true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, true, false, false, true, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, true, true, true, false, true, false, true, false, true, true, true, true, true, false, true, true, true, false, false, false, false, true, false, false, true, false, false, true, false, false] (61853469184829429986091801293807909 - 1) 1
      (by decide +kernel) (by decide +kernel)
  · intro q hq hd
    rw [show (61853469184829429986091801293807909 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (33181 ^ 1 * (130844895031 ^ 1 * (1187234650202556569 ^ 1)))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with hd | hd | hd | hd | hd
    · have h : q = 2 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p2 hd
      subst q
      rw [a178811_pow 61853469184829429986091801293807909 2 [true, false, true, true, true, true, true, false, true, false, false, true, true, false, false, true, true, true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, true, false, false, true, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, false, true, false, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, false, false, false, false, true, true, true, false, true, false, true, false, true, true, true, true, true, false, true, true, true, false, false, false, false, true, false, false, true, false, false, true, false] ((61853469184829429986091801293807909 - 1) / 2) 61853469184829429986091801293807908
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 3 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p3 hd
      subst q
      rw [a178811_pow 61853469184829429986091801293807909 2 [true, true, true, true, true, true, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, false, false, false, true, true, false, true, false, true, false, true, false, true, true, false, false, true, true, true, false, false, true, true, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, true, true, false, true, true, true, true, false, false, true, true, true, true, false, false, true, true, true, false, true, false, true, false, true, true, false, true, false, false, false, true, true, true, false, true, false, true, false, false, true, false, false, true, false, true, true, false, false, false, false, true, true, false, false] ((61853469184829429986091801293807909 - 1) / 3) 47089650232570202087604313892129049
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 33181 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p33181 hd
      subst q
      rw [a178811_pow 61853469184829429986091801293807909 2 [true, false, true, true, true, true, false, false, false, false, true, true, true, false, true, false, false, true, true, true, false, true, false, false, false, false, false, false, false, true, false, true, true, false, true, true, false, false, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false, true, true, true, true, true, false, true, true, true, true, false, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, true, true, false, true, true, false, true, true, false, true, true, true, true, false, false, true, true, true, false, true, false, false] ((61853469184829429986091801293807909 - 1) / 33181) 35314313618197606792370004133201350
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 130844895031 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p130844895031 hd
      subst q
      rw [a178811_pow 61853469184829429986091801293807909 2 [true, true, false, false, true, false, false, false, false, false, true, true, false, true, false, false, true, true, false, false, true, false, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, false, false, true, false, true, false, true, true, false, false, true, true, false, false, false, true, true, true, false, true, false, true, false, true, true, true, false, false, false, true, true, true, true, true, true, true, false, false] ((61853469184829429986091801293807909 - 1) / 130844895031) 4930495974550319781129693882264020
        (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · have h : q = 1187234650202556569 := Nat.prime_eq_prime_of_dvd_pow hq a178811_p1187234650202556569 hd
      subst q
      rw [a178811_pow 61853469184829429986091801293807909 2 [true, false, true, true, true, false, false, true, false, false, false, true, false, true, true, true, true, false, false, false, true, true, true, false, true, true, true, true, true, false, true, false, false, true, false, true, false, true, true, true, false, false, true, false, true, true, false, false, true, true, false, false, false, true, false, false] ((61853469184829429986091801293807909 - 1) / 1187234650202556569) 56968412180926926711707474741078054
        (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem a178811_fac (p q r s t : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) :
    (p ^ 3 * q ^ 2 * r ^ 2 * s ^ 2 * t ^ 2).factorization =
      Finsupp.single p 3 + Finsupp.single q 2 + Finsupp.single r 2 +
        Finsupp.single s 2 + Finsupp.single t 2 := by
  have hp0 : p ^ 3 ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hq0 : q ^ 2 ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hr0 : r ^ 2 ≠ 0 := pow_ne_zero _ hr.ne_zero
  have hs0 : s ^ 2 ≠ 0 := pow_ne_zero _ hs.ne_zero
  have ht0 : t ^ 2 ≠ 0 := pow_ne_zero _ ht.ne_zero
  have hpq := mul_ne_zero hp0 hq0
  have hpqr := mul_ne_zero hpq hr0
  have hpqrs := mul_ne_zero hpqr hs0
  rw [Nat.factorization_mul hpqrs ht0, Nat.factorization_mul hpqr hs0,
    Nat.factorization_mul hpq hr0, Nat.factorization_mul hp0 hq0,
    hp.factorization_pow, hq.factorization_pow, hr.factorization_pow,
    hs.factorization_pow, ht.factorization_pow]

private theorem a178811_fm : (10672200 : ℕ).factorization =
    Finsupp.single 2 3 + Finsupp.single 3 2 + Finsupp.single 5 2 + Finsupp.single 7 2 + Finsupp.single 11 2 := by
  calc
    (10672200 : ℕ).factorization = (2 ^ 3 * 3 ^ 2 * 5 ^ 2 * 7 ^ 2 * 11 ^ 2 : ℕ).factorization :=
      congrArg Nat.factorization (by norm_num)
    _ = _ := a178811_fac 2 3 5 7 11
      a178811_p2 a178811_p3 a178811_p5 a178811_p7 a178811_p11

private theorem a178811_sm : sig 10672200 = (([3, 2, 2, 2, 2] : List ℕ) : Multiset ℕ) := by
  have hpfs : (10672200 : ℕ).primeFactors = ({2, 3, 5, 7, 11} : Finset ℕ) := by
    rw [← Nat.support_factorization, a178811_fm]
    ext z
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  have hv : ({2, 3, 5, 7, 11} : Finset ℕ).val = ([2, 3, 5, 7, 11] : List ℕ) := by decide +kernel
  unfold sig
  rw [hpfs, a178811_fm, hv]
  change ((List.map (⇑(Finsupp.single 2 3 + Finsupp.single 3 2 + Finsupp.single 5 2 + Finsupp.single 7 2 + Finsupp.single 11 2 : ℕ →₀ ℕ)) [2, 3, 5, 7, 11] : List ℕ) : Multiset ℕ) = _
  norm_num [Finsupp.add_apply, Finsupp.single_apply]

private theorem a178811_fx : (12060988175814077525103089858803400807061146388053160933788947402094570694643847 : ℕ).factorization =
    Finsupp.single 23 3 + Finsupp.single 1361 2 + Finsupp.single 39157289 2 + Finsupp.single 13475265289 2 + Finsupp.single 43842128059343041 2 := by
  calc
    (12060988175814077525103089858803400807061146388053160933788947402094570694643847 : ℕ).factorization = (23 ^ 3 * 1361 ^ 2 * 39157289 ^ 2 * 13475265289 ^ 2 * 43842128059343041 ^ 2 : ℕ).factorization :=
      congrArg Nat.factorization (by norm_num)
    _ = _ := a178811_fac 23 1361 39157289 13475265289 43842128059343041
      a178811_p23 a178811_p1361 a178811_p39157289 a178811_p13475265289 a178811_p43842128059343041

private theorem a178811_sx : sig 12060988175814077525103089858803400807061146388053160933788947402094570694643847 = (([3, 2, 2, 2, 2] : List ℕ) : Multiset ℕ) := by
  have hpfs : (12060988175814077525103089858803400807061146388053160933788947402094570694643847 : ℕ).primeFactors = ({23, 1361, 39157289, 13475265289, 43842128059343041} : Finset ℕ) := by
    rw [← Nat.support_factorization, a178811_fx]
    ext z
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  have hv : ({23, 1361, 39157289, 13475265289, 43842128059343041} : Finset ℕ).val = ([23, 1361, 39157289, 13475265289, 43842128059343041] : List ℕ) := by decide +kernel
  unfold sig
  rw [hpfs, a178811_fx, hv]
  change ((List.map (⇑(Finsupp.single 23 3 + Finsupp.single 1361 2 + Finsupp.single 39157289 2 + Finsupp.single 13475265289 2 + Finsupp.single 43842128059343041 2 : ℕ →₀ ℕ)) [23, 1361, 39157289, 13475265289, 43842128059343041] : List ℕ) : Multiset ℕ) = _
  norm_num [Finsupp.add_apply, Finsupp.single_apply]

private theorem a178811_fy : (12060988175814077525103089858803400807061146388053160933788947402094570694643848 : ℕ).factorization =
    Finsupp.single 2 3 + Finsupp.single 3 2 + Finsupp.single 13 2 + Finsupp.single 509 2 + Finsupp.single 61853469184829429986091801293807909 2 := by
  calc
    (12060988175814077525103089858803400807061146388053160933788947402094570694643848 : ℕ).factorization = (2 ^ 3 * 3 ^ 2 * 13 ^ 2 * 509 ^ 2 * 61853469184829429986091801293807909 ^ 2 : ℕ).factorization :=
      congrArg Nat.factorization (by norm_num)
    _ = _ := a178811_fac 2 3 13 509 61853469184829429986091801293807909
      a178811_p2 a178811_p3 a178811_p13 a178811_p509 a178811_p61853469184829429986091801293807909

private theorem a178811_sy : sig 12060988175814077525103089858803400807061146388053160933788947402094570694643848 = (([3, 2, 2, 2, 2] : List ℕ) : Multiset ℕ) := by
  have hpfs : (12060988175814077525103089858803400807061146388053160933788947402094570694643848 : ℕ).primeFactors = ({2, 3, 13, 509, 61853469184829429986091801293807909} : Finset ℕ) := by
    rw [← Nat.support_factorization, a178811_fy]
    ext z
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  have hv : ({2, 3, 13, 509, 61853469184829429986091801293807909} : Finset ℕ).val = ([2, 3, 13, 509, 61853469184829429986091801293807909] : List ℕ) := by decide +kernel
  unfold sig
  rw [hpfs, a178811_fy, hv]
  change ((List.map (⇑(Finsupp.single 2 3 + Finsupp.single 3 2 + Finsupp.single 13 2 + Finsupp.single 509 2 + Finsupp.single 61853469184829429986091801293807909 2 : ℕ →₀ ℕ)) [2, 3, 13, 509, 61853469184829429986091801293807909] : List ℕ) : Multiset ℕ) = _
  norm_num [Finsupp.add_apply, Finsupp.single_apply]

set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a178811.main) := by
  intro h
  have hm : IsProdPrimorials 10672200 := by
    refine ⟨by norm_num, ?_⟩
    intro p q hp hq hpq
    rw [a178811_fm]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hbig : 11 < q
    · have h2 : q ≠ 2 := by omega
      have h3 : q ≠ 3 := by omega
      have h5 : q ≠ 5 := by omega
      have h7 : q ≠ 7 := by omega
      have h11 : q ≠ 11 := by omega
      simp [Ne.symm h2, Ne.symm h3, Ne.symm h5, Ne.symm h7, Ne.symm h11]
    · have hp2 := hp.two_le
      have hq2 := hq.two_le
      have hq11 : q ≤ 11 := by omega
      have hp11 : p ≤ 11 := by omega
      interval_cases p <;> interval_cases q <;>
        first
        | (norm_num at hp; done)
        | (norm_num at hq; done)
        | (norm_num at hpq; done)
        | norm_num
  have hpow : IsPowerful 10672200 := by
    intro p hp hd
    have hne : (10672200 : ℕ) ≠ 0 := by norm_num
    have hpos := hp.factorization_pos_of_dvd hne hd
    apply (hp.pow_dvd_iff_le_factorization hne).2
    rw [a178811_fm] at hpos ⊢
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hpos ⊢
    split_ifs at hpos ⊢ <;> omega
  have hy : (12060988175814077525103089858803400807061146388053160933788947402094570694643847 : ℕ) + 1 = 12060988175814077525103089858803400807061146388053160933788947402094570694643848 := by norm_num
  have hx : sig 12060988175814077525103089858803400807061146388053160933788947402094570694643847 = sig 10672200 := a178811_sx.trans a178811_sm.symm
  have hx1 : sig (12060988175814077525103089858803400807061146388053160933788947402094570694643847 + 1) = sig 10672200 := by
    simpa only [hy] using a178811_sy.trans a178811_sm.symm
  exact h 10672200 hm hpow 12060988175814077525103089858803400807061146388053160933788947402094570694643847 (by norm_num) ⟨hx, hx1⟩
