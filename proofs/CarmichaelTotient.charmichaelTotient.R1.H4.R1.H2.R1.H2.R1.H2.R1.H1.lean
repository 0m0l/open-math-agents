import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-
Exhibit m ≠ N * k with φ(m) = φ(N * k) for every 2 ≤ k ≤ 300, where N = 56973301988652.
-/

namespace OMA.P_CarmichaelTotient_H1

private def swapArr : Array (ℕ × ℕ) := #[(8, 10), (324, 109), (16, 20), (108, 37), (8, 10), (108, 37), (32, 40), (972, 489), (216, 73), (108, 37), (16, 20), (108, 37), (8, 10), (324, 109), (64, 80), (108, 37), (8, 10), (108, 37), (432, 468), (324, 109), (8, 10), (108, 37), (32, 40), (108, 37), (8, 10), (2916, 1467), (16, 20), (108, 37), (648, 351), (108, 37), (128, 160), (324, 109), (8, 10), (108, 37), (16, 20), (148, 73), (8, 10), (324, 109), (32, 17), (108, 37), (8, 10), (108, 37), (16, 20), (972, 489), (8, 10), (108, 37), (64, 80), (108, 37), (216, 73), (324, 109), (16, 20), (108, 37), (8, 10), (108, 37), (32, 40), (324, 109), (8, 10), (108, 37), (1296, 433), (108, 37), (8, 10), (972, 489), (256, 320), (108, 37), (8, 10), (108, 37), (16, 20), (324, 109), (216, 73), (108, 37), (32, 40), (108, 37), (8, 10), (324, 109), (16, 20), (108, 37), (8, 10), (108, 37), (1728, 577), (8748, 2917), (8, 10), (108, 37), (16, 20), (108, 37), (8, 10), (324, 109), (32, 40), (108, 37), (1944, 1053), (108, 37), (16, 20), (324, 109), (8, 10), (108, 37), (128, 160), (108, 37), (8, 10), (972, 489), (432, 468), (108, 37), (8, 10), (108, 37), (32, 40), (324, 109), (8, 10), (108, 37), (16, 20), (108, 37), (216, 73), (324, 109), (64, 80), (108, 37), (8, 10), (108, 37), (16, 20), (972, 489), (8, 10), (108, 37), (32, 17), (108, 37), (8, 10), (324, 109), (16, 20), (108, 37), (8, 10), (108, 37), (512, 640), (324, 109), (216, 73), (108, 37), (16, 20), (108, 37), (8, 10), (2916, 1467), (32, 40), (108, 37), (8, 10), (108, 37), (432, 468), (324, 109), (8, 10), (108, 37), (64, 80), (108, 37), (8, 10), (324, 109), (16, 20), (108, 37), (648, 351), (108, 37), (32, 40), (972, 489), (8, 10), (108, 37), (16, 20), (108, 37), (8, 10), (324, 109), (3456, 1153), (108, 37), (8, 10), (108, 37), (16, 20), (324, 109), (8, 10), (108, 37), (32, 40), (108, 37), (216, 73), (972, 489), (16, 20), (108, 37), (8, 10), (108, 37), (64, 80), (324, 109), (8, 10), (108, 37), (3888, 1297), (108, 37), (8, 10), (324, 109), (32, 40), (148, 73), (8, 10), (108, 37), (16, 20), (2916, 1467), (216, 73), (108, 37), (256, 320), (108, 37), (8, 10), (324, 109), (16, 20), (108, 37), (8, 10), (108, 37), (32, 17), (324, 109), (8, 10), (108, 37), (16, 20), (108, 37), (8, 10), (972, 489), (64, 80), (108, 37), (648, 351), (108, 37), (16, 20), (324, 109), (8, 10), (108, 37), (32, 40), (108, 37), (8, 10), (324, 109), (432, 468), (108, 37), (8, 10), (108, 37), (128, 160), (972, 489), (8, 10), (108, 37), (16, 20), (108, 37), (216, 73), (324, 109), (32, 40), (108, 37), (8, 10), (108, 37), (16, 20), (324, 109), (8, 10), (108, 37), (5184, 5616), (108, 37), (8, 10), (26244, 13203), (16, 20), (108, 37), (8, 10), (108, 37), (32, 40), (324, 109), (216, 73), (108, 37), (16, 20), (108, 37), (8, 10), (324, 109), (1024, 1280), (108, 37), (8, 10), (148, 73), (432, 444), (972, 489), (8, 10), (108, 37), (32, 40), (108, 37), (8, 10), (324, 109), (16, 20), (108, 37), (5832, 3159), (108, 37), (64, 80), (324, 109), (8, 10), (108, 37), (16, 20), (108, 37), (8, 10), (972, 489), (32, 17), (108, 37), (8, 10), (108, 37), (16, 20), (324, 109), (8, 10), (108, 37), (128, 160), (108, 37), (216, 73), (324, 109), (16, 20), (108, 37), (8, 10), (108, 37), (32, 40), (2916, 1467), (8, 10), (108, 37), (1296, 433)]

private def swapOf (k : ℕ) : ℕ × ℕ := swapArr.getD (k - 2) (1, 1)

private def pairs : List (ℕ × ℕ) := [(8, 10), (16, 20), (32, 17), (32, 40), (64, 80), (108, 37), (128, 160), (148, 73), (216, 73), (256, 320), (324, 109), (432, 444), (432, 468), (512, 640), (648, 351), (972, 489), (1024, 1280), (1296, 433), (1728, 577), (1944, 1053), (2916, 1467), (3456, 1153), (3888, 1297), (5184, 5616), (5832, 3159), (8748, 2917), (26244, 13203)]

private lemma totient_eq_of_mem (p : ℕ × ℕ) (hp : p ∈ pairs) : p.1.totient = p.2.totient := by
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (8).totient = (10).totient
    have h1 : (8).totient = 4 := by rw [show 8 = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; try norm_num
    have h2 : (10).totient = 4 := by rw [show 10 = 2 * 5 by norm_num, Nat.totient_mul (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 2)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num
    rw [h1, h2]
  · change (16).totient = (20).totient
    have h1 : (16).totient = 8 := by rw [show 16 = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; try norm_num
    have h2 : (20).totient = 8 := by rw [show 20 = 4 * 5 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 4 = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num
    rw [h1, h2]
  · change (32).totient = (17).totient
    have h1 : (32).totient = 16 := by rw [show 32 = 2 ^ 5 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; try norm_num
    have h2 : (17).totient = 16 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 17)]; try norm_num
    rw [h1, h2]
  · change (32).totient = (40).totient
    have h1 : (32).totient = 16 := by rw [show 32 = 2 ^ 5 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; try norm_num
    have h2 : (40).totient = 16 := by rw [show 40 = 8 * 5 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 8 = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num
    rw [h1, h2]
  · change (64).totient = (80).totient
    have h1 : (64).totient = 32 := by rw [show 64 = 2 ^ 6 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; try norm_num
    have h2 : (80).totient = 32 := by rw [show 80 = 16 * 5 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 16 = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num
    rw [h1, h2]
  · change (108).totient = (37).totient
    have h1 : (108).totient = 36 := by rw [show 108 = 4 * 27 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 4 = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 27 = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (37).totient = 36 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 37)]; try norm_num
    rw [h1, h2]
  · change (128).totient = (160).totient
    have h1 : (128).totient = 64 := by rw [show 128 = 2 ^ 7 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; try norm_num
    have h2 : (160).totient = 64 := by rw [show 160 = 32 * 5 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 32 = 2 ^ 5 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num
    rw [h1, h2]
  · change (148).totient = (73).totient
    have h1 : (148).totient = 72 := by rw [show 148 = 4 * 37 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 4 = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 37)]; try norm_num
    have h2 : (73).totient = 72 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 73)]; try norm_num
    rw [h1, h2]
  · change (216).totient = (73).totient
    have h1 : (216).totient = 72 := by rw [show 216 = 8 * 27 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 8 = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 27 = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (73).totient = 72 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 73)]; try norm_num
    rw [h1, h2]
  · change (256).totient = (320).totient
    have h1 : (256).totient = 128 := by rw [show 256 = 2 ^ 8 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; try norm_num
    have h2 : (320).totient = 128 := by rw [show 320 = 64 * 5 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 64 = 2 ^ 6 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num
    rw [h1, h2]
  · change (324).totient = (109).totient
    have h1 : (324).totient = 108 := by rw [show 324 = 4 * 81 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 4 = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 81 = 3 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (109).totient = 108 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 109)]; try norm_num
    rw [h1, h2]
  · change (432).totient = (444).totient
    have h1 : (432).totient = 144 := by rw [show 432 = 16 * 27 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 16 = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 27 = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (444).totient = 144 := by rw [show 444 = 4 * 111 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 4 = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 111 = 3 * 37 by norm_num, Nat.totient_mul (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 37)]; try norm_num
    rw [h1, h2]
  · change (432).totient = (468).totient
    have h1 : (432).totient = 144 := by rw [show 432 = 16 * 27 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 16 = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 27 = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (468).totient = 144 := by rw [show 468 = 4 * 117 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 4 = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 117 = 9 * 13 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 9 = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]; try norm_num
    rw [h1, h2]
  · change (512).totient = (640).totient
    have h1 : (512).totient = 256 := by rw [show 512 = 2 ^ 9 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; try norm_num
    have h2 : (640).totient = 256 := by rw [show 640 = 128 * 5 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 128 = 2 ^ 7 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num
    rw [h1, h2]
  · change (648).totient = (351).totient
    have h1 : (648).totient = 216 := by rw [show 648 = 8 * 81 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 8 = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 81 = 3 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (351).totient = 216 := by rw [show 351 = 27 * 13 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 27 = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]; try norm_num
    rw [h1, h2]
  · change (972).totient = (489).totient
    have h1 : (972).totient = 324 := by rw [show 972 = 4 * 243 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 4 = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 243 = 3 ^ 5 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (489).totient = 324 := by rw [show 489 = 3 * 163 by norm_num, Nat.totient_mul (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 163)]; try norm_num
    rw [h1, h2]
  · change (1024).totient = (1280).totient
    have h1 : (1024).totient = 512 := by rw [show 1024 = 2 ^ 10 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; try norm_num
    have h2 : (1280).totient = 512 := by rw [show 1280 = 256 * 5 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 256 = 2 ^ 8 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]; try norm_num
    rw [h1, h2]
  · change (1296).totient = (433).totient
    have h1 : (1296).totient = 432 := by rw [show 1296 = 16 * 81 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 16 = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 81 = 3 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (433).totient = 432 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 433)]; try norm_num
    rw [h1, h2]
  · change (1728).totient = (577).totient
    have h1 : (1728).totient = 576 := by rw [show 1728 = 64 * 27 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 64 = 2 ^ 6 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 27 = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (577).totient = 576 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 577)]; try norm_num
    rw [h1, h2]
  · change (1944).totient = (1053).totient
    have h1 : (1944).totient = 648 := by rw [show 1944 = 8 * 243 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 8 = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 243 = 3 ^ 5 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (1053).totient = 648 := by rw [show 1053 = 81 * 13 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 81 = 3 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]; try norm_num
    rw [h1, h2]
  · change (2916).totient = (1467).totient
    have h1 : (2916).totient = 972 := by rw [show 2916 = 4 * 729 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 4 = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 729 = 3 ^ 6 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (1467).totient = 972 := by rw [show 1467 = 9 * 163 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 9 = 3 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 163)]; try norm_num
    rw [h1, h2]
  · change (3456).totient = (1153).totient
    have h1 : (3456).totient = 1152 := by rw [show 3456 = 128 * 27 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 128 = 2 ^ 7 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 27 = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (1153).totient = 1152 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 1153)]; try norm_num
    rw [h1, h2]
  · change (3888).totient = (1297).totient
    have h1 : (3888).totient = 1296 := by rw [show 3888 = 16 * 243 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 16 = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 243 = 3 ^ 5 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (1297).totient = 1296 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 1297)]; try norm_num
    rw [h1, h2]
  · change (5184).totient = (5616).totient
    have h1 : (5184).totient = 1728 := by rw [show 5184 = 64 * 81 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 64 = 2 ^ 6 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 81 = 3 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (5616).totient = 1728 := by rw [show 5616 = 16 * 351 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 16 = 2 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 351 = 27 * 13 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 27 = 3 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]; try norm_num
    rw [h1, h2]
  · change (5832).totient = (3159).totient
    have h1 : (5832).totient = 1944 := by rw [show 5832 = 8 * 729 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 8 = 2 ^ 3 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 729 = 3 ^ 6 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (3159).totient = 1944 := by rw [show 3159 = 243 * 13 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 243 = 3 ^ 5 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 13)]; try norm_num
    rw [h1, h2]
  · change (8748).totient = (2917).totient
    have h1 : (8748).totient = 2916 := by rw [show 8748 = 4 * 2187 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 4 = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 2187 = 3 ^ 7 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (2917).totient = 2916 := by rw [Nat.totient_prime (by norm_num : Nat.Prime 2917)]; try norm_num
    rw [h1, h2]
  · change (26244).totient = (13203).totient
    have h1 : (26244).totient = 8748 := by rw [show 26244 = 4 * 6561 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 4 = 2 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by norm_num)]; rw [show 6561 = 3 ^ 8 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; try norm_num
    have h2 : (13203).totient = 8748 := by rw [show 13203 = 81 * 163 by norm_num, Nat.totient_mul (by norm_num)]; rw [show 81 = 3 ^ 4 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by norm_num)]; rw [Nat.totient_prime (by norm_num : Nat.Prime 163)]; try norm_num
    rw [h1, h2]

private def checkOne (k : ℕ) : Bool :=
  let (d, r) := swapOf k
  let nk := 56973301988652 * k
  let u := nk / d
  decide ((d, r) ∈ pairs) && decide (u * d = nk) && decide (u.Coprime d) && decide (u.Coprime r) && decide (u * r ≠ nk)

private def checkAll (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkOne (lo + n) && checkAll lo n

private lemma hc : checkAll 2 299 = true := by decide +kernel

private lemma checkAll_spec (lo n k : ℕ) (h : checkAll lo n = true) (hlo : lo ≤ k) (hhi : k < lo + n) :
    checkOne k = true := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases heq : k = lo + m
    · subst heq; exact h.1
    · exact ih h.2 (by omega)

end OMA.P_CarmichaelTotient_H1

open OMA.P_CarmichaelTotient_H1
open OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi hne
  have hok : checkOne k = true := checkAll_spec 2 299 k hc (by omega) (by omega)
  unfold checkOne at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  generalize hsw : swapOf k = pr at hok
  rcases hok with ⟨⟨⟨⟨hmem, heq⟩, hc1⟩, hc2⟩, hne_m⟩
  refine ⟨(56973301988652 * k / pr.1) * pr.2, hne_m, ?_⟩
  have hpos : 0 < pr.1 := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at heq; omega)
  have hdiv : 56973301988652 * k / pr.1 * pr.1 / pr.1 = 56973301988652 * k / pr.1 := Nat.mul_div_cancel _ hpos
  rw [Nat.totient_mul hc2, ← heq, Nat.totient_mul hc1, totient_eq_of_mem pr hmem, hdiv]
