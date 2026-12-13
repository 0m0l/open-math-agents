import OMAReductions.R_oeis_a077085_R1
import Mathlib
namespace A077085Orbit
open Function OMA.S_oeis_a077085

private theorem phiMul {a b n x y z : Nat} (h : a*b = n) (cop : a.Coprime b)
    (ha : Nat.totient a = x) (hb : Nat.totient b = y) (hc : x*y = z) : Nat.totient n = z := by
  rw [← h, Nat.totient_mul cop, ha, hb, hc]

private theorem sigMul {a b n x y z : Nat} (h : a*b = n) (cop : a.Coprime b)
    (ha : ArithmeticFunction.sigma 1 a = x) (hb : ArithmeticFunction.sigma 1 b = y)
    (hc : x*y = z) : ArithmeticFunction.sigma 1 n = z := by
  rw [← h, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop, ha, hb, hc]

private theorem fStep {n a b s y : Nat} (ha : ArithmeticFunction.sigma 1 n = a)
    (hb : Nat.totient n = b) (hs : a+b = s) (hv : Nat.totient s = y) : f n = y := by
  unfold f
  rw [ha,hb,hs,hv]

private theorem chain {x y k : Nat} (step : f x = y) (tail : f^[k] y = 12960) :
    f^[k+1] x = 12960 := by rw [Function.iterate_succ_apply, step, tail]

private theorem reached : f^[0] 12960 = 12960 := rfl

private theorem sig_2 : ArithmeticFunction.sigma 1 2 = 3 := by
  calc
    ArithmeticFunction.sigma 1 2 = ArithmeticFunction.sigma 1 (2 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 2)
    _ = 3 := by norm_num [Finset.sum_range_succ]
private theorem sig_3 : ArithmeticFunction.sigma 1 3 = 4 := by
  calc
    ArithmeticFunction.sigma 1 3 = ArithmeticFunction.sigma 1 (3 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 3)
    _ = 4 := by norm_num [Finset.sum_range_succ]
private theorem sig_89 : ArithmeticFunction.sigma 1 89 = 90 := by
  calc
    ArithmeticFunction.sigma 1 89 = ArithmeticFunction.sigma 1 (89 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 89)
    _ = 90 := by norm_num [Finset.sum_range_succ]
private theorem sig_267 : ArithmeticFunction.sigma 1 267 = 360 :=
  sigMul (a := 3) (b := 89) (by rfl) (by decide) sig_3 sig_89 (by rfl)
private theorem sig_534 : ArithmeticFunction.sigma 1 534 = 1080 :=
  sigMul (a := 2) (b := 267) (by rfl) (by decide) sig_2 sig_267 (by rfl)
private theorem phi_2 : Nat.totient 2 = 1 := by
  calc
    Nat.totient 2 = Nat.totient (2 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide : 0 < (1 : Nat))
    _ = 1 := by decide +kernel
private theorem phi_3 : Nat.totient 3 = 2 := by
  calc
    Nat.totient 3 = Nat.totient (3 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by decide : 0 < (1 : Nat))
    _ = 2 := by decide +kernel
private theorem phi_89 : Nat.totient 89 = 88 := by
  calc
    Nat.totient 89 = Nat.totient (89 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 89) (by decide : 0 < (1 : Nat))
    _ = 88 := by decide +kernel
private theorem phi_267 : Nat.totient 267 = 176 :=
  phiMul (a := 3) (b := 89) (by rfl) (by decide) phi_3 phi_89 (by rfl)
private theorem phi_534 : Nat.totient 534 = 176 :=
  phiMul (a := 2) (b := 267) (by rfl) (by decide) phi_2 phi_267 (by rfl)
private theorem phi_8 : Nat.totient 8 = 4 := by
  calc
    Nat.totient 8 = Nat.totient (2 ^ 3) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide : 0 < (3 : Nat))
    _ = 4 := by decide +kernel
private theorem phi_157 : Nat.totient 157 = 156 := by
  calc
    Nat.totient 157 = Nat.totient (157 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 157) (by decide : 0 < (1 : Nat))
    _ = 156 := by decide +kernel
private theorem phi_1256 : Nat.totient 1256 = 624 :=
  phiMul (a := 8) (b := 157) (by rfl) (by decide) phi_8 phi_157 (by rfl)
private theorem step_534 : f 534 = 624 := fStep sig_534 phi_534 (by rfl) phi_1256
private theorem sig_16 : ArithmeticFunction.sigma 1 16 = 31 := by
  calc
    ArithmeticFunction.sigma 1 16 = ArithmeticFunction.sigma 1 (2 ^ 4) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 4) (by norm_num : Nat.Prime 2)
    _ = 31 := by norm_num [Finset.sum_range_succ]
private theorem sig_13 : ArithmeticFunction.sigma 1 13 = 14 := by
  calc
    ArithmeticFunction.sigma 1 13 = ArithmeticFunction.sigma 1 (13 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 13)
    _ = 14 := by norm_num [Finset.sum_range_succ]
private theorem sig_39 : ArithmeticFunction.sigma 1 39 = 56 :=
  sigMul (a := 3) (b := 13) (by rfl) (by decide) sig_3 sig_13 (by rfl)
private theorem sig_624 : ArithmeticFunction.sigma 1 624 = 1736 :=
  sigMul (a := 16) (b := 39) (by rfl) (by decide) sig_16 sig_39 (by rfl)
private theorem phi_16 : Nat.totient 16 = 8 := by
  calc
    Nat.totient 16 = Nat.totient (2 ^ 4) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide : 0 < (4 : Nat))
    _ = 8 := by decide +kernel
private theorem phi_13 : Nat.totient 13 = 12 := by
  calc
    Nat.totient 13 = Nat.totient (13 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by decide : 0 < (1 : Nat))
    _ = 12 := by decide +kernel
private theorem phi_39 : Nat.totient 39 = 24 :=
  phiMul (a := 3) (b := 13) (by rfl) (by decide) phi_3 phi_13 (by rfl)
private theorem phi_624 : Nat.totient 624 = 192 :=
  phiMul (a := 16) (b := 39) (by rfl) (by decide) phi_16 phi_39 (by rfl)
private theorem phi_241 : Nat.totient 241 = 240 := by
  calc
    Nat.totient 241 = Nat.totient (241 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 241) (by decide : 0 < (1 : Nat))
    _ = 240 := by decide +kernel
private theorem phi_1928 : Nat.totient 1928 = 960 :=
  phiMul (a := 8) (b := 241) (by rfl) (by decide) phi_8 phi_241 (by rfl)
private theorem step_624 : f 624 = 960 := fStep sig_624 phi_624 (by rfl) phi_1928
private theorem sig_64 : ArithmeticFunction.sigma 1 64 = 127 := by
  calc
    ArithmeticFunction.sigma 1 64 = ArithmeticFunction.sigma 1 (2 ^ 6) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 6) (by norm_num : Nat.Prime 2)
    _ = 127 := by norm_num [Finset.sum_range_succ]
private theorem sig_5 : ArithmeticFunction.sigma 1 5 = 6 := by
  calc
    ArithmeticFunction.sigma 1 5 = ArithmeticFunction.sigma 1 (5 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 5)
    _ = 6 := by norm_num [Finset.sum_range_succ]
private theorem sig_15 : ArithmeticFunction.sigma 1 15 = 24 :=
  sigMul (a := 3) (b := 5) (by rfl) (by decide) sig_3 sig_5 (by rfl)
private theorem sig_960 : ArithmeticFunction.sigma 1 960 = 3048 :=
  sigMul (a := 64) (b := 15) (by rfl) (by decide) sig_64 sig_15 (by rfl)
private theorem phi_64 : Nat.totient 64 = 32 := by
  calc
    Nat.totient 64 = Nat.totient (2 ^ 6) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide : 0 < (6 : Nat))
    _ = 32 := by decide +kernel
private theorem phi_5 : Nat.totient 5 = 4 := by
  calc
    Nat.totient 5 = Nat.totient (5 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by decide : 0 < (1 : Nat))
    _ = 4 := by decide +kernel
private theorem phi_15 : Nat.totient 15 = 8 :=
  phiMul (a := 3) (b := 5) (by rfl) (by decide) phi_3 phi_5 (by rfl)
private theorem phi_960 : Nat.totient 960 = 256 :=
  phiMul (a := 64) (b := 15) (by rfl) (by decide) phi_64 phi_15 (by rfl)
private theorem phi_7 : Nat.totient 7 = 6 := by
  calc
    Nat.totient 7 = Nat.totient (7 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by decide : 0 < (1 : Nat))
    _ = 6 := by decide +kernel
private theorem phi_59 : Nat.totient 59 = 58 := by
  calc
    Nat.totient 59 = Nat.totient (59 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 59) (by decide : 0 < (1 : Nat))
    _ = 58 := by decide +kernel
private theorem phi_413 : Nat.totient 413 = 348 :=
  phiMul (a := 7) (b := 59) (by rfl) (by decide) phi_7 phi_59 (by rfl)
private theorem phi_3304 : Nat.totient 3304 = 1392 :=
  phiMul (a := 8) (b := 413) (by rfl) (by decide) phi_8 phi_413 (by rfl)
private theorem step_960 : f 960 = 1392 := fStep sig_960 phi_960 (by rfl) phi_3304
private theorem sig_29 : ArithmeticFunction.sigma 1 29 = 30 := by
  calc
    ArithmeticFunction.sigma 1 29 = ArithmeticFunction.sigma 1 (29 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 29)
    _ = 30 := by norm_num [Finset.sum_range_succ]
private theorem sig_87 : ArithmeticFunction.sigma 1 87 = 120 :=
  sigMul (a := 3) (b := 29) (by rfl) (by decide) sig_3 sig_29 (by rfl)
private theorem sig_1392 : ArithmeticFunction.sigma 1 1392 = 3720 :=
  sigMul (a := 16) (b := 87) (by rfl) (by decide) sig_16 sig_87 (by rfl)
private theorem phi_29 : Nat.totient 29 = 28 := by
  calc
    Nat.totient 29 = Nat.totient (29 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 29) (by decide : 0 < (1 : Nat))
    _ = 28 := by decide +kernel
private theorem phi_87 : Nat.totient 87 = 56 :=
  phiMul (a := 3) (b := 29) (by rfl) (by decide) phi_3 phi_29 (by rfl)
private theorem phi_1392 : Nat.totient 1392 = 448 :=
  phiMul (a := 16) (b := 87) (by rfl) (by decide) phi_16 phi_87 (by rfl)
private theorem phi_521 : Nat.totient 521 = 520 := by
  calc
    Nat.totient 521 = Nat.totient (521 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 521) (by decide : 0 < (1 : Nat))
    _ = 520 := by decide +kernel
private theorem phi_4168 : Nat.totient 4168 = 2080 :=
  phiMul (a := 8) (b := 521) (by rfl) (by decide) phi_8 phi_521 (by rfl)
private theorem step_1392 : f 1392 = 2080 := fStep sig_1392 phi_1392 (by rfl) phi_4168
private theorem sig_32 : ArithmeticFunction.sigma 1 32 = 63 := by
  calc
    ArithmeticFunction.sigma 1 32 = ArithmeticFunction.sigma 1 (2 ^ 5) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 5) (by norm_num : Nat.Prime 2)
    _ = 63 := by norm_num [Finset.sum_range_succ]
private theorem sig_65 : ArithmeticFunction.sigma 1 65 = 84 :=
  sigMul (a := 5) (b := 13) (by rfl) (by decide) sig_5 sig_13 (by rfl)
private theorem sig_2080 : ArithmeticFunction.sigma 1 2080 = 5292 :=
  sigMul (a := 32) (b := 65) (by rfl) (by decide) sig_32 sig_65 (by rfl)
private theorem phi_32 : Nat.totient 32 = 16 := by
  calc
    Nat.totient 32 = Nat.totient (2 ^ 5) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide : 0 < (5 : Nat))
    _ = 16 := by decide +kernel
private theorem phi_65 : Nat.totient 65 = 48 :=
  phiMul (a := 5) (b := 13) (by rfl) (by decide) phi_5 phi_13 (by rfl)
private theorem phi_2080 : Nat.totient 2080 = 768 :=
  phiMul (a := 32) (b := 65) (by rfl) (by decide) phi_32 phi_65 (by rfl)
private theorem phi_4 : Nat.totient 4 = 2 := by
  calc
    Nat.totient 4 = Nat.totient (2 ^ 2) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide : 0 < (2 : Nat))
    _ = 2 := by decide +kernel
private theorem phi_101 : Nat.totient 101 = 100 := by
  calc
    Nat.totient 101 = Nat.totient (101 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 101) (by decide : 0 < (1 : Nat))
    _ = 100 := by decide +kernel
private theorem phi_505 : Nat.totient 505 = 400 :=
  phiMul (a := 5) (b := 101) (by rfl) (by decide) phi_5 phi_101 (by rfl)
private theorem phi_1515 : Nat.totient 1515 = 800 :=
  phiMul (a := 3) (b := 505) (by rfl) (by decide) phi_3 phi_505 (by rfl)
private theorem phi_6060 : Nat.totient 6060 = 1600 :=
  phiMul (a := 4) (b := 1515) (by rfl) (by decide) phi_4 phi_1515 (by rfl)
private theorem step_2080 : f 2080 = 1600 := fStep sig_2080 phi_2080 (by rfl) phi_6060
private theorem sig_25 : ArithmeticFunction.sigma 1 25 = 31 := by
  calc
    ArithmeticFunction.sigma 1 25 = ArithmeticFunction.sigma 1 (5 ^ 2) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 5)
    _ = 31 := by norm_num [Finset.sum_range_succ]
private theorem sig_1600 : ArithmeticFunction.sigma 1 1600 = 3937 :=
  sigMul (a := 64) (b := 25) (by rfl) (by decide) sig_64 sig_25 (by rfl)
private theorem phi_25 : Nat.totient 25 = 20 := by
  calc
    Nat.totient 25 = Nat.totient (5 ^ 2) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by decide : 0 < (2 : Nat))
    _ = 20 := by decide +kernel
private theorem phi_1600 : Nat.totient 1600 = 640 :=
  phiMul (a := 64) (b := 25) (by rfl) (by decide) phi_64 phi_25 (by rfl)
private theorem phi_23 : Nat.totient 23 = 22 := by
  calc
    Nat.totient 23 = Nat.totient (23 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 23) (by decide : 0 < (1 : Nat))
    _ = 22 := by decide +kernel
private theorem phi_199 : Nat.totient 199 = 198 := by
  calc
    Nat.totient 199 = Nat.totient (199 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 199) (by decide : 0 < (1 : Nat))
    _ = 198 := by decide +kernel
private theorem phi_4577 : Nat.totient 4577 = 4356 :=
  phiMul (a := 23) (b := 199) (by rfl) (by decide) phi_23 phi_199 (by rfl)
private theorem step_1600 : f 1600 = 4356 := fStep sig_1600 phi_1600 (by rfl) phi_4577
private theorem sig_4 : ArithmeticFunction.sigma 1 4 = 7 := by
  calc
    ArithmeticFunction.sigma 1 4 = ArithmeticFunction.sigma 1 (2 ^ 2) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 2)
    _ = 7 := by norm_num [Finset.sum_range_succ]
private theorem sig_9 : ArithmeticFunction.sigma 1 9 = 13 := by
  calc
    ArithmeticFunction.sigma 1 9 = ArithmeticFunction.sigma 1 (3 ^ 2) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 3)
    _ = 13 := by norm_num [Finset.sum_range_succ]
private theorem sig_121 : ArithmeticFunction.sigma 1 121 = 133 := by
  calc
    ArithmeticFunction.sigma 1 121 = ArithmeticFunction.sigma 1 (11 ^ 2) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 11)
    _ = 133 := by norm_num [Finset.sum_range_succ]
private theorem sig_1089 : ArithmeticFunction.sigma 1 1089 = 1729 :=
  sigMul (a := 9) (b := 121) (by rfl) (by decide) sig_9 sig_121 (by rfl)
private theorem sig_4356 : ArithmeticFunction.sigma 1 4356 = 12103 :=
  sigMul (a := 4) (b := 1089) (by rfl) (by decide) sig_4 sig_1089 (by rfl)
private theorem phi_9 : Nat.totient 9 = 6 := by
  calc
    Nat.totient 9 = Nat.totient (3 ^ 2) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by decide : 0 < (2 : Nat))
    _ = 6 := by decide +kernel
private theorem phi_121 : Nat.totient 121 = 110 := by
  calc
    Nat.totient 121 = Nat.totient (11 ^ 2) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 11) (by decide : 0 < (2 : Nat))
    _ = 110 := by decide +kernel
private theorem phi_1089 : Nat.totient 1089 = 660 :=
  phiMul (a := 9) (b := 121) (by rfl) (by decide) phi_9 phi_121 (by rfl)
private theorem phi_4356 : Nat.totient 4356 = 1320 :=
  phiMul (a := 4) (b := 1089) (by rfl) (by decide) phi_4 phi_1089 (by rfl)
private theorem phi_31 : Nat.totient 31 = 30 := by
  calc
    Nat.totient 31 = Nat.totient (31 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 31) (by decide : 0 < (1 : Nat))
    _ = 30 := by decide +kernel
private theorem phi_433 : Nat.totient 433 = 432 := by
  calc
    Nat.totient 433 = Nat.totient (433 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 433) (by decide : 0 < (1 : Nat))
    _ = 432 := by decide +kernel
private theorem phi_13423 : Nat.totient 13423 = 12960 :=
  phiMul (a := 31) (b := 433) (by rfl) (by decide) phi_31 phi_433 (by rfl)
private theorem step_4356 : f 4356 = 12960 := fStep sig_4356 phi_4356 (by rfl) phi_13423
private theorem sig_139 : ArithmeticFunction.sigma 1 139 = 140 := by
  calc
    ArithmeticFunction.sigma 1 139 = ArithmeticFunction.sigma 1 (139 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 139)
    _ = 140 := by norm_num [Finset.sum_range_succ]
private theorem sig_556 : ArithmeticFunction.sigma 1 556 = 980 :=
  sigMul (a := 4) (b := 139) (by rfl) (by decide) sig_4 sig_139 (by rfl)
private theorem phi_139 : Nat.totient 139 = 138 := by
  calc
    Nat.totient 139 = Nat.totient (139 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 139) (by decide : 0 < (1 : Nat))
    _ = 138 := by decide +kernel
private theorem phi_556 : Nat.totient 556 = 276 :=
  phiMul (a := 4) (b := 139) (by rfl) (by decide) phi_4 phi_139 (by rfl)
private theorem step_556 : f 556 = 624 := fStep sig_556 phi_556 (by rfl) phi_1256
private theorem sig_557 : ArithmeticFunction.sigma 1 557 = 558 := by
  calc
    ArithmeticFunction.sigma 1 557 = ArithmeticFunction.sigma 1 (557 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 557)
    _ = 558 := by norm_num [Finset.sum_range_succ]
private theorem phi_557 : Nat.totient 557 = 556 := by
  calc
    Nat.totient 557 = Nat.totient (557 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 557) (by decide : 0 < (1 : Nat))
    _ = 556 := by decide +kernel
private theorem phi_1114 : Nat.totient 1114 = 556 :=
  phiMul (a := 2) (b := 557) (by rfl) (by decide) phi_2 phi_557 (by rfl)
private theorem step_557 : f 557 = 556 := fStep sig_557 phi_557 (by rfl) phi_1114
private theorem sig_145 : ArithmeticFunction.sigma 1 145 = 180 :=
  sigMul (a := 5) (b := 29) (by rfl) (by decide) sig_5 sig_29 (by rfl)
private theorem sig_580 : ArithmeticFunction.sigma 1 580 = 1260 :=
  sigMul (a := 4) (b := 145) (by rfl) (by decide) sig_4 sig_145 (by rfl)
private theorem phi_145 : Nat.totient 145 = 112 :=
  phiMul (a := 5) (b := 29) (by rfl) (by decide) phi_5 phi_29 (by rfl)
private theorem phi_580 : Nat.totient 580 = 224 :=
  phiMul (a := 4) (b := 145) (by rfl) (by decide) phi_4 phi_145 (by rfl)
private theorem phi_53 : Nat.totient 53 = 52 := by
  calc
    Nat.totient 53 = Nat.totient (53 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 53) (by decide : 0 < (1 : Nat))
    _ = 52 := by decide +kernel
private theorem phi_371 : Nat.totient 371 = 312 :=
  phiMul (a := 7) (b := 53) (by rfl) (by decide) phi_7 phi_53 (by rfl)
private theorem phi_1484 : Nat.totient 1484 = 624 :=
  phiMul (a := 4) (b := 371) (by rfl) (by decide) phi_4 phi_371 (by rfl)
private theorem step_580 : f 580 = 624 := fStep sig_580 phi_580 (by rfl) phi_1484
private theorem sig_27 : ArithmeticFunction.sigma 1 27 = 40 := by
  calc
    ArithmeticFunction.sigma 1 27 = ArithmeticFunction.sigma 1 (3 ^ 3) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 3)
    _ = 40 := by norm_num [Finset.sum_range_succ]
private theorem sig_351 : ArithmeticFunction.sigma 1 351 = 560 :=
  sigMul (a := 27) (b := 13) (by rfl) (by decide) sig_27 sig_13 (by rfl)
private theorem sig_702 : ArithmeticFunction.sigma 1 702 = 1680 :=
  sigMul (a := 2) (b := 351) (by rfl) (by decide) sig_2 sig_351 (by rfl)
private theorem phi_27 : Nat.totient 27 = 18 := by
  calc
    Nat.totient 27 = Nat.totient (3 ^ 3) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by decide : 0 < (3 : Nat))
    _ = 18 := by decide +kernel
private theorem phi_351 : Nat.totient 351 = 216 :=
  phiMul (a := 27) (b := 13) (by rfl) (by decide) phi_27 phi_13 (by rfl)
private theorem phi_702 : Nat.totient 702 = 216 :=
  phiMul (a := 2) (b := 351) (by rfl) (by decide) phi_2 phi_351 (by rfl)
private theorem phi_79 : Nat.totient 79 = 78 := by
  calc
    Nat.totient 79 = Nat.totient (79 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 79) (by decide : 0 < (1 : Nat))
    _ = 78 := by decide +kernel
private theorem phi_237 : Nat.totient 237 = 156 :=
  phiMul (a := 3) (b := 79) (by rfl) (by decide) phi_3 phi_79 (by rfl)
private theorem phi_1896 : Nat.totient 1896 = 624 :=
  phiMul (a := 8) (b := 237) (by rfl) (by decide) phi_8 phi_237 (by rfl)
private theorem step_702 : f 702 = 624 := fStep sig_702 phi_702 (by rfl) phi_1896
private theorem sig_71 : ArithmeticFunction.sigma 1 71 = 72 := by
  calc
    ArithmeticFunction.sigma 1 71 = ArithmeticFunction.sigma 1 (71 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 71)
    _ = 72 := by norm_num [Finset.sum_range_succ]
private theorem sig_355 : ArithmeticFunction.sigma 1 355 = 432 :=
  sigMul (a := 5) (b := 71) (by rfl) (by decide) sig_5 sig_71 (by rfl)
private theorem sig_710 : ArithmeticFunction.sigma 1 710 = 1296 :=
  sigMul (a := 2) (b := 355) (by rfl) (by decide) sig_2 sig_355 (by rfl)
private theorem phi_71 : Nat.totient 71 = 70 := by
  calc
    Nat.totient 71 = Nat.totient (71 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 71) (by decide : 0 < (1 : Nat))
    _ = 70 := by decide +kernel
private theorem phi_355 : Nat.totient 355 = 280 :=
  phiMul (a := 5) (b := 71) (by rfl) (by decide) phi_5 phi_71 (by rfl)
private theorem phi_710 : Nat.totient 710 = 280 :=
  phiMul (a := 2) (b := 355) (by rfl) (by decide) phi_2 phi_355 (by rfl)
private theorem phi_197 : Nat.totient 197 = 196 := by
  calc
    Nat.totient 197 = Nat.totient (197 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 197) (by decide : 0 < (1 : Nat))
    _ = 196 := by decide +kernel
private theorem phi_1576 : Nat.totient 1576 = 784 :=
  phiMul (a := 8) (b := 197) (by rfl) (by decide) phi_8 phi_197 (by rfl)
private theorem step_710 : f 710 = 784 := fStep sig_710 phi_710 (by rfl) phi_1576
private theorem sig_49 : ArithmeticFunction.sigma 1 49 = 57 := by
  calc
    ArithmeticFunction.sigma 1 49 = ArithmeticFunction.sigma 1 (7 ^ 2) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 7)
    _ = 57 := by norm_num [Finset.sum_range_succ]
private theorem sig_784 : ArithmeticFunction.sigma 1 784 = 1767 :=
  sigMul (a := 16) (b := 49) (by rfl) (by decide) sig_16 sig_49 (by rfl)
private theorem phi_49 : Nat.totient 49 = 42 := by
  calc
    Nat.totient 49 = Nat.totient (7 ^ 2) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by decide : 0 < (2 : Nat))
    _ = 42 := by decide +kernel
private theorem phi_784 : Nat.totient 784 = 336 :=
  phiMul (a := 16) (b := 49) (by rfl) (by decide) phi_16 phi_49 (by rfl)
private theorem phi_701 : Nat.totient 701 = 700 := by
  calc
    Nat.totient 701 = Nat.totient (701 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 701) (by decide : 0 < (1 : Nat))
    _ = 700 := by decide +kernel
private theorem phi_2103 : Nat.totient 2103 = 1400 :=
  phiMul (a := 3) (b := 701) (by rfl) (by decide) phi_3 phi_701 (by rfl)
private theorem step_784 : f 784 = 1400 := fStep sig_784 phi_784 (by rfl) phi_2103
private theorem sig_8 : ArithmeticFunction.sigma 1 8 = 15 := by
  calc
    ArithmeticFunction.sigma 1 8 = ArithmeticFunction.sigma 1 (2 ^ 3) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 2)
    _ = 15 := by norm_num [Finset.sum_range_succ]
private theorem sig_7 : ArithmeticFunction.sigma 1 7 = 8 := by
  calc
    ArithmeticFunction.sigma 1 7 = ArithmeticFunction.sigma 1 (7 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 7)
    _ = 8 := by norm_num [Finset.sum_range_succ]
private theorem sig_175 : ArithmeticFunction.sigma 1 175 = 248 :=
  sigMul (a := 25) (b := 7) (by rfl) (by decide) sig_25 sig_7 (by rfl)
private theorem sig_1400 : ArithmeticFunction.sigma 1 1400 = 3720 :=
  sigMul (a := 8) (b := 175) (by rfl) (by decide) sig_8 sig_175 (by rfl)
private theorem phi_175 : Nat.totient 175 = 120 :=
  phiMul (a := 25) (b := 7) (by rfl) (by decide) phi_25 phi_7 (by rfl)
private theorem phi_1400 : Nat.totient 1400 = 480 :=
  phiMul (a := 8) (b := 175) (by rfl) (by decide) phi_8 phi_175 (by rfl)
private theorem phi_525 : Nat.totient 525 = 240 :=
  phiMul (a := 3) (b := 175) (by rfl) (by decide) phi_3 phi_175 (by rfl)
private theorem phi_4200 : Nat.totient 4200 = 960 :=
  phiMul (a := 8) (b := 525) (by rfl) (by decide) phi_8 phi_525 (by rfl)
private theorem step_1400 : f 1400 = 960 := fStep sig_1400 phi_1400 (by rfl) phi_4200
private theorem sig_41 : ArithmeticFunction.sigma 1 41 = 42 := by
  calc
    ArithmeticFunction.sigma 1 41 = ArithmeticFunction.sigma 1 (41 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 41)
    _ = 42 := by norm_num [Finset.sum_range_succ]
private theorem sig_369 : ArithmeticFunction.sigma 1 369 = 546 :=
  sigMul (a := 9) (b := 41) (by rfl) (by decide) sig_9 sig_41 (by rfl)
private theorem sig_738 : ArithmeticFunction.sigma 1 738 = 1638 :=
  sigMul (a := 2) (b := 369) (by rfl) (by decide) sig_2 sig_369 (by rfl)
private theorem phi_41 : Nat.totient 41 = 40 := by
  calc
    Nat.totient 41 = Nat.totient (41 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 41) (by decide : 0 < (1 : Nat))
    _ = 40 := by decide +kernel
private theorem phi_369 : Nat.totient 369 = 240 :=
  phiMul (a := 9) (b := 41) (by rfl) (by decide) phi_9 phi_41 (by rfl)
private theorem phi_738 : Nat.totient 738 = 240 :=
  phiMul (a := 2) (b := 369) (by rfl) (by decide) phi_2 phi_369 (by rfl)
private theorem phi_313 : Nat.totient 313 = 312 := by
  calc
    Nat.totient 313 = Nat.totient (313 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 313) (by decide : 0 < (1 : Nat))
    _ = 312 := by decide +kernel
private theorem phi_939 : Nat.totient 939 = 624 :=
  phiMul (a := 3) (b := 313) (by rfl) (by decide) phi_3 phi_313 (by rfl)
private theorem phi_1878 : Nat.totient 1878 = 624 :=
  phiMul (a := 2) (b := 939) (by rfl) (by decide) phi_2 phi_939 (by rfl)
private theorem step_738 : f 738 = 624 := fStep sig_738 phi_738 (by rfl) phi_1878
private theorem sig_739 : ArithmeticFunction.sigma 1 739 = 740 := by
  calc
    ArithmeticFunction.sigma 1 739 = ArithmeticFunction.sigma 1 (739 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 739)
    _ = 740 := by norm_num [Finset.sum_range_succ]
private theorem phi_739 : Nat.totient 739 = 738 := by
  calc
    Nat.totient 739 = Nat.totient (739 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 739) (by decide : 0 < (1 : Nat))
    _ = 738 := by decide +kernel
private theorem phi_1478 : Nat.totient 1478 = 738 :=
  phiMul (a := 2) (b := 739) (by rfl) (by decide) phi_2 phi_739 (by rfl)
private theorem step_739 : f 739 = 738 := fStep sig_739 phi_739 (by rfl) phi_1478
private theorem sig_37 : ArithmeticFunction.sigma 1 37 = 38 := by
  calc
    ArithmeticFunction.sigma 1 37 = ArithmeticFunction.sigma 1 (37 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 37)
    _ = 38 := by norm_num [Finset.sum_range_succ]
private theorem sig_185 : ArithmeticFunction.sigma 1 185 = 228 :=
  sigMul (a := 5) (b := 37) (by rfl) (by decide) sig_5 sig_37 (by rfl)
private theorem sig_740 : ArithmeticFunction.sigma 1 740 = 1596 :=
  sigMul (a := 4) (b := 185) (by rfl) (by decide) sig_4 sig_185 (by rfl)
private theorem phi_37 : Nat.totient 37 = 36 := by
  calc
    Nat.totient 37 = Nat.totient (37 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 37) (by decide : 0 < (1 : Nat))
    _ = 36 := by decide +kernel
private theorem phi_185 : Nat.totient 185 = 144 :=
  phiMul (a := 5) (b := 37) (by rfl) (by decide) phi_5 phi_37 (by rfl)
private theorem phi_740 : Nat.totient 740 = 288 :=
  phiMul (a := 4) (b := 185) (by rfl) (by decide) phi_4 phi_185 (by rfl)
private theorem phi_471 : Nat.totient 471 = 312 :=
  phiMul (a := 3) (b := 157) (by rfl) (by decide) phi_3 phi_157 (by rfl)
private theorem phi_1884 : Nat.totient 1884 = 624 :=
  phiMul (a := 4) (b := 471) (by rfl) (by decide) phi_4 phi_471 (by rfl)
private theorem step_740 : f 740 = 624 := fStep sig_740 phi_740 (by rfl) phi_1884
private theorem sig_11 : ArithmeticFunction.sigma 1 11 = 12 := by
  calc
    ArithmeticFunction.sigma 1 11 = ArithmeticFunction.sigma 1 (11 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 11)
    _ = 12 := by norm_num [Finset.sum_range_succ]
private theorem sig_17 : ArithmeticFunction.sigma 1 17 = 18 := by
  calc
    ArithmeticFunction.sigma 1 17 = ArithmeticFunction.sigma 1 (17 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 17)
    _ = 18 := by norm_num [Finset.sum_range_succ]
private theorem sig_187 : ArithmeticFunction.sigma 1 187 = 216 :=
  sigMul (a := 11) (b := 17) (by rfl) (by decide) sig_11 sig_17 (by rfl)
private theorem sig_748 : ArithmeticFunction.sigma 1 748 = 1512 :=
  sigMul (a := 4) (b := 187) (by rfl) (by decide) sig_4 sig_187 (by rfl)
private theorem phi_11 : Nat.totient 11 = 10 := by
  calc
    Nat.totient 11 = Nat.totient (11 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 11) (by decide : 0 < (1 : Nat))
    _ = 10 := by decide +kernel
private theorem phi_17 : Nat.totient 17 = 16 := by
  calc
    Nat.totient 17 = Nat.totient (17 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 17) (by decide : 0 < (1 : Nat))
    _ = 16 := by decide +kernel
private theorem phi_187 : Nat.totient 187 = 160 :=
  phiMul (a := 11) (b := 17) (by rfl) (by decide) phi_11 phi_17 (by rfl)
private theorem phi_748 : Nat.totient 748 = 320 :=
  phiMul (a := 4) (b := 187) (by rfl) (by decide) phi_4 phi_187 (by rfl)
private theorem phi_229 : Nat.totient 229 = 228 := by
  calc
    Nat.totient 229 = Nat.totient (229 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 229) (by decide : 0 < (1 : Nat))
    _ = 228 := by decide +kernel
private theorem phi_1832 : Nat.totient 1832 = 912 :=
  phiMul (a := 8) (b := 229) (by rfl) (by decide) phi_8 phi_229 (by rfl)
private theorem step_748 : f 748 = 912 := fStep sig_748 phi_748 (by rfl) phi_1832
private theorem sig_19 : ArithmeticFunction.sigma 1 19 = 20 := by
  calc
    ArithmeticFunction.sigma 1 19 = ArithmeticFunction.sigma 1 (19 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 19)
    _ = 20 := by norm_num [Finset.sum_range_succ]
private theorem sig_57 : ArithmeticFunction.sigma 1 57 = 80 :=
  sigMul (a := 3) (b := 19) (by rfl) (by decide) sig_3 sig_19 (by rfl)
private theorem sig_912 : ArithmeticFunction.sigma 1 912 = 2480 :=
  sigMul (a := 16) (b := 57) (by rfl) (by decide) sig_16 sig_57 (by rfl)
private theorem phi_19 : Nat.totient 19 = 18 := by
  calc
    Nat.totient 19 = Nat.totient (19 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 19) (by decide : 0 < (1 : Nat))
    _ = 18 := by decide +kernel
private theorem phi_57 : Nat.totient 57 = 36 :=
  phiMul (a := 3) (b := 19) (by rfl) (by decide) phi_3 phi_19 (by rfl)
private theorem phi_912 : Nat.totient 912 = 288 :=
  phiMul (a := 16) (b := 57) (by rfl) (by decide) phi_16 phi_57 (by rfl)
private theorem phi_173 : Nat.totient 173 = 172 := by
  calc
    Nat.totient 173 = Nat.totient (173 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 173) (by decide : 0 < (1 : Nat))
    _ = 172 := by decide +kernel
private theorem phi_2768 : Nat.totient 2768 = 1376 :=
  phiMul (a := 16) (b := 173) (by rfl) (by decide) phi_16 phi_173 (by rfl)
private theorem step_912 : f 912 = 1376 := fStep sig_912 phi_912 (by rfl) phi_2768
private theorem sig_43 : ArithmeticFunction.sigma 1 43 = 44 := by
  calc
    ArithmeticFunction.sigma 1 43 = ArithmeticFunction.sigma 1 (43 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 43)
    _ = 44 := by norm_num [Finset.sum_range_succ]
private theorem sig_1376 : ArithmeticFunction.sigma 1 1376 = 2772 :=
  sigMul (a := 32) (b := 43) (by rfl) (by decide) sig_32 sig_43 (by rfl)
private theorem phi_43 : Nat.totient 43 = 42 := by
  calc
    Nat.totient 43 = Nat.totient (43 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 43) (by decide : 0 < (1 : Nat))
    _ = 42 := by decide +kernel
private theorem phi_1376 : Nat.totient 1376 = 672 :=
  phiMul (a := 32) (b := 43) (by rfl) (by decide) phi_32 phi_43 (by rfl)
private theorem phi_287 : Nat.totient 287 = 240 :=
  phiMul (a := 7) (b := 41) (by rfl) (by decide) phi_7 phi_41 (by rfl)
private theorem phi_861 : Nat.totient 861 = 480 :=
  phiMul (a := 3) (b := 287) (by rfl) (by decide) phi_3 phi_287 (by rfl)
private theorem phi_3444 : Nat.totient 3444 = 960 :=
  phiMul (a := 4) (b := 861) (by rfl) (by decide) phi_4 phi_861 (by rfl)
private theorem step_1376 : f 1376 = 960 := fStep sig_1376 phi_1376 (by rfl) phi_3444
private theorem sig_263 : ArithmeticFunction.sigma 1 263 = 264 := by
  calc
    ArithmeticFunction.sigma 1 263 = ArithmeticFunction.sigma 1 (263 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 263)
    _ = 264 := by norm_num [Finset.sum_range_succ]
private theorem sig_789 : ArithmeticFunction.sigma 1 789 = 1056 :=
  sigMul (a := 3) (b := 263) (by rfl) (by decide) sig_3 sig_263 (by rfl)
private theorem phi_263 : Nat.totient 263 = 262 := by
  calc
    Nat.totient 263 = Nat.totient (263 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 263) (by decide : 0 < (1 : Nat))
    _ = 262 := by decide +kernel
private theorem phi_789 : Nat.totient 789 = 524 :=
  phiMul (a := 3) (b := 263) (by rfl) (by decide) phi_3 phi_263 (by rfl)
private theorem phi_395 : Nat.totient 395 = 312 :=
  phiMul (a := 5) (b := 79) (by rfl) (by decide) phi_5 phi_79 (by rfl)
private theorem phi_1580 : Nat.totient 1580 = 624 :=
  phiMul (a := 4) (b := 395) (by rfl) (by decide) phi_4 phi_395 (by rfl)
private theorem step_789 : f 789 = 624 := fStep sig_789 phi_789 (by rfl) phi_1580
private theorem sig_137 : ArithmeticFunction.sigma 1 137 = 138 := by
  calc
    ArithmeticFunction.sigma 1 137 = ArithmeticFunction.sigma 1 (137 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 137)
    _ = 138 := by norm_num [Finset.sum_range_succ]
private theorem sig_411 : ArithmeticFunction.sigma 1 411 = 552 :=
  sigMul (a := 3) (b := 137) (by rfl) (by decide) sig_3 sig_137 (by rfl)
private theorem sig_822 : ArithmeticFunction.sigma 1 822 = 1656 :=
  sigMul (a := 2) (b := 411) (by rfl) (by decide) sig_2 sig_411 (by rfl)
private theorem phi_137 : Nat.totient 137 = 136 := by
  calc
    Nat.totient 137 = Nat.totient (137 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 137) (by decide : 0 < (1 : Nat))
    _ = 136 := by decide +kernel
private theorem phi_411 : Nat.totient 411 = 272 :=
  phiMul (a := 3) (b := 137) (by rfl) (by decide) phi_3 phi_137 (by rfl)
private theorem phi_822 : Nat.totient 822 = 272 :=
  phiMul (a := 2) (b := 411) (by rfl) (by decide) phi_2 phi_411 (by rfl)
private theorem step_822 : f 822 = 960 := fStep sig_822 phi_822 (by rfl) phi_1928
private theorem sig_823 : ArithmeticFunction.sigma 1 823 = 824 := by
  calc
    ArithmeticFunction.sigma 1 823 = ArithmeticFunction.sigma 1 (823 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 823)
    _ = 824 := by norm_num [Finset.sum_range_succ]
private theorem phi_823 : Nat.totient 823 = 822 := by
  calc
    Nat.totient 823 = Nat.totient (823 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 823) (by decide : 0 < (1 : Nat))
    _ = 822 := by decide +kernel
private theorem phi_1646 : Nat.totient 1646 = 822 :=
  phiMul (a := 2) (b := 823) (by rfl) (by decide) phi_2 phi_823 (by rfl)
private theorem step_823 : f 823 = 822 := fStep sig_823 phi_823 (by rfl) phi_1646
private theorem sig_841 : ArithmeticFunction.sigma 1 841 = 871 := by
  calc
    ArithmeticFunction.sigma 1 841 = ArithmeticFunction.sigma 1 (29 ^ 2) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 29)
    _ = 871 := by norm_num [Finset.sum_range_succ]
private theorem phi_841 : Nat.totient 841 = 812 := by
  calc
    Nat.totient 841 = Nat.totient (29 ^ 2) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 29) (by decide : 0 < (2 : Nat))
    _ = 812 := by decide +kernel
private theorem phi_1683 : Nat.totient 1683 = 960 :=
  phiMul (a := 9) (b := 187) (by rfl) (by decide) phi_9 phi_187 (by rfl)
private theorem step_841 : f 841 = 960 := fStep sig_841 phi_841 (by rfl) phi_1683
private theorem sig_213 : ArithmeticFunction.sigma 1 213 = 288 :=
  sigMul (a := 3) (b := 71) (by rfl) (by decide) sig_3 sig_71 (by rfl)
private theorem sig_852 : ArithmeticFunction.sigma 1 852 = 2016 :=
  sigMul (a := 4) (b := 213) (by rfl) (by decide) sig_4 sig_213 (by rfl)
private theorem phi_213 : Nat.totient 213 = 140 :=
  phiMul (a := 3) (b := 71) (by rfl) (by decide) phi_3 phi_71 (by rfl)
private theorem phi_852 : Nat.totient 852 = 280 :=
  phiMul (a := 4) (b := 213) (by rfl) (by decide) phi_4 phi_213 (by rfl)
private theorem phi_2296 : Nat.totient 2296 = 960 :=
  phiMul (a := 8) (b := 287) (by rfl) (by decide) phi_8 phi_287 (by rfl)
private theorem step_852 : f 852 = 960 := fStep sig_852 phi_852 (by rfl) phi_2296
private theorem sig_853 : ArithmeticFunction.sigma 1 853 = 854 := by
  calc
    ArithmeticFunction.sigma 1 853 = ArithmeticFunction.sigma 1 (853 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 853)
    _ = 854 := by norm_num [Finset.sum_range_succ]
private theorem phi_853 : Nat.totient 853 = 852 := by
  calc
    Nat.totient 853 = Nat.totient (853 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 853) (by decide : 0 < (1 : Nat))
    _ = 852 := by decide +kernel
private theorem phi_1706 : Nat.totient 1706 = 852 :=
  phiMul (a := 2) (b := 853) (by rfl) (by decide) phi_2 phi_853 (by rfl)
private theorem step_853 : f 853 = 852 := fStep sig_853 phi_853 (by rfl) phi_1706
private theorem sig_225 : ArithmeticFunction.sigma 1 225 = 403 :=
  sigMul (a := 9) (b := 25) (by rfl) (by decide) sig_9 sig_25 (by rfl)
private theorem sig_900 : ArithmeticFunction.sigma 1 900 = 2821 :=
  sigMul (a := 4) (b := 225) (by rfl) (by decide) sig_4 sig_225 (by rfl)
private theorem phi_225 : Nat.totient 225 = 120 :=
  phiMul (a := 9) (b := 25) (by rfl) (by decide) phi_9 phi_25 (by rfl)
private theorem phi_900 : Nat.totient 900 = 240 :=
  phiMul (a := 4) (b := 225) (by rfl) (by decide) phi_4 phi_225 (by rfl)
private theorem phi_3061 : Nat.totient 3061 = 3060 := by
  calc
    Nat.totient 3061 = Nat.totient (3061 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 3061) (by decide : 0 < (1 : Nat))
    _ = 3060 := by decide +kernel
private theorem step_900 : f 900 = 3060 := fStep sig_900 phi_900 (by rfl) phi_3061
private theorem sig_85 : ArithmeticFunction.sigma 1 85 = 108 :=
  sigMul (a := 5) (b := 17) (by rfl) (by decide) sig_5 sig_17 (by rfl)
private theorem sig_765 : ArithmeticFunction.sigma 1 765 = 1404 :=
  sigMul (a := 9) (b := 85) (by rfl) (by decide) sig_9 sig_85 (by rfl)
private theorem sig_3060 : ArithmeticFunction.sigma 1 3060 = 9828 :=
  sigMul (a := 4) (b := 765) (by rfl) (by decide) sig_4 sig_765 (by rfl)
private theorem phi_85 : Nat.totient 85 = 64 :=
  phiMul (a := 5) (b := 17) (by rfl) (by decide) phi_5 phi_17 (by rfl)
private theorem phi_765 : Nat.totient 765 = 384 :=
  phiMul (a := 9) (b := 85) (by rfl) (by decide) phi_9 phi_85 (by rfl)
private theorem phi_3060 : Nat.totient 3060 = 768 :=
  phiMul (a := 4) (b := 765) (by rfl) (by decide) phi_4 phi_765 (by rfl)
private theorem phi_883 : Nat.totient 883 = 882 := by
  calc
    Nat.totient 883 = Nat.totient (883 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 883) (by decide : 0 < (1 : Nat))
    _ = 882 := by decide +kernel
private theorem phi_2649 : Nat.totient 2649 = 1764 :=
  phiMul (a := 3) (b := 883) (by rfl) (by decide) phi_3 phi_883 (by rfl)
private theorem phi_10596 : Nat.totient 10596 = 3528 :=
  phiMul (a := 4) (b := 2649) (by rfl) (by decide) phi_4 phi_2649 (by rfl)
private theorem step_3060 : f 3060 = 3528 := fStep sig_3060 phi_3060 (by rfl) phi_10596
private theorem sig_441 : ArithmeticFunction.sigma 1 441 = 741 :=
  sigMul (a := 9) (b := 49) (by rfl) (by decide) sig_9 sig_49 (by rfl)
private theorem sig_3528 : ArithmeticFunction.sigma 1 3528 = 11115 :=
  sigMul (a := 8) (b := 441) (by rfl) (by decide) sig_8 sig_441 (by rfl)
private theorem phi_441 : Nat.totient 441 = 252 :=
  phiMul (a := 9) (b := 49) (by rfl) (by decide) phi_9 phi_49 (by rfl)
private theorem phi_3528 : Nat.totient 3528 = 1008 :=
  phiMul (a := 8) (b := 441) (by rfl) (by decide) phi_8 phi_441 (by rfl)
private theorem phi_449 : Nat.totient 449 = 448 := by
  calc
    Nat.totient 449 = Nat.totient (449 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 449) (by decide : 0 < (1 : Nat))
    _ = 448 := by decide +kernel
private theorem phi_12123 : Nat.totient 12123 = 8064 :=
  phiMul (a := 27) (b := 449) (by rfl) (by decide) phi_27 phi_449 (by rfl)
private theorem step_3528 : f 3528 = 8064 := fStep sig_3528 phi_3528 (by rfl) phi_12123
private theorem sig_128 : ArithmeticFunction.sigma 1 128 = 255 := by
  calc
    ArithmeticFunction.sigma 1 128 = ArithmeticFunction.sigma 1 (2 ^ 7) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 7) (by norm_num : Nat.Prime 2)
    _ = 255 := by norm_num [Finset.sum_range_succ]
private theorem sig_63 : ArithmeticFunction.sigma 1 63 = 104 :=
  sigMul (a := 9) (b := 7) (by rfl) (by decide) sig_9 sig_7 (by rfl)
private theorem sig_8064 : ArithmeticFunction.sigma 1 8064 = 26520 :=
  sigMul (a := 128) (b := 63) (by rfl) (by decide) sig_128 sig_63 (by rfl)
private theorem phi_128 : Nat.totient 128 = 64 := by
  calc
    Nat.totient 128 = Nat.totient (2 ^ 7) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide : 0 < (7 : Nat))
    _ = 64 := by decide +kernel
private theorem phi_63 : Nat.totient 63 = 36 :=
  phiMul (a := 9) (b := 7) (by rfl) (by decide) phi_9 phi_7 (by rfl)
private theorem phi_8064 : Nat.totient 8064 = 2304 :=
  phiMul (a := 128) (b := 63) (by rfl) (by decide) phi_128 phi_63 (by rfl)
private theorem phi_1201 : Nat.totient 1201 = 1200 := by
  calc
    Nat.totient 1201 = Nat.totient (1201 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 1201) (by decide : 0 < (1 : Nat))
    _ = 1200 := by decide +kernel
private theorem phi_3603 : Nat.totient 3603 = 2400 :=
  phiMul (a := 3) (b := 1201) (by rfl) (by decide) phi_3 phi_1201 (by rfl)
private theorem phi_28824 : Nat.totient 28824 = 9600 :=
  phiMul (a := 8) (b := 3603) (by rfl) (by decide) phi_8 phi_3603 (by rfl)
private theorem step_8064 : f 8064 = 9600 := fStep sig_8064 phi_8064 (by rfl) phi_28824
private theorem sig_75 : ArithmeticFunction.sigma 1 75 = 124 :=
  sigMul (a := 3) (b := 25) (by rfl) (by decide) sig_3 sig_25 (by rfl)
private theorem sig_9600 : ArithmeticFunction.sigma 1 9600 = 31620 :=
  sigMul (a := 128) (b := 75) (by rfl) (by decide) sig_128 sig_75 (by rfl)
private theorem phi_75 : Nat.totient 75 = 40 :=
  phiMul (a := 3) (b := 25) (by rfl) (by decide) phi_3 phi_25 (by rfl)
private theorem phi_9600 : Nat.totient 9600 = 2560 :=
  phiMul (a := 128) (b := 75) (by rfl) (by decide) phi_128 phi_75 (by rfl)
private theorem phi_1709 : Nat.totient 1709 = 1708 := by
  calc
    Nat.totient 1709 = Nat.totient (1709 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 1709) (by decide : 0 < (1 : Nat))
    _ = 1708 := by decide +kernel
private theorem phi_8545 : Nat.totient 8545 = 6832 :=
  phiMul (a := 5) (b := 1709) (by rfl) (by decide) phi_5 phi_1709 (by rfl)
private theorem phi_34180 : Nat.totient 34180 = 13664 :=
  phiMul (a := 4) (b := 8545) (by rfl) (by decide) phi_4 phi_8545 (by rfl)
private theorem step_9600 : f 9600 = 13664 := fStep sig_9600 phi_9600 (by rfl) phi_34180
private theorem sig_61 : ArithmeticFunction.sigma 1 61 = 62 := by
  calc
    ArithmeticFunction.sigma 1 61 = ArithmeticFunction.sigma 1 (61 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 61)
    _ = 62 := by norm_num [Finset.sum_range_succ]
private theorem sig_427 : ArithmeticFunction.sigma 1 427 = 496 :=
  sigMul (a := 7) (b := 61) (by rfl) (by decide) sig_7 sig_61 (by rfl)
private theorem sig_13664 : ArithmeticFunction.sigma 1 13664 = 31248 :=
  sigMul (a := 32) (b := 427) (by rfl) (by decide) sig_32 sig_427 (by rfl)
private theorem phi_61 : Nat.totient 61 = 60 := by
  calc
    Nat.totient 61 = Nat.totient (61 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 61) (by decide : 0 < (1 : Nat))
    _ = 60 := by decide +kernel
private theorem phi_427 : Nat.totient 427 = 360 :=
  phiMul (a := 7) (b := 61) (by rfl) (by decide) phi_7 phi_61 (by rfl)
private theorem phi_13664 : Nat.totient 13664 = 5760 :=
  phiMul (a := 32) (b := 427) (by rfl) (by decide) phi_32 phi_427 (by rfl)
private theorem phi_257 : Nat.totient 257 = 256 := by
  calc
    Nat.totient 257 = Nat.totient (257 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 257) (by decide : 0 < (1 : Nat))
    _ = 256 := by decide +kernel
private theorem phi_2313 : Nat.totient 2313 = 1536 :=
  phiMul (a := 9) (b := 257) (by rfl) (by decide) phi_9 phi_257 (by rfl)
private theorem phi_37008 : Nat.totient 37008 = 12288 :=
  phiMul (a := 16) (b := 2313) (by rfl) (by decide) phi_16 phi_2313 (by rfl)
private theorem step_13664 : f 13664 = 12288 := fStep sig_13664 phi_13664 (by rfl) phi_37008
private theorem sig_4096 : ArithmeticFunction.sigma 1 4096 = 8191 := by
  calc
    ArithmeticFunction.sigma 1 4096 = ArithmeticFunction.sigma 1 (2 ^ 12) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 12) (by norm_num : Nat.Prime 2)
    _ = 8191 := by norm_num [Finset.sum_range_succ]
private theorem sig_12288 : ArithmeticFunction.sigma 1 12288 = 32764 :=
  sigMul (a := 4096) (b := 3) (by rfl) (by decide) sig_4096 sig_3 (by rfl)
private theorem phi_4096 : Nat.totient 4096 = 2048 := by
  calc
    Nat.totient 4096 = Nat.totient (2 ^ 12) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide : 0 < (12 : Nat))
    _ = 2048 := by decide +kernel
private theorem phi_12288 : Nat.totient 12288 = 4096 :=
  phiMul (a := 4096) (b := 3) (by rfl) (by decide) phi_4096 phi_3 (by rfl)
private theorem phi_97 : Nat.totient 97 = 96 := by
  calc
    Nat.totient 97 = Nat.totient (97 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 97) (by decide : 0 < (1 : Nat))
    _ = 96 := by decide +kernel
private theorem phi_1843 : Nat.totient 1843 = 1728 :=
  phiMul (a := 19) (b := 97) (by rfl) (by decide) phi_19 phi_97 (by rfl)
private theorem phi_9215 : Nat.totient 9215 = 6912 :=
  phiMul (a := 5) (b := 1843) (by rfl) (by decide) phi_5 phi_1843 (by rfl)
private theorem phi_36860 : Nat.totient 36860 = 13824 :=
  phiMul (a := 4) (b := 9215) (by rfl) (by decide) phi_4 phi_9215 (by rfl)
private theorem step_12288 : f 12288 = 13824 := fStep sig_12288 phi_12288 (by rfl) phi_36860
private theorem sig_512 : ArithmeticFunction.sigma 1 512 = 1023 := by
  calc
    ArithmeticFunction.sigma 1 512 = ArithmeticFunction.sigma 1 (2 ^ 9) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 9) (by norm_num : Nat.Prime 2)
    _ = 1023 := by norm_num [Finset.sum_range_succ]
private theorem sig_13824 : ArithmeticFunction.sigma 1 13824 = 40920 :=
  sigMul (a := 512) (b := 27) (by rfl) (by decide) sig_512 sig_27 (by rfl)
private theorem phi_512 : Nat.totient 512 = 256 := by
  calc
    Nat.totient 512 = Nat.totient (2 ^ 9) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide : 0 < (9 : Nat))
    _ = 256 := by decide +kernel
private theorem phi_13824 : Nat.totient 13824 = 4608 :=
  phiMul (a := 512) (b := 27) (by rfl) (by decide) phi_512 phi_27 (by rfl)
private theorem phi_271 : Nat.totient 271 = 270 := by
  calc
    Nat.totient 271 = Nat.totient (271 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 271) (by decide : 0 < (1 : Nat))
    _ = 270 := by decide +kernel
private theorem phi_1897 : Nat.totient 1897 = 1620 :=
  phiMul (a := 7) (b := 271) (by rfl) (by decide) phi_7 phi_271 (by rfl)
private theorem phi_5691 : Nat.totient 5691 = 3240 :=
  phiMul (a := 3) (b := 1897) (by rfl) (by decide) phi_3 phi_1897 (by rfl)
private theorem phi_45528 : Nat.totient 45528 = 12960 :=
  phiMul (a := 8) (b := 5691) (by rfl) (by decide) phi_8 phi_5691 (by rfl)
private theorem step_13824 : f 13824 = 12960 := fStep sig_13824 phi_13824 (by rfl) phi_45528
private theorem sig_83 : ArithmeticFunction.sigma 1 83 = 84 := by
  calc
    ArithmeticFunction.sigma 1 83 = ArithmeticFunction.sigma 1 (83 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 83)
    _ = 84 := by norm_num [Finset.sum_range_succ]
private theorem sig_913 : ArithmeticFunction.sigma 1 913 = 1008 :=
  sigMul (a := 11) (b := 83) (by rfl) (by decide) sig_11 sig_83 (by rfl)
private theorem phi_83 : Nat.totient 83 = 82 := by
  calc
    Nat.totient 83 = Nat.totient (83 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 83) (by decide : 0 < (1 : Nat))
    _ = 82 := by decide +kernel
private theorem phi_913 : Nat.totient 913 = 820 :=
  phiMul (a := 11) (b := 83) (by rfl) (by decide) phi_11 phi_83 (by rfl)
private theorem phi_457 : Nat.totient 457 = 456 := by
  calc
    Nat.totient 457 = Nat.totient (457 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 457) (by decide : 0 < (1 : Nat))
    _ = 456 := by decide +kernel
private theorem phi_1828 : Nat.totient 1828 = 912 :=
  phiMul (a := 4) (b := 457) (by rfl) (by decide) phi_4 phi_457 (by rfl)
private theorem step_913 : f 913 = 912 := fStep sig_913 phi_913 (by rfl) phi_1828
private theorem sig_229 : ArithmeticFunction.sigma 1 229 = 230 := by
  calc
    ArithmeticFunction.sigma 1 229 = ArithmeticFunction.sigma 1 (229 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 229)
    _ = 230 := by norm_num [Finset.sum_range_succ]
private theorem sig_916 : ArithmeticFunction.sigma 1 916 = 1610 :=
  sigMul (a := 4) (b := 229) (by rfl) (by decide) sig_4 sig_229 (by rfl)
private theorem phi_916 : Nat.totient 916 = 456 :=
  phiMul (a := 4) (b := 229) (by rfl) (by decide) phi_4 phi_229 (by rfl)
private theorem phi_1033 : Nat.totient 1033 = 1032 := by
  calc
    Nat.totient 1033 = Nat.totient (1033 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 1033) (by decide : 0 < (1 : Nat))
    _ = 1032 := by decide +kernel
private theorem phi_2066 : Nat.totient 2066 = 1032 :=
  phiMul (a := 2) (b := 1033) (by rfl) (by decide) phi_2 phi_1033 (by rfl)
private theorem step_916 : f 916 = 1032 := fStep sig_916 phi_916 (by rfl) phi_2066
private theorem sig_129 : ArithmeticFunction.sigma 1 129 = 176 :=
  sigMul (a := 3) (b := 43) (by rfl) (by decide) sig_3 sig_43 (by rfl)
private theorem sig_1032 : ArithmeticFunction.sigma 1 1032 = 2640 :=
  sigMul (a := 8) (b := 129) (by rfl) (by decide) sig_8 sig_129 (by rfl)
private theorem phi_129 : Nat.totient 129 = 84 :=
  phiMul (a := 3) (b := 43) (by rfl) (by decide) phi_3 phi_43 (by rfl)
private theorem phi_1032 : Nat.totient 1032 = 336 :=
  phiMul (a := 8) (b := 129) (by rfl) (by decide) phi_8 phi_129 (by rfl)
private theorem phi_93 : Nat.totient 93 = 60 :=
  phiMul (a := 3) (b := 31) (by rfl) (by decide) phi_3 phi_31 (by rfl)
private theorem phi_2976 : Nat.totient 2976 = 960 :=
  phiMul (a := 32) (b := 93) (by rfl) (by decide) phi_32 phi_93 (by rfl)
private theorem step_1032 : f 1032 = 960 := fStep sig_1032 phi_1032 (by rfl) phi_2976
private theorem sig_77 : ArithmeticFunction.sigma 1 77 = 96 :=
  sigMul (a := 7) (b := 11) (by rfl) (by decide) sig_7 sig_11 (by rfl)
private theorem sig_231 : ArithmeticFunction.sigma 1 231 = 384 :=
  sigMul (a := 3) (b := 77) (by rfl) (by decide) sig_3 sig_77 (by rfl)
private theorem sig_924 : ArithmeticFunction.sigma 1 924 = 2688 :=
  sigMul (a := 4) (b := 231) (by rfl) (by decide) sig_4 sig_231 (by rfl)
private theorem phi_77 : Nat.totient 77 = 60 :=
  phiMul (a := 7) (b := 11) (by rfl) (by decide) phi_7 phi_11 (by rfl)
private theorem phi_231 : Nat.totient 231 = 120 :=
  phiMul (a := 3) (b := 77) (by rfl) (by decide) phi_3 phi_77 (by rfl)
private theorem phi_924 : Nat.totient 924 = 240 :=
  phiMul (a := 4) (b := 231) (by rfl) (by decide) phi_4 phi_231 (by rfl)
private theorem phi_183 : Nat.totient 183 = 120 :=
  phiMul (a := 3) (b := 61) (by rfl) (by decide) phi_3 phi_61 (by rfl)
private theorem phi_2928 : Nat.totient 2928 = 960 :=
  phiMul (a := 16) (b := 183) (by rfl) (by decide) phi_16 phi_183 (by rfl)
private theorem step_924 : f 924 = 960 := fStep sig_924 phi_924 (by rfl) phi_2928
private theorem sig_931 : ArithmeticFunction.sigma 1 931 = 1140 :=
  sigMul (a := 49) (b := 19) (by rfl) (by decide) sig_49 sig_19 (by rfl)
private theorem phi_931 : Nat.totient 931 = 756 :=
  phiMul (a := 49) (b := 19) (by rfl) (by decide) phi_49 phi_19 (by rfl)
private theorem step_931 : f 931 = 624 := fStep sig_931 phi_931 (by rfl) phi_1896
private theorem sig_67 : ArithmeticFunction.sigma 1 67 = 68 := by
  calc
    ArithmeticFunction.sigma 1 67 = ArithmeticFunction.sigma 1 (67 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 67)
    _ = 68 := by norm_num [Finset.sum_range_succ]
private theorem sig_469 : ArithmeticFunction.sigma 1 469 = 544 :=
  sigMul (a := 7) (b := 67) (by rfl) (by decide) sig_7 sig_67 (by rfl)
private theorem sig_938 : ArithmeticFunction.sigma 1 938 = 1632 :=
  sigMul (a := 2) (b := 469) (by rfl) (by decide) sig_2 sig_469 (by rfl)
private theorem phi_67 : Nat.totient 67 = 66 := by
  calc
    Nat.totient 67 = Nat.totient (67 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 67) (by decide : 0 < (1 : Nat))
    _ = 66 := by decide +kernel
private theorem phi_469 : Nat.totient 469 = 396 :=
  phiMul (a := 7) (b := 67) (by rfl) (by decide) phi_7 phi_67 (by rfl)
private theorem phi_938 : Nat.totient 938 = 396 :=
  phiMul (a := 2) (b := 469) (by rfl) (by decide) phi_2 phi_469 (by rfl)
private theorem phi_169 : Nat.totient 169 = 156 := by
  calc
    Nat.totient 169 = Nat.totient (13 ^ 2) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by decide : 0 < (2 : Nat))
    _ = 156 := by decide +kernel
private theorem phi_507 : Nat.totient 507 = 312 :=
  phiMul (a := 3) (b := 169) (by rfl) (by decide) phi_3 phi_169 (by rfl)
private theorem phi_2028 : Nat.totient 2028 = 624 :=
  phiMul (a := 4) (b := 507) (by rfl) (by decide) phi_4 phi_507 (by rfl)
private theorem step_938 : f 938 = 624 := fStep sig_938 phi_938 (by rfl) phi_2028
private theorem sig_961 : ArithmeticFunction.sigma 1 961 = 993 := by
  calc
    ArithmeticFunction.sigma 1 961 = ArithmeticFunction.sigma 1 (31 ^ 2) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 2) (by norm_num : Nat.Prime 31)
    _ = 993 := by norm_num [Finset.sum_range_succ]
private theorem phi_961 : Nat.totient 961 = 930 := by
  calc
    Nat.totient 961 = Nat.totient (31 ^ 2) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 31) (by decide : 0 < (2 : Nat))
    _ = 930 := by decide +kernel
private theorem phi_641 : Nat.totient 641 = 640 := by
  calc
    Nat.totient 641 = Nat.totient (641 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 641) (by decide : 0 < (1 : Nat))
    _ = 640 := by decide +kernel
private theorem phi_1923 : Nat.totient 1923 = 1280 :=
  phiMul (a := 3) (b := 641) (by rfl) (by decide) phi_3 phi_641 (by rfl)
private theorem step_961 : f 961 = 1280 := fStep sig_961 phi_961 (by rfl) phi_1923
private theorem sig_256 : ArithmeticFunction.sigma 1 256 = 511 := by
  calc
    ArithmeticFunction.sigma 1 256 = ArithmeticFunction.sigma 1 (2 ^ 8) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 8) (by norm_num : Nat.Prime 2)
    _ = 511 := by norm_num [Finset.sum_range_succ]
private theorem sig_1280 : ArithmeticFunction.sigma 1 1280 = 3066 :=
  sigMul (a := 256) (b := 5) (by rfl) (by decide) sig_256 sig_5 (by rfl)
private theorem phi_256 : Nat.totient 256 = 128 := by
  calc
    Nat.totient 256 = Nat.totient (2 ^ 8) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by decide : 0 < (8 : Nat))
    _ = 128 := by decide +kernel
private theorem phi_1280 : Nat.totient 1280 = 512 :=
  phiMul (a := 256) (b := 5) (by rfl) (by decide) phi_256 phi_5 (by rfl)
private theorem phi_1789 : Nat.totient 1789 = 1788 := by
  calc
    Nat.totient 1789 = Nat.totient (1789 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 1789) (by decide : 0 < (1 : Nat))
    _ = 1788 := by decide +kernel
private theorem phi_3578 : Nat.totient 3578 = 1788 :=
  phiMul (a := 2) (b := 1789) (by rfl) (by decide) phi_2 phi_1789 (by rfl)
private theorem step_1280 : f 1280 = 1788 := fStep sig_1280 phi_1280 (by rfl) phi_3578
private theorem sig_149 : ArithmeticFunction.sigma 1 149 = 150 := by
  calc
    ArithmeticFunction.sigma 1 149 = ArithmeticFunction.sigma 1 (149 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 149)
    _ = 150 := by norm_num [Finset.sum_range_succ]
private theorem sig_447 : ArithmeticFunction.sigma 1 447 = 600 :=
  sigMul (a := 3) (b := 149) (by rfl) (by decide) sig_3 sig_149 (by rfl)
private theorem sig_1788 : ArithmeticFunction.sigma 1 1788 = 4200 :=
  sigMul (a := 4) (b := 447) (by rfl) (by decide) sig_4 sig_447 (by rfl)
private theorem phi_149 : Nat.totient 149 = 148 := by
  calc
    Nat.totient 149 = Nat.totient (149 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 149) (by decide : 0 < (1 : Nat))
    _ = 148 := by decide +kernel
private theorem phi_447 : Nat.totient 447 = 296 :=
  phiMul (a := 3) (b := 149) (by rfl) (by decide) phi_3 phi_149 (by rfl)
private theorem phi_1788 : Nat.totient 1788 = 592 :=
  phiMul (a := 4) (b := 447) (by rfl) (by decide) phi_4 phi_447 (by rfl)
private theorem phi_599 : Nat.totient 599 = 598 := by
  calc
    Nat.totient 599 = Nat.totient (599 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 599) (by decide : 0 < (1 : Nat))
    _ = 598 := by decide +kernel
private theorem phi_4792 : Nat.totient 4792 = 2392 :=
  phiMul (a := 8) (b := 599) (by rfl) (by decide) phi_8 phi_599 (by rfl)
private theorem step_1788 : f 1788 = 2392 := fStep sig_1788 phi_1788 (by rfl) phi_4792
private theorem sig_23 : ArithmeticFunction.sigma 1 23 = 24 := by
  calc
    ArithmeticFunction.sigma 1 23 = ArithmeticFunction.sigma 1 (23 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 23)
    _ = 24 := by norm_num [Finset.sum_range_succ]
private theorem sig_299 : ArithmeticFunction.sigma 1 299 = 336 :=
  sigMul (a := 13) (b := 23) (by rfl) (by decide) sig_13 sig_23 (by rfl)
private theorem sig_2392 : ArithmeticFunction.sigma 1 2392 = 5040 :=
  sigMul (a := 8) (b := 299) (by rfl) (by decide) sig_8 sig_299 (by rfl)
private theorem phi_299 : Nat.totient 299 = 264 :=
  phiMul (a := 13) (b := 23) (by rfl) (by decide) phi_13 phi_23 (by rfl)
private theorem phi_2392 : Nat.totient 2392 = 1056 :=
  phiMul (a := 8) (b := 299) (by rfl) (by decide) phi_8 phi_299 (by rfl)
private theorem phi_127 : Nat.totient 127 = 126 := by
  calc
    Nat.totient 127 = Nat.totient (127 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 127) (by decide : 0 < (1 : Nat))
    _ = 126 := by decide +kernel
private theorem phi_381 : Nat.totient 381 = 252 :=
  phiMul (a := 3) (b := 127) (by rfl) (by decide) phi_3 phi_127 (by rfl)
private theorem phi_6096 : Nat.totient 6096 = 2016 :=
  phiMul (a := 16) (b := 381) (by rfl) (by decide) phi_16 phi_381 (by rfl)
private theorem step_2392 : f 2392 = 2016 := fStep sig_2392 phi_2392 (by rfl) phi_6096
private theorem sig_2016 : ArithmeticFunction.sigma 1 2016 = 6552 :=
  sigMul (a := 32) (b := 63) (by rfl) (by decide) sig_32 sig_63 (by rfl)
private theorem phi_2016 : Nat.totient 2016 = 576 :=
  phiMul (a := 32) (b := 63) (by rfl) (by decide) phi_32 phi_63 (by rfl)
private theorem phi_81 : Nat.totient 81 = 54 := by
  calc
    Nat.totient 81 = Nat.totient (3 ^ 4) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by decide : 0 < (4 : Nat))
    _ = 54 := by decide +kernel
private theorem phi_891 : Nat.totient 891 = 540 :=
  phiMul (a := 81) (b := 11) (by rfl) (by decide) phi_81 phi_11 (by rfl)
private theorem phi_7128 : Nat.totient 7128 = 2160 :=
  phiMul (a := 8) (b := 891) (by rfl) (by decide) phi_8 phi_891 (by rfl)
private theorem step_2016 : f 2016 = 2160 := fStep sig_2016 phi_2016 (by rfl) phi_7128
private theorem sig_135 : ArithmeticFunction.sigma 1 135 = 240 :=
  sigMul (a := 27) (b := 5) (by rfl) (by decide) sig_27 sig_5 (by rfl)
private theorem sig_2160 : ArithmeticFunction.sigma 1 2160 = 7440 :=
  sigMul (a := 16) (b := 135) (by rfl) (by decide) sig_16 sig_135 (by rfl)
private theorem phi_135 : Nat.totient 135 = 72 :=
  phiMul (a := 27) (b := 5) (by rfl) (by decide) phi_27 phi_5 (by rfl)
private theorem phi_2160 : Nat.totient 2160 = 576 :=
  phiMul (a := 16) (b := 135) (by rfl) (by decide) phi_16 phi_135 (by rfl)
private theorem phi_167 : Nat.totient 167 = 166 := by
  calc
    Nat.totient 167 = Nat.totient (167 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 167) (by decide : 0 < (1 : Nat))
    _ = 166 := by decide +kernel
private theorem phi_501 : Nat.totient 501 = 332 :=
  phiMul (a := 3) (b := 167) (by rfl) (by decide) phi_3 phi_167 (by rfl)
private theorem phi_8016 : Nat.totient 8016 = 2656 :=
  phiMul (a := 16) (b := 501) (by rfl) (by decide) phi_16 phi_501 (by rfl)
private theorem step_2160 : f 2160 = 2656 := fStep sig_2160 phi_2160 (by rfl) phi_8016
private theorem sig_2656 : ArithmeticFunction.sigma 1 2656 = 5292 :=
  sigMul (a := 32) (b := 83) (by rfl) (by decide) sig_32 sig_83 (by rfl)
private theorem phi_2656 : Nat.totient 2656 = 1312 :=
  phiMul (a := 32) (b := 83) (by rfl) (by decide) phi_32 phi_83 (by rfl)
private theorem phi_1651 : Nat.totient 1651 = 1512 :=
  phiMul (a := 13) (b := 127) (by rfl) (by decide) phi_13 phi_127 (by rfl)
private theorem phi_6604 : Nat.totient 6604 = 3024 :=
  phiMul (a := 4) (b := 1651) (by rfl) (by decide) phi_4 phi_1651 (by rfl)
private theorem step_2656 : f 2656 = 3024 := fStep sig_2656 phi_2656 (by rfl) phi_6604
private theorem sig_189 : ArithmeticFunction.sigma 1 189 = 320 :=
  sigMul (a := 27) (b := 7) (by rfl) (by decide) sig_27 sig_7 (by rfl)
private theorem sig_3024 : ArithmeticFunction.sigma 1 3024 = 9920 :=
  sigMul (a := 16) (b := 189) (by rfl) (by decide) sig_16 sig_189 (by rfl)
private theorem phi_189 : Nat.totient 189 = 108 :=
  phiMul (a := 27) (b := 7) (by rfl) (by decide) phi_27 phi_7 (by rfl)
private theorem phi_3024 : Nat.totient 3024 = 864 :=
  phiMul (a := 16) (b := 189) (by rfl) (by decide) phi_16 phi_189 (by rfl)
private theorem phi_337 : Nat.totient 337 = 336 := by
  calc
    Nat.totient 337 = Nat.totient (337 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 337) (by decide : 0 < (1 : Nat))
    _ = 336 := by decide +kernel
private theorem phi_10784 : Nat.totient 10784 = 5376 :=
  phiMul (a := 32) (b := 337) (by rfl) (by decide) phi_32 phi_337 (by rfl)
private theorem step_3024 : f 3024 = 5376 := fStep sig_3024 phi_3024 (by rfl) phi_10784
private theorem sig_21 : ArithmeticFunction.sigma 1 21 = 32 :=
  sigMul (a := 3) (b := 7) (by rfl) (by decide) sig_3 sig_7 (by rfl)
private theorem sig_5376 : ArithmeticFunction.sigma 1 5376 = 16352 :=
  sigMul (a := 256) (b := 21) (by rfl) (by decide) sig_256 sig_21 (by rfl)
private theorem phi_21 : Nat.totient 21 = 12 :=
  phiMul (a := 3) (b := 7) (by rfl) (by decide) phi_3 phi_7 (by rfl)
private theorem phi_5376 : Nat.totient 5376 = 1536 :=
  phiMul (a := 256) (b := 21) (by rfl) (by decide) phi_256 phi_21 (by rfl)
private theorem phi_559 : Nat.totient 559 = 504 :=
  phiMul (a := 13) (b := 43) (by rfl) (by decide) phi_13 phi_43 (by rfl)
private theorem phi_17888 : Nat.totient 17888 = 8064 :=
  phiMul (a := 32) (b := 559) (by rfl) (by decide) phi_32 phi_559 (by rfl)
private theorem step_5376 : f 5376 = 8064 := fStep sig_5376 phi_5376 (by rfl) phi_17888
private theorem sig_481 : ArithmeticFunction.sigma 1 481 = 532 :=
  sigMul (a := 13) (b := 37) (by rfl) (by decide) sig_13 sig_37 (by rfl)
private theorem sig_962 : ArithmeticFunction.sigma 1 962 = 1596 :=
  sigMul (a := 2) (b := 481) (by rfl) (by decide) sig_2 sig_481 (by rfl)
private theorem phi_481 : Nat.totient 481 = 432 :=
  phiMul (a := 13) (b := 37) (by rfl) (by decide) phi_13 phi_37 (by rfl)
private theorem phi_962 : Nat.totient 962 = 432 :=
  phiMul (a := 2) (b := 481) (by rfl) (by decide) phi_2 phi_481 (by rfl)
private theorem step_962 : f 962 = 624 := fStep sig_962 phi_962 (by rfl) phi_2028
private theorem sig_255 : ArithmeticFunction.sigma 1 255 = 432 :=
  sigMul (a := 3) (b := 85) (by rfl) (by decide) sig_3 sig_85 (by rfl)
private theorem sig_1020 : ArithmeticFunction.sigma 1 1020 = 3024 :=
  sigMul (a := 4) (b := 255) (by rfl) (by decide) sig_4 sig_255 (by rfl)
private theorem phi_255 : Nat.totient 255 = 128 :=
  phiMul (a := 3) (b := 85) (by rfl) (by decide) phi_3 phi_85 (by rfl)
private theorem phi_1020 : Nat.totient 1020 = 256 :=
  phiMul (a := 4) (b := 255) (by rfl) (by decide) phi_4 phi_255 (by rfl)
private theorem phi_205 : Nat.totient 205 = 160 :=
  phiMul (a := 5) (b := 41) (by rfl) (by decide) phi_5 phi_41 (by rfl)
private theorem phi_3280 : Nat.totient 3280 = 1280 :=
  phiMul (a := 16) (b := 205) (by rfl) (by decide) phi_16 phi_205 (by rfl)
private theorem step_1020 : f 1020 = 1280 := fStep sig_1020 phi_1020 (by rfl) phi_3280
private theorem sig_1021 : ArithmeticFunction.sigma 1 1021 = 1022 := by
  calc
    ArithmeticFunction.sigma 1 1021 = ArithmeticFunction.sigma 1 (1021 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 1021)
    _ = 1022 := by norm_num [Finset.sum_range_succ]
private theorem phi_1021 : Nat.totient 1021 = 1020 := by
  calc
    Nat.totient 1021 = Nat.totient (1021 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 1021) (by decide : 0 < (1 : Nat))
    _ = 1020 := by decide +kernel
private theorem phi_2042 : Nat.totient 2042 = 1020 :=
  phiMul (a := 2) (b := 1021) (by rfl) (by decide) phi_2 phi_1021 (by rfl)
private theorem step_1021 : f 1021 = 1020 := fStep sig_1021 phi_1021 (by rfl) phi_2042
private theorem sig_343 : ArithmeticFunction.sigma 1 343 = 400 := by
  calc
    ArithmeticFunction.sigma 1 343 = ArithmeticFunction.sigma 1 (7 ^ 3) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 7)
    _ = 400 := by norm_num [Finset.sum_range_succ]
private theorem sig_1029 : ArithmeticFunction.sigma 1 1029 = 1600 :=
  sigMul (a := 3) (b := 343) (by rfl) (by decide) sig_3 sig_343 (by rfl)
private theorem phi_343 : Nat.totient 343 = 294 := by
  calc
    Nat.totient 343 = Nat.totient (7 ^ 3) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by decide : 0 < (3 : Nat))
    _ = 294 := by decide +kernel
private theorem phi_1029 : Nat.totient 1029 = 588 :=
  phiMul (a := 3) (b := 343) (by rfl) (by decide) phi_3 phi_343 (by rfl)
private theorem phi_547 : Nat.totient 547 = 546 := by
  calc
    Nat.totient 547 = Nat.totient (547 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 547) (by decide : 0 < (1 : Nat))
    _ = 546 := by decide +kernel
private theorem phi_2188 : Nat.totient 2188 = 1092 :=
  phiMul (a := 4) (b := 547) (by rfl) (by decide) phi_4 phi_547 (by rfl)
private theorem step_1029 : f 1029 = 1092 := fStep sig_1029 phi_1029 (by rfl) phi_2188
private theorem sig_91 : ArithmeticFunction.sigma 1 91 = 112 :=
  sigMul (a := 7) (b := 13) (by rfl) (by decide) sig_7 sig_13 (by rfl)
private theorem sig_273 : ArithmeticFunction.sigma 1 273 = 448 :=
  sigMul (a := 3) (b := 91) (by rfl) (by decide) sig_3 sig_91 (by rfl)
private theorem sig_1092 : ArithmeticFunction.sigma 1 1092 = 3136 :=
  sigMul (a := 4) (b := 273) (by rfl) (by decide) sig_4 sig_273 (by rfl)
private theorem phi_91 : Nat.totient 91 = 72 :=
  phiMul (a := 7) (b := 13) (by rfl) (by decide) phi_7 phi_13 (by rfl)
private theorem phi_273 : Nat.totient 273 = 144 :=
  phiMul (a := 3) (b := 91) (by rfl) (by decide) phi_3 phi_91 (by rfl)
private theorem phi_1092 : Nat.totient 1092 = 288 :=
  phiMul (a := 4) (b := 273) (by rfl) (by decide) phi_4 phi_273 (by rfl)
private theorem phi_107 : Nat.totient 107 = 106 := by
  calc
    Nat.totient 107 = Nat.totient (107 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 107) (by decide : 0 < (1 : Nat))
    _ = 106 := by decide +kernel
private theorem phi_3424 : Nat.totient 3424 = 1696 :=
  phiMul (a := 32) (b := 107) (by rfl) (by decide) phi_32 phi_107 (by rfl)
private theorem step_1092 : f 1092 = 1696 := fStep sig_1092 phi_1092 (by rfl) phi_3424
private theorem sig_53 : ArithmeticFunction.sigma 1 53 = 54 := by
  calc
    ArithmeticFunction.sigma 1 53 = ArithmeticFunction.sigma 1 (53 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 53)
    _ = 54 := by norm_num [Finset.sum_range_succ]
private theorem sig_1696 : ArithmeticFunction.sigma 1 1696 = 3402 :=
  sigMul (a := 32) (b := 53) (by rfl) (by decide) sig_32 sig_53 (by rfl)
private theorem phi_1696 : Nat.totient 1696 = 832 :=
  phiMul (a := 32) (b := 53) (by rfl) (by decide) phi_32 phi_53 (by rfl)
private theorem phi_73 : Nat.totient 73 = 72 := by
  calc
    Nat.totient 73 = Nat.totient (73 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 73) (by decide : 0 < (1 : Nat))
    _ = 72 := by decide +kernel
private theorem phi_2117 : Nat.totient 2117 = 2016 :=
  phiMul (a := 29) (b := 73) (by rfl) (by decide) phi_29 phi_73 (by rfl)
private theorem phi_4234 : Nat.totient 4234 = 2016 :=
  phiMul (a := 2) (b := 2117) (by rfl) (by decide) phi_2 phi_2117 (by rfl)
private theorem step_1696 : f 1696 = 2016 := fStep sig_1696 phi_1696 (by rfl) phi_4234
private theorem sig_1033 : ArithmeticFunction.sigma 1 1033 = 1034 := by
  calc
    ArithmeticFunction.sigma 1 1033 = ArithmeticFunction.sigma 1 (1033 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 1033)
    _ = 1034 := by norm_num [Finset.sum_range_succ]
private theorem step_1033 : f 1033 = 1032 := fStep sig_1033 phi_1033 (by rfl) phi_2066
private theorem sig_47 : ArithmeticFunction.sigma 1 47 = 48 := by
  calc
    ArithmeticFunction.sigma 1 47 = ArithmeticFunction.sigma 1 (47 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 47)
    _ = 48 := by norm_num [Finset.sum_range_succ]
private theorem sig_517 : ArithmeticFunction.sigma 1 517 = 576 :=
  sigMul (a := 11) (b := 47) (by rfl) (by decide) sig_11 sig_47 (by rfl)
private theorem sig_1034 : ArithmeticFunction.sigma 1 1034 = 1728 :=
  sigMul (a := 2) (b := 517) (by rfl) (by decide) sig_2 sig_517 (by rfl)
private theorem phi_47 : Nat.totient 47 = 46 := by
  calc
    Nat.totient 47 = Nat.totient (47 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 47) (by decide : 0 < (1 : Nat))
    _ = 46 := by decide +kernel
private theorem phi_517 : Nat.totient 517 = 460 :=
  phiMul (a := 11) (b := 47) (by rfl) (by decide) phi_11 phi_47 (by rfl)
private theorem phi_1034 : Nat.totient 1034 = 460 :=
  phiMul (a := 2) (b := 517) (by rfl) (by decide) phi_2 phi_517 (by rfl)
private theorem step_1034 : f 1034 = 1092 := fStep sig_1034 phi_1034 (by rfl) phi_2188
private theorem sig_1065 : ArithmeticFunction.sigma 1 1065 = 1728 :=
  sigMul (a := 3) (b := 355) (by rfl) (by decide) sig_3 sig_355 (by rfl)
private theorem phi_1065 : Nat.totient 1065 = 560 :=
  phiMul (a := 3) (b := 355) (by rfl) (by decide) phi_3 phi_355 (by rfl)
private theorem phi_143 : Nat.totient 143 = 120 :=
  phiMul (a := 11) (b := 13) (by rfl) (by decide) phi_11 phi_13 (by rfl)
private theorem phi_2288 : Nat.totient 2288 = 960 :=
  phiMul (a := 16) (b := 143) (by rfl) (by decide) phi_16 phi_143 (by rfl)
private theorem step_1065 : f 1065 = 960 := fStep sig_1065 phi_1065 (by rfl) phi_2288
private theorem phi_2389 : Nat.totient 2389 = 2388 := by
  calc
    Nat.totient 2389 = Nat.totient (2389 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 2389) (by decide : 0 < (1 : Nat))
    _ = 2388 := by decide +kernel
private theorem step_1089 : f 1089 = 2388 := fStep sig_1089 phi_1089 (by rfl) phi_2389
private theorem sig_199 : ArithmeticFunction.sigma 1 199 = 200 := by
  calc
    ArithmeticFunction.sigma 1 199 = ArithmeticFunction.sigma 1 (199 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 199)
    _ = 200 := by norm_num [Finset.sum_range_succ]
private theorem sig_597 : ArithmeticFunction.sigma 1 597 = 800 :=
  sigMul (a := 3) (b := 199) (by rfl) (by decide) sig_3 sig_199 (by rfl)
private theorem sig_2388 : ArithmeticFunction.sigma 1 2388 = 5600 :=
  sigMul (a := 4) (b := 597) (by rfl) (by decide) sig_4 sig_597 (by rfl)
private theorem phi_597 : Nat.totient 597 = 396 :=
  phiMul (a := 3) (b := 199) (by rfl) (by decide) phi_3 phi_199 (by rfl)
private theorem phi_2388 : Nat.totient 2388 = 792 :=
  phiMul (a := 4) (b := 597) (by rfl) (by decide) phi_4 phi_597 (by rfl)
private theorem phi_799 : Nat.totient 799 = 736 :=
  phiMul (a := 17) (b := 47) (by rfl) (by decide) phi_17 phi_47 (by rfl)
private theorem phi_6392 : Nat.totient 6392 = 2944 :=
  phiMul (a := 8) (b := 799) (by rfl) (by decide) phi_8 phi_799 (by rfl)
private theorem step_2388 : f 2388 = 2944 := fStep sig_2388 phi_2388 (by rfl) phi_6392
private theorem sig_2944 : ArithmeticFunction.sigma 1 2944 = 6120 :=
  sigMul (a := 128) (b := 23) (by rfl) (by decide) sig_128 sig_23 (by rfl)
private theorem phi_2944 : Nat.totient 2944 = 1408 :=
  phiMul (a := 128) (b := 23) (by rfl) (by decide) phi_128 phi_23 (by rfl)
private theorem phi_941 : Nat.totient 941 = 940 := by
  calc
    Nat.totient 941 = Nat.totient (941 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 941) (by decide : 0 < (1 : Nat))
    _ = 940 := by decide +kernel
private theorem phi_7528 : Nat.totient 7528 = 3760 :=
  phiMul (a := 8) (b := 941) (by rfl) (by decide) phi_8 phi_941 (by rfl)
private theorem step_2944 : f 2944 = 3760 := fStep sig_2944 phi_2944 (by rfl) phi_7528
private theorem sig_235 : ArithmeticFunction.sigma 1 235 = 288 :=
  sigMul (a := 5) (b := 47) (by rfl) (by decide) sig_5 sig_47 (by rfl)
private theorem sig_3760 : ArithmeticFunction.sigma 1 3760 = 8928 :=
  sigMul (a := 16) (b := 235) (by rfl) (by decide) sig_16 sig_235 (by rfl)
private theorem phi_235 : Nat.totient 235 = 184 :=
  phiMul (a := 5) (b := 47) (by rfl) (by decide) phi_5 phi_47 (by rfl)
private theorem phi_3760 : Nat.totient 3760 = 1472 :=
  phiMul (a := 16) (b := 235) (by rfl) (by decide) phi_16 phi_235 (by rfl)
private theorem phi_325 : Nat.totient 325 = 240 :=
  phiMul (a := 25) (b := 13) (by rfl) (by decide) phi_25 phi_13 (by rfl)
private theorem phi_10400 : Nat.totient 10400 = 3840 :=
  phiMul (a := 32) (b := 325) (by rfl) (by decide) phi_32 phi_325 (by rfl)
private theorem step_3760 : f 3760 = 3840 := fStep sig_3760 phi_3760 (by rfl) phi_10400
private theorem sig_3840 : ArithmeticFunction.sigma 1 3840 = 12264 :=
  sigMul (a := 256) (b := 15) (by rfl) (by decide) sig_256 sig_15 (by rfl)
private theorem phi_3840 : Nat.totient 3840 = 1024 :=
  phiMul (a := 256) (b := 15) (by rfl) (by decide) phi_256 phi_15 (by rfl)
private theorem phi_151 : Nat.totient 151 = 150 := by
  calc
    Nat.totient 151 = Nat.totient (151 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 151) (by decide : 0 < (1 : Nat))
    _ = 150 := by decide +kernel
private theorem phi_1661 : Nat.totient 1661 = 1500 :=
  phiMul (a := 11) (b := 151) (by rfl) (by decide) phi_11 phi_151 (by rfl)
private theorem phi_13288 : Nat.totient 13288 = 6000 :=
  phiMul (a := 8) (b := 1661) (by rfl) (by decide) phi_8 phi_1661 (by rfl)
private theorem step_3840 : f 3840 = 6000 := fStep sig_3840 phi_3840 (by rfl) phi_13288
private theorem sig_125 : ArithmeticFunction.sigma 1 125 = 156 := by
  calc
    ArithmeticFunction.sigma 1 125 = ArithmeticFunction.sigma 1 (5 ^ 3) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 3) (by norm_num : Nat.Prime 5)
    _ = 156 := by norm_num [Finset.sum_range_succ]
private theorem sig_375 : ArithmeticFunction.sigma 1 375 = 624 :=
  sigMul (a := 3) (b := 125) (by rfl) (by decide) sig_3 sig_125 (by rfl)
private theorem sig_6000 : ArithmeticFunction.sigma 1 6000 = 19344 :=
  sigMul (a := 16) (b := 375) (by rfl) (by decide) sig_16 sig_375 (by rfl)
private theorem phi_125 : Nat.totient 125 = 100 := by
  calc
    Nat.totient 125 = Nat.totient (5 ^ 3) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by decide : 0 < (3 : Nat))
    _ = 100 := by decide +kernel
private theorem phi_375 : Nat.totient 375 = 200 :=
  phiMul (a := 3) (b := 125) (by rfl) (by decide) phi_3 phi_125 (by rfl)
private theorem phi_6000 : Nat.totient 6000 = 1600 :=
  phiMul (a := 16) (b := 375) (by rfl) (by decide) phi_16 phi_375 (by rfl)
private theorem phi_1309 : Nat.totient 1309 = 960 :=
  phiMul (a := 7) (b := 187) (by rfl) (by decide) phi_7 phi_187 (by rfl)
private theorem phi_20944 : Nat.totient 20944 = 7680 :=
  phiMul (a := 16) (b := 1309) (by rfl) (by decide) phi_16 phi_1309 (by rfl)
private theorem step_6000 : f 6000 = 7680 := fStep sig_6000 phi_6000 (by rfl) phi_20944
private theorem sig_7680 : ArithmeticFunction.sigma 1 7680 = 24552 :=
  sigMul (a := 512) (b := 15) (by rfl) (by decide) sig_512 sig_15 (by rfl)
private theorem phi_7680 : Nat.totient 7680 = 2048 :=
  phiMul (a := 512) (b := 15) (by rfl) (by decide) phi_512 phi_15 (by rfl)
private theorem phi_133 : Nat.totient 133 = 108 :=
  phiMul (a := 7) (b := 19) (by rfl) (by decide) phi_7 phi_19 (by rfl)
private theorem phi_3325 : Nat.totient 3325 = 2160 :=
  phiMul (a := 25) (b := 133) (by rfl) (by decide) phi_25 phi_133 (by rfl)
private theorem phi_26600 : Nat.totient 26600 = 8640 :=
  phiMul (a := 8) (b := 3325) (by rfl) (by decide) phi_8 phi_3325 (by rfl)
private theorem step_7680 : f 7680 = 8640 := fStep sig_7680 phi_7680 (by rfl) phi_26600
private theorem sig_8640 : ArithmeticFunction.sigma 1 8640 = 30480 :=
  sigMul (a := 64) (b := 135) (by rfl) (by decide) sig_64 sig_135 (by rfl)
private theorem phi_8640 : Nat.totient 8640 = 2304 :=
  phiMul (a := 64) (b := 135) (by rfl) (by decide) phi_64 phi_135 (by rfl)
private theorem phi_683 : Nat.totient 683 = 682 := by
  calc
    Nat.totient 683 = Nat.totient (683 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 683) (by decide : 0 < (1 : Nat))
    _ = 682 := by decide +kernel
private theorem phi_2049 : Nat.totient 2049 = 1364 :=
  phiMul (a := 3) (b := 683) (by rfl) (by decide) phi_3 phi_683 (by rfl)
private theorem phi_32784 : Nat.totient 32784 = 10912 :=
  phiMul (a := 16) (b := 2049) (by rfl) (by decide) phi_16 phi_2049 (by rfl)
private theorem step_8640 : f 8640 = 10912 := fStep sig_8640 phi_8640 (by rfl) phi_32784
private theorem sig_31 : ArithmeticFunction.sigma 1 31 = 32 := by
  calc
    ArithmeticFunction.sigma 1 31 = ArithmeticFunction.sigma 1 (31 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 31)
    _ = 32 := by norm_num [Finset.sum_range_succ]
private theorem sig_341 : ArithmeticFunction.sigma 1 341 = 384 :=
  sigMul (a := 11) (b := 31) (by rfl) (by decide) sig_11 sig_31 (by rfl)
private theorem sig_10912 : ArithmeticFunction.sigma 1 10912 = 24192 :=
  sigMul (a := 32) (b := 341) (by rfl) (by decide) sig_32 sig_341 (by rfl)
private theorem phi_341 : Nat.totient 341 = 300 :=
  phiMul (a := 11) (b := 31) (by rfl) (by decide) phi_11 phi_31 (by rfl)
private theorem phi_10912 : Nat.totient 10912 = 4800 :=
  phiMul (a := 32) (b := 341) (by rfl) (by decide) phi_32 phi_341 (by rfl)
private theorem phi_453 : Nat.totient 453 = 300 :=
  phiMul (a := 3) (b := 151) (by rfl) (by decide) phi_3 phi_151 (by rfl)
private theorem phi_28992 : Nat.totient 28992 = 9600 :=
  phiMul (a := 64) (b := 453) (by rfl) (by decide) phi_64 phi_453 (by rfl)
private theorem step_10912 : f 10912 = 9600 := fStep sig_10912 phi_10912 (by rfl) phi_28992
private theorem sig_1093 : ArithmeticFunction.sigma 1 1093 = 1094 := by
  calc
    ArithmeticFunction.sigma 1 1093 = ArithmeticFunction.sigma 1 (1093 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 1093)
    _ = 1094 := by norm_num [Finset.sum_range_succ]
private theorem phi_1093 : Nat.totient 1093 = 1092 := by
  calc
    Nat.totient 1093 = Nat.totient (1093 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 1093) (by decide : 0 < (1 : Nat))
    _ = 1092 := by decide +kernel
private theorem phi_2186 : Nat.totient 2186 = 1092 :=
  phiMul (a := 2) (b := 1093) (by rfl) (by decide) phi_2 phi_1093 (by rfl)
private theorem step_1093 : f 1093 = 1092 := fStep sig_1093 phi_1093 (by rfl) phi_2186
private theorem sig_549 : ArithmeticFunction.sigma 1 549 = 806 :=
  sigMul (a := 9) (b := 61) (by rfl) (by decide) sig_9 sig_61 (by rfl)
private theorem sig_1098 : ArithmeticFunction.sigma 1 1098 = 2418 :=
  sigMul (a := 2) (b := 549) (by rfl) (by decide) sig_2 sig_549 (by rfl)
private theorem phi_549 : Nat.totient 549 = 360 :=
  phiMul (a := 9) (b := 61) (by rfl) (by decide) phi_9 phi_61 (by rfl)
private theorem phi_1098 : Nat.totient 1098 = 360 :=
  phiMul (a := 2) (b := 549) (by rfl) (by decide) phi_2 phi_549 (by rfl)
private theorem phi_463 : Nat.totient 463 = 462 := by
  calc
    Nat.totient 463 = Nat.totient (463 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 463) (by decide : 0 < (1 : Nat))
    _ = 462 := by decide +kernel
private theorem phi_1389 : Nat.totient 1389 = 924 :=
  phiMul (a := 3) (b := 463) (by rfl) (by decide) phi_3 phi_463 (by rfl)
private theorem phi_2778 : Nat.totient 2778 = 924 :=
  phiMul (a := 2) (b := 1389) (by rfl) (by decide) phi_2 phi_1389 (by rfl)
private theorem step_1098 : f 1098 = 924 := fStep sig_1098 phi_1098 (by rfl) phi_2778
private theorem sig_563 : ArithmeticFunction.sigma 1 563 = 564 := by
  calc
    ArithmeticFunction.sigma 1 563 = ArithmeticFunction.sigma 1 (563 ^ 1) := congrArg (ArithmeticFunction.sigma 1) (by rfl)
    _ = _ := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 563)
    _ = 564 := by norm_num [Finset.sum_range_succ]
private theorem sig_1126 : ArithmeticFunction.sigma 1 1126 = 1692 :=
  sigMul (a := 2) (b := 563) (by rfl) (by decide) sig_2 sig_563 (by rfl)
private theorem phi_563 : Nat.totient 563 = 562 := by
  calc
    Nat.totient 563 = Nat.totient (563 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 563) (by decide : 0 < (1 : Nat))
    _ = 562 := by decide +kernel
private theorem phi_1126 : Nat.totient 1126 = 562 :=
  phiMul (a := 2) (b := 563) (by rfl) (by decide) phi_2 phi_563 (by rfl)
private theorem phi_1127 : Nat.totient 1127 = 924 :=
  phiMul (a := 49) (b := 23) (by rfl) (by decide) phi_49 phi_23 (by rfl)
private theorem phi_2254 : Nat.totient 2254 = 924 :=
  phiMul (a := 2) (b := 1127) (by rfl) (by decide) phi_2 phi_1127 (by rfl)
private theorem step_1126 : f 1126 = 924 := fStep sig_1126 phi_1126 (by rfl) phi_2254
private theorem sig_1136 : ArithmeticFunction.sigma 1 1136 = 2232 :=
  sigMul (a := 16) (b := 71) (by rfl) (by decide) sig_16 sig_71 (by rfl)
private theorem phi_1136 : Nat.totient 1136 = 560 :=
  phiMul (a := 16) (b := 71) (by rfl) (by decide) phi_16 phi_71 (by rfl)
private theorem phi_349 : Nat.totient 349 = 348 := by
  calc
    Nat.totient 349 = Nat.totient (349 ^ 1) := congrArg (Nat.totient) (by rfl)
    _ = _ := Nat.totient_prime_pow (by norm_num : Nat.Prime 349) (by decide : 0 < (1 : Nat))
    _ = 348 := by decide +kernel
private theorem phi_2792 : Nat.totient 2792 = 1392 :=
  phiMul (a := 8) (b := 349) (by rfl) (by decide) phi_8 phi_349 (by rfl)
private theorem step_1136 : f 1136 = 1392 := fStep sig_1136 phi_1136 (by rfl) phi_2792

open OMA.R_oeis_a077085_R1 in
private theorem joins : H1 := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, by decide, (chain step_534 (chain step_624 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨7, by decide, (chain step_556 (chain step_624 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨8, by decide, (chain step_557 (chain step_556 (chain step_624 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached))))))))⟩
  · exact ⟨7, by decide, (chain step_580 (chain step_624 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨6, by decide, (chain step_624 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached))))))⟩
  · exact ⟨7, by decide, (chain step_702 (chain step_624 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨8, by decide, (chain step_710 (chain step_784 (chain step_1400 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached))))))))⟩
  · exact ⟨7, by decide, (chain step_738 (chain step_624 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨8, by decide, (chain step_739 (chain step_738 (chain step_624 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached))))))))⟩
  · exact ⟨7, by decide, (chain step_740 (chain step_624 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨8, by decide, (chain step_748 (chain step_912 (chain step_1376 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached))))))))⟩
  · exact ⟨7, by decide, (chain step_784 (chain step_1400 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨7, by decide, (chain step_789 (chain step_624 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨6, by decide, (chain step_822 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached))))))⟩
  · exact ⟨7, by decide, (chain step_823 (chain step_822 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨6, by decide, (chain step_841 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached))))))⟩
  · exact ⟨6, by decide, (chain step_852 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached))))))⟩
  · exact ⟨7, by decide, (chain step_853 (chain step_852 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨8, by decide, (chain step_900 (chain step_3060 (chain step_3528 (chain step_8064 (chain step_9600 (chain step_13664 (chain step_12288 (chain step_13824 reached))))))))⟩
  · exact ⟨7, by decide, (chain step_912 (chain step_1376 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨8, by decide, (chain step_913 (chain step_912 (chain step_1376 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached))))))))⟩
  · exact ⟨7, by decide, (chain step_916 (chain step_1032 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨6, by decide, (chain step_924 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached))))))⟩
  · exact ⟨7, by decide, (chain step_931 (chain step_624 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨7, by decide, (chain step_938 (chain step_624 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨5, by decide, (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))⟩
  · exact ⟨14, by decide, (chain step_961 (chain step_1280 (chain step_1788 (chain step_2392 (chain step_2016 (chain step_2160 (chain step_2656 (chain step_3024 (chain step_5376 (chain step_8064 (chain step_9600 (chain step_13664 (chain step_12288 (chain step_13824 reached))))))))))))))⟩
  · exact ⟨7, by decide, (chain step_962 (chain step_624 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨14, by decide, (chain step_1020 (chain step_1280 (chain step_1788 (chain step_2392 (chain step_2016 (chain step_2160 (chain step_2656 (chain step_3024 (chain step_5376 (chain step_8064 (chain step_9600 (chain step_13664 (chain step_12288 (chain step_13824 reached))))))))))))))⟩
  · exact ⟨15, by decide, (chain step_1021 (chain step_1020 (chain step_1280 (chain step_1788 (chain step_2392 (chain step_2016 (chain step_2160 (chain step_2656 (chain step_3024 (chain step_5376 (chain step_8064 (chain step_9600 (chain step_13664 (chain step_12288 (chain step_13824 reached)))))))))))))))⟩
  · exact ⟨13, by decide, (chain step_1029 (chain step_1092 (chain step_1696 (chain step_2016 (chain step_2160 (chain step_2656 (chain step_3024 (chain step_5376 (chain step_8064 (chain step_9600 (chain step_13664 (chain step_12288 (chain step_13824 reached)))))))))))))⟩
  · exact ⟨6, by decide, (chain step_1032 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached))))))⟩
  · exact ⟨7, by decide, (chain step_1033 (chain step_1032 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨13, by decide, (chain step_1034 (chain step_1092 (chain step_1696 (chain step_2016 (chain step_2160 (chain step_2656 (chain step_3024 (chain step_5376 (chain step_8064 (chain step_9600 (chain step_13664 (chain step_12288 (chain step_13824 reached)))))))))))))⟩
  · exact ⟨6, by decide, (chain step_1065 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached))))))⟩
  · exact ⟨13, by decide, (chain step_1089 (chain step_2388 (chain step_2944 (chain step_3760 (chain step_3840 (chain step_6000 (chain step_7680 (chain step_8640 (chain step_10912 (chain step_9600 (chain step_13664 (chain step_12288 (chain step_13824 reached)))))))))))))⟩
  · exact ⟨12, by decide, (chain step_1092 (chain step_1696 (chain step_2016 (chain step_2160 (chain step_2656 (chain step_3024 (chain step_5376 (chain step_8064 (chain step_9600 (chain step_13664 (chain step_12288 (chain step_13824 reached))))))))))))⟩
  · exact ⟨13, by decide, (chain step_1093 (chain step_1092 (chain step_1696 (chain step_2016 (chain step_2160 (chain step_2656 (chain step_3024 (chain step_5376 (chain step_8064 (chain step_9600 (chain step_13664 (chain step_12288 (chain step_13824 reached)))))))))))))⟩
  · exact ⟨7, by decide, (chain step_1098 (chain step_924 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨7, by decide, (chain step_1126 (chain step_924 (chain step_960 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))))⟩
  · exact ⟨5, by decide, (chain step_1136 (chain step_1392 (chain step_2080 (chain step_1600 (chain step_4356 reached)))))⟩
end A077085Orbit
theorem OMA.solution : OMA.R_oeis_a077085_R1.H1 := A077085Orbit.joins
