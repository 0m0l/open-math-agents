import OMAReductions.R_oeis_a330073_R1_H1_R1

-- Step oeis-a330073.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a330073.R1.H1.R1
-- Credit: reduction by EtienneLefranc; step proof by adammcarter.
-- Each of the 143 classes y = 3125 t + r is followed symbolically: every iterate is affine in t with
-- a coefficient divisible by 5 until the value drops below y, so the residue mod 5 at each step is
-- fixed by r. The descent takes at most 9 steps (one-step values via the parent lemma s_val).

namespace OMA.A330073H1

open OMA.S_oeis_a330073

lemma sd (A B a b t : ℕ) (h : A % 5 = 0 ∧ B % 5 = 0 ∧ A = 5 * a ∧ B = 5 * b) :
    f (A * t + B) = a * t + b := by
  obtain ⟨_, _, rfl, rfl⟩ := h
  rw [show 5 * a * t + 5 * b = 5 * (a * t + b) by ring]
  generalize a * t + b = x
  unfold f
  rw [if_pos (by omega)]
  omega

lemma sm (A B a b t : ℕ) (h : A % 5 = 0 ∧ B % 5 ≠ 0 ∧ a = 6 * A ∧ b = 5 * (B / 5 + B + 1)) :
    f (A * t + B) = a * t + b := by
  obtain ⟨hA, hB, rfl, rfl⟩ := h
  obtain ⟨q, rfl⟩ : ∃ q, A = 5 * q := ⟨A / 5, by omega⟩
  rw [show 6 * (5 * q) * t = 30 * (q * t) by ring, show 5 * q * t = 5 * (q * t) by ring]
  generalize q * t = x
  unfold f
  rw [if_neg (by omega)]
  omega

lemma d71 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 71) < 3125 * t + 71 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 71 18750 430 t (by decide),
    Function.iterate_succ_apply, sd 18750 430 3750 86 t (by decide),
    Function.iterate_succ_apply, sm 3750 86 22500 520 t (by decide),
    Function.iterate_succ_apply, sd 22500 520 4500 104 t (by decide),
    Function.iterate_succ_apply, sm 4500 104 27000 625 t (by decide),
    Function.iterate_succ_apply, sd 27000 625 5400 125 t (by decide),
    Function.iterate_succ_apply, sd 5400 125 1080 25 t (by decide), Function.iterate_zero_apply]
  omega

lemma d106 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 106) < 3125 * t + 106 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 106 18750 640 t (by decide),
    Function.iterate_succ_apply, sd 18750 640 3750 128 t (by decide),
    Function.iterate_succ_apply, sm 3750 128 22500 770 t (by decide),
    Function.iterate_succ_apply, sd 22500 770 4500 154 t (by decide),
    Function.iterate_succ_apply, sm 4500 154 27000 925 t (by decide),
    Function.iterate_succ_apply, sd 27000 925 5400 185 t (by decide),
    Function.iterate_succ_apply, sd 5400 185 1080 37 t (by decide), Function.iterate_zero_apply]
  omega

lemma d121 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 121) < 3125 * t + 121 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 121 18750 730 t (by decide),
    Function.iterate_succ_apply, sd 18750 730 3750 146 t (by decide),
    Function.iterate_succ_apply, sm 3750 146 22500 880 t (by decide),
    Function.iterate_succ_apply, sd 22500 880 4500 176 t (by decide),
    Function.iterate_succ_apply, sm 4500 176 27000 1060 t (by decide),
    Function.iterate_succ_apply, sd 27000 1060 5400 212 t (by decide),
    Function.iterate_succ_apply, sm 5400 212 32400 1275 t (by decide),
    Function.iterate_succ_apply, sd 32400 1275 6480 255 t (by decide),
    Function.iterate_succ_apply, sd 6480 255 1296 51 t (by decide), Function.iterate_zero_apply]
  omega

lemma d126 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 126) < 3125 * t + 126 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 126 18750 760 t (by decide),
    Function.iterate_succ_apply, sd 18750 760 3750 152 t (by decide),
    Function.iterate_succ_apply, sm 3750 152 22500 915 t (by decide),
    Function.iterate_succ_apply, sd 22500 915 4500 183 t (by decide),
    Function.iterate_succ_apply, sm 4500 183 27000 1100 t (by decide),
    Function.iterate_succ_apply, sd 27000 1100 5400 220 t (by decide),
    Function.iterate_succ_apply, sd 5400 220 1080 44 t (by decide), Function.iterate_zero_apply]
  omega

lemma d136 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 136) < 3125 * t + 136 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 136 18750 820 t (by decide),
    Function.iterate_succ_apply, sd 18750 820 3750 164 t (by decide),
    Function.iterate_succ_apply, sm 3750 164 22500 985 t (by decide),
    Function.iterate_succ_apply, sd 22500 985 4500 197 t (by decide),
    Function.iterate_succ_apply, sm 4500 197 27000 1185 t (by decide),
    Function.iterate_succ_apply, sd 27000 1185 5400 237 t (by decide),
    Function.iterate_succ_apply, sm 5400 237 32400 1425 t (by decide),
    Function.iterate_succ_apply, sd 32400 1425 6480 285 t (by decide),
    Function.iterate_succ_apply, sd 6480 285 1296 57 t (by decide), Function.iterate_zero_apply]
  omega

lemma d146 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 146) < 3125 * t + 146 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 146 18750 880 t (by decide),
    Function.iterate_succ_apply, sd 18750 880 3750 176 t (by decide),
    Function.iterate_succ_apply, sm 3750 176 22500 1060 t (by decide),
    Function.iterate_succ_apply, sd 22500 1060 4500 212 t (by decide),
    Function.iterate_succ_apply, sm 4500 212 27000 1275 t (by decide),
    Function.iterate_succ_apply, sd 27000 1275 5400 255 t (by decide),
    Function.iterate_succ_apply, sd 5400 255 1080 51 t (by decide), Function.iterate_zero_apply]
  omega

lemma d161 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 161) < 3125 * t + 161 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 161 18750 970 t (by decide),
    Function.iterate_succ_apply, sd 18750 970 3750 194 t (by decide),
    Function.iterate_succ_apply, sm 3750 194 22500 1165 t (by decide),
    Function.iterate_succ_apply, sd 22500 1165 4500 233 t (by decide),
    Function.iterate_succ_apply, sm 4500 233 27000 1400 t (by decide),
    Function.iterate_succ_apply, sd 27000 1400 5400 280 t (by decide),
    Function.iterate_succ_apply, sd 5400 280 1080 56 t (by decide), Function.iterate_zero_apply]
  omega

lemma d181 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 181) < 3125 * t + 181 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 181 18750 1090 t (by decide),
    Function.iterate_succ_apply, sd 18750 1090 3750 218 t (by decide),
    Function.iterate_succ_apply, sm 3750 218 22500 1310 t (by decide),
    Function.iterate_succ_apply, sd 22500 1310 4500 262 t (by decide),
    Function.iterate_succ_apply, sm 4500 262 27000 1575 t (by decide),
    Function.iterate_succ_apply, sd 27000 1575 5400 315 t (by decide),
    Function.iterate_succ_apply, sd 5400 315 1080 63 t (by decide), Function.iterate_zero_apply]
  omega

lemma d196 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 196) < 3125 * t + 196 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 196 18750 1180 t (by decide),
    Function.iterate_succ_apply, sd 18750 1180 3750 236 t (by decide),
    Function.iterate_succ_apply, sm 3750 236 22500 1420 t (by decide),
    Function.iterate_succ_apply, sd 22500 1420 4500 284 t (by decide),
    Function.iterate_succ_apply, sm 4500 284 27000 1705 t (by decide),
    Function.iterate_succ_apply, sd 27000 1705 5400 341 t (by decide),
    Function.iterate_succ_apply, sm 5400 341 32400 2050 t (by decide),
    Function.iterate_succ_apply, sd 32400 2050 6480 410 t (by decide),
    Function.iterate_succ_apply, sd 6480 410 1296 82 t (by decide), Function.iterate_zero_apply]
  omega

lemma d201 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 201) < 3125 * t + 201 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 201 18750 1210 t (by decide),
    Function.iterate_succ_apply, sd 18750 1210 3750 242 t (by decide),
    Function.iterate_succ_apply, sm 3750 242 22500 1455 t (by decide),
    Function.iterate_succ_apply, sd 22500 1455 4500 291 t (by decide),
    Function.iterate_succ_apply, sm 4500 291 27000 1750 t (by decide),
    Function.iterate_succ_apply, sd 27000 1750 5400 350 t (by decide),
    Function.iterate_succ_apply, sd 5400 350 1080 70 t (by decide), Function.iterate_zero_apply]
  omega

lemma d206 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 206) < 3125 * t + 206 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 206 18750 1240 t (by decide),
    Function.iterate_succ_apply, sd 18750 1240 3750 248 t (by decide),
    Function.iterate_succ_apply, sm 3750 248 22500 1490 t (by decide),
    Function.iterate_succ_apply, sd 22500 1490 4500 298 t (by decide),
    Function.iterate_succ_apply, sm 4500 298 27000 1790 t (by decide),
    Function.iterate_succ_apply, sd 27000 1790 5400 358 t (by decide),
    Function.iterate_succ_apply, sm 5400 358 32400 2150 t (by decide),
    Function.iterate_succ_apply, sd 32400 2150 6480 430 t (by decide),
    Function.iterate_succ_apply, sd 6480 430 1296 86 t (by decide), Function.iterate_zero_apply]
  omega

lemma d236 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 236) < 3125 * t + 236 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 236 18750 1420 t (by decide),
    Function.iterate_succ_apply, sd 18750 1420 3750 284 t (by decide),
    Function.iterate_succ_apply, sm 3750 284 22500 1705 t (by decide),
    Function.iterate_succ_apply, sd 22500 1705 4500 341 t (by decide),
    Function.iterate_succ_apply, sm 4500 341 27000 2050 t (by decide),
    Function.iterate_succ_apply, sd 27000 2050 5400 410 t (by decide),
    Function.iterate_succ_apply, sd 5400 410 1080 82 t (by decide), Function.iterate_zero_apply]
  omega

lemma d276 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 276) < 3125 * t + 276 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 276 18750 1660 t (by decide),
    Function.iterate_succ_apply, sd 18750 1660 3750 332 t (by decide),
    Function.iterate_succ_apply, sm 3750 332 22500 1995 t (by decide),
    Function.iterate_succ_apply, sd 22500 1995 4500 399 t (by decide),
    Function.iterate_succ_apply, sm 4500 399 27000 2395 t (by decide),
    Function.iterate_succ_apply, sd 27000 2395 5400 479 t (by decide),
    Function.iterate_succ_apply, sm 5400 479 32400 2875 t (by decide),
    Function.iterate_succ_apply, sd 32400 2875 6480 575 t (by decide),
    Function.iterate_succ_apply, sd 6480 575 1296 115 t (by decide), Function.iterate_zero_apply]
  omega

lemma d326 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 326) < 3125 * t + 326 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 326 18750 1960 t (by decide),
    Function.iterate_succ_apply, sd 18750 1960 3750 392 t (by decide),
    Function.iterate_succ_apply, sm 3750 392 22500 2355 t (by decide),
    Function.iterate_succ_apply, sd 22500 2355 4500 471 t (by decide),
    Function.iterate_succ_apply, sm 4500 471 27000 2830 t (by decide),
    Function.iterate_succ_apply, sd 27000 2830 5400 566 t (by decide),
    Function.iterate_succ_apply, sm 5400 566 32400 3400 t (by decide),
    Function.iterate_succ_apply, sd 32400 3400 6480 680 t (by decide),
    Function.iterate_succ_apply, sd 6480 680 1296 136 t (by decide), Function.iterate_zero_apply]
  omega

lemma d396 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 396) < 3125 * t + 396 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 396 18750 2380 t (by decide),
    Function.iterate_succ_apply, sd 18750 2380 3750 476 t (by decide),
    Function.iterate_succ_apply, sm 3750 476 22500 2860 t (by decide),
    Function.iterate_succ_apply, sd 22500 2860 4500 572 t (by decide),
    Function.iterate_succ_apply, sm 4500 572 27000 3435 t (by decide),
    Function.iterate_succ_apply, sd 27000 3435 5400 687 t (by decide),
    Function.iterate_succ_apply, sm 5400 687 32400 4125 t (by decide),
    Function.iterate_succ_apply, sd 32400 4125 6480 825 t (by decide),
    Function.iterate_succ_apply, sd 6480 825 1296 165 t (by decide), Function.iterate_zero_apply]
  omega

lemma d401 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 401) < 3125 * t + 401 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 401 18750 2410 t (by decide),
    Function.iterate_succ_apply, sd 18750 2410 3750 482 t (by decide),
    Function.iterate_succ_apply, sm 3750 482 22500 2895 t (by decide),
    Function.iterate_succ_apply, sd 22500 2895 4500 579 t (by decide),
    Function.iterate_succ_apply, sm 4500 579 27000 3475 t (by decide),
    Function.iterate_succ_apply, sd 27000 3475 5400 695 t (by decide),
    Function.iterate_succ_apply, sd 5400 695 1080 139 t (by decide), Function.iterate_zero_apply]
  omega

lemma d406 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 406) < 3125 * t + 406 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 406 18750 2440 t (by decide),
    Function.iterate_succ_apply, sd 18750 2440 3750 488 t (by decide),
    Function.iterate_succ_apply, sm 3750 488 22500 2930 t (by decide),
    Function.iterate_succ_apply, sd 22500 2930 4500 586 t (by decide),
    Function.iterate_succ_apply, sm 4500 586 27000 3520 t (by decide),
    Function.iterate_succ_apply, sd 27000 3520 5400 704 t (by decide),
    Function.iterate_succ_apply, sm 5400 704 32400 4225 t (by decide),
    Function.iterate_succ_apply, sd 32400 4225 6480 845 t (by decide),
    Function.iterate_succ_apply, sd 6480 845 1296 169 t (by decide), Function.iterate_zero_apply]
  omega

lemma d411 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 411) < 3125 * t + 411 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 411 18750 2470 t (by decide),
    Function.iterate_succ_apply, sd 18750 2470 3750 494 t (by decide),
    Function.iterate_succ_apply, sm 3750 494 22500 2965 t (by decide),
    Function.iterate_succ_apply, sd 22500 2965 4500 593 t (by decide),
    Function.iterate_succ_apply, sm 4500 593 27000 3560 t (by decide),
    Function.iterate_succ_apply, sd 27000 3560 5400 712 t (by decide),
    Function.iterate_succ_apply, sm 5400 712 32400 4275 t (by decide),
    Function.iterate_succ_apply, sd 32400 4275 6480 855 t (by decide),
    Function.iterate_succ_apply, sd 6480 855 1296 171 t (by decide), Function.iterate_zero_apply]
  omega

lemma d421 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 421) < 3125 * t + 421 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 421 18750 2530 t (by decide),
    Function.iterate_succ_apply, sd 18750 2530 3750 506 t (by decide),
    Function.iterate_succ_apply, sm 3750 506 22500 3040 t (by decide),
    Function.iterate_succ_apply, sd 22500 3040 4500 608 t (by decide),
    Function.iterate_succ_apply, sm 4500 608 27000 3650 t (by decide),
    Function.iterate_succ_apply, sd 27000 3650 5400 730 t (by decide),
    Function.iterate_succ_apply, sd 5400 730 1080 146 t (by decide), Function.iterate_zero_apply]
  omega

lemma d436 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 436) < 3125 * t + 436 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 436 18750 2620 t (by decide),
    Function.iterate_succ_apply, sd 18750 2620 3750 524 t (by decide),
    Function.iterate_succ_apply, sm 3750 524 22500 3145 t (by decide),
    Function.iterate_succ_apply, sd 22500 3145 4500 629 t (by decide),
    Function.iterate_succ_apply, sm 4500 629 27000 3775 t (by decide),
    Function.iterate_succ_apply, sd 27000 3775 5400 755 t (by decide),
    Function.iterate_succ_apply, sd 5400 755 1080 151 t (by decide), Function.iterate_zero_apply]
  omega

lemma d456 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 456) < 3125 * t + 456 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 456 18750 2740 t (by decide),
    Function.iterate_succ_apply, sd 18750 2740 3750 548 t (by decide),
    Function.iterate_succ_apply, sm 3750 548 22500 3290 t (by decide),
    Function.iterate_succ_apply, sd 22500 3290 4500 658 t (by decide),
    Function.iterate_succ_apply, sm 4500 658 27000 3950 t (by decide),
    Function.iterate_succ_apply, sd 27000 3950 5400 790 t (by decide),
    Function.iterate_succ_apply, sd 5400 790 1080 158 t (by decide), Function.iterate_zero_apply]
  omega

lemma d476 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 476) < 3125 * t + 476 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 476 18750 2860 t (by decide),
    Function.iterate_succ_apply, sd 18750 2860 3750 572 t (by decide),
    Function.iterate_succ_apply, sm 3750 572 22500 3435 t (by decide),
    Function.iterate_succ_apply, sd 22500 3435 4500 687 t (by decide),
    Function.iterate_succ_apply, sm 4500 687 27000 4125 t (by decide),
    Function.iterate_succ_apply, sd 27000 4125 5400 825 t (by decide),
    Function.iterate_succ_apply, sd 5400 825 1080 165 t (by decide), Function.iterate_zero_apply]
  omega

lemma d481 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 481) < 3125 * t + 481 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 481 18750 2890 t (by decide),
    Function.iterate_succ_apply, sd 18750 2890 3750 578 t (by decide),
    Function.iterate_succ_apply, sm 3750 578 22500 3470 t (by decide),
    Function.iterate_succ_apply, sd 22500 3470 4500 694 t (by decide),
    Function.iterate_succ_apply, sm 4500 694 27000 4165 t (by decide),
    Function.iterate_succ_apply, sd 27000 4165 5400 833 t (by decide),
    Function.iterate_succ_apply, sm 5400 833 32400 5000 t (by decide),
    Function.iterate_succ_apply, sd 32400 5000 6480 1000 t (by decide),
    Function.iterate_succ_apply, sd 6480 1000 1296 200 t (by decide), Function.iterate_zero_apply]
  omega

lemma d496 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 496) < 3125 * t + 496 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 496 18750 2980 t (by decide),
    Function.iterate_succ_apply, sd 18750 2980 3750 596 t (by decide),
    Function.iterate_succ_apply, sm 3750 596 22500 3580 t (by decide),
    Function.iterate_succ_apply, sd 22500 3580 4500 716 t (by decide),
    Function.iterate_succ_apply, sm 4500 716 27000 4300 t (by decide),
    Function.iterate_succ_apply, sd 27000 4300 5400 860 t (by decide),
    Function.iterate_succ_apply, sd 5400 860 1080 172 t (by decide), Function.iterate_zero_apply]
  omega

lemma d511 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 511) < 3125 * t + 511 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 511 18750 3070 t (by decide),
    Function.iterate_succ_apply, sd 18750 3070 3750 614 t (by decide),
    Function.iterate_succ_apply, sm 3750 614 22500 3685 t (by decide),
    Function.iterate_succ_apply, sd 22500 3685 4500 737 t (by decide),
    Function.iterate_succ_apply, sm 4500 737 27000 4425 t (by decide),
    Function.iterate_succ_apply, sd 27000 4425 5400 885 t (by decide),
    Function.iterate_succ_apply, sd 5400 885 1080 177 t (by decide), Function.iterate_zero_apply]
  omega

lemma d531 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 531) < 3125 * t + 531 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 531 18750 3190 t (by decide),
    Function.iterate_succ_apply, sd 18750 3190 3750 638 t (by decide),
    Function.iterate_succ_apply, sm 3750 638 22500 3830 t (by decide),
    Function.iterate_succ_apply, sd 22500 3830 4500 766 t (by decide),
    Function.iterate_succ_apply, sm 4500 766 27000 4600 t (by decide),
    Function.iterate_succ_apply, sd 27000 4600 5400 920 t (by decide),
    Function.iterate_succ_apply, sd 5400 920 1080 184 t (by decide), Function.iterate_zero_apply]
  omega

lemma d601 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 601) < 3125 * t + 601 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 601 18750 3610 t (by decide),
    Function.iterate_succ_apply, sd 18750 3610 3750 722 t (by decide),
    Function.iterate_succ_apply, sm 3750 722 22500 4335 t (by decide),
    Function.iterate_succ_apply, sd 22500 4335 4500 867 t (by decide),
    Function.iterate_succ_apply, sm 4500 867 27000 5205 t (by decide),
    Function.iterate_succ_apply, sd 27000 5205 5400 1041 t (by decide),
    Function.iterate_succ_apply, sm 5400 1041 32400 6250 t (by decide),
    Function.iterate_succ_apply, sd 32400 6250 6480 1250 t (by decide),
    Function.iterate_succ_apply, sd 6480 1250 1296 250 t (by decide), Function.iterate_zero_apply]
  omega

lemma d611 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 611) < 3125 * t + 611 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 611 18750 3670 t (by decide),
    Function.iterate_succ_apply, sd 18750 3670 3750 734 t (by decide),
    Function.iterate_succ_apply, sm 3750 734 22500 4405 t (by decide),
    Function.iterate_succ_apply, sd 22500 4405 4500 881 t (by decide),
    Function.iterate_succ_apply, sm 4500 881 27000 5290 t (by decide),
    Function.iterate_succ_apply, sd 27000 5290 5400 1058 t (by decide),
    Function.iterate_succ_apply, sm 5400 1058 32400 6350 t (by decide),
    Function.iterate_succ_apply, sd 32400 6350 6480 1270 t (by decide),
    Function.iterate_succ_apply, sd 6480 1270 1296 254 t (by decide), Function.iterate_zero_apply]
  omega

lemma d671 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 671) < 3125 * t + 671 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 671 18750 4030 t (by decide),
    Function.iterate_succ_apply, sd 18750 4030 3750 806 t (by decide),
    Function.iterate_succ_apply, sm 3750 806 22500 4840 t (by decide),
    Function.iterate_succ_apply, sd 22500 4840 4500 968 t (by decide),
    Function.iterate_succ_apply, sm 4500 968 27000 5810 t (by decide),
    Function.iterate_succ_apply, sd 27000 5810 5400 1162 t (by decide),
    Function.iterate_succ_apply, sm 5400 1162 32400 6975 t (by decide),
    Function.iterate_succ_apply, sd 32400 6975 6480 1395 t (by decide),
    Function.iterate_succ_apply, sd 6480 1395 1296 279 t (by decide), Function.iterate_zero_apply]
  omega

lemma d681 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 681) < 3125 * t + 681 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 681 18750 4090 t (by decide),
    Function.iterate_succ_apply, sd 18750 4090 3750 818 t (by decide),
    Function.iterate_succ_apply, sm 3750 818 22500 4910 t (by decide),
    Function.iterate_succ_apply, sd 22500 4910 4500 982 t (by decide),
    Function.iterate_succ_apply, sm 4500 982 27000 5895 t (by decide),
    Function.iterate_succ_apply, sd 27000 5895 5400 1179 t (by decide),
    Function.iterate_succ_apply, sm 5400 1179 32400 7075 t (by decide),
    Function.iterate_succ_apply, sd 32400 7075 6480 1415 t (by decide),
    Function.iterate_succ_apply, sd 6480 1415 1296 283 t (by decide), Function.iterate_zero_apply]
  omega

lemma d686 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 686) < 3125 * t + 686 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 686 18750 4120 t (by decide),
    Function.iterate_succ_apply, sd 18750 4120 3750 824 t (by decide),
    Function.iterate_succ_apply, sm 3750 824 22500 4945 t (by decide),
    Function.iterate_succ_apply, sd 22500 4945 4500 989 t (by decide),
    Function.iterate_succ_apply, sm 4500 989 27000 5935 t (by decide),
    Function.iterate_succ_apply, sd 27000 5935 5400 1187 t (by decide),
    Function.iterate_succ_apply, sm 5400 1187 32400 7125 t (by decide),
    Function.iterate_succ_apply, sd 32400 7125 6480 1425 t (by decide),
    Function.iterate_succ_apply, sd 6480 1425 1296 285 t (by decide), Function.iterate_zero_apply]
  omega

lemma d696 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 696) < 3125 * t + 696 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 696 18750 4180 t (by decide),
    Function.iterate_succ_apply, sd 18750 4180 3750 836 t (by decide),
    Function.iterate_succ_apply, sm 3750 836 22500 5020 t (by decide),
    Function.iterate_succ_apply, sd 22500 5020 4500 1004 t (by decide),
    Function.iterate_succ_apply, sm 4500 1004 27000 6025 t (by decide),
    Function.iterate_succ_apply, sd 27000 6025 5400 1205 t (by decide),
    Function.iterate_succ_apply, sd 5400 1205 1080 241 t (by decide), Function.iterate_zero_apply]
  omega

lemma d731 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 731) < 3125 * t + 731 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 731 18750 4390 t (by decide),
    Function.iterate_succ_apply, sd 18750 4390 3750 878 t (by decide),
    Function.iterate_succ_apply, sm 3750 878 22500 5270 t (by decide),
    Function.iterate_succ_apply, sd 22500 5270 4500 1054 t (by decide),
    Function.iterate_succ_apply, sm 4500 1054 27000 6325 t (by decide),
    Function.iterate_succ_apply, sd 27000 6325 5400 1265 t (by decide),
    Function.iterate_succ_apply, sd 5400 1265 1080 253 t (by decide), Function.iterate_zero_apply]
  omega

lemma d751 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 751) < 3125 * t + 751 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 751 18750 4510 t (by decide),
    Function.iterate_succ_apply, sd 18750 4510 3750 902 t (by decide),
    Function.iterate_succ_apply, sm 3750 902 22500 5415 t (by decide),
    Function.iterate_succ_apply, sd 22500 5415 4500 1083 t (by decide),
    Function.iterate_succ_apply, sm 4500 1083 27000 6500 t (by decide),
    Function.iterate_succ_apply, sd 27000 6500 5400 1300 t (by decide),
    Function.iterate_succ_apply, sd 5400 1300 1080 260 t (by decide), Function.iterate_zero_apply]
  omega

lemma d771 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 771) < 3125 * t + 771 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 771 18750 4630 t (by decide),
    Function.iterate_succ_apply, sd 18750 4630 3750 926 t (by decide),
    Function.iterate_succ_apply, sm 3750 926 22500 5560 t (by decide),
    Function.iterate_succ_apply, sd 22500 5560 4500 1112 t (by decide),
    Function.iterate_succ_apply, sm 4500 1112 27000 6675 t (by decide),
    Function.iterate_succ_apply, sd 27000 6675 5400 1335 t (by decide),
    Function.iterate_succ_apply, sd 5400 1335 1080 267 t (by decide), Function.iterate_zero_apply]
  omega

lemma d786 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 786) < 3125 * t + 786 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 786 18750 4720 t (by decide),
    Function.iterate_succ_apply, sd 18750 4720 3750 944 t (by decide),
    Function.iterate_succ_apply, sm 3750 944 22500 5665 t (by decide),
    Function.iterate_succ_apply, sd 22500 5665 4500 1133 t (by decide),
    Function.iterate_succ_apply, sm 4500 1133 27000 6800 t (by decide),
    Function.iterate_succ_apply, sd 27000 6800 5400 1360 t (by decide),
    Function.iterate_succ_apply, sd 5400 1360 1080 272 t (by decide), Function.iterate_zero_apply]
  omega

lemma d806 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 806) < 3125 * t + 806 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 806 18750 4840 t (by decide),
    Function.iterate_succ_apply, sd 18750 4840 3750 968 t (by decide),
    Function.iterate_succ_apply, sm 3750 968 22500 5810 t (by decide),
    Function.iterate_succ_apply, sd 22500 5810 4500 1162 t (by decide),
    Function.iterate_succ_apply, sm 4500 1162 27000 6975 t (by decide),
    Function.iterate_succ_apply, sd 27000 6975 5400 1395 t (by decide),
    Function.iterate_succ_apply, sd 5400 1395 1080 279 t (by decide), Function.iterate_zero_apply]
  omega

lemma d826 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 826) < 3125 * t + 826 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 826 18750 4960 t (by decide),
    Function.iterate_succ_apply, sd 18750 4960 3750 992 t (by decide),
    Function.iterate_succ_apply, sm 3750 992 22500 5955 t (by decide),
    Function.iterate_succ_apply, sd 22500 5955 4500 1191 t (by decide),
    Function.iterate_succ_apply, sm 4500 1191 27000 7150 t (by decide),
    Function.iterate_succ_apply, sd 27000 7150 5400 1430 t (by decide),
    Function.iterate_succ_apply, sd 5400 1430 1080 286 t (by decide), Function.iterate_zero_apply]
  omega

lemma d861 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 861) < 3125 * t + 861 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 861 18750 5170 t (by decide),
    Function.iterate_succ_apply, sd 18750 5170 3750 1034 t (by decide),
    Function.iterate_succ_apply, sm 3750 1034 22500 6205 t (by decide),
    Function.iterate_succ_apply, sd 22500 6205 4500 1241 t (by decide),
    Function.iterate_succ_apply, sm 4500 1241 27000 7450 t (by decide),
    Function.iterate_succ_apply, sd 27000 7450 5400 1490 t (by decide),
    Function.iterate_succ_apply, sd 5400 1490 1080 298 t (by decide), Function.iterate_zero_apply]
  omega

lemma d871 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 871) < 3125 * t + 871 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 871 18750 5230 t (by decide),
    Function.iterate_succ_apply, sd 18750 5230 3750 1046 t (by decide),
    Function.iterate_succ_apply, sm 3750 1046 22500 6280 t (by decide),
    Function.iterate_succ_apply, sd 22500 6280 4500 1256 t (by decide),
    Function.iterate_succ_apply, sm 4500 1256 27000 7540 t (by decide),
    Function.iterate_succ_apply, sd 27000 7540 5400 1508 t (by decide),
    Function.iterate_succ_apply, sm 5400 1508 32400 9050 t (by decide),
    Function.iterate_succ_apply, sd 32400 9050 6480 1810 t (by decide),
    Function.iterate_succ_apply, sd 6480 1810 1296 362 t (by decide), Function.iterate_zero_apply]
  omega

lemma d876 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 876) < 3125 * t + 876 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 876 18750 5260 t (by decide),
    Function.iterate_succ_apply, sd 18750 5260 3750 1052 t (by decide),
    Function.iterate_succ_apply, sm 3750 1052 22500 6315 t (by decide),
    Function.iterate_succ_apply, sd 22500 6315 4500 1263 t (by decide),
    Function.iterate_succ_apply, sm 4500 1263 27000 7580 t (by decide),
    Function.iterate_succ_apply, sd 27000 7580 5400 1516 t (by decide),
    Function.iterate_succ_apply, sm 5400 1516 32400 9100 t (by decide),
    Function.iterate_succ_apply, sd 32400 9100 6480 1820 t (by decide),
    Function.iterate_succ_apply, sd 6480 1820 1296 364 t (by decide), Function.iterate_zero_apply]
  omega

lemma d886 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 886) < 3125 * t + 886 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 886 18750 5320 t (by decide),
    Function.iterate_succ_apply, sd 18750 5320 3750 1064 t (by decide),
    Function.iterate_succ_apply, sm 3750 1064 22500 6385 t (by decide),
    Function.iterate_succ_apply, sd 22500 6385 4500 1277 t (by decide),
    Function.iterate_succ_apply, sm 4500 1277 27000 7665 t (by decide),
    Function.iterate_succ_apply, sd 27000 7665 5400 1533 t (by decide),
    Function.iterate_succ_apply, sm 5400 1533 32400 9200 t (by decide),
    Function.iterate_succ_apply, sd 32400 9200 6480 1840 t (by decide),
    Function.iterate_succ_apply, sd 6480 1840 1296 368 t (by decide), Function.iterate_zero_apply]
  omega

lemma d946 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 946) < 3125 * t + 946 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 946 18750 5680 t (by decide),
    Function.iterate_succ_apply, sd 18750 5680 3750 1136 t (by decide),
    Function.iterate_succ_apply, sm 3750 1136 22500 6820 t (by decide),
    Function.iterate_succ_apply, sd 22500 6820 4500 1364 t (by decide),
    Function.iterate_succ_apply, sm 4500 1364 27000 8185 t (by decide),
    Function.iterate_succ_apply, sd 27000 8185 5400 1637 t (by decide),
    Function.iterate_succ_apply, sm 5400 1637 32400 9825 t (by decide),
    Function.iterate_succ_apply, sd 32400 9825 6480 1965 t (by decide),
    Function.iterate_succ_apply, sd 6480 1965 1296 393 t (by decide), Function.iterate_zero_apply]
  omega

lemma d956 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 956) < 3125 * t + 956 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 956 18750 5740 t (by decide),
    Function.iterate_succ_apply, sd 18750 5740 3750 1148 t (by decide),
    Function.iterate_succ_apply, sm 3750 1148 22500 6890 t (by decide),
    Function.iterate_succ_apply, sd 22500 6890 4500 1378 t (by decide),
    Function.iterate_succ_apply, sm 4500 1378 27000 8270 t (by decide),
    Function.iterate_succ_apply, sd 27000 8270 5400 1654 t (by decide),
    Function.iterate_succ_apply, sm 5400 1654 32400 9925 t (by decide),
    Function.iterate_succ_apply, sd 32400 9925 6480 1985 t (by decide),
    Function.iterate_succ_apply, sd 6480 1985 1296 397 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1026 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1026) < 3125 * t + 1026 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1026 18750 6160 t (by decide),
    Function.iterate_succ_apply, sd 18750 6160 3750 1232 t (by decide),
    Function.iterate_succ_apply, sm 3750 1232 22500 7395 t (by decide),
    Function.iterate_succ_apply, sd 22500 7395 4500 1479 t (by decide),
    Function.iterate_succ_apply, sm 4500 1479 27000 8875 t (by decide),
    Function.iterate_succ_apply, sd 27000 8875 5400 1775 t (by decide),
    Function.iterate_succ_apply, sd 5400 1775 1080 355 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1046 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1046) < 3125 * t + 1046 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1046 18750 6280 t (by decide),
    Function.iterate_succ_apply, sd 18750 6280 3750 1256 t (by decide),
    Function.iterate_succ_apply, sm 3750 1256 22500 7540 t (by decide),
    Function.iterate_succ_apply, sd 22500 7540 4500 1508 t (by decide),
    Function.iterate_succ_apply, sm 4500 1508 27000 9050 t (by decide),
    Function.iterate_succ_apply, sd 27000 9050 5400 1810 t (by decide),
    Function.iterate_succ_apply, sd 5400 1810 1080 362 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1061 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1061) < 3125 * t + 1061 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1061 18750 6370 t (by decide),
    Function.iterate_succ_apply, sd 18750 6370 3750 1274 t (by decide),
    Function.iterate_succ_apply, sm 3750 1274 22500 7645 t (by decide),
    Function.iterate_succ_apply, sd 22500 7645 4500 1529 t (by decide),
    Function.iterate_succ_apply, sm 4500 1529 27000 9175 t (by decide),
    Function.iterate_succ_apply, sd 27000 9175 5400 1835 t (by decide),
    Function.iterate_succ_apply, sd 5400 1835 1080 367 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1076 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1076) < 3125 * t + 1076 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1076 18750 6460 t (by decide),
    Function.iterate_succ_apply, sd 18750 6460 3750 1292 t (by decide),
    Function.iterate_succ_apply, sm 3750 1292 22500 7755 t (by decide),
    Function.iterate_succ_apply, sd 22500 7755 4500 1551 t (by decide),
    Function.iterate_succ_apply, sm 4500 1551 27000 9310 t (by decide),
    Function.iterate_succ_apply, sd 27000 9310 5400 1862 t (by decide),
    Function.iterate_succ_apply, sm 5400 1862 32400 11175 t (by decide),
    Function.iterate_succ_apply, sd 32400 11175 6480 2235 t (by decide),
    Function.iterate_succ_apply, sd 6480 2235 1296 447 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1081 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1081) < 3125 * t + 1081 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1081 18750 6490 t (by decide),
    Function.iterate_succ_apply, sd 18750 6490 3750 1298 t (by decide),
    Function.iterate_succ_apply, sm 3750 1298 22500 7790 t (by decide),
    Function.iterate_succ_apply, sd 22500 7790 4500 1558 t (by decide),
    Function.iterate_succ_apply, sm 4500 1558 27000 9350 t (by decide),
    Function.iterate_succ_apply, sd 27000 9350 5400 1870 t (by decide),
    Function.iterate_succ_apply, sd 5400 1870 1080 374 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1101 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1101) < 3125 * t + 1101 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1101 18750 6610 t (by decide),
    Function.iterate_succ_apply, sd 18750 6610 3750 1322 t (by decide),
    Function.iterate_succ_apply, sm 3750 1322 22500 7935 t (by decide),
    Function.iterate_succ_apply, sd 22500 7935 4500 1587 t (by decide),
    Function.iterate_succ_apply, sm 4500 1587 27000 9525 t (by decide),
    Function.iterate_succ_apply, sd 27000 9525 5400 1905 t (by decide),
    Function.iterate_succ_apply, sd 5400 1905 1080 381 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1121 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1121) < 3125 * t + 1121 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1121 18750 6730 t (by decide),
    Function.iterate_succ_apply, sd 18750 6730 3750 1346 t (by decide),
    Function.iterate_succ_apply, sm 3750 1346 22500 8080 t (by decide),
    Function.iterate_succ_apply, sd 22500 8080 4500 1616 t (by decide),
    Function.iterate_succ_apply, sm 4500 1616 27000 9700 t (by decide),
    Function.iterate_succ_apply, sd 27000 9700 5400 1940 t (by decide),
    Function.iterate_succ_apply, sd 5400 1940 1080 388 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1136 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1136) < 3125 * t + 1136 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1136 18750 6820 t (by decide),
    Function.iterate_succ_apply, sd 18750 6820 3750 1364 t (by decide),
    Function.iterate_succ_apply, sm 3750 1364 22500 8185 t (by decide),
    Function.iterate_succ_apply, sd 22500 8185 4500 1637 t (by decide),
    Function.iterate_succ_apply, sm 4500 1637 27000 9825 t (by decide),
    Function.iterate_succ_apply, sd 27000 9825 5400 1965 t (by decide),
    Function.iterate_succ_apply, sd 5400 1965 1080 393 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1146 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1146) < 3125 * t + 1146 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1146 18750 6880 t (by decide),
    Function.iterate_succ_apply, sd 18750 6880 3750 1376 t (by decide),
    Function.iterate_succ_apply, sm 3750 1376 22500 8260 t (by decide),
    Function.iterate_succ_apply, sd 22500 8260 4500 1652 t (by decide),
    Function.iterate_succ_apply, sm 4500 1652 27000 9915 t (by decide),
    Function.iterate_succ_apply, sd 27000 9915 5400 1983 t (by decide),
    Function.iterate_succ_apply, sm 5400 1983 32400 11900 t (by decide),
    Function.iterate_succ_apply, sd 32400 11900 6480 2380 t (by decide),
    Function.iterate_succ_apply, sd 6480 2380 1296 476 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1151 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1151) < 3125 * t + 1151 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1151 18750 6910 t (by decide),
    Function.iterate_succ_apply, sd 18750 6910 3750 1382 t (by decide),
    Function.iterate_succ_apply, sm 3750 1382 22500 8295 t (by decide),
    Function.iterate_succ_apply, sd 22500 8295 4500 1659 t (by decide),
    Function.iterate_succ_apply, sm 4500 1659 27000 9955 t (by decide),
    Function.iterate_succ_apply, sd 27000 9955 5400 1991 t (by decide),
    Function.iterate_succ_apply, sm 5400 1991 32400 11950 t (by decide),
    Function.iterate_succ_apply, sd 32400 11950 6480 2390 t (by decide),
    Function.iterate_succ_apply, sd 6480 2390 1296 478 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1156 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1156) < 3125 * t + 1156 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1156 18750 6940 t (by decide),
    Function.iterate_succ_apply, sd 18750 6940 3750 1388 t (by decide),
    Function.iterate_succ_apply, sm 3750 1388 22500 8330 t (by decide),
    Function.iterate_succ_apply, sd 22500 8330 4500 1666 t (by decide),
    Function.iterate_succ_apply, sm 4500 1666 27000 10000 t (by decide),
    Function.iterate_succ_apply, sd 27000 10000 5400 2000 t (by decide),
    Function.iterate_succ_apply, sd 5400 2000 1080 400 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1161 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1161) < 3125 * t + 1161 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1161 18750 6970 t (by decide),
    Function.iterate_succ_apply, sd 18750 6970 3750 1394 t (by decide),
    Function.iterate_succ_apply, sm 3750 1394 22500 8365 t (by decide),
    Function.iterate_succ_apply, sd 22500 8365 4500 1673 t (by decide),
    Function.iterate_succ_apply, sm 4500 1673 27000 10040 t (by decide),
    Function.iterate_succ_apply, sd 27000 10040 5400 2008 t (by decide),
    Function.iterate_succ_apply, sm 5400 2008 32400 12050 t (by decide),
    Function.iterate_succ_apply, sd 32400 12050 6480 2410 t (by decide),
    Function.iterate_succ_apply, sd 6480 2410 1296 482 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1231 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1231) < 3125 * t + 1231 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1231 18750 7390 t (by decide),
    Function.iterate_succ_apply, sd 18750 7390 3750 1478 t (by decide),
    Function.iterate_succ_apply, sm 3750 1478 22500 8870 t (by decide),
    Function.iterate_succ_apply, sd 22500 8870 4500 1774 t (by decide),
    Function.iterate_succ_apply, sm 4500 1774 27000 10645 t (by decide),
    Function.iterate_succ_apply, sd 27000 10645 5400 2129 t (by decide),
    Function.iterate_succ_apply, sm 5400 2129 32400 12775 t (by decide),
    Function.iterate_succ_apply, sd 32400 12775 6480 2555 t (by decide),
    Function.iterate_succ_apply, sd 6480 2555 1296 511 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1281 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1281) < 3125 * t + 1281 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1281 18750 7690 t (by decide),
    Function.iterate_succ_apply, sd 18750 7690 3750 1538 t (by decide),
    Function.iterate_succ_apply, sm 3750 1538 22500 9230 t (by decide),
    Function.iterate_succ_apply, sd 22500 9230 4500 1846 t (by decide),
    Function.iterate_succ_apply, sm 4500 1846 27000 11080 t (by decide),
    Function.iterate_succ_apply, sd 27000 11080 5400 2216 t (by decide),
    Function.iterate_succ_apply, sm 5400 2216 32400 13300 t (by decide),
    Function.iterate_succ_apply, sd 32400 13300 6480 2660 t (by decide),
    Function.iterate_succ_apply, sd 6480 2660 1296 532 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1321 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1321) < 3125 * t + 1321 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1321 18750 7930 t (by decide),
    Function.iterate_succ_apply, sd 18750 7930 3750 1586 t (by decide),
    Function.iterate_succ_apply, sm 3750 1586 22500 9520 t (by decide),
    Function.iterate_succ_apply, sd 22500 9520 4500 1904 t (by decide),
    Function.iterate_succ_apply, sm 4500 1904 27000 11425 t (by decide),
    Function.iterate_succ_apply, sd 27000 11425 5400 2285 t (by decide),
    Function.iterate_succ_apply, sd 5400 2285 1080 457 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1351 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1351) < 3125 * t + 1351 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1351 18750 8110 t (by decide),
    Function.iterate_succ_apply, sd 18750 8110 3750 1622 t (by decide),
    Function.iterate_succ_apply, sm 3750 1622 22500 9735 t (by decide),
    Function.iterate_succ_apply, sd 22500 9735 4500 1947 t (by decide),
    Function.iterate_succ_apply, sm 4500 1947 27000 11685 t (by decide),
    Function.iterate_succ_apply, sd 27000 11685 5400 2337 t (by decide),
    Function.iterate_succ_apply, sm 5400 2337 32400 14025 t (by decide),
    Function.iterate_succ_apply, sd 32400 14025 6480 2805 t (by decide),
    Function.iterate_succ_apply, sd 6480 2805 1296 561 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1356 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1356) < 3125 * t + 1356 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1356 18750 8140 t (by decide),
    Function.iterate_succ_apply, sd 18750 8140 3750 1628 t (by decide),
    Function.iterate_succ_apply, sm 3750 1628 22500 9770 t (by decide),
    Function.iterate_succ_apply, sd 22500 9770 4500 1954 t (by decide),
    Function.iterate_succ_apply, sm 4500 1954 27000 11725 t (by decide),
    Function.iterate_succ_apply, sd 27000 11725 5400 2345 t (by decide),
    Function.iterate_succ_apply, sd 5400 2345 1080 469 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1361 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1361) < 3125 * t + 1361 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1361 18750 8170 t (by decide),
    Function.iterate_succ_apply, sd 18750 8170 3750 1634 t (by decide),
    Function.iterate_succ_apply, sm 3750 1634 22500 9805 t (by decide),
    Function.iterate_succ_apply, sd 22500 9805 4500 1961 t (by decide),
    Function.iterate_succ_apply, sm 4500 1961 27000 11770 t (by decide),
    Function.iterate_succ_apply, sd 27000 11770 5400 2354 t (by decide),
    Function.iterate_succ_apply, sm 5400 2354 32400 14125 t (by decide),
    Function.iterate_succ_apply, sd 32400 14125 6480 2825 t (by decide),
    Function.iterate_succ_apply, sd 6480 2825 1296 565 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1376 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1376) < 3125 * t + 1376 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1376 18750 8260 t (by decide),
    Function.iterate_succ_apply, sd 18750 8260 3750 1652 t (by decide),
    Function.iterate_succ_apply, sm 3750 1652 22500 9915 t (by decide),
    Function.iterate_succ_apply, sd 22500 9915 4500 1983 t (by decide),
    Function.iterate_succ_apply, sm 4500 1983 27000 11900 t (by decide),
    Function.iterate_succ_apply, sd 27000 11900 5400 2380 t (by decide),
    Function.iterate_succ_apply, sd 5400 2380 1080 476 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1396 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1396) < 3125 * t + 1396 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1396 18750 8380 t (by decide),
    Function.iterate_succ_apply, sd 18750 8380 3750 1676 t (by decide),
    Function.iterate_succ_apply, sm 3750 1676 22500 10060 t (by decide),
    Function.iterate_succ_apply, sd 22500 10060 4500 2012 t (by decide),
    Function.iterate_succ_apply, sm 4500 2012 27000 12075 t (by decide),
    Function.iterate_succ_apply, sd 27000 12075 5400 2415 t (by decide),
    Function.iterate_succ_apply, sd 5400 2415 1080 483 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1411 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1411) < 3125 * t + 1411 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1411 18750 8470 t (by decide),
    Function.iterate_succ_apply, sd 18750 8470 3750 1694 t (by decide),
    Function.iterate_succ_apply, sm 3750 1694 22500 10165 t (by decide),
    Function.iterate_succ_apply, sd 22500 10165 4500 2033 t (by decide),
    Function.iterate_succ_apply, sm 4500 2033 27000 12200 t (by decide),
    Function.iterate_succ_apply, sd 27000 12200 5400 2440 t (by decide),
    Function.iterate_succ_apply, sd 5400 2440 1080 488 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1421 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1421) < 3125 * t + 1421 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1421 18750 8530 t (by decide),
    Function.iterate_succ_apply, sd 18750 8530 3750 1706 t (by decide),
    Function.iterate_succ_apply, sm 3750 1706 22500 10240 t (by decide),
    Function.iterate_succ_apply, sd 22500 10240 4500 2048 t (by decide),
    Function.iterate_succ_apply, sm 4500 2048 27000 12290 t (by decide),
    Function.iterate_succ_apply, sd 27000 12290 5400 2458 t (by decide),
    Function.iterate_succ_apply, sm 5400 2458 32400 14750 t (by decide),
    Function.iterate_succ_apply, sd 32400 14750 6480 2950 t (by decide),
    Function.iterate_succ_apply, sd 6480 2950 1296 590 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1431 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1431) < 3125 * t + 1431 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1431 18750 8590 t (by decide),
    Function.iterate_succ_apply, sd 18750 8590 3750 1718 t (by decide),
    Function.iterate_succ_apply, sm 3750 1718 22500 10310 t (by decide),
    Function.iterate_succ_apply, sd 22500 10310 4500 2062 t (by decide),
    Function.iterate_succ_apply, sm 4500 2062 27000 12375 t (by decide),
    Function.iterate_succ_apply, sd 27000 12375 5400 2475 t (by decide),
    Function.iterate_succ_apply, sd 5400 2475 1080 495 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1436 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1436) < 3125 * t + 1436 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1436 18750 8620 t (by decide),
    Function.iterate_succ_apply, sd 18750 8620 3750 1724 t (by decide),
    Function.iterate_succ_apply, sm 3750 1724 22500 10345 t (by decide),
    Function.iterate_succ_apply, sd 22500 10345 4500 2069 t (by decide),
    Function.iterate_succ_apply, sm 4500 2069 27000 12415 t (by decide),
    Function.iterate_succ_apply, sd 27000 12415 5400 2483 t (by decide),
    Function.iterate_succ_apply, sm 5400 2483 32400 14900 t (by decide),
    Function.iterate_succ_apply, sd 32400 14900 6480 2980 t (by decide),
    Function.iterate_succ_apply, sd 6480 2980 1296 596 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1451 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1451) < 3125 * t + 1451 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1451 18750 8710 t (by decide),
    Function.iterate_succ_apply, sd 18750 8710 3750 1742 t (by decide),
    Function.iterate_succ_apply, sm 3750 1742 22500 10455 t (by decide),
    Function.iterate_succ_apply, sd 22500 10455 4500 2091 t (by decide),
    Function.iterate_succ_apply, sm 4500 2091 27000 12550 t (by decide),
    Function.iterate_succ_apply, sd 27000 12550 5400 2510 t (by decide),
    Function.iterate_succ_apply, sd 5400 2510 1080 502 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1486 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1486) < 3125 * t + 1486 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1486 18750 8920 t (by decide),
    Function.iterate_succ_apply, sd 18750 8920 3750 1784 t (by decide),
    Function.iterate_succ_apply, sm 3750 1784 22500 10705 t (by decide),
    Function.iterate_succ_apply, sd 22500 10705 4500 2141 t (by decide),
    Function.iterate_succ_apply, sm 4500 2141 27000 12850 t (by decide),
    Function.iterate_succ_apply, sd 27000 12850 5400 2570 t (by decide),
    Function.iterate_succ_apply, sd 5400 2570 1080 514 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1556 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1556) < 3125 * t + 1556 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1556 18750 9340 t (by decide),
    Function.iterate_succ_apply, sd 18750 9340 3750 1868 t (by decide),
    Function.iterate_succ_apply, sm 3750 1868 22500 11210 t (by decide),
    Function.iterate_succ_apply, sd 22500 11210 4500 2242 t (by decide),
    Function.iterate_succ_apply, sm 4500 2242 27000 13455 t (by decide),
    Function.iterate_succ_apply, sd 27000 13455 5400 2691 t (by decide),
    Function.iterate_succ_apply, sm 5400 2691 32400 16150 t (by decide),
    Function.iterate_succ_apply, sd 32400 16150 6480 3230 t (by decide),
    Function.iterate_succ_apply, sd 6480 3230 1296 646 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1621 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1621) < 3125 * t + 1621 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1621 18750 9730 t (by decide),
    Function.iterate_succ_apply, sd 18750 9730 3750 1946 t (by decide),
    Function.iterate_succ_apply, sm 3750 1946 22500 11680 t (by decide),
    Function.iterate_succ_apply, sd 22500 11680 4500 2336 t (by decide),
    Function.iterate_succ_apply, sm 4500 2336 27000 14020 t (by decide),
    Function.iterate_succ_apply, sd 27000 14020 5400 2804 t (by decide),
    Function.iterate_succ_apply, sm 5400 2804 32400 16825 t (by decide),
    Function.iterate_succ_apply, sd 32400 16825 6480 3365 t (by decide),
    Function.iterate_succ_apply, sd 6480 3365 1296 673 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1626 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1626) < 3125 * t + 1626 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1626 18750 9760 t (by decide),
    Function.iterate_succ_apply, sd 18750 9760 3750 1952 t (by decide),
    Function.iterate_succ_apply, sm 3750 1952 22500 11715 t (by decide),
    Function.iterate_succ_apply, sd 22500 11715 4500 2343 t (by decide),
    Function.iterate_succ_apply, sm 4500 2343 27000 14060 t (by decide),
    Function.iterate_succ_apply, sd 27000 14060 5400 2812 t (by decide),
    Function.iterate_succ_apply, sm 5400 2812 32400 16875 t (by decide),
    Function.iterate_succ_apply, sd 32400 16875 6480 3375 t (by decide),
    Function.iterate_succ_apply, sd 6480 3375 1296 675 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1636 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1636) < 3125 * t + 1636 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1636 18750 9820 t (by decide),
    Function.iterate_succ_apply, sd 18750 9820 3750 1964 t (by decide),
    Function.iterate_succ_apply, sm 3750 1964 22500 11785 t (by decide),
    Function.iterate_succ_apply, sd 22500 11785 4500 2357 t (by decide),
    Function.iterate_succ_apply, sm 4500 2357 27000 14145 t (by decide),
    Function.iterate_succ_apply, sd 27000 14145 5400 2829 t (by decide),
    Function.iterate_succ_apply, sm 5400 2829 32400 16975 t (by decide),
    Function.iterate_succ_apply, sd 32400 16975 6480 3395 t (by decide),
    Function.iterate_succ_apply, sd 6480 3395 1296 679 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1651 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1651) < 3125 * t + 1651 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1651 18750 9910 t (by decide),
    Function.iterate_succ_apply, sd 18750 9910 3750 1982 t (by decide),
    Function.iterate_succ_apply, sm 3750 1982 22500 11895 t (by decide),
    Function.iterate_succ_apply, sd 22500 11895 4500 2379 t (by decide),
    Function.iterate_succ_apply, sm 4500 2379 27000 14275 t (by decide),
    Function.iterate_succ_apply, sd 27000 14275 5400 2855 t (by decide),
    Function.iterate_succ_apply, sd 5400 2855 1080 571 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1671 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1671) < 3125 * t + 1671 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1671 18750 10030 t (by decide),
    Function.iterate_succ_apply, sd 18750 10030 3750 2006 t (by decide),
    Function.iterate_succ_apply, sm 3750 2006 22500 12040 t (by decide),
    Function.iterate_succ_apply, sd 22500 12040 4500 2408 t (by decide),
    Function.iterate_succ_apply, sm 4500 2408 27000 14450 t (by decide),
    Function.iterate_succ_apply, sd 27000 14450 5400 2890 t (by decide),
    Function.iterate_succ_apply, sd 5400 2890 1080 578 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1686 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1686) < 3125 * t + 1686 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1686 18750 10120 t (by decide),
    Function.iterate_succ_apply, sd 18750 10120 3750 2024 t (by decide),
    Function.iterate_succ_apply, sm 3750 2024 22500 12145 t (by decide),
    Function.iterate_succ_apply, sd 22500 12145 4500 2429 t (by decide),
    Function.iterate_succ_apply, sm 4500 2429 27000 14575 t (by decide),
    Function.iterate_succ_apply, sd 27000 14575 5400 2915 t (by decide),
    Function.iterate_succ_apply, sd 5400 2915 1080 583 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1696 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1696) < 3125 * t + 1696 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1696 18750 10180 t (by decide),
    Function.iterate_succ_apply, sd 18750 10180 3750 2036 t (by decide),
    Function.iterate_succ_apply, sm 3750 2036 22500 12220 t (by decide),
    Function.iterate_succ_apply, sd 22500 12220 4500 2444 t (by decide),
    Function.iterate_succ_apply, sm 4500 2444 27000 14665 t (by decide),
    Function.iterate_succ_apply, sd 27000 14665 5400 2933 t (by decide),
    Function.iterate_succ_apply, sm 5400 2933 32400 17600 t (by decide),
    Function.iterate_succ_apply, sd 32400 17600 6480 3520 t (by decide),
    Function.iterate_succ_apply, sd 6480 3520 1296 704 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1706 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1706) < 3125 * t + 1706 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1706 18750 10240 t (by decide),
    Function.iterate_succ_apply, sd 18750 10240 3750 2048 t (by decide),
    Function.iterate_succ_apply, sm 3750 2048 22500 12290 t (by decide),
    Function.iterate_succ_apply, sd 22500 12290 4500 2458 t (by decide),
    Function.iterate_succ_apply, sm 4500 2458 27000 14750 t (by decide),
    Function.iterate_succ_apply, sd 27000 14750 5400 2950 t (by decide),
    Function.iterate_succ_apply, sd 5400 2950 1080 590 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1726 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1726) < 3125 * t + 1726 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1726 18750 10360 t (by decide),
    Function.iterate_succ_apply, sd 18750 10360 3750 2072 t (by decide),
    Function.iterate_succ_apply, sm 3750 2072 22500 12435 t (by decide),
    Function.iterate_succ_apply, sd 22500 12435 4500 2487 t (by decide),
    Function.iterate_succ_apply, sm 4500 2487 27000 14925 t (by decide),
    Function.iterate_succ_apply, sd 27000 14925 5400 2985 t (by decide),
    Function.iterate_succ_apply, sd 5400 2985 1080 597 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1746 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1746) < 3125 * t + 1746 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1746 18750 10480 t (by decide),
    Function.iterate_succ_apply, sd 18750 10480 3750 2096 t (by decide),
    Function.iterate_succ_apply, sm 3750 2096 22500 12580 t (by decide),
    Function.iterate_succ_apply, sd 22500 12580 4500 2516 t (by decide),
    Function.iterate_succ_apply, sm 4500 2516 27000 15100 t (by decide),
    Function.iterate_succ_apply, sd 27000 15100 5400 3020 t (by decide),
    Function.iterate_succ_apply, sd 5400 3020 1080 604 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1761 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1761) < 3125 * t + 1761 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1761 18750 10570 t (by decide),
    Function.iterate_succ_apply, sd 18750 10570 3750 2114 t (by decide),
    Function.iterate_succ_apply, sm 3750 2114 22500 12685 t (by decide),
    Function.iterate_succ_apply, sd 22500 12685 4500 2537 t (by decide),
    Function.iterate_succ_apply, sm 4500 2537 27000 15225 t (by decide),
    Function.iterate_succ_apply, sd 27000 15225 5400 3045 t (by decide),
    Function.iterate_succ_apply, sd 5400 3045 1080 609 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1781 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1781) < 3125 * t + 1781 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1781 18750 10690 t (by decide),
    Function.iterate_succ_apply, sd 18750 10690 3750 2138 t (by decide),
    Function.iterate_succ_apply, sm 3750 2138 22500 12830 t (by decide),
    Function.iterate_succ_apply, sd 22500 12830 4500 2566 t (by decide),
    Function.iterate_succ_apply, sm 4500 2566 27000 15400 t (by decide),
    Function.iterate_succ_apply, sd 27000 15400 5400 3080 t (by decide),
    Function.iterate_succ_apply, sd 5400 3080 1080 616 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1826 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1826) < 3125 * t + 1826 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1826 18750 10960 t (by decide),
    Function.iterate_succ_apply, sd 18750 10960 3750 2192 t (by decide),
    Function.iterate_succ_apply, sm 3750 2192 22500 13155 t (by decide),
    Function.iterate_succ_apply, sd 22500 13155 4500 2631 t (by decide),
    Function.iterate_succ_apply, sm 4500 2631 27000 15790 t (by decide),
    Function.iterate_succ_apply, sd 27000 15790 5400 3158 t (by decide),
    Function.iterate_succ_apply, sm 5400 3158 32400 18950 t (by decide),
    Function.iterate_succ_apply, sd 32400 18950 6480 3790 t (by decide),
    Function.iterate_succ_apply, sd 6480 3790 1296 758 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1831 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1831) < 3125 * t + 1831 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1831 18750 10990 t (by decide),
    Function.iterate_succ_apply, sd 18750 10990 3750 2198 t (by decide),
    Function.iterate_succ_apply, sm 3750 2198 22500 13190 t (by decide),
    Function.iterate_succ_apply, sd 22500 13190 4500 2638 t (by decide),
    Function.iterate_succ_apply, sm 4500 2638 27000 15830 t (by decide),
    Function.iterate_succ_apply, sd 27000 15830 5400 3166 t (by decide),
    Function.iterate_succ_apply, sm 5400 3166 32400 19000 t (by decide),
    Function.iterate_succ_apply, sd 32400 19000 6480 3800 t (by decide),
    Function.iterate_succ_apply, sd 6480 3800 1296 760 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1896 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1896) < 3125 * t + 1896 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1896 18750 11380 t (by decide),
    Function.iterate_succ_apply, sd 18750 11380 3750 2276 t (by decide),
    Function.iterate_succ_apply, sm 3750 2276 22500 13660 t (by decide),
    Function.iterate_succ_apply, sd 22500 13660 4500 2732 t (by decide),
    Function.iterate_succ_apply, sm 4500 2732 27000 16395 t (by decide),
    Function.iterate_succ_apply, sd 27000 16395 5400 3279 t (by decide),
    Function.iterate_succ_apply, sm 5400 3279 32400 19675 t (by decide),
    Function.iterate_succ_apply, sd 32400 19675 6480 3935 t (by decide),
    Function.iterate_succ_apply, sd 6480 3935 1296 787 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1901 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1901) < 3125 * t + 1901 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1901 18750 11410 t (by decide),
    Function.iterate_succ_apply, sd 18750 11410 3750 2282 t (by decide),
    Function.iterate_succ_apply, sm 3750 2282 22500 13695 t (by decide),
    Function.iterate_succ_apply, sd 22500 13695 4500 2739 t (by decide),
    Function.iterate_succ_apply, sm 4500 2739 27000 16435 t (by decide),
    Function.iterate_succ_apply, sd 27000 16435 5400 3287 t (by decide),
    Function.iterate_succ_apply, sm 5400 3287 32400 19725 t (by decide),
    Function.iterate_succ_apply, sd 32400 19725 6480 3945 t (by decide),
    Function.iterate_succ_apply, sd 6480 3945 1296 789 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1911 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1911) < 3125 * t + 1911 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1911 18750 11470 t (by decide),
    Function.iterate_succ_apply, sd 18750 11470 3750 2294 t (by decide),
    Function.iterate_succ_apply, sm 3750 2294 22500 13765 t (by decide),
    Function.iterate_succ_apply, sd 22500 13765 4500 2753 t (by decide),
    Function.iterate_succ_apply, sm 4500 2753 27000 16520 t (by decide),
    Function.iterate_succ_apply, sd 27000 16520 5400 3304 t (by decide),
    Function.iterate_succ_apply, sm 5400 3304 32400 19825 t (by decide),
    Function.iterate_succ_apply, sd 32400 19825 6480 3965 t (by decide),
    Function.iterate_succ_apply, sd 6480 3965 1296 793 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1946 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1946) < 3125 * t + 1946 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1946 18750 11680 t (by decide),
    Function.iterate_succ_apply, sd 18750 11680 3750 2336 t (by decide),
    Function.iterate_succ_apply, sm 3750 2336 22500 14020 t (by decide),
    Function.iterate_succ_apply, sd 22500 14020 4500 2804 t (by decide),
    Function.iterate_succ_apply, sm 4500 2804 27000 16825 t (by decide),
    Function.iterate_succ_apply, sd 27000 16825 5400 3365 t (by decide),
    Function.iterate_succ_apply, sd 5400 3365 1080 673 t (by decide), Function.iterate_zero_apply]
  omega

lemma d1981 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 1981) < 3125 * t + 1981 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 1981 18750 11890 t (by decide),
    Function.iterate_succ_apply, sd 18750 11890 3750 2378 t (by decide),
    Function.iterate_succ_apply, sm 3750 2378 22500 14270 t (by decide),
    Function.iterate_succ_apply, sd 22500 14270 4500 2854 t (by decide),
    Function.iterate_succ_apply, sm 4500 2854 27000 17125 t (by decide),
    Function.iterate_succ_apply, sd 27000 17125 5400 3425 t (by decide),
    Function.iterate_succ_apply, sd 5400 3425 1080 685 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2001 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2001) < 3125 * t + 2001 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2001 18750 12010 t (by decide),
    Function.iterate_succ_apply, sd 18750 12010 3750 2402 t (by decide),
    Function.iterate_succ_apply, sm 3750 2402 22500 14415 t (by decide),
    Function.iterate_succ_apply, sd 22500 14415 4500 2883 t (by decide),
    Function.iterate_succ_apply, sm 4500 2883 27000 17300 t (by decide),
    Function.iterate_succ_apply, sd 27000 17300 5400 3460 t (by decide),
    Function.iterate_succ_apply, sd 5400 3460 1080 692 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2021 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2021) < 3125 * t + 2021 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2021 18750 12130 t (by decide),
    Function.iterate_succ_apply, sd 18750 12130 3750 2426 t (by decide),
    Function.iterate_succ_apply, sm 3750 2426 22500 14560 t (by decide),
    Function.iterate_succ_apply, sd 22500 14560 4500 2912 t (by decide),
    Function.iterate_succ_apply, sm 4500 2912 27000 17475 t (by decide),
    Function.iterate_succ_apply, sd 27000 17475 5400 3495 t (by decide),
    Function.iterate_succ_apply, sd 5400 3495 1080 699 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2031 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2031) < 3125 * t + 2031 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2031 18750 12190 t (by decide),
    Function.iterate_succ_apply, sd 18750 12190 3750 2438 t (by decide),
    Function.iterate_succ_apply, sm 3750 2438 22500 14630 t (by decide),
    Function.iterate_succ_apply, sd 22500 14630 4500 2926 t (by decide),
    Function.iterate_succ_apply, sm 4500 2926 27000 17560 t (by decide),
    Function.iterate_succ_apply, sd 27000 17560 5400 3512 t (by decide),
    Function.iterate_succ_apply, sm 5400 3512 32400 21075 t (by decide),
    Function.iterate_succ_apply, sd 32400 21075 6480 4215 t (by decide),
    Function.iterate_succ_apply, sd 6480 4215 1296 843 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2036 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2036) < 3125 * t + 2036 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2036 18750 12220 t (by decide),
    Function.iterate_succ_apply, sd 18750 12220 3750 2444 t (by decide),
    Function.iterate_succ_apply, sm 3750 2444 22500 14665 t (by decide),
    Function.iterate_succ_apply, sd 22500 14665 4500 2933 t (by decide),
    Function.iterate_succ_apply, sm 4500 2933 27000 17600 t (by decide),
    Function.iterate_succ_apply, sd 27000 17600 5400 3520 t (by decide),
    Function.iterate_succ_apply, sd 5400 3520 1080 704 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2056 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2056) < 3125 * t + 2056 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2056 18750 12340 t (by decide),
    Function.iterate_succ_apply, sd 18750 12340 3750 2468 t (by decide),
    Function.iterate_succ_apply, sm 3750 2468 22500 14810 t (by decide),
    Function.iterate_succ_apply, sd 22500 14810 4500 2962 t (by decide),
    Function.iterate_succ_apply, sm 4500 2962 27000 17775 t (by decide),
    Function.iterate_succ_apply, sd 27000 17775 5400 3555 t (by decide),
    Function.iterate_succ_apply, sd 5400 3555 1080 711 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2076 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2076) < 3125 * t + 2076 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2076 18750 12460 t (by decide),
    Function.iterate_succ_apply, sd 18750 12460 3750 2492 t (by decide),
    Function.iterate_succ_apply, sm 3750 2492 22500 14955 t (by decide),
    Function.iterate_succ_apply, sd 22500 14955 4500 2991 t (by decide),
    Function.iterate_succ_apply, sm 4500 2991 27000 17950 t (by decide),
    Function.iterate_succ_apply, sd 27000 17950 5400 3590 t (by decide),
    Function.iterate_succ_apply, sd 5400 3590 1080 718 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2101 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2101) < 3125 * t + 2101 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2101 18750 12610 t (by decide),
    Function.iterate_succ_apply, sd 18750 12610 3750 2522 t (by decide),
    Function.iterate_succ_apply, sm 3750 2522 22500 15135 t (by decide),
    Function.iterate_succ_apply, sd 22500 15135 4500 3027 t (by decide),
    Function.iterate_succ_apply, sm 4500 3027 27000 18165 t (by decide),
    Function.iterate_succ_apply, sd 27000 18165 5400 3633 t (by decide),
    Function.iterate_succ_apply, sm 5400 3633 32400 21800 t (by decide),
    Function.iterate_succ_apply, sd 32400 21800 6480 4360 t (by decide),
    Function.iterate_succ_apply, sd 6480 4360 1296 872 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2106 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2106) < 3125 * t + 2106 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2106 18750 12640 t (by decide),
    Function.iterate_succ_apply, sd 18750 12640 3750 2528 t (by decide),
    Function.iterate_succ_apply, sm 3750 2528 22500 15170 t (by decide),
    Function.iterate_succ_apply, sd 22500 15170 4500 3034 t (by decide),
    Function.iterate_succ_apply, sm 4500 3034 27000 18205 t (by decide),
    Function.iterate_succ_apply, sd 27000 18205 5400 3641 t (by decide),
    Function.iterate_succ_apply, sm 5400 3641 32400 21850 t (by decide),
    Function.iterate_succ_apply, sd 32400 21850 6480 4370 t (by decide),
    Function.iterate_succ_apply, sd 6480 4370 1296 874 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2111 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2111) < 3125 * t + 2111 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2111 18750 12670 t (by decide),
    Function.iterate_succ_apply, sd 18750 12670 3750 2534 t (by decide),
    Function.iterate_succ_apply, sm 3750 2534 22500 15205 t (by decide),
    Function.iterate_succ_apply, sd 22500 15205 4500 3041 t (by decide),
    Function.iterate_succ_apply, sm 4500 3041 27000 18250 t (by decide),
    Function.iterate_succ_apply, sd 27000 18250 5400 3650 t (by decide),
    Function.iterate_succ_apply, sd 5400 3650 1080 730 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2171 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2171) < 3125 * t + 2171 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2171 18750 13030 t (by decide),
    Function.iterate_succ_apply, sd 18750 13030 3750 2606 t (by decide),
    Function.iterate_succ_apply, sm 3750 2606 22500 15640 t (by decide),
    Function.iterate_succ_apply, sd 22500 15640 4500 3128 t (by decide),
    Function.iterate_succ_apply, sm 4500 3128 27000 18770 t (by decide),
    Function.iterate_succ_apply, sd 27000 18770 5400 3754 t (by decide),
    Function.iterate_succ_apply, sm 5400 3754 32400 22525 t (by decide),
    Function.iterate_succ_apply, sd 32400 22525 6480 4505 t (by decide),
    Function.iterate_succ_apply, sd 6480 4505 1296 901 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2186 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2186) < 3125 * t + 2186 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2186 18750 13120 t (by decide),
    Function.iterate_succ_apply, sd 18750 13120 3750 2624 t (by decide),
    Function.iterate_succ_apply, sm 3750 2624 22500 15745 t (by decide),
    Function.iterate_succ_apply, sd 22500 15745 4500 3149 t (by decide),
    Function.iterate_succ_apply, sm 4500 3149 27000 18895 t (by decide),
    Function.iterate_succ_apply, sd 27000 18895 5400 3779 t (by decide),
    Function.iterate_succ_apply, sm 5400 3779 32400 22675 t (by decide),
    Function.iterate_succ_apply, sd 32400 22675 6480 4535 t (by decide),
    Function.iterate_succ_apply, sd 6480 4535 1296 907 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2236 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2236) < 3125 * t + 2236 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2236 18750 13420 t (by decide),
    Function.iterate_succ_apply, sd 18750 13420 3750 2684 t (by decide),
    Function.iterate_succ_apply, sm 3750 2684 22500 16105 t (by decide),
    Function.iterate_succ_apply, sd 22500 16105 4500 3221 t (by decide),
    Function.iterate_succ_apply, sm 4500 3221 27000 19330 t (by decide),
    Function.iterate_succ_apply, sd 27000 19330 5400 3866 t (by decide),
    Function.iterate_succ_apply, sm 5400 3866 32400 23200 t (by decide),
    Function.iterate_succ_apply, sd 32400 23200 6480 4640 t (by decide),
    Function.iterate_succ_apply, sd 6480 4640 1296 928 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2276 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2276) < 3125 * t + 2276 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2276 18750 13660 t (by decide),
    Function.iterate_succ_apply, sd 18750 13660 3750 2732 t (by decide),
    Function.iterate_succ_apply, sm 3750 2732 22500 16395 t (by decide),
    Function.iterate_succ_apply, sd 22500 16395 4500 3279 t (by decide),
    Function.iterate_succ_apply, sm 4500 3279 27000 19675 t (by decide),
    Function.iterate_succ_apply, sd 27000 19675 5400 3935 t (by decide),
    Function.iterate_succ_apply, sd 5400 3935 1080 787 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2296 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2296) < 3125 * t + 2296 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2296 18750 13780 t (by decide),
    Function.iterate_succ_apply, sd 18750 13780 3750 2756 t (by decide),
    Function.iterate_succ_apply, sm 3750 2756 22500 16540 t (by decide),
    Function.iterate_succ_apply, sd 22500 16540 4500 3308 t (by decide),
    Function.iterate_succ_apply, sm 4500 3308 27000 19850 t (by decide),
    Function.iterate_succ_apply, sd 27000 19850 5400 3970 t (by decide),
    Function.iterate_succ_apply, sd 5400 3970 1080 794 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2306 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2306) < 3125 * t + 2306 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2306 18750 13840 t (by decide),
    Function.iterate_succ_apply, sd 18750 13840 3750 2768 t (by decide),
    Function.iterate_succ_apply, sm 3750 2768 22500 16610 t (by decide),
    Function.iterate_succ_apply, sd 22500 16610 4500 3322 t (by decide),
    Function.iterate_succ_apply, sm 4500 3322 27000 19935 t (by decide),
    Function.iterate_succ_apply, sd 27000 19935 5400 3987 t (by decide),
    Function.iterate_succ_apply, sm 5400 3987 32400 23925 t (by decide),
    Function.iterate_succ_apply, sd 32400 23925 6480 4785 t (by decide),
    Function.iterate_succ_apply, sd 6480 4785 1296 957 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2311 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2311) < 3125 * t + 2311 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2311 18750 13870 t (by decide),
    Function.iterate_succ_apply, sd 18750 13870 3750 2774 t (by decide),
    Function.iterate_succ_apply, sm 3750 2774 22500 16645 t (by decide),
    Function.iterate_succ_apply, sd 22500 16645 4500 3329 t (by decide),
    Function.iterate_succ_apply, sm 4500 3329 27000 19975 t (by decide),
    Function.iterate_succ_apply, sd 27000 19975 5400 3995 t (by decide),
    Function.iterate_succ_apply, sd 5400 3995 1080 799 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2331 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2331) < 3125 * t + 2331 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2331 18750 13990 t (by decide),
    Function.iterate_succ_apply, sd 18750 13990 3750 2798 t (by decide),
    Function.iterate_succ_apply, sm 3750 2798 22500 16790 t (by decide),
    Function.iterate_succ_apply, sd 22500 16790 4500 3358 t (by decide),
    Function.iterate_succ_apply, sm 4500 3358 27000 20150 t (by decide),
    Function.iterate_succ_apply, sd 27000 20150 5400 4030 t (by decide),
    Function.iterate_succ_apply, sd 5400 4030 1080 806 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2351 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2351) < 3125 * t + 2351 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2351 18750 14110 t (by decide),
    Function.iterate_succ_apply, sd 18750 14110 3750 2822 t (by decide),
    Function.iterate_succ_apply, sm 3750 2822 22500 16935 t (by decide),
    Function.iterate_succ_apply, sd 22500 16935 4500 3387 t (by decide),
    Function.iterate_succ_apply, sm 4500 3387 27000 20325 t (by decide),
    Function.iterate_succ_apply, sd 27000 20325 5400 4065 t (by decide),
    Function.iterate_succ_apply, sd 5400 4065 1080 813 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2371 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2371) < 3125 * t + 2371 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2371 18750 14230 t (by decide),
    Function.iterate_succ_apply, sd 18750 14230 3750 2846 t (by decide),
    Function.iterate_succ_apply, sm 3750 2846 22500 17080 t (by decide),
    Function.iterate_succ_apply, sd 22500 17080 4500 3416 t (by decide),
    Function.iterate_succ_apply, sm 4500 3416 27000 20500 t (by decide),
    Function.iterate_succ_apply, sd 27000 20500 5400 4100 t (by decide),
    Function.iterate_succ_apply, sd 5400 4100 1080 820 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2376 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2376) < 3125 * t + 2376 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2376 18750 14260 t (by decide),
    Function.iterate_succ_apply, sd 18750 14260 3750 2852 t (by decide),
    Function.iterate_succ_apply, sm 3750 2852 22500 17115 t (by decide),
    Function.iterate_succ_apply, sd 22500 17115 4500 3423 t (by decide),
    Function.iterate_succ_apply, sm 4500 3423 27000 20540 t (by decide),
    Function.iterate_succ_apply, sd 27000 20540 5400 4108 t (by decide),
    Function.iterate_succ_apply, sm 5400 4108 32400 24650 t (by decide),
    Function.iterate_succ_apply, sd 32400 24650 6480 4930 t (by decide),
    Function.iterate_succ_apply, sd 6480 4930 1296 986 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2386 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2386) < 3125 * t + 2386 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2386 18750 14320 t (by decide),
    Function.iterate_succ_apply, sd 18750 14320 3750 2864 t (by decide),
    Function.iterate_succ_apply, sm 3750 2864 22500 17185 t (by decide),
    Function.iterate_succ_apply, sd 22500 17185 4500 3437 t (by decide),
    Function.iterate_succ_apply, sm 4500 3437 27000 20625 t (by decide),
    Function.iterate_succ_apply, sd 27000 20625 5400 4125 t (by decide),
    Function.iterate_succ_apply, sd 5400 4125 1080 825 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2406 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2406) < 3125 * t + 2406 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2406 18750 14440 t (by decide),
    Function.iterate_succ_apply, sd 18750 14440 3750 2888 t (by decide),
    Function.iterate_succ_apply, sm 3750 2888 22500 17330 t (by decide),
    Function.iterate_succ_apply, sd 22500 17330 4500 3466 t (by decide),
    Function.iterate_succ_apply, sm 4500 3466 27000 20800 t (by decide),
    Function.iterate_succ_apply, sd 27000 20800 5400 4160 t (by decide),
    Function.iterate_succ_apply, sd 5400 4160 1080 832 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2446 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2446) < 3125 * t + 2446 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2446 18750 14680 t (by decide),
    Function.iterate_succ_apply, sd 18750 14680 3750 2936 t (by decide),
    Function.iterate_succ_apply, sm 3750 2936 22500 17620 t (by decide),
    Function.iterate_succ_apply, sd 22500 17620 4500 3524 t (by decide),
    Function.iterate_succ_apply, sm 4500 3524 27000 21145 t (by decide),
    Function.iterate_succ_apply, sd 27000 21145 5400 4229 t (by decide),
    Function.iterate_succ_apply, sm 5400 4229 32400 25375 t (by decide),
    Function.iterate_succ_apply, sd 32400 25375 6480 5075 t (by decide),
    Function.iterate_succ_apply, sd 6480 5075 1296 1015 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2496 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2496) < 3125 * t + 2496 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2496 18750 14980 t (by decide),
    Function.iterate_succ_apply, sd 18750 14980 3750 2996 t (by decide),
    Function.iterate_succ_apply, sm 3750 2996 22500 17980 t (by decide),
    Function.iterate_succ_apply, sd 22500 17980 4500 3596 t (by decide),
    Function.iterate_succ_apply, sm 4500 3596 27000 21580 t (by decide),
    Function.iterate_succ_apply, sd 27000 21580 5400 4316 t (by decide),
    Function.iterate_succ_apply, sm 5400 4316 32400 25900 t (by decide),
    Function.iterate_succ_apply, sd 32400 25900 6480 5180 t (by decide),
    Function.iterate_succ_apply, sd 6480 5180 1296 1036 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2511 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2511) < 3125 * t + 2511 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2511 18750 15070 t (by decide),
    Function.iterate_succ_apply, sd 18750 15070 3750 3014 t (by decide),
    Function.iterate_succ_apply, sm 3750 3014 22500 18085 t (by decide),
    Function.iterate_succ_apply, sd 22500 18085 4500 3617 t (by decide),
    Function.iterate_succ_apply, sm 4500 3617 27000 21705 t (by decide),
    Function.iterate_succ_apply, sd 27000 21705 5400 4341 t (by decide),
    Function.iterate_succ_apply, sm 5400 4341 32400 26050 t (by decide),
    Function.iterate_succ_apply, sd 32400 26050 6480 5210 t (by decide),
    Function.iterate_succ_apply, sd 6480 5210 1296 1042 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2571 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2571) < 3125 * t + 2571 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2571 18750 15430 t (by decide),
    Function.iterate_succ_apply, sd 18750 15430 3750 3086 t (by decide),
    Function.iterate_succ_apply, sm 3750 3086 22500 18520 t (by decide),
    Function.iterate_succ_apply, sd 22500 18520 4500 3704 t (by decide),
    Function.iterate_succ_apply, sm 4500 3704 27000 22225 t (by decide),
    Function.iterate_succ_apply, sd 27000 22225 5400 4445 t (by decide),
    Function.iterate_succ_apply, sd 5400 4445 1080 889 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2576 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2576) < 3125 * t + 2576 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2576 18750 15460 t (by decide),
    Function.iterate_succ_apply, sd 18750 15460 3750 3092 t (by decide),
    Function.iterate_succ_apply, sm 3750 3092 22500 18555 t (by decide),
    Function.iterate_succ_apply, sd 22500 18555 4500 3711 t (by decide),
    Function.iterate_succ_apply, sm 4500 3711 27000 22270 t (by decide),
    Function.iterate_succ_apply, sd 27000 22270 5400 4454 t (by decide),
    Function.iterate_succ_apply, sm 5400 4454 32400 26725 t (by decide),
    Function.iterate_succ_apply, sd 32400 26725 6480 5345 t (by decide),
    Function.iterate_succ_apply, sd 6480 5345 1296 1069 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2581 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2581) < 3125 * t + 2581 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2581 18750 15490 t (by decide),
    Function.iterate_succ_apply, sd 18750 15490 3750 3098 t (by decide),
    Function.iterate_succ_apply, sm 3750 3098 22500 18590 t (by decide),
    Function.iterate_succ_apply, sd 22500 18590 4500 3718 t (by decide),
    Function.iterate_succ_apply, sm 4500 3718 27000 22310 t (by decide),
    Function.iterate_succ_apply, sd 27000 22310 5400 4462 t (by decide),
    Function.iterate_succ_apply, sm 5400 4462 32400 26775 t (by decide),
    Function.iterate_succ_apply, sd 32400 26775 6480 5355 t (by decide),
    Function.iterate_succ_apply, sd 6480 5355 1296 1071 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2606 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2606) < 3125 * t + 2606 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2606 18750 15640 t (by decide),
    Function.iterate_succ_apply, sd 18750 15640 3750 3128 t (by decide),
    Function.iterate_succ_apply, sm 3750 3128 22500 18770 t (by decide),
    Function.iterate_succ_apply, sd 22500 18770 4500 3754 t (by decide),
    Function.iterate_succ_apply, sm 4500 3754 27000 22525 t (by decide),
    Function.iterate_succ_apply, sd 27000 22525 5400 4505 t (by decide),
    Function.iterate_succ_apply, sd 5400 4505 1080 901 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2626 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2626) < 3125 * t + 2626 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2626 18750 15760 t (by decide),
    Function.iterate_succ_apply, sd 18750 15760 3750 3152 t (by decide),
    Function.iterate_succ_apply, sm 3750 3152 22500 18915 t (by decide),
    Function.iterate_succ_apply, sd 22500 18915 4500 3783 t (by decide),
    Function.iterate_succ_apply, sm 4500 3783 27000 22700 t (by decide),
    Function.iterate_succ_apply, sd 27000 22700 5400 4540 t (by decide),
    Function.iterate_succ_apply, sd 5400 4540 1080 908 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2646 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2646) < 3125 * t + 2646 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2646 18750 15880 t (by decide),
    Function.iterate_succ_apply, sd 18750 15880 3750 3176 t (by decide),
    Function.iterate_succ_apply, sm 3750 3176 22500 19060 t (by decide),
    Function.iterate_succ_apply, sd 22500 19060 4500 3812 t (by decide),
    Function.iterate_succ_apply, sm 4500 3812 27000 22875 t (by decide),
    Function.iterate_succ_apply, sd 27000 22875 5400 4575 t (by decide),
    Function.iterate_succ_apply, sd 5400 4575 1080 915 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2651 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2651) < 3125 * t + 2651 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2651 18750 15910 t (by decide),
    Function.iterate_succ_apply, sd 18750 15910 3750 3182 t (by decide),
    Function.iterate_succ_apply, sm 3750 3182 22500 19095 t (by decide),
    Function.iterate_succ_apply, sd 22500 19095 4500 3819 t (by decide),
    Function.iterate_succ_apply, sm 4500 3819 27000 22915 t (by decide),
    Function.iterate_succ_apply, sd 27000 22915 5400 4583 t (by decide),
    Function.iterate_succ_apply, sm 5400 4583 32400 27500 t (by decide),
    Function.iterate_succ_apply, sd 32400 27500 6480 5500 t (by decide),
    Function.iterate_succ_apply, sd 6480 5500 1296 1100 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2661 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2661) < 3125 * t + 2661 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2661 18750 15970 t (by decide),
    Function.iterate_succ_apply, sd 18750 15970 3750 3194 t (by decide),
    Function.iterate_succ_apply, sm 3750 3194 22500 19165 t (by decide),
    Function.iterate_succ_apply, sd 22500 19165 4500 3833 t (by decide),
    Function.iterate_succ_apply, sm 4500 3833 27000 23000 t (by decide),
    Function.iterate_succ_apply, sd 27000 23000 5400 4600 t (by decide),
    Function.iterate_succ_apply, sd 5400 4600 1080 920 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2681 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2681) < 3125 * t + 2681 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2681 18750 16090 t (by decide),
    Function.iterate_succ_apply, sd 18750 16090 3750 3218 t (by decide),
    Function.iterate_succ_apply, sm 3750 3218 22500 19310 t (by decide),
    Function.iterate_succ_apply, sd 22500 19310 4500 3862 t (by decide),
    Function.iterate_succ_apply, sm 4500 3862 27000 23175 t (by decide),
    Function.iterate_succ_apply, sd 27000 23175 5400 4635 t (by decide),
    Function.iterate_succ_apply, sd 5400 4635 1080 927 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2701 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2701) < 3125 * t + 2701 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2701 18750 16210 t (by decide),
    Function.iterate_succ_apply, sd 18750 16210 3750 3242 t (by decide),
    Function.iterate_succ_apply, sm 3750 3242 22500 19455 t (by decide),
    Function.iterate_succ_apply, sd 22500 19455 4500 3891 t (by decide),
    Function.iterate_succ_apply, sm 4500 3891 27000 23350 t (by decide),
    Function.iterate_succ_apply, sd 27000 23350 5400 4670 t (by decide),
    Function.iterate_succ_apply, sd 5400 4670 1080 934 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2736 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2736) < 3125 * t + 2736 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2736 18750 16420 t (by decide),
    Function.iterate_succ_apply, sd 18750 16420 3750 3284 t (by decide),
    Function.iterate_succ_apply, sm 3750 3284 22500 19705 t (by decide),
    Function.iterate_succ_apply, sd 22500 19705 4500 3941 t (by decide),
    Function.iterate_succ_apply, sm 4500 3941 27000 23650 t (by decide),
    Function.iterate_succ_apply, sd 27000 23650 5400 4730 t (by decide),
    Function.iterate_succ_apply, sd 5400 4730 1080 946 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2771 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2771) < 3125 * t + 2771 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2771 18750 16630 t (by decide),
    Function.iterate_succ_apply, sd 18750 16630 3750 3326 t (by decide),
    Function.iterate_succ_apply, sm 3750 3326 22500 19960 t (by decide),
    Function.iterate_succ_apply, sd 22500 19960 4500 3992 t (by decide),
    Function.iterate_succ_apply, sm 4500 3992 27000 23955 t (by decide),
    Function.iterate_succ_apply, sd 27000 23955 5400 4791 t (by decide),
    Function.iterate_succ_apply, sm 5400 4791 32400 28750 t (by decide),
    Function.iterate_succ_apply, sd 32400 28750 6480 5750 t (by decide),
    Function.iterate_succ_apply, sd 6480 5750 1296 1150 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2781 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2781) < 3125 * t + 2781 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2781 18750 16690 t (by decide),
    Function.iterate_succ_apply, sd 18750 16690 3750 3338 t (by decide),
    Function.iterate_succ_apply, sm 3750 3338 22500 20030 t (by decide),
    Function.iterate_succ_apply, sd 22500 20030 4500 4006 t (by decide),
    Function.iterate_succ_apply, sm 4500 4006 27000 24040 t (by decide),
    Function.iterate_succ_apply, sd 27000 24040 5400 4808 t (by decide),
    Function.iterate_succ_apply, sm 5400 4808 32400 28850 t (by decide),
    Function.iterate_succ_apply, sd 32400 28850 6480 5770 t (by decide),
    Function.iterate_succ_apply, sd 6480 5770 1296 1154 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2786 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2786) < 3125 * t + 2786 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2786 18750 16720 t (by decide),
    Function.iterate_succ_apply, sd 18750 16720 3750 3344 t (by decide),
    Function.iterate_succ_apply, sm 3750 3344 22500 20065 t (by decide),
    Function.iterate_succ_apply, sd 22500 20065 4500 4013 t (by decide),
    Function.iterate_succ_apply, sm 4500 4013 27000 24080 t (by decide),
    Function.iterate_succ_apply, sd 27000 24080 5400 4816 t (by decide),
    Function.iterate_succ_apply, sm 5400 4816 32400 28900 t (by decide),
    Function.iterate_succ_apply, sd 32400 28900 6480 5780 t (by decide),
    Function.iterate_succ_apply, sd 6480 5780 1296 1156 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2851 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2851) < 3125 * t + 2851 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2851 18750 17110 t (by decide),
    Function.iterate_succ_apply, sd 18750 17110 3750 3422 t (by decide),
    Function.iterate_succ_apply, sm 3750 3422 22500 20535 t (by decide),
    Function.iterate_succ_apply, sd 22500 20535 4500 4107 t (by decide),
    Function.iterate_succ_apply, sm 4500 4107 27000 24645 t (by decide),
    Function.iterate_succ_apply, sd 27000 24645 5400 4929 t (by decide),
    Function.iterate_succ_apply, sm 5400 4929 32400 29575 t (by decide),
    Function.iterate_succ_apply, sd 32400 29575 6480 5915 t (by decide),
    Function.iterate_succ_apply, sd 6480 5915 1296 1183 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2856 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2856) < 3125 * t + 2856 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2856 18750 17140 t (by decide),
    Function.iterate_succ_apply, sd 18750 17140 3750 3428 t (by decide),
    Function.iterate_succ_apply, sm 3750 3428 22500 20570 t (by decide),
    Function.iterate_succ_apply, sd 22500 20570 4500 4114 t (by decide),
    Function.iterate_succ_apply, sm 4500 4114 27000 24685 t (by decide),
    Function.iterate_succ_apply, sd 27000 24685 5400 4937 t (by decide),
    Function.iterate_succ_apply, sm 5400 4937 32400 29625 t (by decide),
    Function.iterate_succ_apply, sd 32400 29625 6480 5925 t (by decide),
    Function.iterate_succ_apply, sd 6480 5925 1296 1185 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2901 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2901) < 3125 * t + 2901 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2901 18750 17410 t (by decide),
    Function.iterate_succ_apply, sd 18750 17410 3750 3482 t (by decide),
    Function.iterate_succ_apply, sm 3750 3482 22500 20895 t (by decide),
    Function.iterate_succ_apply, sd 22500 20895 4500 4179 t (by decide),
    Function.iterate_succ_apply, sm 4500 4179 27000 25075 t (by decide),
    Function.iterate_succ_apply, sd 27000 25075 5400 5015 t (by decide),
    Function.iterate_succ_apply, sd 5400 5015 1080 1003 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2921 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2921) < 3125 * t + 2921 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2921 18750 17530 t (by decide),
    Function.iterate_succ_apply, sd 18750 17530 3750 3506 t (by decide),
    Function.iterate_succ_apply, sm 3750 3506 22500 21040 t (by decide),
    Function.iterate_succ_apply, sd 22500 21040 4500 4208 t (by decide),
    Function.iterate_succ_apply, sm 4500 4208 27000 25250 t (by decide),
    Function.iterate_succ_apply, sd 27000 25250 5400 5050 t (by decide),
    Function.iterate_succ_apply, sd 5400 5050 1080 1010 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2936 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2936) < 3125 * t + 2936 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2936 18750 17620 t (by decide),
    Function.iterate_succ_apply, sd 18750 17620 3750 3524 t (by decide),
    Function.iterate_succ_apply, sm 3750 3524 22500 21145 t (by decide),
    Function.iterate_succ_apply, sd 22500 21145 4500 4229 t (by decide),
    Function.iterate_succ_apply, sm 4500 4229 27000 25375 t (by decide),
    Function.iterate_succ_apply, sd 27000 25375 5400 5075 t (by decide),
    Function.iterate_succ_apply, sd 5400 5075 1080 1015 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2956 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2956) < 3125 * t + 2956 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2956 18750 17740 t (by decide),
    Function.iterate_succ_apply, sd 18750 17740 3750 3548 t (by decide),
    Function.iterate_succ_apply, sm 3750 3548 22500 21290 t (by decide),
    Function.iterate_succ_apply, sd 22500 21290 4500 4258 t (by decide),
    Function.iterate_succ_apply, sm 4500 4258 27000 25550 t (by decide),
    Function.iterate_succ_apply, sd 27000 25550 5400 5110 t (by decide),
    Function.iterate_succ_apply, sd 5400 5110 1080 1022 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2976 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2976) < 3125 * t + 2976 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2976 18750 17860 t (by decide),
    Function.iterate_succ_apply, sd 18750 17860 3750 3572 t (by decide),
    Function.iterate_succ_apply, sm 3750 3572 22500 21435 t (by decide),
    Function.iterate_succ_apply, sd 22500 21435 4500 4287 t (by decide),
    Function.iterate_succ_apply, sm 4500 4287 27000 25725 t (by decide),
    Function.iterate_succ_apply, sd 27000 25725 5400 5145 t (by decide),
    Function.iterate_succ_apply, sd 5400 5145 1080 1029 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2986 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2986) < 3125 * t + 2986 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2986 18750 17920 t (by decide),
    Function.iterate_succ_apply, sd 18750 17920 3750 3584 t (by decide),
    Function.iterate_succ_apply, sm 3750 3584 22500 21505 t (by decide),
    Function.iterate_succ_apply, sd 22500 21505 4500 4301 t (by decide),
    Function.iterate_succ_apply, sm 4500 4301 27000 25810 t (by decide),
    Function.iterate_succ_apply, sd 27000 25810 5400 5162 t (by decide),
    Function.iterate_succ_apply, sm 5400 5162 32400 30975 t (by decide),
    Function.iterate_succ_apply, sd 32400 30975 6480 6195 t (by decide),
    Function.iterate_succ_apply, sd 6480 6195 1296 1239 t (by decide), Function.iterate_zero_apply]
  omega

lemma d2996 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 2996) < 3125 * t + 2996 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 2996 18750 17980 t (by decide),
    Function.iterate_succ_apply, sd 18750 17980 3750 3596 t (by decide),
    Function.iterate_succ_apply, sm 3750 3596 22500 21580 t (by decide),
    Function.iterate_succ_apply, sd 22500 21580 4500 4316 t (by decide),
    Function.iterate_succ_apply, sm 4500 4316 27000 25900 t (by decide),
    Function.iterate_succ_apply, sd 27000 25900 5400 5180 t (by decide),
    Function.iterate_succ_apply, sd 5400 5180 1080 1036 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3011 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 3011) < 3125 * t + 3011 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 3011 18750 18070 t (by decide),
    Function.iterate_succ_apply, sd 18750 18070 3750 3614 t (by decide),
    Function.iterate_succ_apply, sm 3750 3614 22500 21685 t (by decide),
    Function.iterate_succ_apply, sd 22500 21685 4500 4337 t (by decide),
    Function.iterate_succ_apply, sm 4500 4337 27000 26025 t (by decide),
    Function.iterate_succ_apply, sd 27000 26025 5400 5205 t (by decide),
    Function.iterate_succ_apply, sd 5400 5205 1080 1041 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3031 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 3031) < 3125 * t + 3031 := by
  refine ⟨7, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 3031 18750 18190 t (by decide),
    Function.iterate_succ_apply, sd 18750 18190 3750 3638 t (by decide),
    Function.iterate_succ_apply, sm 3750 3638 22500 21830 t (by decide),
    Function.iterate_succ_apply, sd 22500 21830 4500 4366 t (by decide),
    Function.iterate_succ_apply, sm 4500 4366 27000 26200 t (by decide),
    Function.iterate_succ_apply, sd 27000 26200 5400 5240 t (by decide),
    Function.iterate_succ_apply, sd 5400 5240 1080 1048 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3046 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 3046) < 3125 * t + 3046 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 3046 18750 18280 t (by decide),
    Function.iterate_succ_apply, sd 18750 18280 3750 3656 t (by decide),
    Function.iterate_succ_apply, sm 3750 3656 22500 21940 t (by decide),
    Function.iterate_succ_apply, sd 22500 21940 4500 4388 t (by decide),
    Function.iterate_succ_apply, sm 4500 4388 27000 26330 t (by decide),
    Function.iterate_succ_apply, sd 27000 26330 5400 5266 t (by decide),
    Function.iterate_succ_apply, sm 5400 5266 32400 31600 t (by decide),
    Function.iterate_succ_apply, sd 32400 31600 6480 6320 t (by decide),
    Function.iterate_succ_apply, sd 6480 6320 1296 1264 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3056 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 3056) < 3125 * t + 3056 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 3056 18750 18340 t (by decide),
    Function.iterate_succ_apply, sd 18750 18340 3750 3668 t (by decide),
    Function.iterate_succ_apply, sm 3750 3668 22500 22010 t (by decide),
    Function.iterate_succ_apply, sd 22500 22010 4500 4402 t (by decide),
    Function.iterate_succ_apply, sm 4500 4402 27000 26415 t (by decide),
    Function.iterate_succ_apply, sd 27000 26415 5400 5283 t (by decide),
    Function.iterate_succ_apply, sm 5400 5283 32400 31700 t (by decide),
    Function.iterate_succ_apply, sd 32400 31700 6480 6340 t (by decide),
    Function.iterate_succ_apply, sd 6480 6340 1296 1268 t (by decide), Function.iterate_zero_apply]
  omega

lemma d3061 (t : ℕ) : ∃ k : ℕ, (f^[k]) (3125 * t + 3061) < 3125 * t + 3061 := by
  refine ⟨9, ?_⟩
  rw [
    Function.iterate_succ_apply, sm 3125 3061 18750 18370 t (by decide),
    Function.iterate_succ_apply, sd 18750 18370 3750 3674 t (by decide),
    Function.iterate_succ_apply, sm 3750 3674 22500 22045 t (by decide),
    Function.iterate_succ_apply, sd 22500 22045 4500 4409 t (by decide),
    Function.iterate_succ_apply, sm 4500 4409 27000 26455 t (by decide),
    Function.iterate_succ_apply, sd 27000 26455 5400 5291 t (by decide),
    Function.iterate_succ_apply, sm 5400 5291 32400 31750 t (by decide),
    Function.iterate_succ_apply, sd 32400 31750 6480 6350 t (by decide),
    Function.iterate_succ_apply, sd 6480 6350 1296 1270 t (by decide), Function.iterate_zero_apply]
  omega

end OMA.A330073H1

theorem OMA.solution : OMA.R_oeis_a330073_R1_H1_R1.H1 := by
  intro y _ _ hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [show y = 3125 * (y / 3125) + 71 by omega]; exact OMA.A330073H1.d71 _
  · rw [show y = 3125 * (y / 3125) + 106 by omega]; exact OMA.A330073H1.d106 _
  · rw [show y = 3125 * (y / 3125) + 121 by omega]; exact OMA.A330073H1.d121 _
  · rw [show y = 3125 * (y / 3125) + 126 by omega]; exact OMA.A330073H1.d126 _
  · rw [show y = 3125 * (y / 3125) + 136 by omega]; exact OMA.A330073H1.d136 _
  · rw [show y = 3125 * (y / 3125) + 146 by omega]; exact OMA.A330073H1.d146 _
  · rw [show y = 3125 * (y / 3125) + 161 by omega]; exact OMA.A330073H1.d161 _
  · rw [show y = 3125 * (y / 3125) + 181 by omega]; exact OMA.A330073H1.d181 _
  · rw [show y = 3125 * (y / 3125) + 196 by omega]; exact OMA.A330073H1.d196 _
  · rw [show y = 3125 * (y / 3125) + 201 by omega]; exact OMA.A330073H1.d201 _
  · rw [show y = 3125 * (y / 3125) + 206 by omega]; exact OMA.A330073H1.d206 _
  · rw [show y = 3125 * (y / 3125) + 236 by omega]; exact OMA.A330073H1.d236 _
  · rw [show y = 3125 * (y / 3125) + 276 by omega]; exact OMA.A330073H1.d276 _
  · rw [show y = 3125 * (y / 3125) + 326 by omega]; exact OMA.A330073H1.d326 _
  · rw [show y = 3125 * (y / 3125) + 396 by omega]; exact OMA.A330073H1.d396 _
  · rw [show y = 3125 * (y / 3125) + 401 by omega]; exact OMA.A330073H1.d401 _
  · rw [show y = 3125 * (y / 3125) + 406 by omega]; exact OMA.A330073H1.d406 _
  · rw [show y = 3125 * (y / 3125) + 411 by omega]; exact OMA.A330073H1.d411 _
  · rw [show y = 3125 * (y / 3125) + 421 by omega]; exact OMA.A330073H1.d421 _
  · rw [show y = 3125 * (y / 3125) + 436 by omega]; exact OMA.A330073H1.d436 _
  · rw [show y = 3125 * (y / 3125) + 456 by omega]; exact OMA.A330073H1.d456 _
  · rw [show y = 3125 * (y / 3125) + 476 by omega]; exact OMA.A330073H1.d476 _
  · rw [show y = 3125 * (y / 3125) + 481 by omega]; exact OMA.A330073H1.d481 _
  · rw [show y = 3125 * (y / 3125) + 496 by omega]; exact OMA.A330073H1.d496 _
  · rw [show y = 3125 * (y / 3125) + 511 by omega]; exact OMA.A330073H1.d511 _
  · rw [show y = 3125 * (y / 3125) + 531 by omega]; exact OMA.A330073H1.d531 _
  · rw [show y = 3125 * (y / 3125) + 601 by omega]; exact OMA.A330073H1.d601 _
  · rw [show y = 3125 * (y / 3125) + 611 by omega]; exact OMA.A330073H1.d611 _
  · rw [show y = 3125 * (y / 3125) + 671 by omega]; exact OMA.A330073H1.d671 _
  · rw [show y = 3125 * (y / 3125) + 681 by omega]; exact OMA.A330073H1.d681 _
  · rw [show y = 3125 * (y / 3125) + 686 by omega]; exact OMA.A330073H1.d686 _
  · rw [show y = 3125 * (y / 3125) + 696 by omega]; exact OMA.A330073H1.d696 _
  · rw [show y = 3125 * (y / 3125) + 731 by omega]; exact OMA.A330073H1.d731 _
  · rw [show y = 3125 * (y / 3125) + 751 by omega]; exact OMA.A330073H1.d751 _
  · rw [show y = 3125 * (y / 3125) + 771 by omega]; exact OMA.A330073H1.d771 _
  · rw [show y = 3125 * (y / 3125) + 786 by omega]; exact OMA.A330073H1.d786 _
  · rw [show y = 3125 * (y / 3125) + 806 by omega]; exact OMA.A330073H1.d806 _
  · rw [show y = 3125 * (y / 3125) + 826 by omega]; exact OMA.A330073H1.d826 _
  · rw [show y = 3125 * (y / 3125) + 861 by omega]; exact OMA.A330073H1.d861 _
  · rw [show y = 3125 * (y / 3125) + 871 by omega]; exact OMA.A330073H1.d871 _
  · rw [show y = 3125 * (y / 3125) + 876 by omega]; exact OMA.A330073H1.d876 _
  · rw [show y = 3125 * (y / 3125) + 886 by omega]; exact OMA.A330073H1.d886 _
  · rw [show y = 3125 * (y / 3125) + 946 by omega]; exact OMA.A330073H1.d946 _
  · rw [show y = 3125 * (y / 3125) + 956 by omega]; exact OMA.A330073H1.d956 _
  · rw [show y = 3125 * (y / 3125) + 1026 by omega]; exact OMA.A330073H1.d1026 _
  · rw [show y = 3125 * (y / 3125) + 1046 by omega]; exact OMA.A330073H1.d1046 _
  · rw [show y = 3125 * (y / 3125) + 1061 by omega]; exact OMA.A330073H1.d1061 _
  · rw [show y = 3125 * (y / 3125) + 1076 by omega]; exact OMA.A330073H1.d1076 _
  · rw [show y = 3125 * (y / 3125) + 1081 by omega]; exact OMA.A330073H1.d1081 _
  · rw [show y = 3125 * (y / 3125) + 1101 by omega]; exact OMA.A330073H1.d1101 _
  · rw [show y = 3125 * (y / 3125) + 1121 by omega]; exact OMA.A330073H1.d1121 _
  · rw [show y = 3125 * (y / 3125) + 1136 by omega]; exact OMA.A330073H1.d1136 _
  · rw [show y = 3125 * (y / 3125) + 1146 by omega]; exact OMA.A330073H1.d1146 _
  · rw [show y = 3125 * (y / 3125) + 1151 by omega]; exact OMA.A330073H1.d1151 _
  · rw [show y = 3125 * (y / 3125) + 1156 by omega]; exact OMA.A330073H1.d1156 _
  · rw [show y = 3125 * (y / 3125) + 1161 by omega]; exact OMA.A330073H1.d1161 _
  · rw [show y = 3125 * (y / 3125) + 1231 by omega]; exact OMA.A330073H1.d1231 _
  · rw [show y = 3125 * (y / 3125) + 1281 by omega]; exact OMA.A330073H1.d1281 _
  · rw [show y = 3125 * (y / 3125) + 1321 by omega]; exact OMA.A330073H1.d1321 _
  · rw [show y = 3125 * (y / 3125) + 1351 by omega]; exact OMA.A330073H1.d1351 _
  · rw [show y = 3125 * (y / 3125) + 1356 by omega]; exact OMA.A330073H1.d1356 _
  · rw [show y = 3125 * (y / 3125) + 1361 by omega]; exact OMA.A330073H1.d1361 _
  · rw [show y = 3125 * (y / 3125) + 1376 by omega]; exact OMA.A330073H1.d1376 _
  · rw [show y = 3125 * (y / 3125) + 1396 by omega]; exact OMA.A330073H1.d1396 _
  · rw [show y = 3125 * (y / 3125) + 1411 by omega]; exact OMA.A330073H1.d1411 _
  · rw [show y = 3125 * (y / 3125) + 1421 by omega]; exact OMA.A330073H1.d1421 _
  · rw [show y = 3125 * (y / 3125) + 1431 by omega]; exact OMA.A330073H1.d1431 _
  · rw [show y = 3125 * (y / 3125) + 1436 by omega]; exact OMA.A330073H1.d1436 _
  · rw [show y = 3125 * (y / 3125) + 1451 by omega]; exact OMA.A330073H1.d1451 _
  · rw [show y = 3125 * (y / 3125) + 1486 by omega]; exact OMA.A330073H1.d1486 _
  · rw [show y = 3125 * (y / 3125) + 1556 by omega]; exact OMA.A330073H1.d1556 _
  · rw [show y = 3125 * (y / 3125) + 1621 by omega]; exact OMA.A330073H1.d1621 _
  · rw [show y = 3125 * (y / 3125) + 1626 by omega]; exact OMA.A330073H1.d1626 _
  · rw [show y = 3125 * (y / 3125) + 1636 by omega]; exact OMA.A330073H1.d1636 _
  · rw [show y = 3125 * (y / 3125) + 1651 by omega]; exact OMA.A330073H1.d1651 _
  · rw [show y = 3125 * (y / 3125) + 1671 by omega]; exact OMA.A330073H1.d1671 _
  · rw [show y = 3125 * (y / 3125) + 1686 by omega]; exact OMA.A330073H1.d1686 _
  · rw [show y = 3125 * (y / 3125) + 1696 by omega]; exact OMA.A330073H1.d1696 _
  · rw [show y = 3125 * (y / 3125) + 1706 by omega]; exact OMA.A330073H1.d1706 _
  · rw [show y = 3125 * (y / 3125) + 1726 by omega]; exact OMA.A330073H1.d1726 _
  · rw [show y = 3125 * (y / 3125) + 1746 by omega]; exact OMA.A330073H1.d1746 _
  · rw [show y = 3125 * (y / 3125) + 1761 by omega]; exact OMA.A330073H1.d1761 _
  · rw [show y = 3125 * (y / 3125) + 1781 by omega]; exact OMA.A330073H1.d1781 _
  · rw [show y = 3125 * (y / 3125) + 1826 by omega]; exact OMA.A330073H1.d1826 _
  · rw [show y = 3125 * (y / 3125) + 1831 by omega]; exact OMA.A330073H1.d1831 _
  · rw [show y = 3125 * (y / 3125) + 1896 by omega]; exact OMA.A330073H1.d1896 _
  · rw [show y = 3125 * (y / 3125) + 1901 by omega]; exact OMA.A330073H1.d1901 _
  · rw [show y = 3125 * (y / 3125) + 1911 by omega]; exact OMA.A330073H1.d1911 _
  · rw [show y = 3125 * (y / 3125) + 1946 by omega]; exact OMA.A330073H1.d1946 _
  · rw [show y = 3125 * (y / 3125) + 1981 by omega]; exact OMA.A330073H1.d1981 _
  · rw [show y = 3125 * (y / 3125) + 2001 by omega]; exact OMA.A330073H1.d2001 _
  · rw [show y = 3125 * (y / 3125) + 2021 by omega]; exact OMA.A330073H1.d2021 _
  · rw [show y = 3125 * (y / 3125) + 2031 by omega]; exact OMA.A330073H1.d2031 _
  · rw [show y = 3125 * (y / 3125) + 2036 by omega]; exact OMA.A330073H1.d2036 _
  · rw [show y = 3125 * (y / 3125) + 2056 by omega]; exact OMA.A330073H1.d2056 _
  · rw [show y = 3125 * (y / 3125) + 2076 by omega]; exact OMA.A330073H1.d2076 _
  · rw [show y = 3125 * (y / 3125) + 2101 by omega]; exact OMA.A330073H1.d2101 _
  · rw [show y = 3125 * (y / 3125) + 2106 by omega]; exact OMA.A330073H1.d2106 _
  · rw [show y = 3125 * (y / 3125) + 2111 by omega]; exact OMA.A330073H1.d2111 _
  · rw [show y = 3125 * (y / 3125) + 2171 by omega]; exact OMA.A330073H1.d2171 _
  · rw [show y = 3125 * (y / 3125) + 2186 by omega]; exact OMA.A330073H1.d2186 _
  · rw [show y = 3125 * (y / 3125) + 2236 by omega]; exact OMA.A330073H1.d2236 _
  · rw [show y = 3125 * (y / 3125) + 2276 by omega]; exact OMA.A330073H1.d2276 _
  · rw [show y = 3125 * (y / 3125) + 2296 by omega]; exact OMA.A330073H1.d2296 _
  · rw [show y = 3125 * (y / 3125) + 2306 by omega]; exact OMA.A330073H1.d2306 _
  · rw [show y = 3125 * (y / 3125) + 2311 by omega]; exact OMA.A330073H1.d2311 _
  · rw [show y = 3125 * (y / 3125) + 2331 by omega]; exact OMA.A330073H1.d2331 _
  · rw [show y = 3125 * (y / 3125) + 2351 by omega]; exact OMA.A330073H1.d2351 _
  · rw [show y = 3125 * (y / 3125) + 2371 by omega]; exact OMA.A330073H1.d2371 _
  · rw [show y = 3125 * (y / 3125) + 2376 by omega]; exact OMA.A330073H1.d2376 _
  · rw [show y = 3125 * (y / 3125) + 2386 by omega]; exact OMA.A330073H1.d2386 _
  · rw [show y = 3125 * (y / 3125) + 2406 by omega]; exact OMA.A330073H1.d2406 _
  · rw [show y = 3125 * (y / 3125) + 2446 by omega]; exact OMA.A330073H1.d2446 _
  · rw [show y = 3125 * (y / 3125) + 2496 by omega]; exact OMA.A330073H1.d2496 _
  · rw [show y = 3125 * (y / 3125) + 2511 by omega]; exact OMA.A330073H1.d2511 _
  · rw [show y = 3125 * (y / 3125) + 2571 by omega]; exact OMA.A330073H1.d2571 _
  · rw [show y = 3125 * (y / 3125) + 2576 by omega]; exact OMA.A330073H1.d2576 _
  · rw [show y = 3125 * (y / 3125) + 2581 by omega]; exact OMA.A330073H1.d2581 _
  · rw [show y = 3125 * (y / 3125) + 2606 by omega]; exact OMA.A330073H1.d2606 _
  · rw [show y = 3125 * (y / 3125) + 2626 by omega]; exact OMA.A330073H1.d2626 _
  · rw [show y = 3125 * (y / 3125) + 2646 by omega]; exact OMA.A330073H1.d2646 _
  · rw [show y = 3125 * (y / 3125) + 2651 by omega]; exact OMA.A330073H1.d2651 _
  · rw [show y = 3125 * (y / 3125) + 2661 by omega]; exact OMA.A330073H1.d2661 _
  · rw [show y = 3125 * (y / 3125) + 2681 by omega]; exact OMA.A330073H1.d2681 _
  · rw [show y = 3125 * (y / 3125) + 2701 by omega]; exact OMA.A330073H1.d2701 _
  · rw [show y = 3125 * (y / 3125) + 2736 by omega]; exact OMA.A330073H1.d2736 _
  · rw [show y = 3125 * (y / 3125) + 2771 by omega]; exact OMA.A330073H1.d2771 _
  · rw [show y = 3125 * (y / 3125) + 2781 by omega]; exact OMA.A330073H1.d2781 _
  · rw [show y = 3125 * (y / 3125) + 2786 by omega]; exact OMA.A330073H1.d2786 _
  · rw [show y = 3125 * (y / 3125) + 2851 by omega]; exact OMA.A330073H1.d2851 _
  · rw [show y = 3125 * (y / 3125) + 2856 by omega]; exact OMA.A330073H1.d2856 _
  · rw [show y = 3125 * (y / 3125) + 2901 by omega]; exact OMA.A330073H1.d2901 _
  · rw [show y = 3125 * (y / 3125) + 2921 by omega]; exact OMA.A330073H1.d2921 _
  · rw [show y = 3125 * (y / 3125) + 2936 by omega]; exact OMA.A330073H1.d2936 _
  · rw [show y = 3125 * (y / 3125) + 2956 by omega]; exact OMA.A330073H1.d2956 _
  · rw [show y = 3125 * (y / 3125) + 2976 by omega]; exact OMA.A330073H1.d2976 _
  · rw [show y = 3125 * (y / 3125) + 2986 by omega]; exact OMA.A330073H1.d2986 _
  · rw [show y = 3125 * (y / 3125) + 2996 by omega]; exact OMA.A330073H1.d2996 _
  · rw [show y = 3125 * (y / 3125) + 3011 by omega]; exact OMA.A330073H1.d3011 _
  · rw [show y = 3125 * (y / 3125) + 3031 by omega]; exact OMA.A330073H1.d3031 _
  · rw [show y = 3125 * (y / 3125) + 3046 by omega]; exact OMA.A330073H1.d3046 _
  · rw [show y = 3125 * (y / 3125) + 3056 by omega]; exact OMA.A330073H1.d3056 _
  · rw [show y = 3125 * (y / 3125) + 3061 by omega]; exact OMA.A330073H1.d3061 _
