import OMAReductions.R_oeis_a356295_R1_H2_R1
import Mathlib

/-
  Every n with 78526384 < n ≤ 78526534 is a cube plus a prime.
  The leftover is every n > 78526534.
-/

namespace OMA.R_oeis_a356295_R1_H2_R1_H2_R1

private theorem exists_78526385 : (∃ j : ℕ, 78526385 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526385 = j ^ 3 + p :=
  Or.inr ⟨424, 2301361, by norm_num, by norm_num⟩
private theorem exists_78526386 : (∃ j : ℕ, 78526386 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526386 = j ^ 3 + p :=
  Or.inr ⟨427, 671903, by norm_num, by norm_num⟩
private theorem exists_78526387 : (∃ j : ℕ, 78526387 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526387 = j ^ 3 + p :=
  Or.inr ⟨416, 6535091, by norm_num, by norm_num⟩
private theorem exists_78526388 : (∃ j : ℕ, 78526388 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526388 = j ^ 3 + p :=
  Or.inr ⟨421, 3907927, by norm_num, by norm_num⟩
private theorem exists_78526389 : (∃ j : ℕ, 78526389 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526389 = j ^ 3 + p :=
  Or.inr ⟨428, 123637, by norm_num, by norm_num⟩
private theorem exists_78526390 : (∃ j : ℕ, 78526390 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526390 = j ^ 3 + p :=
  Or.inr ⟨417, 6014677, by norm_num, by norm_num⟩
private theorem exists_78526391 : (∃ j : ℕ, 78526391 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526391 = j ^ 3 + p :=
  Or.inr ⟨420, 4438391, by norm_num, by norm_num⟩
private theorem exists_78526392 : (∃ j : ℕ, 78526392 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526392 = j ^ 3 + p :=
  Or.inr ⟨425, 1760767, by norm_num, by norm_num⟩
private theorem exists_78526393 : (∃ j : ℕ, 78526393 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526393 = j ^ 3 + p :=
  Or.inr ⟨426, 1217617, by norm_num, by norm_num⟩
private theorem exists_78526394 : (∃ j : ℕ, 78526394 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526394 = j ^ 3 + p :=
  Or.inr ⟨427, 671911, by norm_num, by norm_num⟩
private theorem exists_78526395 : (∃ j : ℕ, 78526395 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526395 = j ^ 3 + p :=
  Or.inr ⟨418, 5491763, by norm_num, by norm_num⟩
private theorem exists_78526396 : (∃ j : ℕ, 78526396 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526396 = j ^ 3 + p :=
  Or.inr ⟨423, 2839429, by norm_num, by norm_num⟩
private theorem exists_78526397 : (∃ j : ℕ, 78526397 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526397 = j ^ 3 + p :=
  Or.inr ⟨420, 4438397, by norm_num, by norm_num⟩
private theorem exists_78526398 : (∃ j : ℕ, 78526398 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526398 = j ^ 3 + p :=
  Or.inr ⟨401, 14045197, by norm_num, by norm_num⟩
private theorem exists_78526399 : (∃ j : ℕ, 78526399 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526399 = j ^ 3 + p :=
  Or.inr ⟨402, 13561591, by norm_num, by norm_num⟩
private theorem exists_78526400 : (∃ j : ℕ, 78526400 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526400 = j ^ 3 + p :=
  Or.inr ⟨427, 671917, by norm_num, by norm_num⟩
private theorem exists_78526401 : (∃ j : ℕ, 78526401 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526401 = j ^ 3 + p :=
  Or.inr ⟨400, 14526401, by norm_num, by norm_num⟩
private theorem exists_78526402 : (∃ j : ℕ, 78526402 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526402 = j ^ 3 + p :=
  Or.inr ⟨425, 1760777, by norm_num, by norm_num⟩
private theorem exists_78526403 : (∃ j : ℕ, 78526403 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526403 = j ^ 3 + p :=
  Or.inr ⟨418, 5491771, by norm_num, by norm_num⟩
private theorem exists_78526404 : (∃ j : ℕ, 78526404 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526404 = j ^ 3 + p :=
  Or.inr ⟨427, 671921, by norm_num, by norm_num⟩
private theorem exists_78526405 : (∃ j : ℕ, 78526405 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526405 = j ^ 3 + p :=
  Or.inr ⟨428, 123653, by norm_num, by norm_num⟩
private theorem exists_78526406 : (∃ j : ℕ, 78526406 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526406 = j ^ 3 + p :=
  Or.inr ⟨415, 7053031, by norm_num, by norm_num⟩
private theorem exists_78526407 : (∃ j : ℕ, 78526407 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526407 = j ^ 3 + p :=
  Or.inr ⟨404, 12587143, by norm_num, by norm_num⟩
private theorem exists_78526408 : (∃ j : ℕ, 78526408 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526408 = j ^ 3 + p :=
  Or.inr ⟨425, 1760783, by norm_num, by norm_num⟩
private theorem exists_78526409 : (∃ j : ℕ, 78526409 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526409 = j ^ 3 + p :=
  Or.inr ⟨418, 5491777, by norm_num, by norm_num⟩
private theorem exists_78526410 : (∃ j : ℕ, 78526410 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526410 = j ^ 3 + p :=
  Or.inr ⟨421, 3907949, by norm_num, by norm_num⟩
private theorem exists_78526411 : (∃ j : ℕ, 78526411 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526411 = j ^ 3 + p :=
  Or.inr ⟨422, 3374963, by norm_num, by norm_num⟩
private theorem exists_78526412 : (∃ j : ℕ, 78526412 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526412 = j ^ 3 + p :=
  Or.inr ⟨421, 3907951, by norm_num, by norm_num⟩
private theorem exists_78526413 : (∃ j : ℕ, 78526413 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526413 = j ^ 3 + p :=
  Or.inr ⟨428, 123661, by norm_num, by norm_num⟩
private theorem exists_78526414 : (∃ j : ℕ, 78526414 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526414 = j ^ 3 + p :=
  Or.inr ⟨381, 23220073, by norm_num, by norm_num⟩
private theorem exists_78526415 : (∃ j : ℕ, 78526415 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526415 = j ^ 3 + p :=
  Or.inr ⟨412, 8591887, by norm_num, by norm_num⟩
private theorem exists_78526416 : (∃ j : ℕ, 78526416 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526416 = j ^ 3 + p :=
  Or.inr ⟨427, 671933, by norm_num, by norm_num⟩
private theorem exists_78526417 : (∃ j : ℕ, 78526417 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526417 = j ^ 3 + p :=
  Or.inr ⟨404, 12587153, by norm_num, by norm_num⟩
private theorem exists_78526418 : (∃ j : ℕ, 78526418 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526418 = j ^ 3 + p :=
  Or.inr ⟨423, 2839451, by norm_num, by norm_num⟩
private theorem exists_78526419 : (∃ j : ℕ, 78526419 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526419 = j ^ 3 + p :=
  Or.inr ⟨428, 123667, by norm_num, by norm_num⟩
private theorem exists_78526420 : (∃ j : ℕ, 78526420 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526420 = j ^ 3 + p :=
  Or.inr ⟨411, 9099889, by norm_num, by norm_num⟩
private theorem exists_78526421 : (∃ j : ℕ, 78526421 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526421 = j ^ 3 + p :=
  Or.inr ⟨334, 41266717, by norm_num, by norm_num⟩
private theorem exists_78526422 : (∃ j : ℕ, 78526422 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526422 = j ^ 3 + p :=
  Or.inr ⟨427, 671939, by norm_num, by norm_num⟩
private theorem exists_78526423 : (∃ j : ℕ, 78526423 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526423 = j ^ 3 + p :=
  Or.inr ⟨426, 1217647, by norm_num, by norm_num⟩
private theorem exists_78526424 : (∃ j : ℕ, 78526424 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526424 = j ^ 3 + p :=
  Or.inr ⟨427, 671941, by norm_num, by norm_num⟩
private theorem exists_78526425 : (∃ j : ℕ, 78526425 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526425 = j ^ 3 + p :=
  Or.inr ⟨424, 2301401, by norm_num, by norm_num⟩
private theorem exists_78526426 : (∃ j : ℕ, 78526426 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526426 = j ^ 3 + p :=
  Or.inr ⟨399, 15005227, by norm_num, by norm_num⟩
private theorem exists_78526427 : (∃ j : ℕ, 78526427 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526427 = j ^ 3 + p :=
  Or.inr ⟨426, 1217651, by norm_num, by norm_num⟩
private theorem exists_78526428 : (∃ j : ℕ, 78526428 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526428 = j ^ 3 + p :=
  Or.inr ⟨409, 10108499, by norm_num, by norm_num⟩
private theorem exists_78526429 : (∃ j : ℕ, 78526429 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526429 = j ^ 3 + p :=
  Or.inr ⟨428, 123677, by norm_num, by norm_num⟩
private theorem exists_78526430 : (∃ j : ℕ, 78526430 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526430 = j ^ 3 + p :=
  Or.inr ⟨427, 671947, by norm_num, by norm_num⟩
private theorem exists_78526431 : (∃ j : ℕ, 78526431 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526431 = j ^ 3 + p :=
  Or.inr ⟨424, 2301407, by norm_num, by norm_num⟩
private theorem exists_78526432 : (∃ j : ℕ, 78526432 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526432 = j ^ 3 + p :=
  Or.inr ⟨419, 4966373, by norm_num, by norm_num⟩
private theorem exists_78526433 : (∃ j : ℕ, 78526433 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526433 = j ^ 3 + p :=
  Or.inr ⟨414, 7568489, by norm_num, by norm_num⟩
private theorem exists_78526434 : (∃ j : ℕ, 78526434 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526434 = j ^ 3 + p :=
  Or.inr ⟨401, 14045233, by norm_num, by norm_num⟩
private theorem exists_78526435 : (∃ j : ℕ, 78526435 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526435 = j ^ 3 + p :=
  Or.inr ⟨318, 46369003, by norm_num, by norm_num⟩
private theorem exists_78526436 : (∃ j : ℕ, 78526436 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526436 = j ^ 3 + p :=
  Or.inr ⟨423, 2839469, by norm_num, by norm_num⟩
private theorem exists_78526437 : (∃ j : ℕ, 78526437 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526437 = j ^ 3 + p :=
  Or.inr ⟨412, 8591909, by norm_num, by norm_num⟩
private theorem exists_78526438 : (∃ j : ℕ, 78526438 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526438 = j ^ 3 + p :=
  Or.inr ⟨425, 1760813, by norm_num, by norm_num⟩
private theorem exists_78526439 : (∃ j : ℕ, 78526439 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526439 = j ^ 3 + p :=
  Or.inr ⟨426, 1217663, by norm_num, by norm_num⟩
private theorem exists_78526440 : (∃ j : ℕ, 78526440 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526440 = j ^ 3 + p :=
  Or.inr ⟨421, 3907979, by norm_num, by norm_num⟩
private theorem exists_78526441 : (∃ j : ℕ, 78526441 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526441 = j ^ 3 + p :=
  Or.inr ⟨414, 7568497, by norm_num, by norm_num⟩
private theorem exists_78526442 : (∃ j : ℕ, 78526442 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526442 = j ^ 3 + p :=
  Or.inr ⟨327, 43560659, by norm_num, by norm_num⟩
private theorem exists_78526443 : (∃ j : ℕ, 78526443 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526443 = j ^ 3 + p :=
  Or.inr ⟨388, 20115371, by norm_num, by norm_num⟩
private theorem exists_78526444 : (∃ j : ℕ, 78526444 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526444 = j ^ 3 + p :=
  Or.inr ⟨401, 14045243, by norm_num, by norm_num⟩
private theorem exists_78526445 : (∃ j : ℕ, 78526445 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526445 = j ^ 3 + p :=
  Or.inr ⟨426, 1217669, by norm_num, by norm_num⟩
private theorem exists_78526446 : (∃ j : ℕ, 78526446 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526446 = j ^ 3 + p :=
  Or.inr ⟨409, 10108517, by norm_num, by norm_num⟩
private theorem exists_78526447 : (∃ j : ℕ, 78526447 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526447 = j ^ 3 + p :=
  Or.inr ⟨414, 7568503, by norm_num, by norm_num⟩
private theorem exists_78526448 : (∃ j : ℕ, 78526448 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526448 = j ^ 3 + p :=
  Or.inr ⟨421, 3907987, by norm_num, by norm_num⟩
private theorem exists_78526449 : (∃ j : ℕ, 78526449 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526449 = j ^ 3 + p :=
  Or.inr ⟨398, 15481657, by norm_num, by norm_num⟩
private theorem exists_78526450 : (∃ j : ℕ, 78526450 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526450 = j ^ 3 + p :=
  Or.inr ⟨423, 2839483, by norm_num, by norm_num⟩
private theorem exists_78526451 : (∃ j : ℕ, 78526451 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526451 = j ^ 3 + p :=
  Or.inr ⟨420, 4438451, by norm_num, by norm_num⟩
private theorem exists_78526452 : (∃ j : ℕ, 78526452 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526452 = j ^ 3 + p :=
  Or.inr ⟨427, 671969, by norm_num, by norm_num⟩
private theorem exists_78526453 : (∃ j : ℕ, 78526453 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526453 = j ^ 3 + p :=
  Or.inr ⟨428, 123701, by norm_num, by norm_num⟩
private theorem exists_78526454 : (∃ j : ℕ, 78526454 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526454 = j ^ 3 + p :=
  Or.inr ⟨427, 671971, by norm_num, by norm_num⟩
private theorem exists_78526455 : (∃ j : ℕ, 78526455 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526455 = j ^ 3 + p :=
  Or.inr ⟨422, 3375007, by norm_num, by norm_num⟩
private theorem exists_78526456 : (∃ j : ℕ, 78526456 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526456 = j ^ 3 + p :=
  Or.inr ⟨377, 24943823, by norm_num, by norm_num⟩
private theorem exists_78526457 : (∃ j : ℕ, 78526457 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526457 = j ^ 3 + p :=
  Or.inr ⟨354, 34164593, by norm_num, by norm_num⟩
private theorem exists_78526458 : (∃ j : ℕ, 78526458 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526458 = j ^ 3 + p :=
  Or.inr ⟨389, 19662589, by norm_num, by norm_num⟩
private theorem exists_78526459 : (∃ j : ℕ, 78526459 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526459 = j ^ 3 + p :=
  Or.inr ⟨428, 123707, by norm_num, by norm_num⟩
private theorem exists_78526460 : (∃ j : ℕ, 78526460 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526460 = j ^ 3 + p :=
  Or.inr ⟨411, 9099929, by norm_num, by norm_num⟩
private theorem exists_78526461 : (∃ j : ℕ, 78526461 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526461 = j ^ 3 + p :=
  Or.inr ⟨410, 9605461, by norm_num, by norm_num⟩
private theorem exists_78526462 : (∃ j : ℕ, 78526462 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526462 = j ^ 3 + p :=
  Or.inr ⟨401, 14045261, by norm_num, by norm_num⟩
private theorem exists_78526463 : (∃ j : ℕ, 78526463 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526463 = j ^ 3 + p :=
  Or.inr ⟨426, 1217687, by norm_num, by norm_num⟩
private theorem exists_78526464 : (∃ j : ℕ, 78526464 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526464 = j ^ 3 + p :=
  Or.inr ⟨427, 671981, by norm_num, by norm_num⟩
private theorem exists_78526465 : (∃ j : ℕ, 78526465 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526465 = j ^ 3 + p :=
  Or.inr ⟨422, 3375017, by norm_num, by norm_num⟩
private theorem exists_78526466 : (∃ j : ℕ, 78526466 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526466 = j ^ 3 + p :=
  Or.inr ⟨387, 20565863, by norm_num, by norm_num⟩
private theorem exists_78526467 : (∃ j : ℕ, 78526467 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526467 = j ^ 3 + p :=
  Or.inr ⟨422, 3375019, by norm_num, by norm_num⟩
private theorem exists_78526468 : (∃ j : ℕ, 78526468 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526468 = j ^ 3 + p :=
  Or.inr ⟨413, 8081471, by norm_num, by norm_num⟩
private theorem exists_78526469 : (∃ j : ℕ, 78526469 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526469 = j ^ 3 + p :=
  Or.inr ⟨412, 8591941, by norm_num, by norm_num⟩
private theorem exists_78526470 : (∃ j : ℕ, 78526470 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526470 = j ^ 3 + p :=
  Or.inr ⟨419, 4966411, by norm_num, by norm_num⟩
private theorem exists_78526471 : (∃ j : ℕ, 78526471 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526471 = j ^ 3 + p :=
  Or.inr ⟨428, 123719, by norm_num, by norm_num⟩
private theorem exists_78526472 : (∃ j : ℕ, 78526472 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526472 = j ^ 3 + p :=
  Or.inr ⟨409, 10108543, by norm_num, by norm_num⟩
private theorem exists_78526473 : (∃ j : ℕ, 78526473 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526473 = j ^ 3 + p :=
  Or.inr ⟨418, 5491841, by norm_num, by norm_num⟩
private theorem exists_78526474 : (∃ j : ℕ, 78526474 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526474 = j ^ 3 + p :=
  Or.inr ⟨425, 1760849, by norm_num, by norm_num⟩
private theorem exists_78526475 : (∃ j : ℕ, 78526475 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526475 = j ^ 3 + p :=
  Or.inr ⟨414, 7568531, by norm_num, by norm_num⟩
private theorem exists_78526476 : (∃ j : ℕ, 78526476 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526476 = j ^ 3 + p :=
  Or.inr ⟨409, 10108547, by norm_num, by norm_num⟩
private theorem exists_78526477 : (∃ j : ℕ, 78526477 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526477 = j ^ 3 + p :=
  Or.inr ⟨404, 12587213, by norm_num, by norm_num⟩
private theorem exists_78526478 : (∃ j : ℕ, 78526478 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526478 = j ^ 3 + p :=
  Or.inr ⟨421, 3908017, by norm_num, by norm_num⟩
private theorem exists_78526479 : (∃ j : ℕ, 78526479 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526479 = j ^ 3 + p :=
  Or.inr ⟨428, 123727, by norm_num, by norm_num⟩
private theorem exists_78526480 : (∃ j : ℕ, 78526480 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526480 = j ^ 3 + p :=
  Or.inr ⟨419, 4966421, by norm_num, by norm_num⟩
private theorem exists_78526481 : (∃ j : ℕ, 78526481 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526481 = j ^ 3 + p :=
  Or.inr ⟨420, 4438481, by norm_num, by norm_num⟩
private theorem exists_78526482 : (∃ j : ℕ, 78526482 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526482 = j ^ 3 + p :=
  Or.inr ⟨427, 671999, by norm_num, by norm_num⟩
private theorem exists_78526483 : (∃ j : ℕ, 78526483 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526483 = j ^ 3 + p :=
  Or.inr ⟨428, 123731, by norm_num, by norm_num⟩
private theorem exists_78526484 : (∃ j : ℕ, 78526484 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526484 = j ^ 3 + p :=
  Or.inr ⟨411, 9099953, by norm_num, by norm_num⟩
private theorem exists_78526485 : (∃ j : ℕ, 78526485 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526485 = j ^ 3 + p :=
  Or.inr ⟨428, 123733, by norm_num, by norm_num⟩
private theorem exists_78526486 : (∃ j : ℕ, 78526486 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526486 = j ^ 3 + p :=
  Or.inr ⟨423, 2839519, by norm_num, by norm_num⟩
private theorem exists_78526487 : (∃ j : ℕ, 78526487 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526487 = j ^ 3 + p :=
  Or.inr ⟨406, 11603071, by norm_num, by norm_num⟩
private theorem exists_78526488 : (∃ j : ℕ, 78526488 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526488 = j ^ 3 + p :=
  Or.inr ⟨421, 3908027, by norm_num, by norm_num⟩
private theorem exists_78526489 : (∃ j : ℕ, 78526489 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526489 = j ^ 3 + p :=
  Or.inr ⟨428, 123737, by norm_num, by norm_num⟩
private theorem exists_78526490 : (∃ j : ℕ, 78526490 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526490 = j ^ 3 + p :=
  Or.inr ⟨421, 3908029, by norm_num, by norm_num⟩
private theorem exists_78526491 : (∃ j : ℕ, 78526491 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526491 = j ^ 3 + p :=
  Or.inr ⟨418, 5491859, by norm_num, by norm_num⟩
private theorem exists_78526492 : (∃ j : ℕ, 78526492 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526492 = j ^ 3 + p :=
  Or.inr ⟨377, 24943859, by norm_num, by norm_num⟩
private theorem exists_78526493 : (∃ j : ℕ, 78526493 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526493 = j ^ 3 + p :=
  Or.inr ⟨414, 7568549, by norm_num, by norm_num⟩
private theorem exists_78526494 : (∃ j : ℕ, 78526494 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526494 = j ^ 3 + p :=
  Or.inr ⟨413, 8081497, by norm_num, by norm_num⟩
private theorem exists_78526495 : (∃ j : ℕ, 78526495 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526495 = j ^ 3 + p :=
  Or.inr ⟨426, 1217719, by norm_num, by norm_num⟩
private theorem exists_78526496 : (∃ j : ℕ, 78526496 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526496 = j ^ 3 + p :=
  Or.inr ⟨345, 37462871, by norm_num, by norm_num⟩
private theorem exists_78526497 : (∃ j : ℕ, 78526497 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526497 = j ^ 3 + p :=
  Or.inr ⟨424, 2301473, by norm_num, by norm_num⟩
private theorem exists_78526498 : (∃ j : ℕ, 78526498 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526498 = j ^ 3 + p :=
  Or.inr ⟨425, 1760873, by norm_num, by norm_num⟩
private theorem exists_78526499 : (∃ j : ℕ, 78526499 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526499 = j ^ 3 + p :=
  Or.inr ⟨372, 27047651, by norm_num, by norm_num⟩
private theorem exists_78526500 : (∃ j : ℕ, 78526500 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526500 = j ^ 3 + p :=
  Or.inr ⟨419, 4966441, by norm_num, by norm_num⟩
private theorem exists_78526501 : (∃ j : ℕ, 78526501 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526501 = j ^ 3 + p :=
  Or.inr ⟨420, 4438501, by norm_num, by norm_num⟩
private theorem exists_78526502 : (∃ j : ℕ, 78526502 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526502 = j ^ 3 + p :=
  Or.inr ⟨427, 672019, by norm_num, by norm_num⟩
private theorem exists_78526503 : (∃ j : ℕ, 78526503 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526503 = j ^ 3 + p :=
  Or.inr ⟨424, 2301479, by norm_num, by norm_num⟩
private theorem exists_78526504 : (∃ j : ℕ, 78526504 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526504 = j ^ 3 + p :=
  Or.inr ⟨401, 14045303, by norm_num, by norm_num⟩
private theorem exists_78526505 : (∃ j : ℕ, 78526505 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526505 = j ^ 3 + p :=
  Or.inr ⟨378, 24516353, by norm_num, by norm_num⟩
private theorem exists_78526506 : (∃ j : ℕ, 78526506 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526506 = j ^ 3 + p :=
  Or.inr ⟨425, 1760881, by norm_num, by norm_num⟩
private theorem exists_78526507 : (∃ j : ℕ, 78526507 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526507 = j ^ 3 + p :=
  Or.inr ⟨426, 1217731, by norm_num, by norm_num⟩
private theorem exists_78526508 : (∃ j : ℕ, 78526508 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526508 = j ^ 3 + p :=
  Or.inr ⟨423, 2839541, by norm_num, by norm_num⟩
private theorem exists_78526509 : (∃ j : ℕ, 78526509 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526509 = j ^ 3 + p :=
  Or.inr ⟨428, 123757, by norm_num, by norm_num⟩
private theorem exists_78526510 : (∃ j : ℕ, 78526510 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526510 = j ^ 3 + p :=
  Or.inr ⟨357, 33027217, by norm_num, by norm_num⟩
private theorem exists_78526511 : (∃ j : ℕ, 78526511 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526511 = j ^ 3 + p :=
  Or.inr ⟨390, 19207511, by norm_num, by norm_num⟩
private theorem exists_78526512 : (∃ j : ℕ, 78526512 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526512 = j ^ 3 + p :=
  Or.inr ⟨427, 672029, by norm_num, by norm_num⟩
private theorem exists_78526513 : (∃ j : ℕ, 78526513 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526513 = j ^ 3 + p :=
  Or.inr ⟨414, 7568569, by norm_num, by norm_num⟩
private theorem exists_78526514 : (∃ j : ℕ, 78526514 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526514 = j ^ 3 + p :=
  Or.inr ⟨423, 2839547, by norm_num, by norm_num⟩
private theorem exists_78526515 : (∃ j : ℕ, 78526515 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526515 = j ^ 3 + p :=
  Or.inr ⟨424, 2301491, by norm_num, by norm_num⟩
private theorem exists_78526516 : (∃ j : ℕ, 78526516 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526516 = j ^ 3 + p :=
  Or.inr ⟨423, 2839549, by norm_num, by norm_num⟩
private theorem exists_78526517 : (∃ j : ℕ, 78526517 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526517 = j ^ 3 + p :=
  Or.inr ⟨424, 2301493, by norm_num, by norm_num⟩
private theorem exists_78526518 : (∃ j : ℕ, 78526518 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526518 = j ^ 3 + p :=
  Or.inr ⟨391, 18750047, by norm_num, by norm_num⟩
private theorem exists_78526519 : (∃ j : ℕ, 78526519 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526519 = j ^ 3 + p :=
  Or.inr ⟨416, 6535223, by norm_num, by norm_num⟩
private theorem exists_78526520 : (∃ j : ℕ, 78526520 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526520 = j ^ 3 + p :=
  Or.inr ⟨423, 2839553, by norm_num, by norm_num⟩
private theorem exists_78526521 : (∃ j : ℕ, 78526521 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526521 = j ^ 3 + p :=
  Or.inr ⟨404, 12587257, by norm_num, by norm_num⟩
private theorem exists_78526522 : (∃ j : ℕ, 78526522 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526522 = j ^ 3 + p :=
  Or.inr ⟨425, 1760897, by norm_num, by norm_num⟩
private theorem exists_78526523 : (∃ j : ℕ, 78526523 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526523 = j ^ 3 + p :=
  Or.inr ⟨424, 2301499, by norm_num, by norm_num⟩
private theorem exists_78526524 : (∃ j : ℕ, 78526524 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526524 = j ^ 3 + p :=
  Or.inr ⟨427, 672041, by norm_num, by norm_num⟩
private theorem exists_78526525 : (∃ j : ℕ, 78526525 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526525 = j ^ 3 + p :=
  Or.inr ⟨422, 3375077, by norm_num, by norm_num⟩
private theorem exists_78526526 : (∃ j : ℕ, 78526526 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526526 = j ^ 3 + p :=
  Or.inr ⟨427, 672043, by norm_num, by norm_num⟩
private theorem exists_78526527 : (∃ j : ℕ, 78526527 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526527 = j ^ 3 + p :=
  Or.inr ⟨424, 2301503, by norm_num, by norm_num⟩
private theorem exists_78526528 : (∃ j : ℕ, 78526528 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526528 = j ^ 3 + p :=
  Or.inr ⟨381, 23220187, by norm_num, by norm_num⟩
private theorem exists_78526529 : (∃ j : ℕ, 78526529 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526529 = j ^ 3 + p :=
  Or.inr ⟨426, 1217753, by norm_num, by norm_num⟩
private theorem exists_78526530 : (∃ j : ℕ, 78526530 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526530 = j ^ 3 + p :=
  Or.inr ⟨409, 10108601, by norm_num, by norm_num⟩
private theorem exists_78526531 : (∃ j : ℕ, 78526531 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526531 = j ^ 3 + p :=
  Or.inr ⟨422, 3375083, by norm_num, by norm_num⟩
private theorem exists_78526532 : (∃ j : ℕ, 78526532 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526532 = j ^ 3 + p :=
  Or.inr ⟨421, 3908071, by norm_num, by norm_num⟩
private theorem exists_78526533 : (∃ j : ℕ, 78526533 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526533 = j ^ 3 + p :=
  Or.inr ⟨404, 12587269, by norm_num, by norm_num⟩
private theorem exists_78526534 : (∃ j : ℕ, 78526534 = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ 78526534 = j ^ 3 + p :=
  Or.inr ⟨423, 2839567, by norm_num, by norm_num⟩
private theorem exists_block_78526385_78526404 (n : ℕ) (hlo : 78526385 ≤ n) (hhi : n ≤ 78526404) :
    (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p := by
  interval_cases n
  · exact exists_78526385
  · exact exists_78526386
  · exact exists_78526387
  · exact exists_78526388
  · exact exists_78526389
  · exact exists_78526390
  · exact exists_78526391
  · exact exists_78526392
  · exact exists_78526393
  · exact exists_78526394
  · exact exists_78526395
  · exact exists_78526396
  · exact exists_78526397
  · exact exists_78526398
  · exact exists_78526399
  · exact exists_78526400
  · exact exists_78526401
  · exact exists_78526402
  · exact exists_78526403
  · exact exists_78526404
private theorem exists_block_78526405_78526424 (n : ℕ) (hlo : 78526405 ≤ n) (hhi : n ≤ 78526424) :
    (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p := by
  interval_cases n
  · exact exists_78526405
  · exact exists_78526406
  · exact exists_78526407
  · exact exists_78526408
  · exact exists_78526409
  · exact exists_78526410
  · exact exists_78526411
  · exact exists_78526412
  · exact exists_78526413
  · exact exists_78526414
  · exact exists_78526415
  · exact exists_78526416
  · exact exists_78526417
  · exact exists_78526418
  · exact exists_78526419
  · exact exists_78526420
  · exact exists_78526421
  · exact exists_78526422
  · exact exists_78526423
  · exact exists_78526424
private theorem exists_block_78526425_78526444 (n : ℕ) (hlo : 78526425 ≤ n) (hhi : n ≤ 78526444) :
    (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p := by
  interval_cases n
  · exact exists_78526425
  · exact exists_78526426
  · exact exists_78526427
  · exact exists_78526428
  · exact exists_78526429
  · exact exists_78526430
  · exact exists_78526431
  · exact exists_78526432
  · exact exists_78526433
  · exact exists_78526434
  · exact exists_78526435
  · exact exists_78526436
  · exact exists_78526437
  · exact exists_78526438
  · exact exists_78526439
  · exact exists_78526440
  · exact exists_78526441
  · exact exists_78526442
  · exact exists_78526443
  · exact exists_78526444
private theorem exists_block_78526445_78526464 (n : ℕ) (hlo : 78526445 ≤ n) (hhi : n ≤ 78526464) :
    (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p := by
  interval_cases n
  · exact exists_78526445
  · exact exists_78526446
  · exact exists_78526447
  · exact exists_78526448
  · exact exists_78526449
  · exact exists_78526450
  · exact exists_78526451
  · exact exists_78526452
  · exact exists_78526453
  · exact exists_78526454
  · exact exists_78526455
  · exact exists_78526456
  · exact exists_78526457
  · exact exists_78526458
  · exact exists_78526459
  · exact exists_78526460
  · exact exists_78526461
  · exact exists_78526462
  · exact exists_78526463
  · exact exists_78526464
private theorem exists_block_78526465_78526484 (n : ℕ) (hlo : 78526465 ≤ n) (hhi : n ≤ 78526484) :
    (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p := by
  interval_cases n
  · exact exists_78526465
  · exact exists_78526466
  · exact exists_78526467
  · exact exists_78526468
  · exact exists_78526469
  · exact exists_78526470
  · exact exists_78526471
  · exact exists_78526472
  · exact exists_78526473
  · exact exists_78526474
  · exact exists_78526475
  · exact exists_78526476
  · exact exists_78526477
  · exact exists_78526478
  · exact exists_78526479
  · exact exists_78526480
  · exact exists_78526481
  · exact exists_78526482
  · exact exists_78526483
  · exact exists_78526484
private theorem exists_block_78526485_78526504 (n : ℕ) (hlo : 78526485 ≤ n) (hhi : n ≤ 78526504) :
    (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p := by
  interval_cases n
  · exact exists_78526485
  · exact exists_78526486
  · exact exists_78526487
  · exact exists_78526488
  · exact exists_78526489
  · exact exists_78526490
  · exact exists_78526491
  · exact exists_78526492
  · exact exists_78526493
  · exact exists_78526494
  · exact exists_78526495
  · exact exists_78526496
  · exact exists_78526497
  · exact exists_78526498
  · exact exists_78526499
  · exact exists_78526500
  · exact exists_78526501
  · exact exists_78526502
  · exact exists_78526503
  · exact exists_78526504
private theorem exists_block_78526505_78526524 (n : ℕ) (hlo : 78526505 ≤ n) (hhi : n ≤ 78526524) :
    (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p := by
  interval_cases n
  · exact exists_78526505
  · exact exists_78526506
  · exact exists_78526507
  · exact exists_78526508
  · exact exists_78526509
  · exact exists_78526510
  · exact exists_78526511
  · exact exists_78526512
  · exact exists_78526513
  · exact exists_78526514
  · exact exists_78526515
  · exact exists_78526516
  · exact exists_78526517
  · exact exists_78526518
  · exact exists_78526519
  · exact exists_78526520
  · exact exists_78526521
  · exact exists_78526522
  · exact exists_78526523
  · exact exists_78526524
private theorem exists_block_78526525_78526534 (n : ℕ) (hlo : 78526525 ≤ n) (hhi : n ≤ 78526534) :
    (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p := by
  interval_cases n
  · exact exists_78526525
  · exact exists_78526526
  · exact exists_78526527
  · exact exists_78526528
  · exact exists_78526529
  · exact exists_78526530
  · exact exists_78526531
  · exact exists_78526532
  · exact exists_78526533
  · exact exists_78526534

private theorem exists_of_range (n : ℕ) (hn : 78526384 < n) (hN : n ≤ 78526534) :
    (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p := by
  rcases Nat.lt_or_ge n 78526405 with h78526405 | h78526405
  · exact exists_block_78526385_78526404 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h78526405)
  rcases Nat.lt_or_ge n 78526425 with h78526425 | h78526425
  · exact exists_block_78526405_78526424 n h78526405 (Nat.lt_succ_iff.mp h78526425)
  rcases Nat.lt_or_ge n 78526445 with h78526445 | h78526445
  · exact exists_block_78526425_78526444 n h78526425 (Nat.lt_succ_iff.mp h78526445)
  rcases Nat.lt_or_ge n 78526465 with h78526465 | h78526465
  · exact exists_block_78526445_78526464 n h78526445 (Nat.lt_succ_iff.mp h78526465)
  rcases Nat.lt_or_ge n 78526485 with h78526485 | h78526485
  · exact exists_block_78526465_78526484 n h78526465 (Nat.lt_succ_iff.mp h78526485)
  rcases Nat.lt_or_ge n 78526505 with h78526505 | h78526505
  · exact exists_block_78526485_78526504 n h78526485 (Nat.lt_succ_iff.mp h78526505)
  rcases Nat.lt_or_ge n 78526525 with h78526525 | h78526525
  · exact exists_block_78526505_78526524 n h78526505 (Nat.lt_succ_iff.mp h78526525)
  exact exists_block_78526525_78526534 n h78526525 hN

def H1 : Prop :=
  ∀ n : ℕ, 78526384 < n → n ≤ 78526534 → (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p

def H2 : Prop :=
  ∀ n : ℕ, 78526534 < n → (∃ j : ℕ, n = j ^ 3) ∨ ∃ j p : ℕ, p.Prime ∧ n = j ^ 3 + p

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a356295_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 78526534 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a356295_R1_H2_R1_H2_R1
