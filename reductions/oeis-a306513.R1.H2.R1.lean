import OMAReductions.R_oeis_a306513_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 has an explicit coprime pair q, r whose totients
  sum to 2 n (two odd primes summing to 2 n + 2). The leftover is the same
  claim for every n > 450.
-/

namespace OMA.R_oeis_a306513_R1_H2_R1

private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_607 : Nat.Prime 607 := by norm_num
private theorem prime_613 : Nat.Prime 613 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_619 : Nat.Prime 619 := by norm_num
private theorem prime_631 : Nat.Prime 631 := by norm_num
private theorem prime_641 : Nat.Prime 641 := by norm_num
private theorem prime_643 : Nat.Prime 643 := by norm_num
private theorem prime_647 : Nat.Prime 647 := by norm_num
private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_659 : Nat.Prime 659 := by norm_num
private theorem prime_661 : Nat.Prime 661 := by norm_num
private theorem prime_673 : Nat.Prime 673 := by norm_num
private theorem prime_677 : Nat.Prime 677 := by norm_num
private theorem prime_683 : Nat.Prime 683 := by norm_num
private theorem prime_691 : Nat.Prime 691 := by norm_num
private theorem prime_701 : Nat.Prime 701 := by norm_num
private theorem prime_709 : Nat.Prime 709 := by norm_num
private theorem prime_719 : Nat.Prime 719 := by norm_num
private theorem prime_727 : Nat.Prime 727 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_739 : Nat.Prime 739 := by norm_num
private theorem prime_743 : Nat.Prime 743 := by norm_num
private theorem prime_751 : Nat.Prime 751 := by norm_num
private theorem prime_757 : Nat.Prime 757 := by norm_num
private theorem prime_761 : Nat.Prime 761 := by norm_num
private theorem prime_769 : Nat.Prime 769 := by norm_num
private theorem prime_773 : Nat.Prime 773 := by norm_num
private theorem prime_787 : Nat.Prime 787 := by norm_num
private theorem prime_797 : Nat.Prime 797 := by norm_num
private theorem prime_809 : Nat.Prime 809 := by norm_num
private theorem prime_811 : Nat.Prime 811 := by norm_num
private theorem prime_821 : Nat.Prime 821 := by norm_num
private theorem prime_823 : Nat.Prime 823 := by norm_num
private theorem prime_827 : Nat.Prime 827 := by norm_num
private theorem prime_829 : Nat.Prime 829 := by norm_num
private theorem prime_839 : Nat.Prime 839 := by norm_num
private theorem prime_853 : Nat.Prime 853 := by norm_num
private theorem prime_857 : Nat.Prime 857 := by norm_num
private theorem prime_859 : Nat.Prime 859 := by norm_num
private theorem prime_863 : Nat.Prime 863 := by norm_num
private theorem prime_877 : Nat.Prime 877 := by norm_num
private theorem prime_881 : Nat.Prime 881 := by norm_num
private theorem prime_883 : Nat.Prime 883 := by norm_num
private theorem prime_887 : Nat.Prime 887 := by norm_num

private theorem exists_301 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 301 := by
  refine ⟨3, 601, prime_3.pos, prime_601.pos,
    (Nat.coprime_primes prime_3 prime_601).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_601]
  try decide
private theorem exists_302 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 302 := by
  refine ⟨5, 601, prime_5.pos, prime_601.pos,
    (Nat.coprime_primes prime_5 prime_601).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_601]
  try decide
private theorem exists_303 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 303 := by
  refine ⟨7, 601, prime_7.pos, prime_601.pos,
    (Nat.coprime_primes prime_7 prime_601).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_601]
  try decide
private theorem exists_304 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 304 := by
  refine ⟨3, 607, prime_3.pos, prime_607.pos,
    (Nat.coprime_primes prime_3 prime_607).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_607]
  try decide
private theorem exists_305 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 305 := by
  refine ⟨5, 607, prime_5.pos, prime_607.pos,
    (Nat.coprime_primes prime_5 prime_607).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_607]
  try decide
private theorem exists_306 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 306 := by
  refine ⟨7, 607, prime_7.pos, prime_607.pos,
    (Nat.coprime_primes prime_7 prime_607).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_607]
  try decide
private theorem exists_307 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 307 := by
  refine ⟨3, 613, prime_3.pos, prime_613.pos,
    (Nat.coprime_primes prime_3 prime_613).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_613]
  try decide
private theorem exists_308 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 308 := by
  refine ⟨5, 613, prime_5.pos, prime_613.pos,
    (Nat.coprime_primes prime_5 prime_613).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_613]
  try decide
private theorem exists_309 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 309 := by
  refine ⟨3, 617, prime_3.pos, prime_617.pos,
    (Nat.coprime_primes prime_3 prime_617).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_617]
  try decide
private theorem exists_310 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 310 := by
  refine ⟨3, 619, prime_3.pos, prime_619.pos,
    (Nat.coprime_primes prime_3 prime_619).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_619]
  try decide
private theorem exists_311 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 311 := by
  refine ⟨5, 619, prime_5.pos, prime_619.pos,
    (Nat.coprime_primes prime_5 prime_619).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_619]
  try decide
private theorem exists_312 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 312 := by
  refine ⟨7, 619, prime_7.pos, prime_619.pos,
    (Nat.coprime_primes prime_7 prime_619).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_619]
  try decide
private theorem exists_313 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 313 := by
  refine ⟨11, 617, prime_11.pos, prime_617.pos,
    (Nat.coprime_primes prime_11 prime_617).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_617]
  try decide
private theorem exists_314 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 314 := by
  refine ⟨11, 619, prime_11.pos, prime_619.pos,
    (Nat.coprime_primes prime_11 prime_619).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_619]
  try decide
private theorem exists_315 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 315 := by
  refine ⟨13, 619, prime_13.pos, prime_619.pos,
    (Nat.coprime_primes prime_13 prime_619).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_619]
  try decide
private theorem exists_316 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 316 := by
  refine ⟨3, 631, prime_3.pos, prime_631.pos,
    (Nat.coprime_primes prime_3 prime_631).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_631]
  try decide
private theorem exists_317 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 317 := by
  refine ⟨5, 631, prime_5.pos, prime_631.pos,
    (Nat.coprime_primes prime_5 prime_631).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_631]
  try decide
private theorem exists_318 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 318 := by
  refine ⟨7, 631, prime_7.pos, prime_631.pos,
    (Nat.coprime_primes prime_7 prime_631).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_631]
  try decide
private theorem exists_319 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 319 := by
  refine ⟨23, 617, prime_23.pos, prime_617.pos,
    (Nat.coprime_primes prime_23 prime_617).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_23, Nat.totient_prime prime_617]
  try decide
private theorem exists_320 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 320 := by
  refine ⟨11, 631, prime_11.pos, prime_631.pos,
    (Nat.coprime_primes prime_11 prime_631).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_631]
  try decide
private theorem exists_321 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 321 := by
  refine ⟨3, 641, prime_3.pos, prime_641.pos,
    (Nat.coprime_primes prime_3 prime_641).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_641]
  try decide
private theorem exists_322 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 322 := by
  refine ⟨3, 643, prime_3.pos, prime_643.pos,
    (Nat.coprime_primes prime_3 prime_643).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_643]
  try decide
private theorem exists_323 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 323 := by
  refine ⟨5, 643, prime_5.pos, prime_643.pos,
    (Nat.coprime_primes prime_5 prime_643).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_643]
  try decide
private theorem exists_324 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 324 := by
  refine ⟨3, 647, prime_3.pos, prime_647.pos,
    (Nat.coprime_primes prime_3 prime_647).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_647]
  try decide
private theorem exists_325 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 325 := by
  refine ⟨5, 647, prime_5.pos, prime_647.pos,
    (Nat.coprime_primes prime_5 prime_647).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_647]
  try decide
private theorem exists_326 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 326 := by
  refine ⟨7, 647, prime_7.pos, prime_647.pos,
    (Nat.coprime_primes prime_7 prime_647).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_647]
  try decide
private theorem exists_327 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 327 := by
  refine ⟨3, 653, prime_3.pos, prime_653.pos,
    (Nat.coprime_primes prime_3 prime_653).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_653]
  try decide
private theorem exists_328 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 328 := by
  refine ⟨5, 653, prime_5.pos, prime_653.pos,
    (Nat.coprime_primes prime_5 prime_653).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_653]
  try decide
private theorem exists_329 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 329 := by
  refine ⟨7, 653, prime_7.pos, prime_653.pos,
    (Nat.coprime_primes prime_7 prime_653).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_653]
  try decide
private theorem exists_330 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 330 := by
  refine ⟨3, 659, prime_3.pos, prime_659.pos,
    (Nat.coprime_primes prime_3 prime_659).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_659]
  try decide
private theorem exists_331 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 331 := by
  refine ⟨3, 661, prime_3.pos, prime_661.pos,
    (Nat.coprime_primes prime_3 prime_661).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_661]
  try decide
private theorem exists_332 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 332 := by
  refine ⟨5, 661, prime_5.pos, prime_661.pos,
    (Nat.coprime_primes prime_5 prime_661).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_661]
  try decide
private theorem exists_333 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 333 := by
  refine ⟨7, 661, prime_7.pos, prime_661.pos,
    (Nat.coprime_primes prime_7 prime_661).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_661]
  try decide
private theorem exists_334 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 334 := by
  refine ⟨11, 659, prime_11.pos, prime_659.pos,
    (Nat.coprime_primes prime_11 prime_659).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_659]
  try decide
private theorem exists_335 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 335 := by
  refine ⟨11, 661, prime_11.pos, prime_661.pos,
    (Nat.coprime_primes prime_11 prime_661).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_661]
  try decide
private theorem exists_336 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 336 := by
  refine ⟨13, 661, prime_13.pos, prime_661.pos,
    (Nat.coprime_primes prime_13 prime_661).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_661]
  try decide
private theorem exists_337 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 337 := by
  refine ⟨3, 673, prime_3.pos, prime_673.pos,
    (Nat.coprime_primes prime_3 prime_673).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_673]
  try decide
private theorem exists_338 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 338 := by
  refine ⟨5, 673, prime_5.pos, prime_673.pos,
    (Nat.coprime_primes prime_5 prime_673).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_673]
  try decide
private theorem exists_339 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 339 := by
  refine ⟨3, 677, prime_3.pos, prime_677.pos,
    (Nat.coprime_primes prime_3 prime_677).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_677]
  try decide
private theorem exists_340 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 340 := by
  refine ⟨5, 677, prime_5.pos, prime_677.pos,
    (Nat.coprime_primes prime_5 prime_677).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_677]
  try decide
private theorem exists_341 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 341 := by
  refine ⟨7, 677, prime_7.pos, prime_677.pos,
    (Nat.coprime_primes prime_7 prime_677).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_677]
  try decide
private theorem exists_342 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 342 := by
  refine ⟨3, 683, prime_3.pos, prime_683.pos,
    (Nat.coprime_primes prime_3 prime_683).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_683]
  try decide
private theorem exists_343 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 343 := by
  refine ⟨5, 683, prime_5.pos, prime_683.pos,
    (Nat.coprime_primes prime_5 prime_683).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_683]
  try decide
private theorem exists_344 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 344 := by
  refine ⟨7, 683, prime_7.pos, prime_683.pos,
    (Nat.coprime_primes prime_7 prime_683).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_683]
  try decide
private theorem exists_345 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 345 := by
  refine ⟨19, 673, prime_19.pos, prime_673.pos,
    (Nat.coprime_primes prime_19 prime_673).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_19, Nat.totient_prime prime_673]
  try decide
private theorem exists_346 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 346 := by
  refine ⟨3, 691, prime_3.pos, prime_691.pos,
    (Nat.coprime_primes prime_3 prime_691).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_691]
  try decide
private theorem exists_347 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 347 := by
  refine ⟨5, 691, prime_5.pos, prime_691.pos,
    (Nat.coprime_primes prime_5 prime_691).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_691]
  try decide
private theorem exists_348 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 348 := by
  refine ⟨7, 691, prime_7.pos, prime_691.pos,
    (Nat.coprime_primes prime_7 prime_691).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_691]
  try decide
private theorem exists_349 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 349 := by
  refine ⟨17, 683, prime_17.pos, prime_683.pos,
    (Nat.coprime_primes prime_17 prime_683).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_17, Nat.totient_prime prime_683]
  try decide
private theorem exists_350 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 350 := by
  refine ⟨11, 691, prime_11.pos, prime_691.pos,
    (Nat.coprime_primes prime_11 prime_691).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_691]
  try decide
private theorem exists_351 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 351 := by
  refine ⟨3, 701, prime_3.pos, prime_701.pos,
    (Nat.coprime_primes prime_3 prime_701).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_701]
  try decide
private theorem exists_352 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 352 := by
  refine ⟨5, 701, prime_5.pos, prime_701.pos,
    (Nat.coprime_primes prime_5 prime_701).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_701]
  try decide
private theorem exists_353 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 353 := by
  refine ⟨7, 701, prime_7.pos, prime_701.pos,
    (Nat.coprime_primes prime_7 prime_701).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_701]
  try decide
private theorem exists_354 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 354 := by
  refine ⟨19, 691, prime_19.pos, prime_691.pos,
    (Nat.coprime_primes prime_19 prime_691).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_19, Nat.totient_prime prime_691]
  try decide
private theorem exists_355 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 355 := by
  refine ⟨3, 709, prime_3.pos, prime_709.pos,
    (Nat.coprime_primes prime_3 prime_709).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_709]
  try decide
private theorem exists_356 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 356 := by
  refine ⟨5, 709, prime_5.pos, prime_709.pos,
    (Nat.coprime_primes prime_5 prime_709).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_709]
  try decide
private theorem exists_357 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 357 := by
  refine ⟨7, 709, prime_7.pos, prime_709.pos,
    (Nat.coprime_primes prime_7 prime_709).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_709]
  try decide
private theorem exists_358 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 358 := by
  refine ⟨17, 701, prime_17.pos, prime_701.pos,
    (Nat.coprime_primes prime_17 prime_701).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_17, Nat.totient_prime prime_701]
  try decide
private theorem exists_359 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 359 := by
  refine ⟨11, 709, prime_11.pos, prime_709.pos,
    (Nat.coprime_primes prime_11 prime_709).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_709]
  try decide
private theorem exists_360 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 360 := by
  refine ⟨3, 719, prime_3.pos, prime_719.pos,
    (Nat.coprime_primes prime_3 prime_719).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_719]
  try decide
private theorem exists_361 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 361 := by
  refine ⟨5, 719, prime_5.pos, prime_719.pos,
    (Nat.coprime_primes prime_5 prime_719).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_719]
  try decide
private theorem exists_362 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 362 := by
  refine ⟨7, 719, prime_7.pos, prime_719.pos,
    (Nat.coprime_primes prime_7 prime_719).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_719]
  try decide
private theorem exists_363 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 363 := by
  refine ⟨19, 709, prime_19.pos, prime_709.pos,
    (Nat.coprime_primes prime_19 prime_709).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_19, Nat.totient_prime prime_709]
  try decide
private theorem exists_364 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 364 := by
  refine ⟨3, 727, prime_3.pos, prime_727.pos,
    (Nat.coprime_primes prime_3 prime_727).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_727]
  try decide
private theorem exists_365 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 365 := by
  refine ⟨5, 727, prime_5.pos, prime_727.pos,
    (Nat.coprime_primes prime_5 prime_727).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_727]
  try decide
private theorem exists_366 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 366 := by
  refine ⟨7, 727, prime_7.pos, prime_727.pos,
    (Nat.coprime_primes prime_7 prime_727).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_727]
  try decide
private theorem exists_367 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 367 := by
  refine ⟨3, 733, prime_3.pos, prime_733.pos,
    (Nat.coprime_primes prime_3 prime_733).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_733]
  try decide
private theorem exists_368 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 368 := by
  refine ⟨5, 733, prime_5.pos, prime_733.pos,
    (Nat.coprime_primes prime_5 prime_733).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_733]
  try decide
private theorem exists_369 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 369 := by
  refine ⟨7, 733, prime_7.pos, prime_733.pos,
    (Nat.coprime_primes prime_7 prime_733).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_733]
  try decide
private theorem exists_370 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 370 := by
  refine ⟨3, 739, prime_3.pos, prime_739.pos,
    (Nat.coprime_primes prime_3 prime_739).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_739]
  try decide
private theorem exists_371 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 371 := by
  refine ⟨5, 739, prime_5.pos, prime_739.pos,
    (Nat.coprime_primes prime_5 prime_739).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_739]
  try decide
private theorem exists_372 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 372 := by
  refine ⟨3, 743, prime_3.pos, prime_743.pos,
    (Nat.coprime_primes prime_3 prime_743).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_743]
  try decide
private theorem exists_373 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 373 := by
  refine ⟨5, 743, prime_5.pos, prime_743.pos,
    (Nat.coprime_primes prime_5 prime_743).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_743]
  try decide
private theorem exists_374 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 374 := by
  refine ⟨7, 743, prime_7.pos, prime_743.pos,
    (Nat.coprime_primes prime_7 prime_743).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_743]
  try decide
private theorem exists_375 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 375 := by
  refine ⟨13, 739, prime_13.pos, prime_739.pos,
    (Nat.coprime_primes prime_13 prime_739).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_739]
  try decide
private theorem exists_376 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 376 := by
  refine ⟨3, 751, prime_3.pos, prime_751.pos,
    (Nat.coprime_primes prime_3 prime_751).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_751]
  try decide
private theorem exists_377 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 377 := by
  refine ⟨5, 751, prime_5.pos, prime_751.pos,
    (Nat.coprime_primes prime_5 prime_751).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_751]
  try decide
private theorem exists_378 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 378 := by
  refine ⟨7, 751, prime_7.pos, prime_751.pos,
    (Nat.coprime_primes prime_7 prime_751).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_751]
  try decide
private theorem exists_379 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 379 := by
  refine ⟨3, 757, prime_3.pos, prime_757.pos,
    (Nat.coprime_primes prime_3 prime_757).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_757]
  try decide
private theorem exists_380 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 380 := by
  refine ⟨5, 757, prime_5.pos, prime_757.pos,
    (Nat.coprime_primes prime_5 prime_757).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_757]
  try decide
private theorem exists_381 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 381 := by
  refine ⟨3, 761, prime_3.pos, prime_761.pos,
    (Nat.coprime_primes prime_3 prime_761).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_761]
  try decide
private theorem exists_382 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 382 := by
  refine ⟨5, 761, prime_5.pos, prime_761.pos,
    (Nat.coprime_primes prime_5 prime_761).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_761]
  try decide
private theorem exists_383 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 383 := by
  refine ⟨7, 761, prime_7.pos, prime_761.pos,
    (Nat.coprime_primes prime_7 prime_761).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_761]
  try decide
private theorem exists_384 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 384 := by
  refine ⟨13, 757, prime_13.pos, prime_757.pos,
    (Nat.coprime_primes prime_13 prime_757).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_757]
  try decide
private theorem exists_385 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 385 := by
  refine ⟨3, 769, prime_3.pos, prime_769.pos,
    (Nat.coprime_primes prime_3 prime_769).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_769]
  try decide
private theorem exists_386 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 386 := by
  refine ⟨5, 769, prime_5.pos, prime_769.pos,
    (Nat.coprime_primes prime_5 prime_769).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_769]
  try decide
private theorem exists_387 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 387 := by
  refine ⟨3, 773, prime_3.pos, prime_773.pos,
    (Nat.coprime_primes prime_3 prime_773).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_773]
  try decide
private theorem exists_388 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 388 := by
  refine ⟨5, 773, prime_5.pos, prime_773.pos,
    (Nat.coprime_primes prime_5 prime_773).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_773]
  try decide
private theorem exists_389 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 389 := by
  refine ⟨7, 773, prime_7.pos, prime_773.pos,
    (Nat.coprime_primes prime_7 prime_773).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_773]
  try decide
private theorem exists_390 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 390 := by
  refine ⟨13, 769, prime_13.pos, prime_769.pos,
    (Nat.coprime_primes prime_13 prime_769).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_769]
  try decide
private theorem exists_391 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 391 := by
  refine ⟨11, 773, prime_11.pos, prime_773.pos,
    (Nat.coprime_primes prime_11 prime_773).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_773]
  try decide
private theorem exists_392 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 392 := by
  refine ⟨13, 773, prime_13.pos, prime_773.pos,
    (Nat.coprime_primes prime_13 prime_773).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_773]
  try decide
private theorem exists_393 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 393 := by
  refine ⟨19, 769, prime_19.pos, prime_769.pos,
    (Nat.coprime_primes prime_19 prime_769).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_19, Nat.totient_prime prime_769]
  try decide
private theorem exists_394 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 394 := by
  refine ⟨3, 787, prime_3.pos, prime_787.pos,
    (Nat.coprime_primes prime_3 prime_787).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_787]
  try decide
private theorem exists_395 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 395 := by
  refine ⟨5, 787, prime_5.pos, prime_787.pos,
    (Nat.coprime_primes prime_5 prime_787).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_787]
  try decide
private theorem exists_396 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 396 := by
  refine ⟨7, 787, prime_7.pos, prime_787.pos,
    (Nat.coprime_primes prime_7 prime_787).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_787]
  try decide
private theorem exists_397 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 397 := by
  refine ⟨23, 773, prime_23.pos, prime_773.pos,
    (Nat.coprime_primes prime_23 prime_773).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_23, Nat.totient_prime prime_773]
  try decide
private theorem exists_398 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 398 := by
  refine ⟨11, 787, prime_11.pos, prime_787.pos,
    (Nat.coprime_primes prime_11 prime_787).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_787]
  try decide
private theorem exists_399 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 399 := by
  refine ⟨3, 797, prime_3.pos, prime_797.pos,
    (Nat.coprime_primes prime_3 prime_797).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_797]
  try decide
private theorem exists_400 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 400 := by
  refine ⟨5, 797, prime_5.pos, prime_797.pos,
    (Nat.coprime_primes prime_5 prime_797).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_797]
  try decide
private theorem exists_401 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 401 := by
  refine ⟨7, 797, prime_7.pos, prime_797.pos,
    (Nat.coprime_primes prime_7 prime_797).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_797]
  try decide
private theorem exists_402 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 402 := by
  refine ⟨19, 787, prime_19.pos, prime_787.pos,
    (Nat.coprime_primes prime_19 prime_787).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_19, Nat.totient_prime prime_787]
  try decide
private theorem exists_403 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 403 := by
  refine ⟨11, 797, prime_11.pos, prime_797.pos,
    (Nat.coprime_primes prime_11 prime_797).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_797]
  try decide
private theorem exists_404 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 404 := by
  refine ⟨13, 797, prime_13.pos, prime_797.pos,
    (Nat.coprime_primes prime_13 prime_797).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_797]
  try decide
private theorem exists_405 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 405 := by
  refine ⟨3, 809, prime_3.pos, prime_809.pos,
    (Nat.coprime_primes prime_3 prime_809).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_809]
  try decide
private theorem exists_406 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 406 := by
  refine ⟨3, 811, prime_3.pos, prime_811.pos,
    (Nat.coprime_primes prime_3 prime_811).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_811]
  try decide
private theorem exists_407 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 407 := by
  refine ⟨5, 811, prime_5.pos, prime_811.pos,
    (Nat.coprime_primes prime_5 prime_811).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_811]
  try decide
private theorem exists_408 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 408 := by
  refine ⟨7, 811, prime_7.pos, prime_811.pos,
    (Nat.coprime_primes prime_7 prime_811).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_811]
  try decide
private theorem exists_409 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 409 := by
  refine ⟨11, 809, prime_11.pos, prime_809.pos,
    (Nat.coprime_primes prime_11 prime_809).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_809]
  try decide
private theorem exists_410 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 410 := by
  refine ⟨11, 811, prime_11.pos, prime_811.pos,
    (Nat.coprime_primes prime_11 prime_811).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_811]
  try decide
private theorem exists_411 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 411 := by
  refine ⟨3, 821, prime_3.pos, prime_821.pos,
    (Nat.coprime_primes prime_3 prime_821).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_821]
  try decide
private theorem exists_412 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 412 := by
  refine ⟨3, 823, prime_3.pos, prime_823.pos,
    (Nat.coprime_primes prime_3 prime_823).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_823]
  try decide
private theorem exists_413 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 413 := by
  refine ⟨5, 823, prime_5.pos, prime_823.pos,
    (Nat.coprime_primes prime_5 prime_823).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_823]
  try decide
private theorem exists_414 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 414 := by
  refine ⟨3, 827, prime_3.pos, prime_827.pos,
    (Nat.coprime_primes prime_3 prime_827).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_827]
  try decide
private theorem exists_415 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 415 := by
  refine ⟨3, 829, prime_3.pos, prime_829.pos,
    (Nat.coprime_primes prime_3 prime_829).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_829]
  try decide
private theorem exists_416 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 416 := by
  refine ⟨5, 829, prime_5.pos, prime_829.pos,
    (Nat.coprime_primes prime_5 prime_829).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_829]
  try decide
private theorem exists_417 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 417 := by
  refine ⟨7, 829, prime_7.pos, prime_829.pos,
    (Nat.coprime_primes prime_7 prime_829).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_829]
  try decide
private theorem exists_418 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 418 := by
  refine ⟨11, 827, prime_11.pos, prime_827.pos,
    (Nat.coprime_primes prime_11 prime_827).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_827]
  try decide
private theorem exists_419 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 419 := by
  refine ⟨11, 829, prime_11.pos, prime_829.pos,
    (Nat.coprime_primes prime_11 prime_829).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_829]
  try decide
private theorem exists_420 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 420 := by
  refine ⟨3, 839, prime_3.pos, prime_839.pos,
    (Nat.coprime_primes prime_3 prime_839).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_839]
  try decide
private theorem exists_421 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 421 := by
  refine ⟨5, 839, prime_5.pos, prime_839.pos,
    (Nat.coprime_primes prime_5 prime_839).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_839]
  try decide
private theorem exists_422 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 422 := by
  refine ⟨7, 839, prime_7.pos, prime_839.pos,
    (Nat.coprime_primes prime_7 prime_839).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_839]
  try decide
private theorem exists_423 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 423 := by
  refine ⟨19, 829, prime_19.pos, prime_829.pos,
    (Nat.coprime_primes prime_19 prime_829).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_19, Nat.totient_prime prime_829]
  try decide
private theorem exists_424 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 424 := by
  refine ⟨11, 839, prime_11.pos, prime_839.pos,
    (Nat.coprime_primes prime_11 prime_839).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_839]
  try decide
private theorem exists_425 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 425 := by
  refine ⟨13, 839, prime_13.pos, prime_839.pos,
    (Nat.coprime_primes prime_13 prime_839).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_839]
  try decide
private theorem exists_426 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 426 := by
  refine ⟨31, 823, prime_31.pos, prime_823.pos,
    (Nat.coprime_primes prime_31 prime_823).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_31, Nat.totient_prime prime_823]
  try decide
private theorem exists_427 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 427 := by
  refine ⟨3, 853, prime_3.pos, prime_853.pos,
    (Nat.coprime_primes prime_3 prime_853).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_853]
  try decide
private theorem exists_428 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 428 := by
  refine ⟨5, 853, prime_5.pos, prime_853.pos,
    (Nat.coprime_primes prime_5 prime_853).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_853]
  try decide
private theorem exists_429 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 429 := by
  refine ⟨3, 857, prime_3.pos, prime_857.pos,
    (Nat.coprime_primes prime_3 prime_857).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_857]
  try decide
private theorem exists_430 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 430 := by
  refine ⟨3, 859, prime_3.pos, prime_859.pos,
    (Nat.coprime_primes prime_3 prime_859).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_859]
  try decide
private theorem exists_431 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 431 := by
  refine ⟨5, 859, prime_5.pos, prime_859.pos,
    (Nat.coprime_primes prime_5 prime_859).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_859]
  try decide
private theorem exists_432 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 432 := by
  refine ⟨3, 863, prime_3.pos, prime_863.pos,
    (Nat.coprime_primes prime_3 prime_863).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_863]
  try decide
private theorem exists_433 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 433 := by
  refine ⟨5, 863, prime_5.pos, prime_863.pos,
    (Nat.coprime_primes prime_5 prime_863).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_863]
  try decide
private theorem exists_434 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 434 := by
  refine ⟨7, 863, prime_7.pos, prime_863.pos,
    (Nat.coprime_primes prime_7 prime_863).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_863]
  try decide
private theorem exists_435 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 435 := by
  refine ⟨13, 859, prime_13.pos, prime_859.pos,
    (Nat.coprime_primes prime_13 prime_859).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_859]
  try decide
private theorem exists_436 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 436 := by
  refine ⟨11, 863, prime_11.pos, prime_863.pos,
    (Nat.coprime_primes prime_11 prime_863).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_863]
  try decide
private theorem exists_437 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 437 := by
  refine ⟨13, 863, prime_13.pos, prime_863.pos,
    (Nat.coprime_primes prime_13 prime_863).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_863]
  try decide
private theorem exists_438 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 438 := by
  refine ⟨19, 859, prime_19.pos, prime_859.pos,
    (Nat.coprime_primes prime_19 prime_859).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_19, Nat.totient_prime prime_859]
  try decide
private theorem exists_439 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 439 := by
  refine ⟨3, 877, prime_3.pos, prime_877.pos,
    (Nat.coprime_primes prime_3 prime_877).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_877]
  try decide
private theorem exists_440 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 440 := by
  refine ⟨5, 877, prime_5.pos, prime_877.pos,
    (Nat.coprime_primes prime_5 prime_877).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_877]
  try decide
private theorem exists_441 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 441 := by
  refine ⟨3, 881, prime_3.pos, prime_881.pos,
    (Nat.coprime_primes prime_3 prime_881).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_881]
  try decide
private theorem exists_442 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 442 := by
  refine ⟨3, 883, prime_3.pos, prime_883.pos,
    (Nat.coprime_primes prime_3 prime_883).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_883]
  try decide
private theorem exists_443 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 443 := by
  refine ⟨5, 883, prime_5.pos, prime_883.pos,
    (Nat.coprime_primes prime_5 prime_883).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_883]
  try decide
private theorem exists_444 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 444 := by
  refine ⟨3, 887, prime_3.pos, prime_887.pos,
    (Nat.coprime_primes prime_3 prime_887).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_887]
  try decide
private theorem exists_445 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 445 := by
  refine ⟨5, 887, prime_5.pos, prime_887.pos,
    (Nat.coprime_primes prime_5 prime_887).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_887]
  try decide
private theorem exists_446 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 446 := by
  refine ⟨7, 887, prime_7.pos, prime_887.pos,
    (Nat.coprime_primes prime_7 prime_887).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_887]
  try decide
private theorem exists_447 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 447 := by
  refine ⟨13, 883, prime_13.pos, prime_883.pos,
    (Nat.coprime_primes prime_13 prime_883).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_883]
  try decide
private theorem exists_448 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 448 := by
  refine ⟨11, 887, prime_11.pos, prime_887.pos,
    (Nat.coprime_primes prime_11 prime_887).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_887]
  try decide
private theorem exists_449 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 449 := by
  refine ⟨13, 887, prime_13.pos, prime_887.pos,
    (Nat.coprime_primes prime_13 prime_887).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_887]
  try decide
private theorem exists_450 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 450 := by
  refine ⟨19, 883, prime_19.pos, prime_883.pos,
    (Nat.coprime_primes prime_19 prime_883).mpr (by decide), ?_⟩
  rw [Nat.totient_prime prime_19, Nat.totient_prime prime_883]
  try decide

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401)
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421)
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441)
  exact exists_block_441_450 n hcut441 hhi

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 →
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n →
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1.H2 := by
  intro h1 h2 n hn _hn1
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a306513_R1_H2_R1
