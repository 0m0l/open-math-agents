import OMAReductions.R_oeis_a235923_R1_H1_R1
import Mathlib.NumberTheory.Bertrand

-- Credit: @damred
-- Adapt the central binomial coefficient argument in Mathlib.NumberTheory.Bertrand.
-- Retain a factor of 2n for each prime in (n, 2n], then use Bertrand's
-- numerical inequality at a smaller scale to absorb these extra factors.

open Nat Finset

private theorem binomBound (n : ℕ) (hn : 2 < n) :
    centralBinom n ≤ (2*n)^(primeCounting (2*n) - primeCounting n + sqrt (2*n)) *
      4^(2*n/3) := by
  let f := fun p : ℕ => p ^ (centralBinom n).factorization p
  have cap (p : ℕ) : f p ≤ 2*n := pow_factorization_choose_le (by omega : 0 < 2*n)
  have sub : primesLE n ⊆ primesLE (2*n) := by
    intro p hp
    exact mem_primesLE.mpr ⟨le_trans (le_of_mem_primesLE hp) (by omega), prime_of_mem_primesLE hp⟩
  have fac : centralBinom n = ∏ p ∈ primesLE (2*n), f p := by
    rw [← n.prod_pow_factorization_centralBinom]
    symm
    apply prod_filter_of_ne
    intro p _ h
    by_contra hp
    exact h (by simp [f, factorization_eq_zero_of_not_prime _ hp])
  have large : ∏ p ∈ primesLE (2*n) \ primesLE n, f p ≤
      (2*n)^(primeCounting (2*n) - primeCounting n) := by
    refine (prod_le_prod' fun p _ => cap p).trans ?_
    rw [prod_const, card_sdiff_of_subset sub, primesLE_card_eq_primeCounting,
      primesLE_card_eq_primeCounting]
  have small : ∏ p ∈ primesLE n with p ≤ sqrt (2*n), f p ≤ (2*n)^sqrt (2*n) := by
    refine (prod_le_prod' fun p _ => cap p).trans ?_
    rw [prod_const]
    apply pow_le_pow_right₀ (by omega : 1 ≤ 2*n)
    apply le_trans (b := (Icc 1 (sqrt (2*n))).card)
    · apply card_le_card
      intro p hp
      obtain ⟨h, h'⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(one_lt_of_mem_primesLE h).le, h'⟩
    · simp
  have medium : ∏ p ∈ primesLE n with ¬ p ≤ sqrt (2*n), f p ≤ 4^(2*n/3) := by
    let s := (primesLE n).filter (fun p => ¬ p ≤ sqrt (2*n))
    have shrink : (∏ p ∈ s, f p) = ∏ p ∈ s with p ≤ 2*n/3, f p := by
      symm
      apply prod_filter_of_ne
      intro p hp h
      by_contra hbig
      have le := le_of_mem_primesLE (mem_filter.mp hp).1
      exact h (by simp [f, factorization_centralBinom_of_two_mul_self_lt_three_mul hn le
        (by omega : 2*n < 3*p)])
    rw [shrink]
    refine le_trans ?_ (primorial_le_four_pow _)
    rw [primorial_eq_prod_primesLE]
    refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h,hs⟩ := mem_filter.mp (mem_filter.mp hp).1
      exact (pow_le_pow_right₀ (one_lt_of_mem_primesLE h).le
        (factorization_choose_le_one (sqrt_lt'.mp (not_le.mp hs)))).trans (pow_one p).le
    · apply prod_le_prod_of_subset_of_one_le'
      · intro p hp
        obtain ⟨h,le⟩ := mem_filter.mp hp
        exact mem_primesLE.mpr ⟨le,prime_of_mem_primesLE (mem_filter.mp h).1⟩
      · exact fun p hp _ => (one_lt_of_mem_primesLE hp).le
  rw [fac, ← prod_sdiff sub, ← prod_filter_mul_prod_filter_not (primesLE n) (· ≤ sqrt (2*n)),
    pow_add, mul_assoc]
  exact Nat.mul_le_mul large (Nat.mul_le_mul small medium)

-- Round down to a multiple of three so that the primorial exponent scales exactly.
private theorem scaled (n : ℕ) (hn : 40000 ≤ n) (d : ℕ) (hd : d ≤ sqrt (2*n)) :
    n * ((2*n)^(d + sqrt (2*n)) * 4^(2*n/3)) ≤ 4^n := by
  let m := 3 * (n/192)
  have hm : 512 ≤ m := by unfold m; omega
  have large : 64*m ≤ n := by unfold m; omega
  have close : n ≤ 65*m := by unfold m; omega
  have base : 2*n ≤ (2*m)^2 := by nlinarith
  let s := sqrt (2*m)
  have hs : 32 ≤ s := le_sqrt'.mpr (by omega)
  have hsq : 2*m < (s+1)^2 := lt_succ_sqrt' _
  have root : sqrt (2*n) < 10*s := by
    apply sqrt_lt'.mpr
    nlinarith
  have powers : n * (2*n)^(d + sqrt (2*n)) ≤ ((2*m)^s)^64 := by
    calc
      _ ≤ (2*m)^2 * ((2*m)^2)^(d + sqrt (2*n)) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left base _)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add, ← pow_mul]
        exact pow_le_pow_right₀ (by omega : 1 ≤ 2*m) (by omega)
  have bound : (2*m)^s * 4^(2*m/3) ≤ 4^m := by
    refine le_trans ?_ (bertrand_main_inequality hm)
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
  have exp : 2*n/3 ≤ (2*m/3)*64 + (n-64*m) := by unfold m; omega
  rw [← mul_assoc]
  calc
    _ ≤ ((2*m)^s)^64 * 4^((2*m/3)*64 + (n-64*m)) :=
      Nat.mul_le_mul powers (pow_le_pow_right₀ (by decide : 1 ≤ (4:ℕ)) exp)
    _ = ((2*m)^s * 4^(2*m/3))^64 * 4^(n-64*m) := by
      rw [pow_add, pow_mul 4, ← mul_assoc, ← mul_pow]
    _ ≤ (4^m)^64 * 4^(n-64*m) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound _)
    _ = 4^n := by rw [← pow_mul, ← pow_add, show m*64 + (n-64*m) = n by omega]

theorem OMA.solution : OMA.R_oeis_a235923_R1_H1_R1.H1 := by
  refine ⟨80000, ?_⟩
  intro x hx
  let n := x/2
  have hn : 40000 ≤ n := by unfold n; omega
  have hm := Nat.monotone_primeCounting (show 2*n ≤ x by unfold n; omega)
  by_contra! h
  have hd : primeCounting (2*n) - primeCounting n ≤ sqrt (2*n) := by
    apply le_sqrt'.mpr
    have le : primeCounting (2*n) - primeCounting n ≤ primeCounting x - primeCounting (x/2) :=
      Nat.sub_le_sub_right hm _
    have := Nat.pow_le_pow_left le 2
    unfold n at *
    omega
  exact (Nat.four_pow_lt_mul_centralBinom n (by omega)).not_ge
    ((Nat.mul_le_mul_left n (binomBound n (by omega))).trans (scaled n hn _ hd))
