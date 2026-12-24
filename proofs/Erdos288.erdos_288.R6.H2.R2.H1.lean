import OMAReductions.R_Erdos288_erdos_288_R6_H2_R2

/-!
# A lower bound for the product of primes in a dyadic interval

We adapt the central binomial coefficient argument in `Mathlib.NumberTheory.Bertrand`.
The primorial up to `2 * n / 3` bounds the contribution of the intermediate primes.
Rescaling `bertrand_main_inequality` bounds the small prime powers, leaving a lower
bound for the product of the primes in `(n, 2 * n]`.
-/

open Finset Nat

-- Keep the contribution of the primes in (n, 2n] in the binomial
-- coefficient argument for Bertrand's postulate.
private theorem dyadic_binom_bound (n : ℕ) (hn : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) *
      (4 ^ (2 * n / 3) * ∏ p ∈ (Icc (n + 1) (2 * n)).filter Nat.Prime, p) := by
  let A := (range (2 * n / 3 + 1)).filter Nat.Prime
  let B := (Icc (n + 1) (2 * n)).filter Nat.Prime
  let S := A ∪ B
  let f := fun p : ℕ => p ^ (centralBinom n).factorization p
  have primeS : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases mem_union.mp hp with h | h <;> exact (mem_filter.mp h).2
  have heq : centralBinom n = ∏ p ∈ S, f p := by
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply Finset.prod_subset
    · intro p hp
      simp only [S, A, B, mem_union, mem_filter, mem_range, mem_Icc] at hp
      rw [mem_range]
      omega
    intro p hp h
    dsimp only [f]
    rw [mem_range] at hp
    by_cases hpr : Nat.Prime p
    · simp only [S, A, B, mem_union, mem_filter, mem_range, mem_Icc, hpr, and_true] at h
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn (by omega : p ≤ n) (by omega),
        pow_zero]
    · rw [factorization_eq_zero_of_not_prime _ hpr, pow_zero]
  have hAB : Disjoint A B := by
    refine disjoint_left.mpr fun p hp hq => ?_
    simp only [A, B, mem_filter, mem_range, mem_Icc] at hp hq
    omega
  rw [heq, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (by omega : 0 < 2 * n)
    rw [Finset.prod_const]
    apply pow_right_mono₀ (by omega : 1 ≤ 2 * n)
    have hc : (Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by simp
    refine le_trans (Finset.card_le_card ?_) hc.le
    intro p hp
    obtain ⟨h, hle⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(primeS p h).pos, hle⟩
  · refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h, hgt⟩ := mem_filter.mp hp
      refine (pow_right_mono₀ (primeS p h).one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp (not_le.mp hgt))
    refine (Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun p hp _ => (primeS p hp).one_lt.le)).trans ?_
    unfold S
    rw [prod_union hAB]
    exact Nat.mul_le_mul_right _ (primorial_le_four_pow (2 * n / 3))

-- Rescaling the numerical estimate from Bertrand's postulate gives
-- enough room for the desired lower bound, using only natural powers.
private theorem dyadic_small_bound (n : ℕ) (hn : 16777216 ≤ n) :
    n * (2 * n) ^ sqrt (2 * n) ≤ 4 ^ (256 * (n / 4096 + 1)) := by
  let m := n / 4096 + 1
  have hm : 4096 ≤ m := by unfold m; omega
  have hnm : n ≤ 4096 * m := by unfold m; omega
  have hbase : n ≤ m ^ 2 := by
    rw [sq]
    exact hnm.trans (Nat.mul_le_mul_right m hm)
  have hs : sqrt (2 * n) ≤ 128 * sqrt (2 * m) := by
    have hpos : 0 < sqrt (2 * m) := Nat.sqrt_pos.mpr (by omega)
    have hlt : sqrt (2 * n) < 64 * (sqrt (2 * m) + 1) := by
      rw [Nat.sqrt_lt', mul_pow]
      have : 2 * m < (sqrt (2 * m) + 1) ^ 2 := Nat.lt_succ_sqrt' _
      omega
    omega
  have hber : m * (2 * m) ^ sqrt (2 * m) ≤ 4 ^ m := by
    refine le_trans ?_ (bertrand_main_inequality (n := m) (by omega))
    exact Nat.le_mul_of_pos_right _ (by positivity)
  calc
    n * (2 * n) ^ sqrt (2 * n)
        ≤ m ^ 256 * ((2 * m) ^ 2) ^ (128 * sqrt (2 * m)) := by
          apply Nat.mul_le_mul
          · exact hbase.trans (pow_right_mono₀ (by omega : 1 ≤ m) (by decide))
          · have h : 2 * n ≤ (2 * m) ^ 2 := by rw [mul_pow]; omega
            exact (Nat.pow_le_pow_left h _).trans
              (pow_right_mono₀ (by omega : 1 ≤ (2 * m) ^ 2) hs)
    _ = (m * (2 * m) ^ sqrt (2 * m)) ^ 256 := by
          rw [mul_pow m, ← pow_mul, ← pow_mul]
          congr 2
          ring
    _ ≤ (4 ^ m) ^ 256 := Nat.pow_le_pow_left hber _
    _ = 4 ^ (256 * (n / 4096 + 1)) := (pow_mul' 4 256 m).symm

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R6_H2_R2.H1 := by
  refine ⟨33554432, ?_⟩
  intro b hb
  let n := b / 2
  have hn : 16777216 ≤ n := by unfold n; omega
  have hsub : (Icc (n + 1) (2 * n)).filter Nat.Prime ⊆
      (Icc (b / 2 + 1) b).filter Nat.Prime := by
    intro p hp
    simp only [n, mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  by_contra! h
  have htop : (∏ p ∈ (Icc (n + 1) (2 * n)).filter Nat.Prime, p) ≤ 2 ^ (b / 4) :=
    (Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => (mem_filter.mp hp).2.one_lt.le)).trans h.le
  apply (Nat.four_pow_lt_mul_centralBinom n (by omega)).not_ge
  calc
    n * centralBinom n
        ≤ n * ((2 * n) ^ sqrt (2 * n) *
            (4 ^ (2 * n / 3) * ∏ p ∈ (Icc (n + 1) (2 * n)).filter Nat.Prime, p)) :=
          Nat.mul_le_mul_left n (dyadic_binom_bound n (by omega))
    _ ≤ 4 ^ (256 * (n / 4096 + 1)) * (4 ^ (2 * n / 3) * 2 ^ (b / 4)) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul (dyadic_small_bound n hn) (Nat.mul_le_mul_left _ htop)
    _ ≤ 4 ^ n := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_mul,
            ← pow_add, ← pow_add]
          apply pow_right_mono₀ (by decide : 1 ≤ (2 : ℕ))
          unfold n at *
          omega
