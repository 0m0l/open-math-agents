import OMAReductions.R_Erdos893_erdos_893_R1
import Mathlib

-- Credit: @TheBeems
/-!
# Odd-divisor concentration for Mersenne divisor sums

For every odd divisor `d` of `k`, the number `2^(k/d)+1` is a distinct
nontrivial divisor of `2^k+1`. The coprime factorization of `2^(2k)-1`
therefore increases its divisor count by at least one plus the number
of odd divisors of `k`. Doubling the indices gives the required bound
whenever at least half the lower sum comes from indices with enough
odd divisors. The remaining cases concern concentration on powers of
two and on the other indices with few odd divisors.

Ken Saso, *A uniform lower bound for the doubling ratio of
Σ τ(2ᵏ−1)*, §5, https://hexagonmath.org/pdf/2611.01162v1, uses a stronger
pointwise estimate from Bang–Zsigmondy. The direct divisor map here
suffices for the stated reduction. The bridge to the parent's prime
factorization sums follows the merged proof of its first hypothesis.
-/

namespace OMA.R_Erdos893_erdos_893_R1_H2_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma BigOperators

/-- Positive odd divisors of the index. -/
private def oddDivisors (k : ℕ) : Finset ℕ := k.divisors.filter Odd

private def weight (k : ℕ) : ℕ := σ 0 ((2 : ℕ)^k - 1)

private theorem odd_divisors_nonempty {k : ℕ} (hk : 0 < k) : 1 ≤ (oddDivisors k).card := by
  apply Finset.card_pos.mpr
  refine ⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd k, hk.ne'⟩, ?_⟩⟩
  decide

private theorem plus_divisor_bound {k : ℕ} (hk : 0 < k) :
    (oddDivisors k).card + 1 ≤ σ 0 ((2 : ℕ)^k + 1) := by
  classical
  let g : ℕ → ℕ := fun d => 2^(k/d) + 1
  have hg (d : ℕ) (hd : d ∈ oddDivisors k) : g d ∈ ((2 : ℕ)^k + 1).divisors := by
    obtain ⟨hdK, hdO⟩ := Finset.mem_filter.mp hd
    have hdDiv := Nat.dvd_of_mem_divisors hdK
    have hpow := hdO.nat_add_dvd_pow_add_pow (x := (2 : ℕ)^(k/d)) (y := 1)
    rw [one_pow, ← pow_mul, Nat.div_mul_cancel hdDiv] at hpow
    exact Nat.mem_divisors.mpr ⟨hpow, Nat.succ_ne_zero (2^k)⟩
  have hinj : Set.InjOn g ↑(oddDivisors k) := by
    intro a ha b hb he
    have haM : a ∈ k.divisors := (Finset.mem_filter.mp (show a ∈ oddDivisors k from ha)).1
    have hbM : b ∈ k.divisors := (Finset.mem_filter.mp (show b ∈ oddDivisors k from hb)).1
    have haD := Nat.dvd_of_mem_divisors haM
    have hbD := Nat.dvd_of_mem_divisors hbM
    have hpos : 0 < k / a := Nat.div_pos (Nat.le_of_dvd hk haD) (Nat.pos_of_mem_divisors haM)
    have hpow : (2 : ℕ)^(k/a) = (2 : ℕ)^(k/b) := by dsimp [g] at he; omega
    have hquot := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) hpow
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      k / a * a = k := Nat.div_mul_cancel haD
      _ = k / b * b := (Nat.div_mul_cancel hbD).symm
      _ = k / a * b := by rw [hquot]
  have hn : 1 ∉ (oddDivisors k).image g := by
    intro he
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp he
    have hpos : 0 < (2 : ℕ)^(k/d) := by positivity
    dsimp [g] at hd
    omega
  have hsub : insert 1 ((oddDivisors k).image g) ⊆ ((2 : ℕ)^k + 1).divisors := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hij
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, Nat.succ_ne_zero (2^k)⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hij
      exact hg d hd
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem hn, Finset.card_image_of_injOn hinj, ← sigma_zero_apply] at hcard

private theorem double_weight {k : ℕ} (hk : 0 < k) :
    ((oddDivisors k).card + 1) * weight k ≤ weight (2*k) := by
  let a := (2 : ℕ)^k - 1
  have hpow := Nat.one_lt_two_pow (n := k) hk.ne'
  have haEq : (2 : ℕ)^k = a + 1 := by dsimp [a]; omega
  obtain ⟨m, hm⟩ := dvd_pow_self (2 : ℕ) hk.ne'
  have ho : Odd a := by
    refine ⟨m-1, ?_⟩
    dsimp [a]
    omega
  have hc : a.Coprime ((2 : ℕ)^k + 1) := by
    rw [haEq, add_assoc, show (1+1 : ℕ) = 2 by decide, Nat.coprime_self_add_right]
    exact (Nat.coprime_two_left.mpr ho).symm
  have hsplit : (2 : ℕ)^(2*k) - 1 = a * (2^k + 1) := by
    rw [mul_comm 2 k, pow_mul, haEq, pow_two]
    have h : (a+1)*(a+1) = a*(a+1+1)+1 := by ring
    rw [h, Nat.add_sub_cancel]
  simp only [weight]
  rw [hsplit, isMultiplicative_sigma.map_mul_of_coprime hc, mul_comm (σ 0 a)]
  exact Nat.mul_le_mul_right _ (plus_divisor_bound hk)

private theorem sum_doubled_le {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 n) :
    (∑ k ∈ S, weight (2*k)) ≤ Erdos893.f (2*n) := by
  let e : ℕ ↪ ℕ := ⟨fun k => 2*k, by intro x y he; change 2*x = 2*y at he; omega⟩
  have hmap : S.map e ⊆ Icc 1 (2*n) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp (hS hj)
    exact Finset.mem_Icc.mpr ⟨by change 1 ≤ 2*j; omega, by change 2*j ≤ 2*n; omega⟩
  calc
    (∑ k ∈ S, weight (2*k)) = ∑ k ∈ S.map e, weight k := by
      rw [Finset.sum_map] <;> rfl
    _ ≤ Erdos893.f (2*n) := Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => Nat.zero_le _)

private theorem twice_total (n : ℕ) : 2 * Erdos893.f n ≤ Erdos893.f (2*n) := by
  calc
    2 * Erdos893.f n = ∑ k ∈ Icc 1 n, 2 * weight k := by
      unfold Erdos893.f weight
      rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Icc 1 n, weight (2*k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk0 := (Finset.mem_Icc.mp hk).1
      have hl := odd_divisors_nonempty (show 0 < k by omega)
      exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ (oddDivisors k).card + 1)).trans
        (double_weight (by omega))
    _ ≤ Erdos893.f (2*n) := sum_doubled_le (fun _ h => h)

/-- Weight on indices with only one odd divisor. -/
private def dyadicWeight (n : ℕ) : ℕ :=
  ∑ k ∈ (Icc 1 n).filter (fun k => (oddDivisors k).card ≤ 1), weight k

/-- Weight on other indices whose odd-divisor count is below the cutoff. -/
private def fewDivisorWeight (M n : ℕ) : ℕ :=
  ∑ k ∈ (Icc 1 n).filter (fun k => 1 < (oddDivisors k).card ∧
    (oddDivisors k).card < 2*(M+1)), weight k

private theorem dispersed_bound {M n : ℕ} (hD : 4 * dyadicWeight n ≤ Erdos893.f n)
    (hF : 4 * fewDivisorWeight M n ≤ Erdos893.f n) :
    (M+1) * Erdos893.f n ≤ Erdos893.f (2*n) := by
  classical
  let S := Icc 1 n
  let A := S.filter fun k => (oddDivisors k).card ≤ 1
  let B := S.filter fun k => 1 < (oddDivisors k).card ∧ (oddDivisors k).card < 2*(M+1)
  let C := S.filter fun k => 2*(M+1) ≤ (oddDivisors k).card
  have hU : A ∪ B ∪ C = S := by
    ext k
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h₁ : (oddDivisors k).card ≤ 1
      · exact Or.inl (Or.inl ⟨h, h₁⟩)
      by_cases h₂ : (oddDivisors k).card < 2*(M+1)
      · exact Or.inl (Or.inr ⟨h, Nat.lt_of_not_ge h₁, h₂⟩)
      · exact Or.inr ⟨h, Nat.le_of_not_gt h₂⟩
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k ha hb
    have hh := (Finset.mem_filter.mp ha).2
    have hh' := (Finset.mem_filter.mp hb).2.1
    omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro k hab hc
    have hh := (Finset.mem_filter.mp hc).2
    rcases Finset.mem_union.mp hab with h | h
    · have h' := (Finset.mem_filter.mp h).2
      omega
    · have h' := (Finset.mem_filter.mp h).2.2
      omega
  have hpart : Erdos893.f n = dyadicWeight n + fewDivisorWeight M n + ∑ k ∈ C, weight k := by
    change (∑ k ∈ S, weight k) = (∑ k ∈ A, weight k) + (∑ k ∈ B, weight k) + _
    calc
      (∑ k ∈ S, weight k) = ∑ k ∈ A ∪ B ∪ C, weight k :=
        congrArg (fun T : Finset ℕ => ∑ k ∈ T, weight k) hU.symm
      _ = _ := by rw [Finset.sum_union hABC, Finset.sum_union hAB]
  have hsize : Erdos893.f n ≤ 2 * (∑ k ∈ C, weight k) := by omega
  calc
    (M+1) * Erdos893.f n ≤ (M+1) * (2 * ∑ k ∈ C, weight k) := Nat.mul_le_mul_left _ hsize
    _ = ∑ k ∈ C, (2*(M+1)) * weight k := by rw [← mul_assoc, mul_comm (M+1) 2, Finset.mul_sum]
    _ ≤ ∑ k ∈ C, weight (2*k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hkS, hkC⟩ := Finset.mem_filter.mp hk
      have hk1 := (Finset.mem_Icc.mp (show k ∈ Icc 1 n from hkS)).1
      exact (Nat.mul_le_mul_right _ (by omega : 2*(M+1) ≤ (oddDivisors k).card + 1)).trans
        (double_weight (by omega))
    _ ≤ Erdos893.f (2*n) := sum_doubled_le (fun _ hk => (Finset.mem_filter.mp hk).1)

private theorem weight_sum (n : ℕ) :
    Erdos893.f n = ∑ k ∈ Icc 1 n, ∏ p ∈ (2 ^ k - 1).primeFactors,
      ((2 ^ k - 1).factorization p + 1) := by
  unfold Erdos893.f
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [sigma_zero_apply, Nat.card_divisors]
  have := Nat.one_lt_two_pow (n := k) (by have := (Finset.mem_Icc.mp hk).1; omega)
  omega

private theorem upper_sum (n : ℕ) :
    Erdos893.f (2*n) = Erdos893.f n + ∑ k ∈ Icc (n+1) (2*n),
      ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1) := by
  rw [weight_sum, weight_sum]
  rw [show Icc (n+1) (2*n) = Ioc n (2*n) by ext k; simp only [mem_Icc, mem_Ioc]; omega,
    show Icc 1 (2*n) = Ioc 0 (2*n) by ext k; simp only [mem_Icc, mem_Ioc]; omega,
    show Icc 1 n = Ioc 0 n by ext k; simp only [mem_Icc, mem_Ioc]; omega]
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le n) (by omega : n ≤ 2*n)]

/-- The first residual concerns concentration on powers of two. -/
def H1 : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    Erdos893.f n < 4 * dyadicWeight n → (M+1) * Erdos893.f n ≤ Erdos893.f (2*n)

/-- With the contribution from powers of two controlled, only concentration on
the other indices with fewer than `2*(M+1)` odd divisors remains. -/
def H2 : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    4 * dyadicWeight n ≤ Erdos893.f n → Erdos893.f n < 4 * fewDivisorWeight M n →
    (M+1) * Erdos893.f n ≤ Erdos893.f (2*n)

theorem main : H1 → H2 → OMA.R_Erdos893_erdos_893_R1.H2 := by
  intro h1 h2 M
  have convert_bound (n : ℕ) (h : (M+1) * Erdos893.f n ≤ Erdos893.f (2*n)) :
      M * (∑ k ∈ Icc 1 n, ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1)) ≤
        ∑ k ∈ Icc (n+1) (2*n), ∏ p ∈ (2 ^ k - 1).primeFactors, ((2 ^ k - 1).factorization p + 1) := by
    rw [← weight_sum]
    rw [upper_sum, Nat.add_mul, one_mul] at h
    omega
  by_cases hM : 2 ≤ M
  · obtain ⟨N₁, hN₁⟩ := h1 M hM
    obtain ⟨N₂, hN₂⟩ := h2 M hM
    refine ⟨max N₁ N₂, fun n hn => convert_bound n ?_⟩
    by_cases hD : 4 * dyadicWeight n ≤ Erdos893.f n
    · by_cases hF : 4 * fewDivisorWeight M n ≤ Erdos893.f n
      · exact dispersed_bound hD hF
      · exact hN₂ n ((le_max_right _ _).trans hn) hD (lt_of_not_ge hF)
    · exact hN₁ n ((le_max_left _ _).trans hn) (lt_of_not_ge hD)
  · refine ⟨0, fun n _ => convert_bound n ?_⟩
    exact (Nat.mul_le_mul_right _ (by omega : M+1 ≤ 2)).trans (twice_total n)

end OMA.R_Erdos893_erdos_893_R1_H2_R2
