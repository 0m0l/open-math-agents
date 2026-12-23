import OMAReductions.R_mo_457918_R1
import Mathlib

/-!
Modulus two. The only unit is `1` and `stdAddChar 1 = -1`, so the quantity is
`|sum_{n <= N} omega(n) (-1)^n|` with `N = floor x`. Writing `omega(n)` as a sum over the primes
dividing `n` and swapping the sums gives `sum_{p <= N} g(p)` with
`g(p) = sum_{j <= N/p} ((-1)^p)^j`. Then `g(2) = N/2` and, for odd `p`, `g(p)` is `0` or `-1`.
Hence the total lies in `[-N, N]`, and `N <= x`.
-/

namespace OMA.P_mo_457918_R1_H1

open Finset
open OMA.S_mo_457918 (innerSum)

/-- Alternating sums `sum_{j=1}^M (-1)^j` are `0` or `-1`. -/
lemma alt_sum (M : ℕ) : ∑ j ∈ Icc 1 M, ((-1 : ℤ) ^ j) = if Even M then 0 else -1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    rcases Nat.even_or_odd M with h | h
    · simp [h, pow_succ, Nat.even_add_one, h.neg_one_pow]
    · simp [Nat.not_even_iff_odd.2 h, pow_succ, Nat.even_add_one, h.neg_one_pow]

/-- The multiples of `p` in `[1, N]` are `p * j` for `j` in `[1, N / p]`. -/
lemma filter_dvd_Icc (N p : ℕ) (hp : 0 < p) :
    (Icc 1 N).filter (fun n => p ∣ n) = (Icc 1 (N / p)).image (fun j => p * j) := by
  ext n
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, j, rfl⟩
    exact ⟨j, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h1), (Nat.le_div_iff_mul_le hp).2 (by rwa [mul_comm])⟩, rfl⟩
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hp h1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).1 h2⟩, dvd_mul_right p j⟩

/-- The contribution of one prime `p`. -/
lemma g_eq (N p : ℕ) (hp : 0 < p) :
    ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), ((-1 : ℤ) ^ n) =
      ∑ j ∈ Icc 1 (N / p), ((-1 : ℤ) ^ p) ^ j := by
  rw [filter_dvd_Icc N p hp, sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h]
  exact sum_congr rfl fun j _ => pow_mul _ _ _

lemma g_bounds (N p : ℕ) (hp : p.Prime) :
    -1 ≤ ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), ((-1 : ℤ) ^ n) ∧
    ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), ((-1 : ℤ) ^ n) ≤ (if p = 2 then (N : ℤ) else 0) := by
  rw [g_eq N p hp.pos]
  by_cases h2 : p = 2
  · subst h2
    rw [if_pos rfl, show ∑ j ∈ Icc 1 (N / 2), ((-1 : ℤ) ^ 2) ^ j = ((N / 2 : ℕ) : ℤ) by simp]
    exact ⟨by omega, by exact_mod_cast Nat.div_le_self N 2⟩
  · rw [if_neg h2, Odd.neg_one_pow (hp.odd_of_ne_two h2), alt_sum]
    split_ifs <;> norm_num

/-- `|sum_{n <= N} omega(n) (-1)^n| <= N`. -/
lemma main_bound (N : ℕ) :
    |∑ n ∈ Icc 1 N, ((n.primeFactors.card : ℤ) * (-1 : ℤ) ^ n)| ≤ N := by
  have hswap : ∑ n ∈ Icc 1 N, ((n.primeFactors.card : ℤ) * (-1 : ℤ) ^ n) =
      ∑ p ∈ (Icc 1 N).filter Nat.Prime,
        ∑ n ∈ (Icc 1 N).filter (fun n => p ∣ n), ((-1 : ℤ) ^ n) := by
    have h1 : ∀ n, ((n.primeFactors.card : ℤ) * (-1 : ℤ) ^ n) =
        ∑ _p ∈ n.primeFactors, ((-1 : ℤ) ^ n) := by
      intro n
      rw [sum_const, nsmul_eq_mul]
    simp_rw [h1]
    apply Finset.sum_comm'
    intro n p
    simp only [mem_Icc, mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hp, hpn, _⟩
      exact ⟨⟨⟨hn1, hnN⟩, hpn⟩, ⟨hp.one_lt.le, (Nat.le_of_dvd (by omega) hpn).trans hnN⟩, hp⟩
    · rintro ⟨⟨⟨hn1, hnN⟩, hpn⟩, _, hp⟩
      exact ⟨⟨hn1, hnN⟩, hp, hpn, by omega⟩
  rw [hswap, abs_le]
  have hcard : (((Icc 1 N).filter Nat.Prime).card : ℤ) ≤ N := by
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  constructor
  · calc -(N : ℤ) ≤ -(((Icc 1 N).filter Nat.Prime).card : ℤ) := by omega
      _ = ∑ _p ∈ (Icc 1 N).filter Nat.Prime, (-1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum (fun p hp => (g_bounds N p (mem_filter.mp hp).2).1)
  · calc _ ≤ ∑ p ∈ (Icc 1 N).filter Nat.Prime, (if p = 2 then (N : ℤ) else 0) :=
          sum_le_sum (fun p hp => (g_bounds N p (mem_filter.mp hp).2).2)
      _ ≤ N := by
          rw [sum_ite_eq']
          split_ifs <;> omega

lemma char_two (n : ℕ) : ZMod.stdAddChar ((n : ZMod 2)) = ((-1 : ℂ)) ^ n := by
  have h := ZMod.stdAddChar_coe (N := 2) (n : ℤ)
  simp only [Int.cast_natCast] at h
  rw [h, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem test_H1 : ∀ (x : ℝ), (2 : ℝ) ≤ Real.sqrt x →
    ‖∑ a : (ZMod 2)ˣ, ZMod.stdAddChar (↑(a⁻¹) : ZMod 2) * innerSum x (a : ZMod 2)‖ ≤ x := by
  intro x hx
  have hx0 : 0 ≤ x := (Real.sqrt_pos.1 (by linarith)).le
  have hu : ∀ a : (ZMod 2)ˣ, (a : ZMod 2) = 1 := by decide
  have hsum : ∑ a : (ZMod 2)ˣ, ZMod.stdAddChar (↑(a⁻¹) : ZMod 2) * innerSum x (a : ZMod 2) =
      ZMod.stdAddChar (1 : ZMod 2) * innerSum x (1 : ZMod 2) := by
    rw [sum_congr rfl (fun a _ => by rw [hu a, hu a⁻¹]), sum_const, card_univ,
      ZMod.card_units_eq_totient, Nat.totient_two, one_smul]
  have hinner : innerSum x (1 : ZMod 2) =
      ((∑ n ∈ Icc 1 ⌊x⌋₊, ((n.primeFactors.card : ℤ) * (-1 : ℤ) ^ n) : ℤ) : ℂ) := by
    unfold innerSum
    push_cast
    refine sum_congr rfl (fun n _ => ?_)
    rw [mul_one, char_two, ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors,
      List.card_toFinset]
  have hone' : ZMod.stdAddChar (1 : ZMod 2) = -1 := by simpa using char_two 1
  rw [hsum, hinner, hone', norm_mul, norm_neg, norm_one, one_mul, Complex.norm_intCast]
  refine le_trans ?_ (Nat.floor_le hx0)
  rw [← Int.cast_abs]
  exact_mod_cast main_bound _

end OMA.P_mo_457918_R1_H1

theorem OMA.solution : OMA.R_mo_457918_R1.H1 := OMA.P_mo_457918_R1_H1.test_H1
