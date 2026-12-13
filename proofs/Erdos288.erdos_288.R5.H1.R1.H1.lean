import OMAReductions.R_Erdos288_erdos_288_R5_H1_R1
import Mathlib

/-!
# Step H1 of reduction Erdos288.erdos_288.R5.H1.R1

Erdős's proof of Bertrand's postulate, keeping the primes of `(n, 2n]`, bounds the central
binomial coefficient by `(2n)^√(2n) · 4^(2n/3) · P`, where `P` is the product of those primes.
With `4^n < n · C(2n, n)` this gives `log P > (2/3) n log 2 - log n - √(2n) log (2n)`.
Writing `2n = t^4` and using `log t ≤ t - 1`, the right side beats `(2n+1)/4 · log 2` once
`t ≥ 100`. For `b = 2n` or `2n + 1` the primes of `(n, 2n]` lie in `(b/2, b]`.
-/

namespace E288H1


/-- Central binomial coefficient bound with the primes of `(n, 2n]` kept (Erdős's proof of
Bertrand's postulate, as in Mathlib's `centralBinom_le_of_no_bertrand_prime`). -/
theorem centralBinom_le (n : ℕ) (n_large : 2 < n) :
    Nat.centralBinom n ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
  let f : ℕ → ℕ := fun x => x ^ (Nat.centralBinom n).factorization x
  have h1 : (∏ p ∈ Finset.range (2 * n / 3 + 1), f p) *
      (∏ p ∈ Finset.Ico (2 * n / 3 + 1) (n + 1), f p) *
      (∏ p ∈ Finset.Ico (n + 1) (2 * n + 1), f p) = Nat.centralBinom n := by
    rw [Finset.range_eq_Ico, Finset.prod_Ico_consecutive _ (by omega) (by omega),
      Finset.prod_Ico_consecutive _ (by omega) (by omega), ← Finset.range_eq_Ico]
    exact Nat.prod_pow_factorization_centralBinom n
  have h2 : ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (n + 1), f p = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rw [Finset.mem_Ico] at hp
    by_cases hpp : p.Prime
    · show p ^ (Nat.centralBinom n).factorization p = 1
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul n_large (by omega)
        (by omega), pow_zero]
    · show p ^ (Nat.centralBinom n).factorization p = 1
      rw [Nat.factorization_eq_zero_of_not_prime _ hpp, pow_zero]
  have h3 : ∏ p ∈ Finset.Ico (n + 1) (2 * n + 1), f p ≤
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
    have hset : Finset.Ico (n + 1) (2 * n + 1) = Finset.Ioc n (2 * n) := by
      ext p
      simp only [Finset.mem_Ico, Finset.mem_Ioc]
      omega
    rw [hset, ← Finset.prod_filter_mul_prod_filter_not (Finset.Ioc n (2 * n)) Nat.Prime]
    have hnp : ∏ p ∈ (Finset.Ioc n (2 * n)).filter (fun p => ¬ p.Prime), f p = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      simp only [Finset.mem_filter] at hp
      show p ^ (Nat.centralBinom n).factorization p = 1
      rw [Nat.factorization_eq_zero_of_not_prime _ hp.2, pow_zero]
    rw [hnp, mul_one]
    apply Finset.prod_le_prod'
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    show p ^ (Nat.centralBinom n).factorization p ≤ p
    have hle : (Nat.centralBinom n).factorization p ≤ 1 := by
      unfold Nat.centralBinom
      apply Nat.factorization_choose_le_one
      have : n + 1 ≤ p := hp.1.1
      nlinarith
    calc p ^ (Nat.centralBinom n).factorization p ≤ p ^ 1 :=
          Nat.pow_le_pow_right hp.2.pos hle
      _ = p := pow_one p
  have h0 : ∏ p ∈ Finset.range (2 * n / 3 + 1), f p ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    have n_pos : 0 < n := by omega
    have n2_pos : 1 ≤ 2 * n := by omega
    let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h
      dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  calc Nat.centralBinom n = (∏ p ∈ Finset.range (2 * n / 3 + 1), f p) *
      (∏ p ∈ Finset.Ico (2 * n / 3 + 1) (n + 1), f p) *
      (∏ p ∈ Finset.Ico (n + 1) (2 * n + 1), f p) := h1.symm
    _ ≤ ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) * 1 *
        ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
      rw [h2]
      exact Nat.mul_le_mul (Nat.mul_le_mul h0 le_rfl) h3
    _ = (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by ring


theorem nat_step (n : ℕ) (hn : 50000000 ≤ n) :
    2 ^ (2 * n + 1) ≤ (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) ^ 4 := by
  set Q : ℕ := ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p with hQ
  have hQpos : 0 < Q := Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos
  have key : 4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * Q) :=
    lt_of_lt_of_le (Nat.four_pow_lt_mul_centralBinom n (by omega))
      (Nat.mul_le_mul_left n (centralBinom_le n (by omega)))
  have keyR : (4 : ℝ) ^ n < (n : ℝ) * (((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) *
      (4 : ℝ) ^ (2 * n / 3) * (Q : ℝ)) := by
    exact_mod_cast key
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hlog := Real.log_lt_log (by positivity) keyR
  rw [Real.log_pow, Real.log_mul hn0.ne' (by positivity), Real.log_mul (by positivity) hQ0.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hsqrt : (Nat.sqrt (2 * n) : ℝ) ≤ √(2 * n) := by
    have := Real.nat_sqrt_le_real_sqrt (a := 2 * n)
    push_cast at this
    exact this
  have hdiv : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * n / 3 := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3)
    push_cast at this
    exact this
  have hnbig : (50000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2n : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have e2n : (((2 * n : ℕ) : ℝ)) = 2 * (n : ℝ) := by push_cast; ring
  rw [e2n] at hlog
  have t1 : (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * n) ≤ √(2 * n) * Real.log (2 * n) :=
    mul_le_mul_of_nonneg_right hsqrt hl2n
  have t2 : ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 ≤ 2 * n / 3 * Real.log 4 :=
    mul_le_mul_of_nonneg_right hdiv hl4
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  set s : ℝ := √(2 * (n : ℝ)) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  set t : ℝ := √s with ht_def
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = s := Real.sq_sqrt hs0
  have hs_big : 10000 ≤ s := by nlinarith
  have ht_big : 100 ≤ t := by nlinarith
  have ht4 : t ^ 4 = 2 * (n : ℝ) := by rw [← hs2, ← ht2]; ring
  have hlogt : Real.log (2 * n) = 4 * Real.log t := by
    rw [← ht4, Real.log_pow]; norm_num
  have hlt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hL : Real.log (2 * n) ≤ 4 * t := by linarith
  have hln : Real.log n ≤ Real.log (2 * n) := Real.log_le_log hn0 (by linarith)
  have t3 : s * Real.log (2 * n) ≤ s * (4 * t) := mul_le_mul_of_nonneg_left hL hs0
  have hst : s * (4 * t) = 4 * t ^ 3 := by rw [← ht2]; ring
  have h1 : 100 * t ≤ t ^ 2 := by nlinarith
  have h2 : 100 * t ^ 2 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
  have h3 : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg ht0 3]
  have hnL2 : (n : ℝ) * 0.6931471803 ≤ n * Real.log 2 :=
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hn0.le
  have hL2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  rw [hlog4] at hlog t2
  have hfin : (2 * (n : ℝ) + 1) * Real.log 2 ≤ 4 * Real.log Q := by
    linarith [hlog, t1, t2, t3, hst, hln, hL, hnL2, hL2, h1, h2, h3, ht4]
  have hR : (2 : ℝ) ^ (2 * n + 1) ≤ (Q : ℝ) ^ 4 := by
    rw [← Real.log_le_log_iff (by positivity) (pow_pos hQ0 4), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  exact_mod_cast hR

end E288H1

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R5_H1_R1.H1 := by
  refine ⟨100000000, fun b hb => ?_⟩
  have hn5 : 50000000 ≤ b / 2 := by omega
  have hNat := E288H1.nat_step (b / 2) hn5
  have hsub : (Finset.Ioc (b / 2) (2 * (b / 2))).filter Nat.Prime ⊆
      (Finset.Ioc (b / 2) b).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have hmono : (∏ p ∈ (Finset.Ioc (b / 2) (2 * (b / 2))).filter Nat.Prime, p) ≤
      ∏ p ∈ (Finset.Ioc (b / 2) b).filter Nat.Prime, p :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le)
  calc 2 ^ b ≤ 2 ^ (2 * (b / 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ _ := hNat
    _ ≤ _ := Nat.pow_le_pow_left hmono 4
