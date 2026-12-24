import OMAReductions.R_oeis_a151819_R1_H2_R1
import Mathlib.NumberTheory.Bertrand

-- Step oeis-a151819.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a151819.R1.H2.R1
-- Credit: @vadimloginov
-- H1 := ∀ p : ℕ, p.Prime → 5 ≤ p →   ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ 2 * p - 2

/-! Two primes in (n, 2n] for n ≥ 512, adapted from Mathlib's proof of Bertrand's postulate
(an extra factor 2n in the central binomial bound). Apply with n = p - 1; small p by a chain
of primes 7, 11, 13, 23, 43, 83, 163, 317, 631. -/


namespace OMA.A151819Step

open Real in
theorem real_ineq {x : ℝ} (x_large : (512 : ℝ) ≤ x) :
    x * (2 * x) * (2 * x) ^ √(2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x => log x + log (2 * x) + √(2 * x) * log (2 * x) - log 4 / 3 * x
  have hf' : ∀ x, 0 < x → 0 < x * (2 * x) * (2 * x) ^ √(2 * x) / 4 ^ (x / 3) := fun x h =>
    div_pos (mul_pos (mul_pos h (mul_pos two_pos h)) (rpow_pos_of_pos (mul_pos two_pos h) _))
      (rpow_pos_of_pos four_pos _)
  have hf : ∀ x, 0 < x → f x = log (x * (2 * x) * (2 * x) ^ √(2 * x) / 4 ^ (x / 3)) := by
    intro x h5
    have h6 := mul_pos (zero_lt_two' ℝ) h5
    have h7 := rpow_pos_of_pos h6 (√(2 * x))
    rw [log_div (mul_pos (mul_pos h5 h6) h7).ne' (rpow_pos_of_pos four_pos _).ne',
      log_mul (mul_pos h5 h6).ne' h7.ne', log_mul h5.ne' h6.ne',
      log_rpow h6, log_rpow zero_lt_four, ← mul_div_right_comm, ← mul_div, mul_comm x]
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  rw [← div_le_one (rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div, ← rpow_sub four_pos, ←
    mul_div 2 x, mul_div_left_comm, ← mul_one_sub, (by norm_num1 : (1 : ℝ) - 2 / 3 = 1 / 3),
    mul_one_div, ← log_nonpos_iff (hf' x h5).le, ← hf x h5]
  have h : ConcaveOn ℝ (Set.Ioi 0.5) f := by
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · apply ConcaveOn.add
        · exact strictConcaveOn_log_Ioi.concaveOn.subset
            (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5)
        refine (strictConcaveOn_log_Ioi.concaveOn.comp_linearMap
          ((2 : ℝ) • LinearMap.id)).subset ?_ (convex_Ioi 0.5)
        intro y hy
        simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul] at hy ⊢
        linarith
      convert!
        ((strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap ((2 : ℝ) • LinearMap.id)))
        using 1
      ext x
      simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, smul_eq_mul]
      rw [← mul_lt_mul_iff_right₀ (two_pos)]
      norm_num1
      rfl
    apply ConvexOn.smul
    · refine div_nonneg (log_nonneg (by norm_num1)) (by norm_num1)
    · exact convexOn_id (convex_Ioi (0.5 : ℝ))
  suffices ∃ x1 x2, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (h.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
  refine ⟨18, 512, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
  · have : √(2 * 18 : ℝ) = 6 := (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonneg_iff (by positivity), this, one_le_div (by norm_num1)]
    norm_num1
  · have : √(2 * 512 : ℝ) = 32 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    rw [hf _ (by norm_num1), log_nonpos_iff (hf' _ (by norm_num1)).le, this,
        div_le_one (by positivity)]
    have e4 : (4 : ℝ) ^ ((512 : ℝ) / 3) = 2 ^ ((1024 : ℝ) / 3) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
      norm_num
    have e2 : (2 : ℝ) ^ (339 : ℝ) ≤ 2 ^ ((1024 : ℝ) / 3) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [e4]
    refine le_trans (le_of_eq ?_) e2
    rw [show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, rpow_natCast,
      show (339 : ℝ) = ((339 : ℕ) : ℝ) by norm_num, rpow_natCast]
    rw [show (339 : ℕ) = 9 + 10 + 10 * 32 by rfl, pow_add, pow_add, pow_mul]
    norm_num

theorem nat_ineq {n : ℕ} (n_large : 512 ≤ n) :
    n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
  refine _root_.trans ?_ (real_ineq (by exact_mod_cast n_large))
  gcongr
  · have n2_pos : 0 < 2 * n := by positivity
    exact mod_cast n2_pos
  · exact_mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num1
  · exact Nat.cast_div_le.trans (by norm_cast)

theorem prod_small_le (n : ℕ) (n_large : 2 < n) :
    ∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (Nat.centralBinom n).factorization p ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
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

theorem two_primes (n : ℕ) (hn : 512 ≤ n) (q : ℕ) :
    ∃ p, p.Prime ∧ n < p ∧ p ≤ 2 * n ∧ p ≠ q := by
  by_contra! H
  have hz : ∀ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), p ≠ q →
      p ^ (Nat.centralBinom n).factorization p = 1 := by
    intro p hp hpq
    rw [Finset.mem_Ico] at hp
    by_cases hpp : p.Prime
    · by_cases hpn : p ≤ n
      · rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hpn
          (by omega), pow_zero]
      · exact absurd (H p hpp (by omega) (by omega)) hpq
    · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, pow_zero]
  have hIco : ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1),
      p ^ (Nat.centralBinom n).factorization p ≤ 2 * n := by
    by_cases hq : q ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1)
    · rw [Finset.prod_eq_single_of_mem q hq hz]
      exact Nat.pow_factorization_choose_le (by omega)
    · rw [Finset.prod_eq_one (fun p hp => hz p hp (fun h => hq (h ▸ hp)))]
      omega
  have key : Nat.centralBinom n ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) := by
    calc Nat.centralBinom n
        = ∏ p ∈ Finset.range (2 * n + 1), p ^ (Nat.centralBinom n).factorization p :=
          (Nat.prod_pow_factorization_centralBinom n).symm
      _ = (∏ p ∈ Finset.range (2 * n / 3 + 1), p ^ (Nat.centralBinom n).factorization p) *
          ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1),
            p ^ (Nat.centralBinom n).factorization p :=
          (Finset.prod_range_mul_prod_Ico _ (by omega)).symm
      _ ≤ _ := Nat.mul_le_mul (prod_small_le n (by omega)) hIco
  have h4 := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have h5 := nat_ineq hn
  have h6 := Nat.mul_le_mul_left n key
  have h7 : n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n)) =
      n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by ring
  omega

end OMA.A151819Step

theorem OMA.solution : OMA.R_oeis_a151819_R1_H2_R1.H1 := by
  intro p hp h5
  by_cases hl : 513 ≤ p
  · obtain ⟨q, hq, h1, h2, h3⟩ := OMA.A151819Step.two_primes (p - 1) (by omega) p
    exact ⟨q, hq, by omega, by omega⟩
  by_cases h7 : p < 7
  · exact ⟨7, by norm_num, by omega, by omega⟩
  by_cases h11 : p < 11
  · exact ⟨11, by norm_num, by omega, by omega⟩
  by_cases h13 : p < 13
  · exact ⟨13, by norm_num, by omega, by omega⟩
  by_cases h23 : p < 23
  · exact ⟨23, by norm_num, by omega, by omega⟩
  by_cases h43 : p < 43
  · exact ⟨43, by norm_num, by omega, by omega⟩
  by_cases h83 : p < 83
  · exact ⟨83, by norm_num, by omega, by omega⟩
  by_cases h163 : p < 163
  · exact ⟨163, by norm_num, by omega, by omega⟩
  by_cases h317 : p < 317
  · exact ⟨317, by norm_num, by omega, by omega⟩
  exact ⟨631, by norm_num, by omega, by omega⟩
