import OMAReductions.R_oeis_a249566_R1

-- Credit: @GusEllerm

namespace Aux_oeis_a249566_R1_H1

open OMA.S_oeis_a249566

lemma chebyshev_centralBinom (m : ℕ) (hm : 1 ≤ m) :
    4 ^ m ≤ (2 * m + 1) * (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
  have h1 : 4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
    have hsum : ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k = 2 ^ (2 * m) :=
      Nat.sum_range_choose (2 * m)
    have h4 : 4 ^ m = 2 ^ (2 * m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
    rw [h4, ← hsum]
    calc ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k
        ≤ ∑ _k ∈ Finset.range (2 * m + 1), (2 * m).choose m :=
          Finset.sum_le_sum fun k _ => by simpa using Nat.choose_le_middle k (2 * m)
      _ = (2 * m + 1) * (2 * m).choose m := by simp
  have hcb_pos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have h2 : (2 * m).choose m ≤ (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
    have hprod : ((2 * m).choose m).factorization.prod (fun p k => p ^ k) = (2 * m).choose m :=
      Nat.prod_factorization_pow_eq_self hcb_pos.ne'
    rw [← hprod, Finsupp.prod]
    have hsub : ((2 * m).choose m).factorization.support ⊆
        (Finset.range (2 * m + 1)).filter Nat.Prime := by
      intro p hp
      have hp' := Nat.support_factorization ((2 * m).choose m) ▸ hp
      have hpr : p.Prime := (Nat.mem_primeFactors.mp hp').1
      have hne0 : ((2 * m).choose m).factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp hp
      have hple : p ≤ 2 * m := by
        by_contra hgt
        exact hne0 (Nat.factorization_choose_eq_zero_of_lt (by omega))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
    calc ∏ p ∈ ((2 * m).choose m).factorization.support,
            p ^ ((2 * m).choose m).factorization p
        ≤ ∏ p ∈ ((2 * m).choose m).factorization.support, (2 * m) :=
          Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ ≤ ∏ _p ∈ (Finset.range (2 * m + 1)).filter Nat.Prime, (2 * m) :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub fun _ _ _ => by omega
      _ = (2 * m) ^ ((Finset.range (2 * m + 1)).filter Nat.Prime).card := by simp
      _ = (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
          rw [Nat.count_eq_card_filter_range]
  exact h1.trans (Nat.mul_le_mul_left _ h2)

lemma add_ten_le_pow (L : ℕ) : L + 10 ≤ 2 ^ (L + 4) := by
  induction L with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by ring
    omega

lemma pr_le_chebyshev (n : ℕ) (hn : 1 ≤ n) : pr n ≤ 4 * n * (Nat.log 2 n + 10) := by
  let L := Nat.log 2 n
  let m := 2 * n * (L + 10)
  have hm : 1 ≤ m := by
    have : 1 ≤ L + 10 := by omega
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have h2m1_le : 2 * m + 1 ≤ 2 ^ (2 * L + 7) := by
    have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hL : L + 10 ≤ 2 ^ (L + 4) := add_ten_le_pow L
    have hmul : 4 * (n + 1) * (L + 10) ≤ 4 * 2 ^ (L + 1) * 2 ^ (L + 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) hL
    have hpow : 4 * 2 ^ (L + 1) * 2 ^ (L + 4) = 2 ^ (2 * L + 7) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, ← pow_add]
      congr 1
      omega
    have h2m : 2 * m + 1 ≤ 4 * (n + 1) * (L + 10) := by
      dsimp only [m]
      nlinarith
    exact h2m.trans (hmul.trans_eq hpow)
  have hcnt_ge : n ≤ Nat.count Nat.Prime (2 * m + 1) := by
    by_contra hlt
    have hle : Nat.count Nat.Prime (2 * m + 1) ≤ n - 1 := by omega
    have hcheb := chebyshev_centralBinom m hm
    have hupper : (2 * m + 1) * (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) ≤
        (2 * m + 1) ^ n := by
      calc (2 * m + 1) * (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1))
          ≤ (2 * m + 1) * (2 * m + 1) ^ (Nat.count Nat.Prime (2 * m + 1)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ ≤ (2 * m + 1) * (2 * m + 1) ^ (n - 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hle)
        _ = (2 * m + 1) ^ (1 + (n - 1)) := by rw [pow_add, pow_one]
        _ = (2 * m + 1) ^ n := by rw [show 1 + (n - 1) = n by omega]
    have hpow_le : (2 * m + 1) ^ n ≤ 2 ^ ((2 * L + 7) * n) := by
      calc (2 * m + 1) ^ n ≤ (2 ^ (2 * L + 7)) ^ n := Nat.pow_le_pow_left h2m1_le n
        _ = 2 ^ ((2 * L + 7) * n) := (pow_mul 2 (2 * L + 7) n).symm
    have h4m : 4 ^ m = 2 ^ (4 * n * (L + 10)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
      congr 1
      dsimp only [m]
      ring
    have hexp_lt : (2 * L + 7) * n < 4 * n * (L + 10) := by nlinarith
    have hlt2 : 2 ^ ((2 * L + 7) * n) < 4 ^ m := by
      rw [h4m]
      exact Nat.pow_lt_pow_right (by decide) hexp_lt
    exact (lt_of_le_of_lt (hcheb.trans (hupper.trans hpow_le)) hlt2).false
  by_contra hgt
  have h2m_eq : 2 * m = 4 * n * (Nat.log 2 n + 10) := by
    dsimp only [m, L]
    ring
  have hge : 2 * m + 1 ≤ pr n := by omega
  have hmono := Nat.count_monotone Nat.Prime hge
  have hpr_cnt : Nat.count Nat.Prime (pr n) = n - 1 := by
    unfold pr
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  omega

lemma cube_log_le_pow (k : ℕ) (hk : 22 ≤ k) : 64 * (k + 10) ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk10 : 32 ≤ k + 10 := by omega
    have hsq : 32 * 32 ≤ (k + 10) * (k + 10) := Nat.mul_le_mul hk10 hk10
    have hstep : (k + 1 + 10) ^ 3 ≤ 2 * (k + 10) ^ 3 := by nlinarith
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    nlinarith

lemma pr_cube_le_pow_four (n : ℕ) (hn : 2 ^ 22 ≤ n) : pr n ^ 3 ≤ n ^ 4 := by
  have hn1 : 1 ≤ n := by omega
  have hL : 22 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have h2L : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h64 : 64 * (Nat.log 2 n + 10) ^ 3 ≤ n := (cube_log_le_pow _ hL).trans h2L
  have hcheb := pr_le_chebyshev n hn1
  calc pr n ^ 3 ≤ (4 * n * (Nat.log 2 n + 10)) ^ 3 := Nat.pow_le_pow_left hcheb 3
    _ = (64 * (Nat.log 2 n + 10) ^ 3) * n ^ 3 := by ring
    _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ h64
    _ = n ^ 4 := by ring

lemma pr_add_two_le_succ (n : ℕ) (hn : 2 ≤ n) : pr n + 2 ≤ pr (n + 1) := by
  have sm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlt : pr n < pr (n + 1) := by
    unfold pr
    exact sm (by omega)
  have hpn : (pr n).Prime := Nat.prime_nth_prime (n - 1)
  have hp1 : (pr (n + 1)).Prime := Nat.prime_nth_prime n
  have hgt2 : 2 < pr n := by
    have h2 : pr 1 = 2 := by
      unfold pr
      simp [Nat.nth_prime_zero_eq_two]
    have hlt2 : pr 1 < pr n := by
      unfold pr
      exact sm (by omega)
    omega
  have hodd : pr n % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hpn with h | h
    · omega
    · exact h
  have hodd1 : pr (n + 1) % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp1 with h | h
    · omega
    · exact h
  omega

lemma choose_two_term_le (a M : ℕ) (hM : 2 ≤ M) :
    M * (M - 1) * 2 * a ^ (M - 2) ≤ (a + 2) ^ M := by
  have hbin : (a + 2) ^ M = ∑ k ∈ Finset.range (M + 1), 2 ^ k * a ^ (M - k) * M.choose k := by
    rw [add_comm a 2, add_pow]
    simp only [Nat.cast_id]
  rw [hbin]
  have hmem : 2 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun k => 2 ^ k * a ^ (M - k) * M.choose k)
    (fun _ _ => Nat.zero_le _) hmem
  have hch2 : M.choose 2 * 2 = M * (M - 1) := by
    rw [Nat.choose_two_right]
    have hdvd : 2 ∣ M * (M - 1) := Nat.even_mul_pred_self M |>.two_dvd
    exact Nat.div_mul_cancel hdvd
  have hterm : 2 ^ 2 * a ^ (M - 2) * M.choose 2 = M * (M - 1) * 2 * a ^ (M - 2) := by
    calc 2 ^ 2 * a ^ (M - 2) * M.choose 2
        = (M.choose 2 * 2) * 2 * a ^ (M - 2) := by ring
      _ = M * (M - 1) * 2 * a ^ (M - 2) := by rw [hch2]
  rwa [hterm] at hle

end Aux_oeis_a249566_R1_H1

open OMA.S_oeis_a249566 Aux_oeis_a249566_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a249566_R1.H1 := by
  refine ⟨2 ^ 22, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hM : 2 ≤ n * n + 2 * n := by nlinarith
  have hcube : pr n ^ 3 ≤ n ^ 4 := pr_cube_le_pow_four n hn
  have hstep : pr n + 2 ≤ pr (n + 1) := pr_add_two_le_succ n hn2
  have hnat : pr n ^ (n * n + 2 * n + 1) ≤ pr (n + 1) ^ (n * n + 2 * n) := by
    have h1 : pr n ^ (n * n + 2 * n + 1) = pr n ^ 3 * pr n ^ (n * n + 2 * n - 2) := by
      rw [← pow_add]
      congr 1
      omega
    have h2 : n ^ 4 ≤ (n * n + 2 * n) * (n * n + 2 * n - 1) * 2 := by
      have hsub : n * n + 2 * n - 1 ≥ n * n := by omega
      nlinarith
    calc pr n ^ (n * n + 2 * n + 1)
        = pr n ^ 3 * pr n ^ (n * n + 2 * n - 2) := h1
      _ ≤ n ^ 4 * pr n ^ (n * n + 2 * n - 2) := Nat.mul_le_mul_right _ hcube
      _ ≤ (n * n + 2 * n) * (n * n + 2 * n - 1) * 2 * pr n ^ (n * n + 2 * n - 2) :=
          Nat.mul_le_mul_right _ h2
      _ ≤ (pr n + 2) ^ (n * n + 2 * n) := choose_two_term_le (pr n) (n * n + 2 * n) hM
      _ ≤ pr (n + 1) ^ (n * n + 2 * n) := Nat.pow_le_pow_left hstep _
  have hreal : (pr n : ℝ) ^ (n * n + 2 * n + 1) ≤ (pr (n + 1) : ℝ) ^ (n * n + 2 * n) := by
    exact_mod_cast hnat
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < (n : ℝ) * ((n + 1 : ℕ) : ℝ) := mul_pos hnpos hn1pos
  have hpr_nonneg : (0 : ℝ) ≤ (pr n : ℝ) := Nat.cast_nonneg _
  have hpr1_nonneg : (0 : ℝ) ≤ (pr (n + 1) : ℝ) := Nat.cast_nonneg _
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hpr_nonneg _)
    (Real.rpow_nonneg hpr1_nonneg _) hexp_pos]
  rw [← Real.rpow_mul hpr_nonneg, ← Real.rpow_mul hpr1_nonneg]
  have he1 : (1 + 1 / (n : ℝ)) * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) =
      ((n * n + 2 * n + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp [hnpos.ne']
    ring
  have he2 : (1 + 1 / ((n + 1 : ℕ) : ℝ)) * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) =
      ((n * n + 2 * n : ℕ) : ℝ) := by
    push_cast
    field_simp [hn1pos.ne']
    ring
  rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast]
  exact hreal
