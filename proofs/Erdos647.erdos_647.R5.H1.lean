import OMAReductions.R_Erdos647_erdos_647_R5

/-
# Proof of H1 for Erdos647.erdos_647.R5

We prove the fourth-power multiplicative upper bound `(σ 0 m) ^ 4 ≤ 9 ^ 4 * m` for all `m : ℕ`
by factoring `((σ 0 m : ℚ) ^ 4) / (m : ℚ)` over prime powers and bounding each prime factor.
-/

namespace OMA_Erdos647_erdos_647_R5_H1

open ArithmeticFunction.sigma

private def primeCap (p : ℕ) : ℚ :=
  if p = 2 then 81 / 2
  else if p = 3 then 256 / 27
  else if p = 5 then 81 / 25
  else if p = 7 then 16 / 7
  else if p = 11 then 16 / 11
  else if p = 13 then 16 / 13
  else 1

private lemma one_le_primeCap (p : ℕ) : 1 ≤ primeCap p := by
  unfold primeCap
  split_ifs <;> norm_num

private lemma primeCap_eq_one {p : ℕ} (hp : p ∉ ({2, 3, 5, 7, 11, 13} : Finset ℕ)) :
    primeCap p = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  rcases hp with ⟨h2, h3, h5, h7, h11, h13⟩
  simp [primeCap, h2, h3, h5, h7, h11, h13]

private lemma pow_four_div_le_of_step {p : ℕ} (hp : 0 < p) {k : ℕ}
    (hstep : ∀ a ≥ k, (a + 2) ^ 4 ≤ p * (a + 1) ^ 4)
    {B : ℚ} (hbase : ((k + 1 : ℚ) ^ 4) / (p : ℚ) ^ k ≤ B)
    {a : ℕ} (ha : k ≤ a) :
    ((a + 1 : ℚ) ^ 4) / (p : ℚ) ^ a ≤ B := by
  induction a, ha using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    have h1 : ((n + 2 : ℚ) ^ 4) / (p : ℚ) ^ (n + 1) ≤ ((n + 1 : ℚ) ^ 4) / (p : ℚ) ^ n := by
      have hp0 : (0 : ℚ) < p := Nat.cast_pos.mpr hp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hst : ((n + 2 : ℚ) ^ 4) ≤ (p : ℚ) * ((n + 1 : ℚ) ^ 4) := by
        exact_mod_cast hstep n hn
      calc ((n + 2 : ℚ) ^ 4) * (p : ℚ) ^ n
          ≤ ((p : ℚ) * ((n + 1 : ℚ) ^ 4)) * (p : ℚ) ^ n :=
            mul_le_mul_of_nonneg_right hst (by positivity)
        _ = ((n + 1 : ℚ) ^ 4) * (p : ℚ) ^ (n + 1) := by rw [pow_succ]; ring
    have hpush : ((n + 1 : ℕ) + 1 : ℚ) = (n + 2 : ℚ) := by push_cast; ring
    rw [hpush]
    exact h1.trans ih

private lemma factor_bound_two (a : ℕ) : ((a + 1 : ℚ) ^ 4) / (2 : ℚ) ^ a ≤ 81 / 2 := by
  rcases lt_or_ge a 5 with hlt | hge
  · interval_cases a <;> norm_num
  · refine pow_four_div_le_of_step (p := 2) (by norm_num) ?_ (by norm_num) hge
    intro n hn
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc (5 + b + 2) ^ 4
        = b ^ 4 + 28 * b ^ 3 + 294 * b ^ 2 + 1372 * b + 2401 := by ring
      _ ≤ 2 * (b ^ 4 + 24 * b ^ 3 + 216 * b ^ 2 + 864 * b + 1296) := by omega
      _ = 2 * (5 + b + 1) ^ 4 := by ring

private lemma factor_bound_three (a : ℕ) : ((a + 1 : ℚ) ^ 4) / (3 : ℚ) ^ a ≤ 256 / 27 := by
  rcases lt_or_ge a 3 with hlt | hge
  · interval_cases a <;> norm_num
  · refine pow_four_div_le_of_step (p := 3) (by norm_num) ?_ (by norm_num) hge
    intro n hn
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc (3 + b + 2) ^ 4
        = b ^ 4 + 20 * b ^ 3 + 150 * b ^ 2 + 500 * b + 625 := by ring
      _ ≤ 3 * (b ^ 4 + 16 * b ^ 3 + 96 * b ^ 2 + 256 * b + 256) := by omega
      _ = 3 * (3 + b + 1) ^ 4 := by ring

private lemma factor_bound_five (a : ℕ) : ((a + 1 : ℚ) ^ 4) / (5 : ℚ) ^ a ≤ 81 / 25 := by
  rcases lt_or_ge a 2 with hlt | hge
  · interval_cases a <;> norm_num
  · refine pow_four_div_le_of_step (p := 5) (by norm_num) ?_ (by norm_num) hge
    intro n hn
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc (2 + b + 2) ^ 4
        = b ^ 4 + 16 * b ^ 3 + 96 * b ^ 2 + 256 * b + 256 := by ring
      _ ≤ 5 * (b ^ 4 + 12 * b ^ 3 + 54 * b ^ 2 + 108 * b + 81) := by omega
      _ = 5 * (2 + b + 1) ^ 4 := by ring

private lemma factor_bound_ge_six {p : ℕ} (hp6 : 6 ≤ p) (hp16 : p ≤ 16) (a : ℕ) :
    ((a + 1 : ℚ) ^ 4) / (p : ℚ) ^ a ≤ 16 / (p : ℚ) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, div_one]
    have hp0 : (0 : ℚ) < p := by positivity
    rw [le_div_iff₀ hp0]
    have hp16' : (p : ℚ) ≤ 16 := by exact_mod_cast hp16
    linarith
  · have hge : 1 ≤ a := Nat.pos_of_ne_zero ha0
    refine pow_four_div_le_of_step (p := p) (by omega) ?_ (by norm_num) hge
    intro n hn
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc (1 + b + 2) ^ 4
        = b ^ 4 + 12 * b ^ 3 + 54 * b ^ 2 + 108 * b + 81 := by ring
      _ ≤ 6 * (b ^ 4 + 8 * b ^ 3 + 24 * b ^ 2 + 32 * b + 16) := by omega
      _ = 6 * (1 + b + 1) ^ 4 := by ring
      _ ≤ p * (1 + b + 1) ^ 4 := Nat.mul_le_mul_right _ hp6

private lemma factor_bound_ge_17 {p : ℕ} (hp17 : 17 ≤ p) (a : ℕ) :
    ((a + 1 : ℚ) ^ 4) / (p : ℚ) ^ a ≤ 1 := by
  refine pow_four_div_le_of_step (p := p) (by omega) ?_ (by norm_num) (Nat.zero_le a)
  intro n _
  calc (n + 2) ^ 4
      ≤ (2 * (n + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = 16 * (n + 1) ^ 4 := by ring
    _ ≤ p * (n + 1) ^ 4 := Nat.mul_le_mul_right _ (by omega)

private lemma factor_bound {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((a + 1 : ℚ) ^ 4) / (p : ℚ) ^ a ≤ primeCap p := by
  by_cases h17 : 17 ≤ p
  · have hnot : p ∉ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    rw [primeCap_eq_one hnot]
    exact factor_bound_ge_17 h17 a
  · have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
      have hlt : p < 17 := by omega
      interval_cases p <;> first | omega | (exfalso; revert hp; decide)
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [primeCap] using factor_bound_two a
    · simpa [primeCap] using factor_bound_three a
    · simpa [primeCap] using factor_bound_five a
    · simpa [primeCap] using factor_bound_ge_six (p := 7) (by norm_num) (by norm_num) a
    · simpa [primeCap] using factor_bound_ge_six (p := 11) (by norm_num) (by norm_num) a
    · simpa [primeCap] using factor_bound_ge_six (p := 13) (by norm_num) (by norm_num) a

theorem h1_proof : OMA.R_Erdos647_erdos_647_R5.H1 := by
  intro m
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hcast : ((σ 0 m : ℚ) ^ 4) ≤ (9 : ℚ) ^ 4 * (m : ℚ) := by
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    rw [← div_le_iff₀ hm_pos]
    have hsig : (σ 0 m : ℚ) = ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℚ) := by
      rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hm0]
      push_cast
      rfl
    have hm_prod : (m : ℚ) = ∏ p ∈ m.primeFactors, (p : ℚ) ^ (m.factorization p) := by
      have hnat : m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hm0).symm
      conv_lhs => rw [hnat]
      push_cast
      rfl
    rw [hsig, hm_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    let S : Finset ℕ := {2, 3, 5, 7, 11, 13}
    have h1 : ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℚ) ^ 4 /
        (p : ℚ) ^ (m.factorization p) ≤ ∏ p ∈ m.primeFactors, primeCap p := by
      refine Finset.prod_le_prod (fun p _ => by positivity) (fun p hp => ?_)
      simpa using factor_bound (Nat.prime_of_mem_primeFactors hp) (m.factorization p)
    have h2 : ∏ p ∈ m.primeFactors, primeCap p ≤ ∏ p ∈ m.primeFactors ∪ S, primeCap p := by
      rw [← Finset.prod_sdiff Finset.subset_union_left]
      exact le_mul_of_one_le_left
        (Finset.prod_nonneg (fun p _ => by linarith [one_le_primeCap p]))
        (Finset.one_le_prod (fun p _ => one_le_primeCap p))
    have h3 : ∏ p ∈ m.primeFactors ∪ S, primeCap p = ∏ p ∈ S, primeCap p := by
      symm
      refine Finset.prod_subset Finset.subset_union_right ?_
      intro p _ hpS
      exact primeCap_eq_one hpS
    have h4 : ∏ p ∈ S, primeCap p ≤ (9 : ℚ) ^ 4 := by
      simp [S, primeCap]
      norm_num
    exact h1.trans (h2.trans (h3.le.trans h4))
  exact_mod_cast hcast

end OMA_Erdos647_erdos_647_R5_H1

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R5.H1 :=
  OMA_Erdos647_erdos_647_R5_H1.h1_proof
