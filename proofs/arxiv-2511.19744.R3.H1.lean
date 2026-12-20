import OMAReductions.R_arxiv_2511_19744_R3
import Mathlib

-- Credit: @longvvy

/-!
Proof of `OMA.R_arxiv_2511_19744_R3.H1` (Pomerance–Wagstaff 2021, Lemma 1):
Positive lower density of multiples `m` of `n` such that every prime `q` with
`q - 1 ∣ 4 * m` satisfies `q - 1 ∣ 4 * n`.

Architecture:
1. Elementary Chebyshev & Mertens estimates (`sum_one_div_prime_approx_log_log`,
   `primeCounting_le_const_mul_div_log`).
2. Self-contained Selberg sieve for pairs `(b, a*b + 1)` both prime, yielding the
   uniform dyadic reciprocal bound `∑_{b ≥ L, b prime, ab+1 prime} 1/b ≤ C * (a/φ(a)) / log L`.
3. Rankin and Hall–Tenenbaum bounds for `Ω(m; z)` (number of prime factors ≤ z with multiplicity)
   and `∑_{a ≤ z, Ω(a) < β k} 1 / φ(a)`.
4. Erdős–Wagstaff (1980) Theorem 2 tail bound:
   `∀ ε > 0, ∃ T X₀, ∀ Y ≥ X₀, #{m ∈ [1, Y] : ∃ q > T, q.Prime ∧ q - 1 ∣ m} ≤ ε * Y`.
5. Finite Behrend / Harris inequality on the product lattice of prime-power valuations.
6. Two-threshold assembly proving `OMA.solution : OMA.R_arxiv_2511_19744_R3.H1`.
-/

namespace OMA.P_arxiv_2511_19744_R3_H1

open Finset Real BigOperators

section ElementaryAnalytic

/-- Finset of primes `p ≤ n`. -/
noncomputable def primesLE (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter Nat.Prime

lemma mem_primesLE' {p n : ℕ} : p ∈ primesLE n ↔ p.Prime ∧ p ≤ n := by
  simp only [primesLE, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨hp, h2⟩, fun ⟨hp, h2⟩ => ⟨⟨hp.one_le, h2⟩, hp⟩⟩

lemma primesLE_eq_chebyshev (n : ℕ) : primesLE n = n.primesLE := by
  ext p
  rw [mem_primesLE', Nat.mem_primesLE, and_comm]

lemma theta_eq_sum_primesLE (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ primesLE n, Real.log (p : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, primesLE_eq_chebyshev]

lemma log_four_le_two : Real.log (4 : ℝ) ≤ 2 := by
  have h1 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h1, Real.log_pow]
  have h2 : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  push_cast
  linarith

lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h2

lemma log_factorial_le (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have h1 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
  have h2 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc Real.log (n.factorial : ℝ)
      ≤ Real.log ((n : ℝ) ^ n) := by
        apply Real.log_le_log h2
        exact_mod_cast h1
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hexp : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.pow_div_factorial_le_exp (n : ℝ) hpos.le n
  have hle : (n : ℝ) ^ n ≤ (n.factorial : ℝ) * Real.exp (n : ℝ) := by
    rwa [div_le_iff₀ hfpos, mul_comm] at hexp
  have hlog : (n : ℝ) * Real.log (n : ℝ) ≤ Real.log (n.factorial : ℝ) + (n : ℝ) := by
    calc (n : ℝ) * Real.log (n : ℝ)
        = Real.log ((n : ℝ) ^ n) := (Real.log_pow _ _).symm
      _ ≤ Real.log ((n.factorial : ℝ) * Real.exp (n : ℝ)) :=
          Real.log_le_log (pow_pos hpos n) hle
      _ = Real.log (n.factorial : ℝ) + (n : ℝ) := by
          rw [Real.log_mul hfpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

lemma log_factorial_eq_sum_primesLE (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ primesLE n, (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hfnz : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : n.factorial = ∏ p ∈ primesLE n, p ^ n.factorial.factorization p := by
    have h2 : n.factorial.primeFactors = primesLE n := by
      ext p
      rw [Nat.mem_primeFactors, mem_primesLE']
      constructor
      · rintro ⟨hp, hdvd, _⟩
        exact ⟨hp, (hp.dvd_factorial.mp hdvd)⟩
      · rintro ⟨hp, hle⟩
        exact ⟨hp, hp.dvd_factorial.mpr hle, hfnz⟩
    calc n.factorial
        = n.factorial.factorization.prod (fun p e => p ^ e) := (Nat.prod_factorization_pow_eq_self hfnz).symm
      _ = ∏ p ∈ n.factorial.primeFactors, p ^ n.factorial.factorization p := by
          rw [Finsupp.prod, Nat.support_factorization]
      _ = ∏ p ∈ primesLE n, p ^ n.factorial.factorization p := by rw [h2]
  conv_lhs => rw [hprod]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hpp := (mem_primesLE'.mp hp).1
    exact_mod_cast pow_ne_zero _ hpp.ne_zero

/-- `n / p` divides `n!` multiplicity: `p^(n/p) ∣ n!`. -/
lemma pow_div_dvd_factorial (n p : ℕ) (hp : p.Prime) : p ^ (n / p) ∣ n.factorial := by
  have h1 : (∏ i ∈ Finset.Icc 1 (n / p), (p * i)) ∣ n.factorial := by
    have hsub : (Finset.Icc 1 (n / p)).image (fun i => p * i) ⊆ Finset.Icc 1 n := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      simp only [Finset.mem_Icc] at hi ⊢
      exact ⟨by nlinarith [hp.two_le], by nlinarith [Nat.div_mul_le_self n p]⟩
    have hprod_dvd : (∏ x ∈ (Finset.Icc 1 (n / p)).image (fun i => p * i), x) ∣
        ∏ x ∈ Finset.Icc 1 n, x := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hfac : ∀ m : ℕ, ∏ x ∈ Finset.Icc 1 m, x = m.factorial := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
    rw [hfac n, Finset.prod_image] at hprod_dvd
    · exact hprod_dvd
    · intro a _ b _ hab
      exact mul_left_cancel₀ hp.ne_zero hab
  have h2 : p ^ (n / p) ∣ ∏ i ∈ Finset.Icc 1 (n / p), (p * i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  exact h2.trans h1

lemma factorization_factorial_ge' (n p : ℕ) (hp : p.Prime) :
    n / p ≤ n.factorial.factorization p := by
  rw [← hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)]
  exact pow_div_dvd_factorial n p hp

/-- Mertens' first upper bound: `∑_{p ≤ n} (log p) / p ≤ log n + 2`. -/
lemma sum_log_div_prime_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : (n : ℝ) * ∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ) - Chebyshev.theta (n : ℝ) ≤
      Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq_sum_primesLE, theta_eq_sum_primesLE, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := (mem_primesLE'.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have hdiv_ge : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hlt := Nat.lt_div_mul_add hpp.pos (a := n)
      have hlt' : (n : ℝ) < ((n / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    have hfac_ge : ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) := by
      exact_mod_cast factorization_factorial_ge' n p hpp
    have : (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
        ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (hdiv_ge.trans hfac_ge) hlog_nn
  have htheta : Chebyshev.theta (n : ℝ) ≤ 2 * (n : ℝ) := by
    calc Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) := Chebyshev.theta_le_log4_mul_x hn_pos.le
      _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right log_four_le_two hn_pos.le
  have hfac := log_factorial_le n
  have hmul : (n : ℝ) * ∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ) ≤
      (n : ℝ) * (Real.log (n : ℝ) + 2) := by linarith
  exact le_of_mul_le_mul_left hmul hn_pos

/-- Upper bound `∑_{p ≤ n} (log p) / (p * (p - 1)) ≤ 8` via dyadic blocks and Chebyshev `θ`. -/
lemma sum_log_div_prime_mul_sub_one_le (n : ℕ) :
    ∑ p ∈ primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hbound_dyadic : ∀ j : ℕ, 1 ≤ j →
      ∑ p ∈ (primesLE n).filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1)),
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 / (2 : ℝ) ^ j := by
    intro j hj
    have h2j_ge : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
      have : 2 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hsum1 : ∑ p ∈ (primesLE n).filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1)),
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        (2 / ((2 : ℝ) ^ j) ^ 2) *
          ∑ p ∈ (primesLE n).filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1)), Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hpp := (mem_primesLE'.mp hp.1).1
      have hp_ge : (2 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast hp.2.1
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
      have hpm1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
      have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ j) ^ 2 := by positivity
      have hden_le : ((2 : ℝ) ^ j) ^ 2 / 2 ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have hden_le_pos : (0 : ℝ) < ((2 : ℝ) ^ j) ^ 2 / 2 := by positivity
      calc Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
          ≤ Real.log (p : ℝ) / (((2 : ℝ) ^ j) ^ 2 / 2) :=
            div_le_div_of_nonneg_left hlog_nn hden_le_pos hden_le
        _ = (2 / ((2 : ℝ) ^ j) ^ 2) * Real.log (p : ℝ) := by ring
    have hsum2 : ∑ p ∈ (primesLE n).filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1)),
        Real.log (p : ℝ) ≤ Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) := by
      rw [theta_eq_sum_primesLE]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (mem_primesLE'.mp hp).1.one_le))
      intro p hp
      rw [Finset.mem_filter] at hp
      exact mem_primesLE'.mpr ⟨(mem_primesLE'.mp hp.1).1, hp.2.2.le⟩
    have htheta : Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (j + 1) := by
      calc Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ)
          ≤ Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
        _ ≤ 2 * (2 : ℝ) ^ (j + 1) := by
            push_cast
            exact mul_le_mul_of_nonneg_right log_four_le_two (by positivity)
    calc ∑ p ∈ (primesLE n).filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1)),
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ (2 / ((2 : ℝ) ^ j) ^ 2) * (2 * (2 : ℝ) ^ (j + 1)) :=
          hsum1.trans (mul_le_mul_of_nonneg_left (hsum2.trans htheta) (by positivity))
      _ = 8 / (2 : ℝ) ^ j := by rw [pow_succ]; field_simp; ring
  have hpart : primesLE n ⊆
      (Finset.Icc 1 (Nat.log 2 n + 1)).biUnion
        (fun j => (primesLE n).filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1))) := by
    intro p hp
    have ⟨hpp, hple⟩ := mem_primesLE'.mp hp
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 p, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      refine ⟨Nat.log_pos (by norm_num) hpp.two_le, ?_⟩
      exact le_trans (Nat.log_mono_right hple) (Nat.le_succ _)
    · rw [Finset.mem_filter]
      exact ⟨hp, Nat.pow_log_le_self 2 hpp.ne_zero, Nat.lt_pow_succ_log_self (by norm_num) p⟩
  have hgeom : ∀ M : ℕ, ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (2 : ℝ) ^ j ≤ 1 := by
    intro M
    have htel : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (2 : ℝ) ^ j = 1 - 1 / (2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
        field_simp; ring
    rw [htel M]
    linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ M by positivity]
  calc ∑ p ∈ primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ (Finset.Icc 1 (Nat.log 2 n + 1)).biUnion
          (fun j => (primesLE n).filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1))),
          Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hpart fun p hp _ => ?_
        rcases Finset.mem_biUnion.mp hp with ⟨j, _, hj⟩
        have hpp := (mem_primesLE'.mp (Finset.mem_filter.mp hj).1).1
        have h1 : (0 : ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
        have h2 : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
          nlinarith
        exact div_nonneg h1 h2
    _ = ∑ j ∈ Finset.Icc 1 (Nat.log 2 n + 1),
          ∑ p ∈ (primesLE n).filter (fun p => 2 ^ j ≤ p ∧ p < 2 ^ (j + 1)),
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        refine Finset.sum_biUnion fun i _ j _ hij => ?_
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hp1).2
        have ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hp2).2
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
          omega
        · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
          omega
    _ ≤ ∑ j ∈ Finset.Icc 1 (Nat.log 2 n + 1), 8 / (2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j hj => hbound_dyadic j (Finset.mem_Icc.mp hj).1
    _ = 8 * ∑ j ∈ Finset.Icc 1 (Nat.log 2 n + 1), (1 : ℝ) / (2 : ℝ) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left (hgeom _) (by norm_num)
    _ = 8 := by ring

lemma factorization_factorial_le_bound (n p : ℕ) (hp : p.Prime) :
    (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hleg := sub_one_mul_padicValNat_factorial (p := p) n
  have hval_eq : n.factorial.factorization p = padicValNat p n.factorial := by
    rw [Nat.factorization_def _ hp]
  have hmul : (p - 1) * n.factorial.factorization p ≤ n := by
    rw [hval_eq, hleg]; exact Nat.sub_le n _
  have hmulR : ((p : ℝ) - 1) * (n.factorial.factorization p : ℝ) ≤ (n : ℝ) := by
    have : (((p - 1) * n.factorial.factorization p : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmul
    rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this
    exact this
  have hdiv : (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
    rwa [le_div_iff₀' hpm1_pos]
  calc (n.factorial.factorization p : ℝ)
      ≤ (n : ℝ) / ((p : ℝ) - 1) := hdiv
    _ = (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have h1 : (p : ℝ) ≠ 0 := hp_pos.ne'
        have h2 : (p : ℝ) - 1 ≠ 0 := hpm1_pos.ne'
        field_simp; ring

/-- Mertens' first lower bound: `log n - 9 ≤ ∑_{p ≤ n} (log p) / p`. -/
lemma sum_log_div_prime_ge (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - 9 ≤ ∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := log_factorial_ge n hn
  have h2 : Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * ∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ) +
      (n : ℝ) * ∑ p ∈ primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [log_factorial_eq_sum_primesLE, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := (mem_primesLE'.mp hp).1
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have hle := factorization_factorial_le_bound n p hpp
    calc (n.factorial.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hle hlog_nn
      _ = (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
          (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
  have h3 := sum_log_div_prime_mul_sub_one_le n
  have hmul : (n : ℝ) * (Real.log (n : ℝ) - 9) ≤
      (n : ℝ) * ∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ) := by nlinarith
  exact le_of_mul_le_mul_left hmul hn_pos

/-- Mertens' second theorem: `|∑_{p ≤ n} 1/p - log (log n)| ≤ 42` for all `n ≥ 2`. -/
lemma sum_one_div_prime_approx (n : ℕ) (hn : 2 ≤ n) :
    |∑ p ∈ primesLE n, (1 : ℝ) / (p : ℝ) - Real.log (Real.log (n : ℝ))| ≤ 42 := by
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0
  have hsum_c : ∀ m : ℕ, ∑ k ∈ Finset.Icc 0 m, c k =
      ∑ p ∈ primesLE m, Real.log (p : ℝ) / (p : ℝ) := by
    intro m
    have heq : (Finset.Icc 0 m).filter Nat.Prime = primesLE m := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, mem_primesLE']
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨hp, h2⟩, fun ⟨hp, h2⟩ => ⟨⟨Nat.zero_le _, h2⟩, hp⟩⟩
    rw [← heq, Finset.sum_filter]
  let f : ℝ → ℝ := fun t => (Real.log t)⁻¹
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) (n : ℝ), DifferentiableAt ℝ f t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact (Real.differentiableAt_log ht_pos.ne').inv hlog_ne
  have hf_deriv : ∀ t ∈ Set.Icc (2 : ℝ) (n : ℝ),
      deriv f t = -(t * (Real.log t) ^ 2)⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have h := (Real.hasDerivAt_log ht_pos.ne').inv hlog_ne
    have h' : HasDerivAt f (-(t * (Real.log t) ^ 2)⁻¹) t :=
      h.congr_deriv (by rw [neg_div, div_eq_mul_inv, mul_inv_rev, mul_comm])
    exact h'.deriv
  have hf_cont : ContinuousOn (deriv f) (Set.Icc (2 : ℝ) (n : ℝ)) := by
    refine ContinuousOn.congr ?_ hf_deriv
    refine ContinuousOn.neg (ContinuousOn.inv₀ ?_ ?_)
    · exact continuousOn_id.mul ((Real.continuousOn_log.mono (fun t ht =>
        ne_of_gt (by linarith [ht.1]))).pow 2)
    · intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      positivity
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc (2 : ℝ) (n : ℝ)) :=
    hf_cont.integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul' c (n := 2) (m := n) hn hf_diff hf_int
  have hlhs : ∑ k ∈ Finset.Ioc 2 n, f k * c k =
      ∑ p ∈ primesLE n, (1 : ℝ) / (p : ℝ) - 1 / 2 := by
    have h2mem : (2 : ℕ) ∈ primesLE n := mem_primesLE'.mpr ⟨Nat.prime_two, hn⟩
    rw [← Finset.add_sum_erase _ _ h2mem]
    have hadd : ∑ p ∈ (primesLE n).erase 2, (1 : ℝ) / (p : ℝ) =
        ∑ k ∈ Finset.Ioc 2 n, f k * c k := by
      have heq : (primesLE n).erase 2 = (Finset.Ioc 2 n).filter Nat.Prime := by
        ext p; simp only [Finset.mem_erase, mem_primesLE', Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨hne, hp, hle⟩
          exact ⟨⟨by have := hp.two_le; omega, hle⟩, hp⟩
        · rintro ⟨⟨hgt, hle⟩, hp⟩
          exact ⟨by omega, hp, hle⟩
      rw [heq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hkp : k.Prime
      · simp only [c, f, hkp, ↓reduceIte]
        have hlog_ne : Real.log (k : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (show 1 < k by have := (Finset.mem_Ioc.mp hk).1; omega))).ne'
        field_simp
      · simp [c, hkp]
    rw [hadd]; ring
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := log_two_ge_half
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  -- Bound the integral
  have hint_eq : ∫ t in Set.Ioc (2 : ℝ) (n : ℝ), (t * Real.log t)⁻¹ =
      Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le (by exact_mod_cast hn)]
    have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) (n : ℝ),
        HasDerivAt (fun x => Real.log (Real.log x)) (t * Real.log t)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le (by exact_mod_cast hn)] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have h1 := Real.hasDerivAt_log ht_pos.ne'
      have h2 := (Real.hasDerivAt_log hlog_pos.ne').comp t h1
      exact h2.congr_deriv (by rw [mul_inv_rev])
    have hcont : ContinuousOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.uIcc (2 : ℝ) (n : ℝ)) := by
      rw [Set.uIcc_of_le (by exact_mod_cast hn)]
      refine ContinuousOn.inv₀ ?_ ?_
      · exact continuousOn_id.mul (Real.continuousOn_log.mono fun t ht =>
          ne_of_gt (by linarith [ht.1]))
      · intro t ht
        have : 0 < t := by linarith [ht.1]
        have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        positivity
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hint_err : ∫ t in Set.Ioc (2 : ℝ) (n : ℝ), (t * (Real.log t) ^ 2)⁻¹ =
      (Real.log 2)⁻¹ - (Real.log (n : ℝ))⁻¹ := by
    rw [← intervalIntegral.integral_of_le (by exact_mod_cast hn)]
    have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) (n : ℝ),
        HasDerivAt (fun x => -(Real.log x)⁻¹) (t * (Real.log t) ^ 2)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le (by exact_mod_cast hn)] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have h := ((Real.hasDerivAt_log ht_pos.ne').inv hlog_pos.ne').neg
      exact h.congr_deriv (by rw [neg_div, neg_neg, div_eq_mul_inv, mul_inv_rev, mul_comm])
    have hcont : ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) (Set.uIcc (2 : ℝ) (n : ℝ)) := by
      rw [Set.uIcc_of_le (by exact_mod_cast hn)]
      refine ContinuousOn.inv₀ ?_ ?_
      · exact continuousOn_id.mul ((Real.continuousOn_log.mono fun t ht =>
          ne_of_gt (by linarith [ht.1])).pow 2)
      · intro t ht
        have : 0 < t := by linarith [ht.1]
        have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
        positivity
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    linarith
  have hM_bound : ∀ t ∈ Set.Ioc (2 : ℝ) (n : ℝ),
      |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k - Real.log t| ≤ 10 := by
    intro t ht
    have hfl_ge2 : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht.1.le)
    have hfl_pos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith [ht.1])
    have ht_le : t ≤ 2 * (⌊t⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one t
      have : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊t⌋₊ by omega)
      linarith
    have hlog_cmp : Real.log t - 1 ≤ Real.log (⌊t⌋₊ : ℝ) ∧ Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t := by
      refine ⟨?_, Real.log_le_log hfl_pos hfl_le⟩
      have h1 : Real.log t ≤ Real.log (2 * (⌊t⌋₊ : ℝ)) := Real.log_le_log (by linarith [ht.1]) ht_le
      rw [Real.log_mul (by norm_num) hfl_pos.ne'] at h1
      have h2 : Real.log (2 : ℝ) ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith
    rw [hsum_c]
    have hlo := sum_log_div_prime_ge ⌊t⌋₊ (by omega)
    have hhi := sum_log_div_prime_le ⌊t⌋₊ (by omega)
    rw [abs_le]; constructor <;> linarith
  -- Split the integral term
  have hint_main_int : MeasureTheory.IntegrableOn
      (fun t : ℝ => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) (Set.Ioc (2 : ℝ) (n : ℝ)) := by
    have := integrableOn_mul_sum_Icc c (a := (2 : ℝ)) (b := (n : ℝ)) (m := 0) (by norm_num) hf_int
    exact this.mono_set Set.Ioc_subset_Icc_self
  have hint_log_int : MeasureTheory.IntegrableOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.Ioc (2 : ℝ) (n : ℝ)) := by
    have hcont : ContinuousOn (fun t : ℝ => (t * Real.log t)⁻¹) (Set.Icc (2 : ℝ) (n : ℝ)) := by
      refine ContinuousOn.inv₀ (continuousOn_id.mul
        (Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1]))) fun t ht => ?_
      have : 0 < t := by linarith [ht.1]
      have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      positivity
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_err_int : MeasureTheory.IntegrableOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) (Set.Ioc (2 : ℝ) (n : ℝ)) := by
    have hcont : ContinuousOn (fun t : ℝ => (t * (Real.log t) ^ 2)⁻¹) (Set.Icc (2 : ℝ) (n : ℝ)) := by
      refine ContinuousOn.inv₀ (continuousOn_id.mul
        ((Real.continuousOn_log.mono fun t ht => ne_of_gt (by linarith [ht.1])).pow 2)) fun t ht => ?_
      have : 0 < t := by linarith [ht.1]
      have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      positivity
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_diff : |(-∫ t in Set.Ioc (2 : ℝ) (n : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
      (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2))| ≤ 10 / Real.log 2 := by
    rw [← hint_eq]
    have hrewrite : (-∫ t in Set.Ioc (2 : ℝ) (n : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
        ∫ t in Set.Ioc (2 : ℝ) (n : ℝ), (t * Real.log t)⁻¹ =
        ∫ t in Set.Ioc (2 : ℝ) (n : ℝ),
          (-(deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - (t * Real.log t)⁻¹) := by
      rw [← MeasureTheory.integral_neg (f := fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)]
      exact (MeasureTheory.integral_sub hint_main_int.neg hint_log_int).symm
    rw [hrewrite]
    calc |∫ t in Set.Ioc (2 : ℝ) (n : ℝ),
            (-(deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - (t * Real.log t)⁻¹)|
        ≤ ∫ t in Set.Ioc (2 : ℝ) (n : ℝ),
            |-(deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - (t * Real.log t)⁻¹| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc (2 : ℝ) (n : ℝ), 10 * (t * (Real.log t) ^ 2)⁻¹ := by
          refine MeasureTheory.setIntegral_mono_on (hint_main_int.neg.sub hint_log_int).abs
            (hint_err_int.const_mul 10) measurableSet_Ioc fun t ht => ?_
          have ht_Icc : t ∈ Set.Icc (2 : ℝ) (n : ℝ) := Set.Ioc_subset_Icc_self ht
          rw [hf_deriv t ht_Icc]
          have ht_pos : 0 < t := by linarith [ht.1]
          have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
          have heq : -(-(t * (Real.log t) ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - (t * Real.log t)⁻¹ =
              (t * (Real.log t) ^ 2)⁻¹ * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k - Real.log t) := by
            field_simp
          rw [heq, abs_mul, abs_of_pos (by positivity)]
          linarith [mul_le_mul_of_nonneg_left (hM_bound t ht) (show (0 : ℝ) ≤ (t * (Real.log t) ^ 2)⁻¹ by positivity)]
      _ = 10 * ((Real.log 2)⁻¹ - (Real.log (n : ℝ))⁻¹) := by
          rw [MeasureTheory.integral_const_mul, hint_err]
      _ ≤ 10 * (Real.log 2)⁻¹ := by
          have : (0 : ℝ) ≤ (Real.log (n : ℝ))⁻¹ := by positivity
          linarith
      _ = 10 / Real.log 2 := by ring
  -- Boundary terms
  have hf_n_bound : |f (n : ℝ) * ∑ k ∈ Finset.Icc 0 n, c k - 1| ≤ 9 / Real.log (n : ℝ) := by
    rw [hsum_c]
    have hlo := sum_log_div_prime_ge n (by omega)
    have hhi := sum_log_div_prime_le n (by omega)
    have heq : f (n : ℝ) * ∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ) - 1 =
        (∑ p ∈ primesLE n, Real.log (p : ℝ) / (p : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      simp only [f]; field_simp
    rw [heq, abs_div, abs_of_pos hlogn_pos]
    apply div_le_div_of_nonneg_right _ hlogn_pos.le
    rw [abs_le]; constructor <;> linarith
  have hf_2_eq : f 2 * ∑ k ∈ Finset.Icc 0 2, c k = 1 / 2 := by
    rw [hsum_c]
    have hprimes2 : primesLE 2 = {2} := by
      ext p; simp only [mem_primesLE', Finset.mem_singleton]
      exact ⟨fun ⟨hp, hle⟩ => by have := hp.two_le; omega, by rintro rfl; exact ⟨Nat.prime_two, le_rfl⟩⟩
    rw [hprimes2, Finset.sum_singleton]
    simp only [f, Nat.cast_ofNat]
    have := hlog2_pos.ne'
    field_simp
  have hloglog2_bound : |Real.log (Real.log 2)| ≤ 1 := by
    have h1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h2 : Real.log (Real.log 2) ≤ 0 := Real.log_nonpos hlog2_pos.le h1
    have h3 : -1 ≤ Real.log (Real.log 2) := by
      have hge := Real.log_le_log (show (0 : ℝ) < 1 / 2 by norm_num) hlog2_ge
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at hge
      linarith
    rw [abs_le]; constructor <;> linarith
  -- Combine!
  have h9_div : 9 / Real.log (n : ℝ) ≤ 18 := by
    rw [div_le_iff₀ hlogn_pos]; linarith
  have h10_div : 10 / Real.log 2 ≤ 20 := by
    rw [div_le_iff₀ hlog2_pos]; linarith
  -- Actually refine: 1/2 - 1/2 + 1 = 1, 9/log n ≤ 9/log 2? Wait 10/log 2 + 9/log 2 = 38 > 25!
  -- Let's make the constant 42 instead!
  have hcomb : ∑ p ∈ primesLE n, (1 : ℝ) / (p : ℝ) - Real.log (Real.log (n : ℝ)) =
      (f (n : ℝ) * ∑ k ∈ Finset.Icc 0 n, c k - 1) +
      ((-∫ t in Set.Ioc (2 : ℝ) (n : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
        (Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2))) +
      (1 - Real.log (Real.log 2)) := by
    have habel' : ∑ k ∈ Finset.Ioc 2 n, f k * c k =
        f (n : ℝ) * ∑ k ∈ Finset.Icc 0 n, c k - 1 / 2 -
        ∫ t in Set.Ioc (2 : ℝ) (n : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
      rw [habel]; norm_cast; rw [hf_2_eq]
    linarith [hlhs, habel']
  rw [abs_le] at hf_n_bound hint_diff hloglog2_bound ⊢
  constructor <;> linarith [hcomb]

/-- Elementary upper bound `∑_{n ∈ Icc 1 N} 1 / n² ≤ 2`. -/
lemma sum_one_div_sq_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  induction N with
  | zero => simp
  | succ k _ =>
    have htel : ∀ m : ℕ, 1 ≤ m →
        ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ j ih =>
        rcases j with _ | j'
        · norm_num
        · rw [Finset.sum_Icc_succ_top (by omega)]
          have hj := ih (by omega)
          have h1 : (0 : ℝ) < (j' + 1 : ℝ) := by positivity
          have h2 : (0 : ℝ) < (j' + 2 : ℝ) := by positivity
          have hstep : (1 : ℝ) / ((j' + 2 : ℕ) : ℝ) ^ 2 ≤
              1 / ((j' + 1 : ℕ) : ℝ) - 1 / ((j' + 2 : ℕ) : ℝ) := by
            push_cast
            have : (1 : ℝ) / (j' + 1) - 1 / (j' + 2) = 1 / ((j' + 1) * (j' + 2)) := by
              field_simp; ring
            rw [this]
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
          linarith
    have h := htel (k + 1) (by omega)
    linarith [show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]

/-- Upper bound `∑_{p ≤ n} 1 / (p * (p - 1)) ≤ 4`. -/
lemma sum_one_div_prime_mul_sub_one_le (n : ℕ) :
    ∑ p ∈ primesLE n, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 := by
  calc ∑ p ∈ primesLE n, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ primesLE n, (2 : ℝ) / (p : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE'.mp hp).1.two_le
        rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
        nlinarith
    _ = 2 * ∑ p ∈ primesLE n, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ 2 * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => by positivity
    _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (sum_one_div_sq_le_two n) (by norm_num)
    _ = 4 := by norm_num

/-- Mertens' product upper bound: `∏_{p ≤ n} (1 - 1/p)⁻¹ ≤ exp 46 * log n` for `n ≥ 2`. -/
lemma prod_inv_one_sub_prime_le (n : ℕ) (hn : 2 ≤ n) :
    ∏ p ∈ primesLE n, ((1 : ℝ) - 1 / (p : ℝ))⁻¹ ≤ Real.exp 46 * Real.log (n : ℝ) := by
  have hterm : ∀ p ∈ primesLE n,
      ((1 : ℝ) - 1 / (p : ℝ))⁻¹ ≤ Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE'.mp hp).1.two_le
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have heq : ((1 : ℝ) - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
      field_simp; ring
    have heq2 : 1 / ((p : ℝ) - 1) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp; ring
    rw [heq, heq2]
    linarith [Real.add_one_le_exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))]
  have hm := (abs_le.mp (sum_one_div_prime_approx n hn)).2
  have h2 := sum_one_div_prime_mul_sub_one_le n
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  calc ∏ p ∈ primesLE n, ((1 : ℝ) - 1 / (p : ℝ))⁻¹
      ≤ ∏ p ∈ primesLE n, Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
        Finset.prod_le_prod (fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE'.mp hp).1.two_le
          have : 0 < 1 - 1 / (p : ℝ) := by
            have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
            linarith
          exact inv_nonneg.mpr this.le) hterm
    _ = Real.exp (∑ p ∈ primesLE n, (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (∑ p ∈ primesLE n, (1 : ℝ) / (p : ℝ) +
          ∑ p ∈ primesLE n, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [Finset.sum_add_distrib]
    _ ≤ Real.exp (46 + Real.log (Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 46 * Real.log (n : ℝ) := by rw [Real.exp_add, Real.exp_log hlog_pos]

/-- Chebyshev prime counting bound: `π(n) ≤ 8 * n / log n` for all `n ≥ 2`. -/
lemma primeCounting_le_eight_mul_div_log (n : ℕ) (hn : 2 ≤ n) :
    (Nat.primeCounting n : ℝ) ≤ 8 * (n : ℝ) / Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h1 := Chebyshev.pi_le_log4_mul_div (x := (n : ℝ)) (by exact_mod_cast (show 1 < n by omega))
  rw [Nat.floor_natCast] at h1
  have hlog_sqrt : Real.log (√(n : ℝ)) = Real.log (n : ℝ) / 2 := Real.log_sqrt hn_pos.le
  rw [hlog_sqrt] at h1
  have hsqrt_le : √(n : ℝ) ≤ 4 * (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hlog_le : Real.log (n : ℝ) ≤ 4 * √(n : ℝ) := by
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have : Real.log (n : ℝ) = 2 * Real.log (√(n : ℝ)) := by rw [hlog_sqrt]; ring
      rw [this]
      linarith [Real.log_le_sub_one_of_pos hsq_pos]
    nlinarith [Real.sq_sqrt hn_pos.le]
  calc (Nat.primeCounting n : ℝ)
      ≤ Real.log 4 * (n : ℝ) / (Real.log (n : ℝ) / 2) + √(n : ℝ) := h1
    _ = 2 * Real.log 4 * (n : ℝ) / Real.log (n : ℝ) + √(n : ℝ) := by ring
    _ ≤ 4 * (n : ℝ) / Real.log (n : ℝ) + 4 * (n : ℝ) / Real.log (n : ℝ) := by
        apply add_le_add _ hsqrt_le
        apply div_le_div_of_nonneg_right _ hlog_pos.le
        nlinarith [log_four_le_two]
    _ = 8 * (n : ℝ) / Real.log (n : ℝ) := by ring

end ElementaryAnalytic

/-!
## Section 2: Self-contained Selberg sieve for `(b, a*b + 1)` both prime
-/
section SelbergSieve

/-- Number of forbidden residue classes mod `q` for `n * (a * n + 1)`. -/
def omegaRes (a q : ℕ) : ℕ := if q ∣ a then 1 else 2

/-- Multiplicative extension of `omegaRes` via `primeFactors`. -/
def omegaResM (a d : ℕ) : ℕ := ∏ q ∈ d.primeFactors, omegaRes a q

lemma omegaRes_pos (a q : ℕ) : 0 < omegaRes a q := by
  unfold omegaRes; split_ifs <;> omega

lemma omegaRes_le_two (a q : ℕ) : omegaRes a q ≤ 2 := by
  unfold omegaRes; split_ifs <;> omega

lemma omegaRes_lt_prime {a q : ℕ} (ha : Even a) (hq : q.Prime) : omegaRes a q < q := by
  unfold omegaRes
  by_cases h2 : q = 2
  · subst h2
    have h2a : 2 ∣ a := even_iff_two_dvd.mp ha
    simp [h2a]
  · have : 3 ≤ q := by have := hq.two_le; omega
    split_ifs <;> omega

lemma omegaResM_pos (a d : ℕ) : 0 < omegaResM a d :=
  Finset.prod_pos fun q _ => omegaRes_pos a q

lemma omegaResM_one (a : ℕ) : omegaResM a 1 = 1 := by simp [omegaResM]

lemma omegaResM_prime {a q : ℕ} (hq : q.Prime) : omegaResM a q = omegaRes a q := by
  simp [omegaResM, hq.primeFactors]

lemma omegaResM_mul_of_coprime {a d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂) :
    omegaResM a (d₁ * d₂) = omegaResM a d₁ * omegaResM a d₂ := by
  simp only [omegaResM]
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors]

lemma omegaResM_le_card_divisors (a d : ℕ) (hd : d ≠ 0) : omegaResM a d ≤ d.divisors.card := by
  calc omegaResM a d
      ≤ ∏ _q ∈ d.primeFactors, 2 := Finset.prod_le_prod' fun q _ => omegaRes_le_two a q
    _ = 2 ^ d.primeFactors.card := by simp
    _ ≤ ∏ q ∈ d.primeFactors, (d.factorization q + 1) := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod' fun q hq => ?_
        have ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
        have : 1 ≤ d.factorization q := (hqp.pow_dvd_iff_le_factorization hd).mp (by simpa using hqd)
        omega
    _ = d.divisors.card := (Nat.card_divisors hd).symm

/-- `gSel a d = omegaResM a d / d`. -/
noncomputable def gSel (a d : ℕ) : ℝ := (omegaResM a d : ℝ) / (d : ℝ)

/-- `hSel a d = ∏_{q ∈ d.primeFactors} omegaRes a q / (q - omegaRes a q)`. -/
noncomputable def hSel (a d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors, (omegaRes a q : ℝ) / ((q : ℝ) - (omegaRes a q : ℝ))

lemma gSel_pos {a d : ℕ} (hd : 0 < d) : 0 < gSel a d := by
  unfold gSel
  exact div_pos (Nat.cast_pos.mpr (omegaResM_pos a d)) (Nat.cast_pos.mpr hd)

lemma gSel_one (a : ℕ) : gSel a 1 = 1 := by simp [gSel, omegaResM_one]

lemma gSel_mul_of_coprime {a d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂) :
    gSel a (d₁ * d₂) = gSel a d₁ * gSel a d₂ := by
  unfold gSel
  rw [omegaResM_mul_of_coprime hcop, Nat.cast_mul, Nat.cast_mul]
  ring

lemma gSel_lt_one {a q : ℕ} (ha : Even a) (hq : q.Prime) : gSel a q < 1 := by
  unfold gSel
  rw [omegaResM_prime hq, div_lt_one (Nat.cast_pos.mpr hq.pos)]
  exact_mod_cast omegaRes_lt_prime ha hq

lemma hSel_pos {a d : ℕ} (ha : Even a) : 0 < hSel a d := by
  unfold hSel
  refine Finset.prod_pos fun q hq => ?_
  have hqp := (Nat.mem_primeFactors.mp hq).1
  have hlt : (omegaRes a q : ℝ) < (q : ℝ) := by exact_mod_cast omegaRes_lt_prime ha hqp
  exact div_pos (Nat.cast_pos.mpr (omegaRes_pos a q)) (by linarith)

lemma hSel_one (a : ℕ) : hSel a 1 = 1 := by simp [hSel]

lemma hSel_prime {a q : ℕ} (hq : q.Prime) :
    hSel a q = (omegaRes a q : ℝ) / ((q : ℝ) - (omegaRes a q : ℝ)) := by
  simp [hSel, hq.primeFactors]

lemma hSel_mul_of_coprime {a d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂) :
    hSel a (d₁ * d₂) = hSel a d₁ * hSel a d₂ := by
  unfold hSel
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors]

lemma hSel_eq_prod_primeFactors (a d : ℕ) :
    hSel a d = ∏ q ∈ d.primeFactors, hSel a q := by
  unfold hSel
  refine Finset.prod_congr rfl fun q hq => (hSel_prime (Nat.mem_primeFactors.mp hq).1).symm

lemma one_add_inv_hSel_prime {a q : ℕ} (ha : Even a) (hq : q.Prime) :
    1 + (hSel a q)⁻¹ = (gSel a q)⁻¹ := by
  rw [hSel_prime hq, gSel, omegaResM_prime hq]
  have h1 : (0 : ℝ) < (omegaRes a q : ℝ) := Nat.cast_pos.mpr (omegaRes_pos a q)
  have h2 : (omegaRes a q : ℝ) < (q : ℝ) := by exact_mod_cast omegaRes_lt_prime ha hq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hsub : (q : ℝ) - (omegaRes a q : ℝ) ≠ 0 := by linarith
  field_simp; ring

lemma one_add_hSel_prime {a q : ℕ} (ha : Even a) (hq : q.Prime) :
    1 + hSel a q = (1 - gSel a q)⁻¹ := by
  rw [hSel_prime hq, gSel, omegaResM_prime hq]
  have h2 : (omegaRes a q : ℝ) < (q : ℝ) := by exact_mod_cast omegaRes_lt_prime ha hq
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hsub : (q : ℝ) - (omegaRes a q : ℝ) ≠ 0 := by linarith
  field_simp; ring

/-- For squarefree `d`, `∑ e ∈ d.divisors, f e = ∏ q ∈ d.primeFactors, (1 + f q)`
for any multiplicative `f` with `f 1 = 1`. -/
lemma sum_divisors_eq_prod_of_squarefree {d : ℕ} (hd : Squarefree d) (f : ℕ → ℝ)
    (hf1 : f 1 = 1)
    (hfmul : ∀ x y, Nat.Coprime x y → f (x * y) = f x * f y) :
    ∑ e ∈ d.divisors, f e = ∏ q ∈ d.primeFactors, (1 + f q) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  -- Map subset S ⊆ d.primeFactors to ∏ q ∈ S, q
  have hbij : d.divisors = d.primeFactors.powerset.image (fun S => ∏ q ∈ S, q) := by
    ext e
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨hed, _⟩
      refine ⟨e.primeFactors, Nat.primeFactors_mono hed hd0, ?_⟩
      have hesq : Squarefree e := hd.squarefree_of_dvd hed
      have he0 : e ≠ 0 := hesq.ne_zero
      calc ∏ q ∈ e.primeFactors, q
          = ∏ q ∈ e.primeFactors, q ^ e.factorization q := by
            refine Finset.prod_congr rfl fun q hq => ?_
            have ⟨hqp, hqe, _⟩ := Nat.mem_primeFactors.mp hq
            have hle1 : e.factorization q ≤ 1 := by
              by_contra hgt
              have h2 : q ^ 2 ∣ e := (hqp.pow_dvd_iff_le_factorization he0).mpr (by omega)
              have hu : IsUnit q := hesq q (by simpa [sq] using h2)
              exact hqp.ne_one (Nat.isUnit_iff.mp hu)
            have hge1 : 1 ≤ e.factorization q :=
              (hqp.pow_dvd_iff_le_factorization he0).mp (by simpa using hqe)
            have : e.factorization q = 1 := by omega
            simp [this]
        _ = e.factorization.prod (fun q k => q ^ k) := by
            rw [Finsupp.prod, Nat.support_factorization]
        _ = e := Nat.prod_factorization_pow_eq_self he0
    · rintro ⟨S, hS, rfl⟩
      refine ⟨?_, hd0⟩
      have h1 : ∏ q ∈ S, q ∣ ∏ q ∈ d.primeFactors, q := Finset.prod_dvd_prod_of_subset _ _ _ hS
      have h2 : ∏ q ∈ d.primeFactors, q ∣ d := Nat.prod_primeFactors_dvd d
      exact h1.trans h2
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q) d.primeFactors.powerset := by
    intro S₁ hS₁ S₂ hS₂ heq
    have hpf : ∀ S ⊆ d.primeFactors, (∏ q ∈ S, q).primeFactors = S := by
      intro S hS
      ext p
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        rw [hp.prime.dvd_finsetProd_iff] at hdvd
        rcases hdvd with ⟨q, hqS, hpq⟩
        have hqp := (Nat.mem_primeFactors.mp (hS hqS)).1
        have := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
        rwa [this]
      · intro hpS
        have hp := (Nat.mem_primeFactors.mp (hS hpS)).1
        refine ⟨hp, Finset.dvd_prod_of_mem _ hpS, ?_⟩
        exact Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.mem_primeFactors.mp (hS hq)).1.ne_zero
    have := congrArg Nat.primeFactors heq
    rwa [hpf S₁ (Finset.mem_powerset.mp hS₁), hpf S₂ (Finset.mem_powerset.mp hS₂)] at this
  rw [hbij, Finset.sum_image hinj]
  have hfprod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → f (∏ q ∈ S, q) = ∏ q ∈ S, f q := by
    intro S hS
    induction S using Finset.cons_induction with
    | empty => simp [hf1]
    | cons p T hpT ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hpp := hS p (Finset.mem_cons_self _ _)
      have hT : ∀ q ∈ T, q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hqp := hT q hq
        exact (hpp.coprime_iff_not_dvd).mpr fun hdvd =>
          hpT ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hdvd ▸ hq)
      rw [hfmul p _ hcop, ih hT]
  calc ∑ S ∈ d.primeFactors.powerset, f (∏ q ∈ S, q)
      = ∑ S ∈ d.primeFactors.powerset, ∏ q ∈ S, f q := by
        refine Finset.sum_congr rfl fun S hS => hfprod S fun q hq =>
          (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hS hq)).1
    _ = ∏ q ∈ d.primeFactors, (1 + f q) := by
        rw [Finset.prod_one_add]

lemma prod_primeFactors_eq_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∏ q ∈ d.primeFactors, q = d := by
  have hd0 := hd.ne_zero
  calc ∏ q ∈ d.primeFactors, q
      = ∏ q ∈ d.primeFactors, q ^ d.factorization q := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
        have hle1 : d.factorization q ≤ 1 := by
          by_contra hgt
          have hge2 : 2 ≤ d.factorization q := by omega
          exact hqp.ne_one (Nat.isUnit_iff.mp (hd q (by
            simpa [sq] using (hqp.pow_dvd_iff_le_factorization hd0).mpr hge2)))
        have hge1 : 1 ≤ d.factorization q :=
          (hqp.pow_dvd_iff_le_factorization hd0).mp (by simpa using hqd)
        have hf1 : d.factorization q = 1 := Nat.le_antisymm hle1 hge1
        simp [hf1]
    _ = d.factorization.prod (fun q k => q ^ k) := by
        rw [Finsupp.prod, Nat.support_factorization]
    _ = d := Nat.prod_factorization_pow_eq_self hd0

lemma gSel_eq_prod_primeFactors_of_squarefree {a d : ℕ} (hd : Squarefree d) :
    gSel a d = ∏ q ∈ d.primeFactors, gSel a q := by
  unfold gSel omegaResM
  rw [Nat.cast_prod]
  have hdsq := prod_primeFactors_eq_of_squarefree hd
  calc (∏ q ∈ d.primeFactors, (omegaRes a q : ℝ)) / (d : ℝ)
      = (∏ q ∈ d.primeFactors, (omegaRes a q : ℝ)) / ((∏ q ∈ d.primeFactors, q : ℕ) : ℝ) := by
        rw [hdsq]
    _ = (∏ q ∈ d.primeFactors, (omegaRes a q : ℝ)) / (∏ q ∈ d.primeFactors, (q : ℝ)) := by
        rw [Nat.cast_prod]
    _ = ∏ q ∈ d.primeFactors, (omegaRes a q : ℝ) / (q : ℝ) := by rw [Finset.prod_div_distrib]
    _ = ∏ q ∈ d.primeFactors, (omegaResM a q : ℝ) / (q : ℝ) := by
        refine Finset.prod_congr rfl fun q hq => by rw [omegaResM_prime (Nat.mem_primeFactors.mp hq).1]

lemma sum_divisors_inv_hSel_eq {a d : ℕ} (ha : Even a) (hd : Squarefree d) :
    ∑ e ∈ d.divisors, (hSel a e)⁻¹ = (gSel a d)⁻¹ := by
  have heq := sum_divisors_eq_prod_of_squarefree hd (fun e => (hSel a e)⁻¹)
    (by simp [hSel_one])
    (fun x y hxy => by rw [hSel_mul_of_coprime hxy, mul_inv_rev, mul_comm])
  rw [heq]
  have hprod : ∏ q ∈ d.primeFactors, (1 + (hSel a q)⁻¹) =
      ∏ q ∈ d.primeFactors, (gSel a q)⁻¹ :=
    Finset.prod_congr rfl fun q hq => one_add_inv_hSel_prime ha (Nat.mem_primeFactors.mp hq).1
  rw [hprod, Finset.prod_inv_distrib, ← gSel_eq_prod_primeFactors_of_squarefree hd]

lemma sum_divisors_hSel_eq {a d : ℕ} (ha : Even a) (hd : Squarefree d) :
    ∑ e ∈ d.divisors, hSel a e = ∏ q ∈ d.primeFactors, (1 - gSel a q)⁻¹ := by
  rw [sum_divisors_eq_prod_of_squarefree hd (hSel a) (hSel_one a)
    (fun x y hxy => hSel_mul_of_coprime hxy)]
  exact Finset.prod_congr rfl fun q hq => one_add_hSel_prime ha (Nat.mem_primeFactors.mp hq).1

/-- For any `n`, `∑ e ∈ n.divisors, μ(e) = if n = 1 then 1 else 0`. -/
lemma sum_divisors_moebius_real (n : ℕ) :
    ∑ e ∈ n.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) = if n = 1 then 1 else 0 := by
  have h := ArithmeticFunction.moebius_mul_coe_zeta
  have hval := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℝ)) h
  rw [ArithmeticFunction.mul_apply] at hval
  have hlhs : ((∑ x ∈ n.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) x.2 : ℤ) : ℤ) : ℝ) =
      ∑ e ∈ n.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun i j =>
      ArithmeticFunction.moebius i * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) j : ℤ))]
    push_cast
    refine Finset.sum_congr rfl fun e he => ?_
    have hd0 : n / e ≠ 0 := by
      have ⟨hed, hn0⟩ := Nat.mem_divisors.mp he
      exact Nat.div_ne_zero_iff_of_dvd hed |>.mpr ⟨hn0, (Nat.pos_of_dvd_of_pos hed (Nat.pos_of_ne_zero hn0)).ne'⟩
    simp [ArithmeticFunction.zeta_apply, hd0]
  have hrhs : (((1 : ArithmeticFunction ℤ) n : ℤ) : ℝ) = if n = 1 then 1 else 0 := by
    simp [ArithmeticFunction.one_apply]
  exact hlhs.symm.trans (hval.trans hrhs)

/-- Number of solutions `r ∈ range D` to `D ∣ r * (a * r + 1)` equals `omegaResM a D`. -/
lemma card_bad_mod_eq_omegaResM (a D : ℕ) (hD : Squarefree D) :
    ((Finset.range D).filter (fun r => D ∣ r * (a * r + 1))).card = omegaResM a D := by
  have hprime_card : ∀ q : ℕ, q.Prime →
      ((Finset.range q).filter (fun r => q ∣ r * (a * r + 1))).card = omegaRes a q := by
    intro q hq
    unfold omegaRes
    by_cases hqa : q ∣ a
    · simp only [hqa, ↓reduceIte]
      have heq : (Finset.range q).filter (fun r => q ∣ r * (a * r + 1)) = {0} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hr, hdvd⟩
          rcases hq.dvd_mul.mp hdvd with h1 | h2
          · exact Nat.eq_zero_of_dvd_of_lt h1 hr
          · exfalso
            have h1 : q ∣ 1 := by
              have : q ∣ a * r := dvd_mul_of_dvd_left hqa r
              exact (Nat.dvd_add_right this).mp h2
            exact hq.not_dvd_one h1
        · rintro rfl; exact ⟨hq.pos, dvd_zero _⟩
      rw [heq, Finset.card_singleton]
    · simp only [hqa, ↓reduceIte]
      have : Fact q.Prime := ⟨hq⟩
      have ha0 : (a : ZMod q) ≠ 0 := by
        intro h; exact hqa ((ZMod.natCast_eq_zero_iff a q).mp h)
      let r1 : ℕ := (-(a : ZMod q)⁻¹).val
      have hr1_lt : r1 < q := ZMod.val_lt _
      have hr1_ne0 : r1 ≠ 0 := by
        intro h
        have : (-(a : ZMod q)⁻¹) = 0 := by
          have := congrArg (fun x : ℕ => (x : ZMod q)) h
          simpa [r1] using this
        have : (a : ZMod q)⁻¹ = 0 := neg_eq_zero.mp this
        exact inv_ne_zero ha0 this
      have heq : (Finset.range q).filter (fun r => q ∣ r * (a * r + 1)) = {0, r1} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hr, hdvd⟩
          rcases hq.dvd_mul.mp hdvd with h1 | h2
          · left; exact Nat.eq_zero_of_dvd_of_lt h1 hr
          · right
            have hz : (a : ZMod q) * (r : ZMod q) + 1 = 0 := by
              have := (ZMod.natCast_eq_zero_iff (a * r + 1) q).mpr h2
              push_cast at this; exact this
            have hrz : (r : ZMod q) = -(a : ZMod q)⁻¹ := by
              have hmul : (a : ZMod q) * (r : ZMod q) = -1 := eq_neg_of_add_eq_zero_left hz
              calc (r : ZMod q) = (a : ZMod q)⁻¹ * ((a : ZMod q) * (r : ZMod q)) := by
                    rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
                _ = (a : ZMod q)⁻¹ * (-1) := by rw [hmul]
                _ = -(a : ZMod q)⁻¹ := by ring
            have hval := congrArg ZMod.val hrz
            rwa [ZMod.val_natCast_of_lt hr] at hval
        · rintro (rfl | rfl)
          · exact ⟨hq.pos, by simp⟩
          · refine ⟨hr1_lt, dvd_mul_of_dvd_right ?_ _⟩
            rw [← ZMod.natCast_eq_zero_iff]
            push_cast
            simp only [r1, ZMod.natCast_zmod_val]
            rw [mul_neg, mul_inv_cancel₀ ha0]
            ring
      rw [heq, Finset.card_pair hr1_ne0.symm]
  -- Induction on number of prime factors
  suffices ∀ n : ℕ, ∀ D : ℕ, Squarefree D → D.primeFactors.card = n →
      ((Finset.range D).filter (fun r => D ∣ r * (a * r + 1))).card = omegaResM a D from
    this D.primeFactors.card D hD rfl
  intro n
  induction n with
  | zero =>
    intro D hD hcard
    have hD1 : D = 1 := by
      have hpf : D.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
      have hd0 := hD.ne_zero
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
      rw [hpf] at this; exact Finset.notMem_empty _ this
    subst hD1; simp [omegaResM_one]
  | succ k ih =>
    intro D hD hcard
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < D.primeFactors.card)
    have ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨D', hDD'⟩ := hpd
    have hD'sq : Squarefree D' := hD.squarefree_of_dvd ⟨p, by linarith⟩
    have hcop : Nat.Coprime p D' := by
      refine hpp.coprime_iff_not_dvd.mpr fun hpd' => ?_
      have : p * p ∣ D := by rw [hDD']; exact Nat.mul_dvd_mul_left p hpd'
      exact hpp.ne_one (Nat.isUnit_iff.mp (hD p this))
    have hcard' : D'.primeFactors.card = k := by
      have h1 : D.primeFactors = insert p D'.primeFactors := by
        rw [hDD', Nat.Coprime.primeFactors_mul hcop, hpp.primeFactors, Finset.singleton_union]
      have hnotmem : p ∉ D'.primeFactors := fun hm =>
        hpp.ne_one (Nat.isUnit_iff.mp (hD p (by
          rw [hDD']; exact Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_primeFactors hm))))
      rw [h1, Finset.card_insert_of_notMem hnotmem] at hcard
      omega
    have heq_card : ((Finset.range D).filter (fun r => D ∣ r * (a * r + 1))).card =
        ((Finset.range p).filter (fun r => p ∣ r * (a * r + 1))).card *
        ((Finset.range D').filter (fun r => D' ∣ r * (a * r + 1))).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun r _ => (r % p, r % D')) ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
        have hd1 : p ∣ r * (a * r + 1) := (hDD' ▸ dvd_mul_right p D').trans hr.2
        have hd2 : D' ∣ r * (a * r + 1) := (hDD' ▸ dvd_mul_left D' p).trans hr.2
        have hmod_quad : ∀ (m r : ℕ), m ∣ r * (a * r + 1) ↔ m ∣ (r % m) * (a * (r % m) + 1) := by
          intro m r
          have hcong : r ≡ r % m [MOD m] := (Nat.mod_modEq r m).symm
          have h1 : a * r + 1 ≡ a * (r % m) + 1 [MOD m] := (hcong.mul_left a).add_right 1
          have h2 : r * (a * r + 1) ≡ (r % m) * (a * (r % m) + 1) [MOD m] := hcong.mul h1
          exact ⟨fun h => Nat.dvd_of_mod_eq_zero (by rw [← h2]; exact Nat.mod_eq_zero_of_dvd h),
                 fun h => Nat.dvd_of_mod_eq_zero (by rw [h2]; exact Nat.mod_eq_zero_of_dvd h)⟩
        have hm1 : p ∣ (r % p) * (a * (r % p) + 1) := (hmod_quad p r).mp hd1
        have hm2 : D' ∣ (r % D') * (a * (r % D') + 1) := (hmod_quad D' r).mp hd2
        exact ⟨⟨Nat.mod_lt r hpp.pos, hm1⟩, ⟨Nat.mod_lt r (Nat.pos_of_ne_zero hD'sq.ne_zero), hm2⟩⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        have ⟨hp1, hD1⟩ := Prod.mk.inj heq
        have hr₁lt := (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)
        have hr₂lt := (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)
        have hc : r₁ ≡ r₂ [MOD p * D'] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp1, hD1⟩
        rw [← hDD'] at hc
        exact Nat.ModEq.eq_of_lt_of_lt hc hr₁lt hr₂lt
      · intro ⟨r₁, r₂⟩ hpair
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hpair
        let x := Nat.chineseRemainder hcop r₁ r₂
        have hxlt : x.1 < p * D' := by
          exact Nat.chineseRemainder_lt_mul hcop r₁ r₂ hpp.ne_zero hD'sq.ne_zero
        refine ⟨x.1, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range, hDD']
          refine ⟨hxlt, ?_⟩
          refine hcop.mul_dvd_of_dvd_of_dvd ?_ ?_
          · have hmod := x.2.1
            have hcong : x.1 * (a * x.1 + 1) ≡ r₁ * (a * r₁ + 1) [MOD p] :=
              hmod.mul ((hmod.mul_left a).add_right 1)
            exact Nat.dvd_of_mod_eq_zero (by rw [hcong]; exact Nat.mod_eq_zero_of_dvd hpair.1.2)
          · have hmod := x.2.2
            have hcong : x.1 * (a * x.1 + 1) ≡ r₂ * (a * r₂ + 1) [MOD D'] :=
              hmod.mul ((hmod.mul_left a).add_right 1)
            exact Nat.dvd_of_mod_eq_zero (by rw [hcong]; exact Nat.mod_eq_zero_of_dvd hpair.2.2)
        · ext
          · change x.1 % p = r₁
            have := x.2.1; rw [Nat.ModEq] at this
            rwa [Nat.mod_eq_of_lt hpair.1.1] at this
          · change x.1 % D' = r₂
            have := x.2.2; rw [Nat.ModEq] at this
            rwa [Nat.mod_eq_of_lt hpair.2.1] at this
    rw [heq_card, hprime_card p hpp, ih D' hD'sq hcard', hDD',
      omegaResM_mul_of_coprime hcop, omegaResM_prime hpp]

/-- Counting error bound for `D ∣ n * (a * n + 1)` on `Ioc M (2 * M)`. -/
lemma card_bad_Ioc_error (a M D : ℕ) (hD : Squarefree D) :
    |(((Finset.Ioc M (2 * M)).filter (fun n => D ∣ n * (a * n + 1))).card : ℝ) -
      (M : ℝ) * gSel a D| ≤ (omegaResM a D : ℝ) := by
  have hDpos : 0 < D := Nat.pos_of_ne_zero hD.ne_zero
  let R := (Finset.range D).filter (fun r => D ∣ r * (a * r + 1))
  have hRcard : R.card = omegaResM a D := card_bad_mod_eq_omegaResM a D hD
  have hpart : ((Finset.Ioc M (2 * M)).filter (fun n => D ∣ n * (a * n + 1))).card =
      ∑ r ∈ R, ((Finset.Ioc M (2 * M)).filter (fun n => n % D = r)).card := by
    have hbi : (Finset.Ioc M (2 * M)).filter (fun n => D ∣ n * (a * n + 1)) =
        R.biUnion (fun r => (Finset.Ioc M (2 * M)).filter (fun n => n % D = r)) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, R, Finset.mem_range]
      have hmod_quad : ∀ (r : ℕ), D ∣ r * (a * r + 1) ↔ D ∣ (r % D) * (a * (r % D) + 1) := by
        intro r
        have hcong : r ≡ r % D [MOD D] := (Nat.mod_modEq r D).symm
        have h2 : r * (a * r + 1) ≡ (r % D) * (a * (r % D) + 1) [MOD D] :=
          hcong.mul ((hcong.mul_left a).add_right 1)
        exact ⟨fun h => Nat.dvd_of_mod_eq_zero (by rw [← h2]; exact Nat.mod_eq_zero_of_dvd h),
               fun h => Nat.dvd_of_mod_eq_zero (by rw [h2]; exact Nat.mod_eq_zero_of_dvd h)⟩
      constructor
      · rintro ⟨hn, hdvd⟩
        exact ⟨n % D, ⟨Nat.mod_lt n hDpos, (hmod_quad n).mp hdvd⟩, hn, rfl⟩
      · rintro ⟨r, ⟨_, hr⟩, hn, rfl⟩
        exact ⟨hn, (hmod_quad n).mpr hr⟩
    rw [hbi, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    exact hne ((Finset.mem_filter.mp hn1).2.symm.trans (Finset.mem_filter.mp hn2).2)
  have hclass_lo : ∀ r ∈ R, (M / D : ℕ) ≤
      ((Finset.Ioc M (2 * M)).filter (fun n => n % D = r)).card := by
    intro r hr
    have hrlt : r < D := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    let off := (r + D - (M + 1) % D) % D
    have hoff_lt : off < D := Nat.mod_lt _ hDpos
    have hsub : (Finset.range (M / D)).image (fun q => M + 1 + q * D + off) ⊆
        (Finset.Ioc M (2 * M)).filter (fun n => n % D = r) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      have hqlt := Finset.mem_range.mp hq
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have h1 : (q + 1) * D ≤ (M / D) * D := Nat.mul_le_mul_right D hqlt
        have h2 : (M / D) * D ≤ M := Nat.div_mul_le_self M D
        nlinarith
      · have h1 : (M + 1 + q * D + off) % D = ((M + 1) % D + off) % D := by
          rw [show M + 1 + q * D + off = (M + 1 + off) + q * D by ring, Nat.add_mul_mod_self_right,
            Nat.add_mod, Nat.mod_mod]
        rw [h1]
        have hmlt : (M + 1) % D < D := Nat.mod_lt _ hDpos
        have h2 : ((M + 1) % D + off) % D = ((M + 1) % D + (r + D - (M + 1) % D)) % D := by
          simp only [off, Nat.add_mod, Nat.mod_mod]
        rw [h2, show (M + 1) % D + (r + D - (M + 1) % D) = r + D by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hrlt]
    calc (M / D : ℕ)
        = (Finset.range (M / D)).card := (Finset.card_range _).symm
      _ = ((Finset.range (M / D)).image (fun q => M + 1 + q * D + off)).card :=
          (Finset.card_image_of_injective _ fun q₁ q₂ h =>
            mul_right_cancel₀ hDpos.ne_zero (by omega)).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hclass_hi : ∀ r ∈ R,
      ((Finset.Ioc M (2 * M)).filter (fun n => n % D = r)).card ≤ M / D + 1 := by
    intro r _
    have hsub : ((Finset.Ioc M (2 * M)).filter (fun n => n % D = r)).image
        (fun n => (n - (M + 1)) / D) ⊆ Finset.range (M / D + 1) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
      have ⟨h1, h2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      rw [Finset.mem_range]
      have : (n - (M + 1)) / D ≤ M / D := Nat.div_le_div_right (by omega)
      omega
    have hinj : Set.InjOn (fun n => (n - (M + 1)) / D)
        ((Finset.Ioc M (2 * M)).filter (fun n => n % D = r)) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 := (Finset.mem_filter.mp hn₁)
      have h2 := (Finset.mem_filter.mp hn₂)
      have hlt1 := (Finset.mem_Ioc.mp h1.1).1
      have hlt2 := (Finset.mem_Ioc.mp h2.1).1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmod : n₁ % D = n₂ % D := h1.2.trans h2.2.symm
        have hdiff : D ≤ n₂ - n₁ := by
          have hd : D ∣ n₂ - n₁ := (Nat.modEq_iff_dvd' hlt.le).mp hmod
          exact Nat.le_of_dvd (by omega) hd
        have : (n₁ - (M + 1)) / D + 1 ≤ (n₂ - (M + 1)) / D := by
          have hle : (n₁ - (M + 1)) + D ≤ n₂ - (M + 1) := by omega
          calc (n₁ - (M + 1)) / D + 1 = ((n₁ - (M + 1)) + D) / D :=
                (Nat.add_div_right _ hDpos).symm
            _ ≤ (n₂ - (M + 1)) / D := Nat.div_le_div_right hle
        dsimp at heq; omega
      · have hmod : n₂ % D = n₁ % D := h2.2.trans h1.2.symm
        have hdiff : D ≤ n₁ - n₂ := by
          have hd : D ∣ n₁ - n₂ := (Nat.modEq_iff_dvd' hgt.le).mp hmod
          exact Nat.le_of_dvd (by omega) hd
        have : (n₂ - (M + 1)) / D + 1 ≤ (n₁ - (M + 1)) / D := by
          have hle : (n₂ - (M + 1)) + D ≤ n₁ - (M + 1) := by omega
          calc (n₂ - (M + 1)) / D + 1 = ((n₂ - (M + 1)) + D) / D :=
                (Nat.add_div_right _ hDpos).symm
            _ ≤ (n₁ - (M + 1)) / D := Nat.div_le_div_right hle
        dsimp at heq; omega
    calc ((Finset.Ioc M (2 * M)).filter (fun n => n % D = r)).card
        = (((Finset.Ioc M (2 * M)).filter (fun n => n % D = r)).image
            (fun n => (n - (M + 1)) / D)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (M / D + 1)).card := Finset.card_le_card hsub
      _ = M / D + 1 := Finset.card_range _
  have hlo : (R.card : ℝ) * ((M / D : ℕ) : ℝ) ≤
      (((Finset.Ioc M (2 * M)).filter (fun n => D ∣ n * (a * n + 1))).card : ℝ) := by
    rw [hpart]; push_cast
    calc (R.card : ℝ) * ((M / D : ℕ) : ℝ)
        = ∑ _r ∈ R, ((M / D : ℕ) : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun r hr => by exact_mod_cast hclass_lo r hr
  have hhi : (((Finset.Ioc M (2 * M)).filter (fun n => D ∣ n * (a * n + 1))).card : ℝ) ≤
      (R.card : ℝ) * (((M / D : ℕ) : ℝ) + 1) := by
    rw [hpart]; push_cast
    calc _ ≤ ∑ _r ∈ R, (((M / D : ℕ) : ℝ) + 1) :=
          Finset.sum_le_sum fun r hr => by exact_mod_cast hclass_hi r hr
      _ = (R.card : ℝ) * (((M / D : ℕ) : ℝ) + 1) := by simp; ring
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hdiv_lo : (M : ℝ) / (D : ℝ) - 1 ≤ ((M / D : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add hDpos (a := M)
    have : (M : ℝ) < ((M / D : ℕ) : ℝ) * (D : ℝ) + (D : ℝ) := by exact_mod_cast this
    rw [sub_le_iff_le_add, div_le_iff₀ hDposR]; linarith
  have hdiv_hi : ((M / D : ℕ) : ℝ) ≤ (M : ℝ) / (D : ℝ) := Nat.cast_div_le
  have hmg : (R.card : ℝ) * ((M : ℝ) / (D : ℝ)) = (M : ℝ) * gSel a D := by
    rw [hRcard, gSel]; ring
  rw [abs_le, ← hRcard]
  have hRnn : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- Squarefree integers in `[1, z]`. -/
def Dset (z : ℕ) : Finset ℕ := (Finset.Icc 1 z).filter Squarefree

/-- Lower bound on `GSel a z := ∑ d ∈ Dset z, hSel a d`. -/
noncomputable def GSel (a z : ℕ) : ℝ := ∑ d ∈ Dset z, hSel a d

lemma GSel_pos {a z : ℕ} (ha : Even a) (hz : 1 ≤ z) : 0 < GSel a z := by
  have h1 : (1 : ℕ) ∈ Dset z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩
  exact Finset.sum_pos (fun d _ => hSel_pos ha) ⟨1, h1⟩

/-- Optimal Selberg weights `λ_d`. -/
noncomputable def lamSel (a z d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d : ℤ) : ℝ) / GSel a z / gSel a d *
    ∑ m ∈ (Dset z).filter (fun m => d ∣ m), hSel a m

lemma abs_lamSel_le_one {a z d : ℕ} (ha : Even a) (hz : 1 ≤ z) (hd : d ∈ Dset z) :
    |lamSel a z d| ≤ 1 := by
  have ⟨hdIcc, hdsq⟩ := Finset.mem_filter.mp hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp hdIcc).1
  have hGpos : 0 < GSel a z := GSel_pos ha hz
  have hμ_abs : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hdsq]
    push_cast
    simp
  have hsum_eq : ∑ m ∈ (Dset z).filter (fun m => d ∣ m), hSel a m =
      hSel a d * ∑ r ∈ (Dset (z / d)).filter (fun r => Nat.Coprime r d), hSel a r := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter] at hm
      have ⟨hmIcc, hmsq⟩ := Finset.mem_filter.mp hm.1
      obtain ⟨r, rfl⟩ := hm.2
      rw [Nat.mul_div_cancel_left r hdpos]
      have hrpos : 1 ≤ r := by
        have := (Finset.mem_Icc.mp hmIcc).1
        rcases r with _ | r'
        · simp at this
        · omega
      have hrle : r ≤ z / d := (Nat.le_div_iff_mul_le hdpos).mpr (by linarith [(Finset.mem_Icc.mp hmIcc).2])
      have hrsq : Squarefree r := hmsq.squarefree_of_dvd (dvd_mul_left r d)
      have hcop : Nat.Coprime r d := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have hpr : p ∣ r := hpg.trans (Nat.gcd_dvd_left r d)
        have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_right r d)
        exact hp.ne_one (Nat.isUnit_iff.mp (hmsq p (Nat.mul_dvd_mul hpd hpr)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrpos, hrle⟩, hrsq⟩, hcop⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (Finset.mem_filter.mp hm₁).2
      have h2 := (Finset.mem_filter.mp hm₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro r hr
      have ⟨hrD, hcop⟩ := Finset.mem_filter.mp hr
      have ⟨hrIcc, hrsq⟩ := Finset.mem_filter.mp hrD
      refine ⟨d * r, ?_, Nat.mul_div_cancel_left r hdpos⟩
      have hle : d * r ≤ z := by
        have := (Nat.le_div_iff_mul_le hdpos).mp (Finset.mem_Icc.mp hrIcc).2
        linarith
      have hsq : Squarefree (d * r) := (Nat.squarefree_mul hcop.symm).mpr ⟨hdsq, hrsq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdpos (Finset.mem_Icc.mp hrIcc).1, hle⟩, hsq⟩, dvd_mul_right d r⟩
    · intro m hm
      have hdvd := (Finset.mem_filter.mp hm).2
      have hmsq := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
      obtain ⟨r, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left r hdpos]
      have hcop : Nat.Coprime d r := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        exact hp.ne_one (Nat.isUnit_iff.mp (hmsq p (Nat.mul_dvd_mul (hpg.trans (Nat.gcd_dvd_left d r))
          (hpg.trans (Nat.gcd_dvd_right d r)))))
      exact hSel_mul_of_coprime hcop
  have hprod_le : (∑ e ∈ d.divisors, hSel a e) *
      (∑ r ∈ (Dset (z / d)).filter (fun r => Nat.Coprime r d), hSel a r) ≤ GSel a z := by
    rw [Finset.sum_mul_sum]
    calc ∑ e ∈ d.divisors, ∑ r ∈ (Dset (z / d)).filter (fun r => Nat.Coprime r d), hSel a e * hSel a r
        = ∑ x ∈ d.divisors ×ˢ (Dset (z / d)).filter (fun r => Nat.Coprime r d), hSel a (x.1 * x.2) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun r hr => ?_
          have hed := (Nat.mem_divisors.mp he).1
          have hcop : Nat.Coprime e r := (Finset.mem_filter.mp hr).2.symm.coprime_dvd_left hed
          exact (hSel_mul_of_coprime hcop).symm
      _ ≤ ∑ m ∈ Dset z, hSel a m := by
          let S := (d.divisors ×ˢ (Dset (z / d)).filter (fun r => Nat.Coprime r d)).image (fun x => x.1 * x.2)
          have hsub : S ⊆ Dset z := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨⟨e, r⟩, hx, rfl⟩
            have ⟨he, hr⟩ := Finset.mem_product.mp hx
            have hed := (Nat.mem_divisors.mp he).1
            have ⟨hrD, hcop⟩ := Finset.mem_filter.mp hr
            have ⟨hrIcc, hrsq⟩ := Finset.mem_filter.mp hrD
            have hesq : Squarefree e := hdsq.squarefree_of_dvd hed
            have hepos : 1 ≤ e := Nat.pos_of_ne_zero hesq.ne_zero
            have hele : e ≤ d := Nat.le_of_dvd hdpos hed
            have hrle : r ≤ z / d := (Finset.mem_Icc.mp hrIcc).2
            have hmle : e * r ≤ z := calc e * r ≤ d * (z / d) := Nat.mul_le_mul hele hrle
              _ ≤ z := Nat.mul_div_le z d
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hepos (Finset.mem_Icc.mp hrIcc).1, hmle⟩, ?_⟩
            exact (Nat.squarefree_mul (hcop.symm.coprime_dvd_left hed)).mpr ⟨hesq, hrsq⟩
          have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
              ((d.divisors ×ˢ (Dset (z / d)).filter (fun r => Nat.Coprime r d)) : Finset (ℕ × ℕ)) := by
            intro ⟨e₁, r₁⟩ h₁ ⟨e₂, r₂⟩ h₂ heq
            rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
            have ⟨he₁, hr₁⟩ := h₁
            have ⟨he₂, hr₂⟩ := h₂
            have hed₁ := (Nat.mem_divisors.mp he₁).1
            have hed₂ := (Nat.mem_divisors.mp he₂).1
            dsimp at heq
            have he1_eq_e2 : e₁ = e₂ := by
              refine Nat.dvd_antisymm ?_ ?_
              · exact (Nat.Coprime.dvd_of_dvd_mul_right ((Finset.mem_filter.mp hr₂).2.symm.coprime_dvd_left hed₁))
                  (by rw [← heq]; exact dvd_mul_right e₁ r₁)
              · exact (Nat.Coprime.dvd_of_dvd_mul_right ((Finset.mem_filter.mp hr₁).2.symm.coprime_dvd_left hed₂))
                  (by rw [heq]; exact dvd_mul_right e₂ r₂)
            have he₁_nz : e₁ ≠ 0 := (hdsq.squarefree_of_dvd hed₁).ne_zero
            exact Prod.ext he1_eq_e2 (mul_left_cancel₀ he₁_nz (he1_eq_e2 ▸ heq))
          rw [← Finset.sum_image hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => (hSel_pos ha).le
  have hrel : hSel a d / gSel a d = ∑ e ∈ d.divisors, hSel a e := by
    rw [sum_divisors_hSel_eq ha hdsq, gSel_eq_prod_primeFactors_of_squarefree hdsq]
    rw [hSel_eq_prod_primeFactors, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hqp := (Nat.mem_primeFactors.mp hq).1
    rw [hSel_prime hqp, gSel, omegaResM_prime hqp]
    have h1 : (0 : ℝ) < (omegaRes a q : ℝ) := Nat.cast_pos.mpr (omegaRes_pos a q)
    have h2 : (omegaRes a q : ℝ) < (q : ℝ) := by exact_mod_cast omegaRes_lt_prime ha hqp
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero
    have hsub : (q : ℝ) - (omegaRes a q : ℝ) ≠ 0 := by linarith
    field_simp
  have hsum_nn : 0 ≤ ∑ r ∈ (Dset (z / d)).filter (fun r => Nat.Coprime r d), hSel a r :=
    Finset.sum_nonneg fun r _ => (hSel_pos ha).le
  have hfrac_le : (hSel a d / gSel a d) *
      ∑ r ∈ (Dset (z / d)).filter (fun r => Nat.Coprime r d), hSel a r / GSel a z ≤ 1 := by
    rw [← Finset.sum_div, mul_div_assoc', div_le_one hGpos, hrel]
    exact hprod_le
  unfold lamSel
  rw [hsum_eq, abs_mul, abs_div, abs_div, abs_of_pos hGpos, abs_of_pos (gSel_pos hdpos),
    abs_of_nonneg (mul_nonneg (hSel_pos ha).le hsum_nn)]
  calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| / GSel a z / gSel a d *
        (hSel a d * ∑ r ∈ (Dset (z / d)).filter (fun r => Nat.Coprime r d), hSel a r)
      ≤ 1 / GSel a z / gSel a d *
        (hSel a d * ∑ r ∈ (Dset (z / d)).filter (fun r => Nat.Coprime r d), hSel a r) := by
        gcongr
        · exact mul_nonneg (hSel_pos ha).le hsum_nn
        · exact (gSel_pos hdpos).le
    _ = (hSel a d / gSel a d) *
        (∑ r ∈ (Dset (z / d)).filter (fun r => Nat.Coprime r d), hSel a r / GSel a z) := by
        rw [← Finset.sum_div]; ring
    _ ≤ 1 := hfrac_le

lemma lamSel_one {a z : ℕ} (ha : Even a) (hz : 1 ≤ z) : lamSel a z 1 = 1 := by
  unfold lamSel
  have hGpos := (GSel_pos ha hz).ne'
  simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, gSel_one, div_one, one_dvd,
    Finset.filter_true]
  change 1 / GSel a z * GSel a z = 1
  field_simp

/-- Exact Selberg quadratic form evaluation:
`∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z, λ_{d₁} λ_{d₂} g(lcm d₁ d₂) = 1 / G(z)`. -/
lemma selberg_quadratic_eq {a z : ℕ} (ha : Even a) (hz : 1 ≤ z) :
    ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
      lamSel a z d₁ * lamSel a z d₂ * gSel a (Nat.lcm d₁ d₂) = (GSel a z)⁻¹ := by
  have hGpos := GSel_pos ha hz
  have hstep1 : ∀ d₁ ∈ Dset z, ∀ d₂ ∈ Dset z,
      gSel a (Nat.lcm d₁ d₂) = gSel a d₁ * gSel a d₂ * (gSel a (Nat.gcd d₁ d₂))⁻¹ := by
    intro d₁ hd₁ d₂ hd₂
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
    have hsq1 := (Finset.mem_filter.mp hd₁).2
    have hsq2 := (Finset.mem_filter.mp hd₂).2
    have hglcm : Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
    have hgcd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ h1
    have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos h1 h2
    have hgcd_sq : Squarefree (Nat.gcd d₁ d₂) := hsq1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
    have hlcm_sq : Squarefree (Nat.lcm d₁ d₂) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have hv1 : d₁.factorization p ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ d₁.factorization p := by omega
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq1 p (by
          simpa [sq] using (hp.pow_dvd_iff_le_factorization (by omega)).mpr hge2)))
      have hv2 : d₂.factorization p ≤ 1 := by
        by_contra hgt
        have hge2 : 2 ≤ d₂.factorization p := by omega
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq2 p (by
          simpa [sq] using (hp.pow_dvd_iff_le_factorization (by omega)).mpr hge2)))
      have hvl : (Nat.lcm d₁ d₂).factorization p = max (d₁.factorization p) (d₂.factorization p) := by
        rw [Nat.factorization_lcm (by omega) (by omega)]; rfl
      have hge2 : 2 ≤ (Nat.lcm d₁ d₂).factorization p :=
        (hp.pow_dvd_iff_le_factorization hlcm_pos.ne').mp (by simpa [sq] using hdvd)
      omega
    have hpf_eq : (Nat.gcd d₁ d₂).primeFactors ∪ (Nat.lcm d₁ d₂).primeFactors =
        d₁.primeFactors ∪ d₂.primeFactors := by
      ext p; simp only [Finset.mem_union, Nat.mem_primeFactors]
      constructor
      · rintro (⟨hp, hpg, _⟩ | ⟨hp, hpl, _⟩)
        · left; exact ⟨hp, hpg.trans (Nat.gcd_dvd_left d₁ d₂), by omega⟩
        · rcases hp.dvd_mul.mp (hpl.trans (hglcm ▸ dvd_mul_left _ _)) with h | h
          · left; exact ⟨hp, h, by omega⟩
          · right; exact ⟨hp, h, by omega⟩
      · rintro (⟨hp, hp1, _⟩ | ⟨hp, hp2, _⟩)
        · right; exact ⟨hp, hp1.trans (Nat.dvd_lcm_left d₁ d₂), hlcm_pos.ne'⟩
        · right; exact ⟨hp, hp2.trans (Nat.dvd_lcm_right d₁ d₂), hlcm_pos.ne'⟩
    have hprod_eq : gSel a (Nat.gcd d₁ d₂) * gSel a (Nat.lcm d₁ d₂) = gSel a d₁ * gSel a d₂ := by
      rw [gSel_eq_prod_primeFactors_of_squarefree hgcd_sq,
          gSel_eq_prod_primeFactors_of_squarefree hlcm_sq,
          gSel_eq_prod_primeFactors_of_squarefree hsq1,
          gSel_eq_prod_primeFactors_of_squarefree hsq2]
      have hmul1 : (∏ q ∈ (Nat.gcd d₁ d₂).primeFactors, gSel a q) *
          (∏ q ∈ (Nat.lcm d₁ d₂).primeFactors, gSel a q) =
          (∏ q ∈ (Nat.gcd d₁ d₂).primeFactors ∪ (Nat.lcm d₁ d₂).primeFactors, gSel a q) *
          (∏ q ∈ (Nat.gcd d₁ d₂).primeFactors ∩ (Nat.lcm d₁ d₂).primeFactors, gSel a q) :=
        (Finset.prod_union_inter).symm
      have hmul2 : (∏ q ∈ d₁.primeFactors, gSel a q) *
          (∏ q ∈ d₂.primeFactors, gSel a q) =
          (∏ q ∈ d₁.primeFactors ∪ d₂.primeFactors, gSel a q) *
          (∏ q ∈ d₁.primeFactors ∩ d₂.primeFactors, gSel a q) :=
        (Finset.prod_union_inter).symm
      have hinter_eq : (Nat.gcd d₁ d₂).primeFactors ∩ (Nat.lcm d₁ d₂).primeFactors =
          d₁.primeFactors ∩ d₂.primeFactors := by
        ext p; simp only [Finset.mem_inter, Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨hp, hpg, _⟩, _⟩
          exact ⟨⟨hp, hpg.trans (Nat.gcd_dvd_left d₁ d₂), by omega⟩,
                 ⟨hp, hpg.trans (Nat.gcd_dvd_right d₁ d₂), by omega⟩⟩
        · rintro ⟨⟨hp, hp1, _⟩, ⟨_, hp2, _⟩⟩
          exact ⟨⟨hp, Nat.dvd_gcd hp1 hp2, hgcd_pos.ne'⟩,
                 ⟨hp, hp1.trans (Nat.dvd_lcm_left d₁ d₂), hlcm_pos.ne'⟩⟩
      rw [hmul1, hmul2, hpf_eq, hinter_eq]
    have hg_ne := (gSel_pos (a := a) hgcd_pos).ne'
    field_simp [hg_ne]
    linarith [hprod_eq]
  have hinner : ∀ e ∈ Dset z,
      ∑ d ∈ (Dset z).filter (fun d => e ∣ d), lamSel a z d * gSel a d =
        ((ArithmeticFunction.moebius e : ℤ) : ℝ) * hSel a e / GSel a z := by
    intro e he
    have h1 : ∀ d ∈ (Dset z).filter (fun d => e ∣ d),
        lamSel a z d * gSel a d =
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) / GSel a z *
            ∑ m ∈ (Dset z).filter (fun m => d ∣ m), hSel a m := by
      intro d hd
      have hdpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
      unfold lamSel
      have hgne := (gSel_pos (a := a) hdpos).ne'
      field_simp [hgne]
    rw [Finset.sum_congr rfl h1]
    calc ∑ d ∈ (Dset z).filter (fun d => e ∣ d),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) / GSel a z *
            ∑ m ∈ (Dset z).filter (fun m => d ∣ m), hSel a m
        = (GSel a z)⁻¹ * ∑ d ∈ (Dset z).filter (fun d => e ∣ d),
            ∑ m ∈ (Dset z).filter (fun m => d ∣ m),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) * hSel a m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = (GSel a z)⁻¹ * ∑ m ∈ (Dset z).filter (fun m => e ∣ m),
            hSel a m * ∑ d ∈ m.divisors.filter (fun d => e ∣ d),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
          congr 1
          have hswap : ∀ (P : ℕ → ℕ → Prop) [DecidableRel P] (F : ℕ → ℕ → ℝ),
              (∑ d ∈ Dset z, ∑ m ∈ Dset z, if P d m then F d m else 0) =
              ∑ m ∈ Dset z, ∑ d ∈ Dset z, if P d m then F d m else 0 := fun _ _ _ => Finset.sum_comm
          have hL : (∑ d ∈ (Dset z).filter (fun d => e ∣ d),
              ∑ m ∈ (Dset z).filter (fun m => d ∣ m),
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) * hSel a m) =
              ∑ d ∈ Dset z, ∑ m ∈ Dset z,
                if e ∣ d ∧ d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * hSel a m else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hed : e ∣ d
            · simp only [hed, true_and, ↓reduceIte, Finset.sum_filter]
            · simp [hed]
          have hR : (∑ m ∈ (Dset z).filter (fun m => e ∣ m),
              hSel a m * ∑ d ∈ m.divisors.filter (fun d => e ∣ d),
                ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
              ∑ m ∈ Dset z, ∑ d ∈ Dset z,
                if e ∣ d ∧ d ∣ m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * hSel a m else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m hm => ?_
            have ⟨hmIcc, hmsq⟩ := Finset.mem_filter.mp hm
            by_cases hem : e ∣ m
            · simp only [hem, ↓reduceIte, Finset.mul_sum]
              have hdiv_eq : m.divisors.filter (fun d => e ∣ d) =
                  (Dset z).filter (fun d => e ∣ d ∧ d ∣ m) := by
                ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Dset, Finset.mem_Icc]
                constructor
                · rintro ⟨⟨hdm, hm0⟩, hed⟩
                  exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdm (Finset.mem_Icc.mp hmIcc).1,
                    (Nat.le_of_dvd (Finset.mem_Icc.mp hmIcc).1 hdm).trans (Finset.mem_Icc.mp hmIcc).2⟩,
                    hmsq.squarefree_of_dvd hdm⟩, hed, hdm⟩
                · rintro ⟨_, hed, hdm⟩
                  exact ⟨⟨hdm, hmsq.ne_zero⟩, hed⟩
              rw [hdiv_eq, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d _ => ?_
              by_cases hc : e ∣ d ∧ d ∣ m
              · simp [hc, mul_comm]
              · simp [hc]
            · simp only [hem, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun d _ => ?_
              have : ¬(e ∣ d ∧ d ∣ m) := fun ⟨h1, h2⟩ => hem (h1.trans h2)
              simp [this]
          rw [hL, hR, hswap]
      _ = (GSel a z)⁻¹ * (((ArithmeticFunction.moebius e : ℤ) : ℝ) * hSel a e) := by
          congr 1
          have hmob_eval : ∀ m ∈ (Dset z).filter (fun m => e ∣ m),
              ∑ d ∈ m.divisors.filter (fun d => e ∣ d), ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
                if m = e then ((ArithmeticFunction.moebius e : ℤ) : ℝ) else 0 := by
            intro m hm
            have ⟨hmD, hem⟩ := Finset.mem_filter.mp hm
            have hmsq := (Finset.mem_filter.mp hmD).2
            have hepos : 0 < e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
            obtain ⟨r, rfl⟩ := hem
            have hcop_er : Nat.Coprime e r := by
              rw [Nat.coprime_iff_gcd_eq_one]
              by_contra hne
              obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
              exact hp.ne_one (Nat.isUnit_iff.mp (hmsq p (Nat.mul_dvd_mul
                (hpg.trans (Nat.gcd_dvd_left e r)) (hpg.trans (Nat.gcd_dvd_right e r)))))
            have hbij : ∑ d ∈ (e * r).divisors.filter (fun d => e ∣ d),
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
                ((ArithmeticFunction.moebius e : ℤ) : ℝ) *
                  ∑ k ∈ r.divisors, ((ArithmeticFunction.moebius k : ℤ) : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun d _ => d / e) ?_ ?_ ?_ ?_
              · intro d hd
                have ⟨hdiv, hed⟩ := Finset.mem_filter.mp hd
                have ⟨hder, her0⟩ := Nat.mem_divisors.mp hdiv
                obtain ⟨k, rfl⟩ := hed
                rw [Nat.mul_div_cancel_left k hepos, Nat.mem_divisors]
                exact ⟨(Nat.mul_dvd_mul_iff_left hepos).mp hder, (right_ne_zero_of_mul her0)⟩
              · intro d₁ hd₁ d₂ hd₂ heq
                have h1 := (Finset.mem_filter.mp hd₁).2
                have h2 := (Finset.mem_filter.mp hd₂).2
                rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
              · intro k hk
                have ⟨hkr, hr0⟩ := Nat.mem_divisors.mp hk
                refine ⟨e * k, ?_, Nat.mul_div_cancel_left k hepos⟩
                rw [Finset.mem_filter, Nat.mem_divisors]
                exact ⟨⟨Nat.mul_dvd_mul_left e hkr, mul_ne_zero hepos.ne' hr0⟩, dvd_mul_right e k⟩
              · intro d hd
                have ⟨hdiv, hed⟩ := Finset.mem_filter.mp hd
                have ⟨hder, _⟩ := Nat.mem_divisors.mp hdiv
                obtain ⟨k, rfl⟩ := hed
                rw [Nat.mul_div_cancel_left k hepos]
                have hkr : k ∣ r := (Nat.mul_dvd_mul_iff_left hepos).mp hder
                have hcop_ek : Nat.Coprime e k := hcop_er.coprime_dvd_right hkr
                rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ek]
                push_cast; ring
            rw [hbij, sum_divisors_moebius_real r]
            by_cases hr1 : r = 1
            · subst hr1; simp
            · have hne : e * r ≠ e := fun h => hr1 (mul_left_cancel₀ hepos.ne' (by simpa using h))
              simp [hr1, hne]
          calc ∑ m ∈ (Dset z).filter (fun m => e ∣ m),
                hSel a m * ∑ d ∈ m.divisors.filter (fun d => e ∣ d),
                  ((ArithmeticFunction.moebius d : ℤ) : ℝ)
              = ∑ m ∈ (Dset z).filter (fun m => e ∣ m),
                  if m = e then ((ArithmeticFunction.moebius e : ℤ) : ℝ) * hSel a e else 0 := by
                refine Finset.sum_congr rfl fun m hm => ?_
                rw [hmob_eval m hm]
                by_cases hme : m = e <;> simp [hme, mul_comm]
            _ = ((ArithmeticFunction.moebius e : ℤ) : ℝ) * hSel a e := by
                rw [Finset.sum_ite_eq']
                have hemem : e ∈ (Dset z).filter (fun m => e ∣ m) :=
                  Finset.mem_filter.mpr ⟨he, dvd_refl e⟩
                simp [hemem]
      _ = ((ArithmeticFunction.moebius e : ℤ) : ℝ) * hSel a e / GSel a z := by ring
  calc ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
        lamSel a z d₁ * lamSel a z d₂ * gSel a (Nat.lcm d₁ d₂)
      = ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
          (lamSel a z d₁ * gSel a d₁) * (lamSel a z d₂ * gSel a d₂) *
            ∑ e ∈ (Nat.gcd d₁ d₂).divisors, (hSel a e)⁻¹ := by
        refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
        have hgcd_sq := (Finset.mem_filter.mp hd₁).2.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
        rw [hstep1 d₁ hd₁ d₂ hd₂, ← sum_divisors_inv_hSel_eq ha hgcd_sq]
        ring
    _ = ∑ e ∈ Dset z, (hSel a e)⁻¹ *
          (∑ d ∈ (Dset z).filter (fun d => e ∣ d), lamSel a z d * gSel a d) ^ 2 := by
        have hL : (∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
            (lamSel a z d₁ * gSel a d₁) * (lamSel a z d₂ * gSel a d₂) *
              ∑ e ∈ (Nat.gcd d₁ d₂).divisors, (hSel a e)⁻¹) =
            ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z, ∑ e ∈ Dset z,
              if e ∣ d₁ ∧ e ∣ d₂ then
                (hSel a e)⁻¹ * (lamSel a z d₁ * gSel a d₁) * (lamSel a z d₂ * gSel a d₂)
              else 0 := by
          refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
          have hsq1 := (Finset.mem_filter.mp hd₁).2
          have hdiv_eq : (Nat.gcd d₁ d₂).divisors =
              (Dset z).filter (fun e => e ∣ d₁ ∧ e ∣ d₂) := by
            ext e; simp only [Nat.mem_divisors, Finset.mem_filter, Dset, Finset.mem_Icc]
            constructor
            · rintro ⟨he, hgnz⟩
              have he1 := he.trans (Nat.gcd_dvd_left d₁ d₂)
              have he2 := he.trans (Nat.gcd_dvd_right d₁ d₂)
              exact ⟨⟨⟨Nat.pos_of_dvd_of_pos he1 h1,
                (Nat.le_of_dvd h1 he1).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2⟩,
                hsq1.squarefree_of_dvd he1⟩, he1, he2⟩
            · rintro ⟨_, he1, he2⟩
              exact ⟨Nat.dvd_gcd he1 he2, (Nat.gcd_pos_of_pos_left d₂ h1).ne'⟩
          rw [hdiv_eq, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases he : e ∣ d₁ ∧ e ∣ d₂ <;> simp [he]; ring
        rw [hL]
        calc ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z, ∑ e ∈ Dset z,
              (if e ∣ d₁ ∧ e ∣ d₂ then
                (hSel a e)⁻¹ * (lamSel a z d₁ * gSel a d₁) * (lamSel a z d₂ * gSel a d₂)
              else 0)
            = ∑ e ∈ Dset z, ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
                (if e ∣ d₁ ∧ e ∣ d₂ then
                  (hSel a e)⁻¹ * (lamSel a z d₁ * gSel a d₁) * (lamSel a z d₂ * gSel a d₂)
                else 0) := by
              conv_lhs => arg 2; ext d₁; rw [Finset.sum_comm]
              exact Finset.sum_comm
          _ = ∑ e ∈ Dset z, (hSel a e)⁻¹ *
                (∑ d ∈ (Dset z).filter (fun d => e ∣ d), lamSel a z d * gSel a d) ^ 2 := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun d₁ _ => ?_
              by_cases hd₁ : e ∣ d₁
              · simp only [hd₁, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun d₂ _ => ?_
                by_cases hd₂ : e ∣ d₂ <;> simp [hd₂]; ring
              · simp [hd₁]
    _ = ∑ e ∈ Dset z, (hSel a e)⁻¹ *
          (((ArithmeticFunction.moebius e : ℤ) : ℝ) * hSel a e / GSel a z) ^ 2 := by
        refine Finset.sum_congr rfl fun e he => by rw [hinner e he]
    _ = ∑ e ∈ Dset z, hSel a e / (GSel a z) ^ 2 := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hesq := (Finset.mem_filter.mp he).2
        have hμ_sq : ((ArithmeticFunction.moebius e : ℤ) : ℝ) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hesq]
          push_cast
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hhne := (hSel_pos (a := a) (d := e) ha).ne'
        have hGne := hGpos.ne'
        calc (hSel a e)⁻¹ * (((ArithmeticFunction.moebius e : ℤ) : ℝ) * hSel a e / GSel a z) ^ 2
            = (hSel a e)⁻¹ * (((ArithmeticFunction.moebius e : ℤ) : ℝ) ^ 2 * (hSel a e) ^ 2 / (GSel a z) ^ 2) := by
              ring
          _ = hSel a e / (GSel a z) ^ 2 := by rw [hμ_sq]; field_simp [hhne, hGne]
    _ = (GSel a z)⁻¹ := by
        rw [← Finset.sum_div]
        change GSel a z / (GSel a z) ^ 2 = (GSel a z)⁻¹
        have hGne := hGpos.ne'
        field_simp [hGne]

/-- Main Selberg sieve upper bound on `Ioc M (2 * M)`:
`#{n ∈ Ioc M (2*M) : n.Prime ∧ (a*n+1).Prime} ≤ M / G(z) + z^2 * (log z + 1)^2`
whenever `z ≤ M`. -/
lemma selberg_pair_count_le {a M z : ℕ} (ha : Even a) (hz : 1 ≤ z) (hzM : z ≤ M) :
    (((Finset.Ioc M (2 * M)).filter (fun n => n.Prime ∧ (a * n + 1).Prime)).card : ℝ) ≤
      (M : ℝ) / GSel a z + (z : ℝ) ^ 2 * (Real.log (z : ℝ) + 1) ^ 2 := by
  have hsq_bound : ∀ n ∈ (Finset.Ioc M (2 * M)).filter (fun n => n.Prime ∧ (a * n + 1).Prime),
      (1 : ℝ) ≤ (∑ d ∈ (Dset z).filter (fun d => d ∣ n * (a * n + 1)), lamSel a z d) ^ 2 := by
    intro n hn
    have ⟨hnIoc, hnp, hanp⟩ := Finset.mem_filter.mp hn
    have hMlt : M < n := (Finset.mem_Ioc.mp hnIoc).1
    have hfilt : (Dset z).filter (fun d => d ∣ n * (a * n + 1)) = {1} := by
      ext d; simp only [Finset.mem_filter, Dset, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨hd1, hdz⟩, _⟩, hdvd⟩
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hp_le_z : p ≤ z := (Nat.le_of_dvd (by omega) hpd).trans hdz
        rcases hp.dvd_mul.mp (hpd.trans hdvd) with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hp hnp).mp h1; omega
        · have := (Nat.prime_dvd_prime_iff_eq hp hanp).mp h2
          have : 1 ≤ a := by
            rcases a with _ | a'
            · simp at hanp; exact absurd hanp Nat.not_prime_one
            · omega
          nlinarith
      · rintro rfl; exact ⟨⟨⟨le_rfl, hz⟩, squarefree_one⟩, one_dvd _⟩
    rw [hfilt, Finset.sum_singleton, lamSel_one ha hz]; norm_num
  have hsum_expand : ∑ n ∈ Finset.Ioc M (2 * M),
      (∑ d ∈ (Dset z).filter (fun d => d ∣ n * (a * n + 1)), lamSel a z d) ^ 2 =
      ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
        lamSel a z d₁ * lamSel a z d₂ *
          (((Finset.Ioc M (2 * M)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (a * n + 1))).card : ℝ) := by
    have hrew : ∀ n ∈ Finset.Ioc M (2 * M),
        (∑ d ∈ (Dset z).filter (fun d => d ∣ n * (a * n + 1)), lamSel a z d) ^ 2 =
        ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
          if Nat.lcm d₁ d₂ ∣ n * (a * n + 1) then lamSel a z d₁ * lamSel a z d₂ else 0 := by
      intro n _
      rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : d₁ ∣ n * (a * n + 1)
      · simp only [h1, ↓reduceIte, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : d₂ ∣ n * (a * n + 1)
        · simp [h2, Nat.lcm_dvd h1 h2]
        · have : ¬ Nat.lcm d₁ d₂ ∣ n * (a * n + 1) := fun h => h2 ((Nat.dvd_lcm_right d₁ d₂).trans h)
          simp [h2, this]
      · simp only [h1, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun d₂ _ => ?_
        have : ¬ Nat.lcm d₁ d₂ ∣ n * (a * n + 1) := fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
        simp [this]
    rw [Finset.sum_congr rfl hrew]
    calc ∑ n ∈ Finset.Ioc M (2 * M), ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
          (if Nat.lcm d₁ d₂ ∣ n * (a * n + 1) then lamSel a z d₁ * lamSel a z d₂ else 0)
        = ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z, ∑ n ∈ Finset.Ioc M (2 * M),
            (if Nat.lcm d₁ d₂ ∣ n * (a * n + 1) then lamSel a z d₁ * lamSel a z d₂ else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_and_err :
      ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
        lamSel a z d₁ * lamSel a z d₂ *
          (((Finset.Ioc M (2 * M)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (a * n + 1))).card : ℝ) ≤
      (M : ℝ) / GSel a z + (∑ d ∈ Dset z, (omegaResM a d : ℝ)) ^ 2 := by
    have hsplit : ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
          lamSel a z d₁ * lamSel a z d₂ *
            (((Finset.Ioc M (2 * M)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (a * n + 1))).card : ℝ) -
        (M : ℝ) / GSel a z =
        ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
          lamSel a z d₁ * lamSel a z d₂ *
            ((((Finset.Ioc M (2 * M)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (a * n + 1))).card : ℝ) -
              (M : ℝ) * gSel a (Nat.lcm d₁ d₂)) := by
      rw [div_eq_mul_inv, ← selberg_quadratic_eq ha hz, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => by ring
    have herr_le : ∑ d₁ ∈ Dset z, ∑ d₂ ∈ Dset z,
          lamSel a z d₁ * lamSel a z d₂ *
            ((((Finset.Ioc M (2 * M)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (a * n + 1))).card : ℝ) -
              (M : ℝ) * gSel a (Nat.lcm d₁ d₂)) ≤
        (∑ d ∈ Dset z, (omegaResM a d : ℝ)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
      have hsq1 := (Finset.mem_filter.mp hd₁).2
      have hsq2 := (Finset.mem_filter.mp hd₂).2
      have hlcm_sq : Squarefree (Nat.lcm d₁ d₂) := by
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hdvd
        have hge2 : 2 ≤ (Nat.lcm d₁ d₂).factorization p :=
          (hp.pow_dvd_iff_le_factorization (Nat.lcm_pos h1 h2).ne').mp (by simpa [sq] using hdvd)
        have hvl : (Nat.lcm d₁ d₂).factorization p = max (d₁.factorization p) (d₂.factorization p) := by
          rw [Nat.factorization_lcm (by omega) (by omega)]; rfl
        have hv1 : d₁.factorization p ≤ 1 := by
          by_contra hgt
          have hge2 : 2 ≤ d₁.factorization p := by omega
          exact hp.ne_one (Nat.isUnit_iff.mp (hsq1 p (by
            simpa [sq] using (hp.pow_dvd_iff_le_factorization (by omega)).mpr hge2)))
        have hv2 : d₂.factorization p ≤ 1 := by
          by_contra hgt
          have hge2 : 2 ≤ d₂.factorization p := by omega
          exact hp.ne_one (Nat.isUnit_iff.mp (hsq2 p (by
            simpa [sq] using (hp.pow_dvd_iff_le_factorization (by omega)).mpr hge2)))
        omega
      have hcard_err := card_bad_Ioc_error a M (Nat.lcm d₁ d₂) hlcm_sq
      have hl1 := abs_lamSel_le_one ha hz hd₁
      have hl2 := abs_lamSel_le_one ha hz hd₂
      have hom_lcm : omegaResM a (Nat.lcm d₁ d₂) ≤ omegaResM a d₁ * omegaResM a d₂ := by
        unfold omegaResM
        have hsub : (Nat.lcm d₁ d₂).primeFactors ⊆ d₁.primeFactors ∪ d₂.primeFactors := by
          intro p hp
          have ⟨hpp, hpl, _⟩ := Nat.mem_primeFactors.mp hp
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
          have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
          rcases hpp.dvd_mul.mp (hpl.trans (Nat.gcd_mul_lcm d₁ d₂ ▸ dvd_mul_left _ _)) with h | h
          · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpp, h, by omega⟩)
          · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpp, h, by omega⟩)
        calc ∏ q ∈ (Nat.lcm d₁ d₂).primeFactors, omegaRes a q
            ≤ ∏ q ∈ d₁.primeFactors ∪ d₂.primeFactors, omegaRes a q :=
              Finset.prod_le_prod_of_subset_of_one_le' hsub fun q _ _ => omegaRes_pos a q
          _ ≤ (∏ q ∈ d₁.primeFactors ∪ d₂.primeFactors, omegaRes a q) *
              (∏ q ∈ d₁.primeFactors ∩ d₂.primeFactors, omegaRes a q) :=
              Nat.le_mul_of_pos_right _ (Finset.prod_pos fun q _ => omegaRes_pos a q)
          _ = (∏ q ∈ d₁.primeFactors, omegaRes a q) * (∏ q ∈ d₂.primeFactors, omegaRes a q) :=
              Finset.prod_union_inter
      calc lamSel a z d₁ * lamSel a z d₂ *
            ((((Finset.Ioc M (2 * M)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (a * n + 1))).card : ℝ) -
              (M : ℝ) * gSel a (Nat.lcm d₁ d₂))
          ≤ |lamSel a z d₁ * lamSel a z d₂ *
              ((((Finset.Ioc M (2 * M)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (a * n + 1))).card : ℝ) -
                (M : ℝ) * gSel a (Nat.lcm d₁ d₂))| := le_abs_self _
        _ = |lamSel a z d₁| * |lamSel a z d₂| *
              |(((Finset.Ioc M (2 * M)).filter (fun n => Nat.lcm d₁ d₂ ∣ n * (a * n + 1))).card : ℝ) -
                (M : ℝ) * gSel a (Nat.lcm d₁ d₂)| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * (omegaResM a (Nat.lcm d₁ d₂) : ℝ) := by gcongr
        _ ≤ (omegaResM a d₁ : ℝ) * (omegaResM a d₂ : ℝ) := by
            rw [one_mul, one_mul]; exact_mod_cast hom_lcm
    linarith [hsplit, herr_le]
  have hsum_om_le : ∑ d ∈ Dset z, (omegaResM a d : ℝ) ≤ (z : ℝ) * (Real.log (z : ℝ) + 1) := by
    have h1 : ∑ d ∈ Dset z, (omegaResM a d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 z, (d.divisors.card : ℝ) := by
      calc ∑ d ∈ Dset z, (omegaResM a d : ℝ)
          ≤ ∑ d ∈ Dset z, (d.divisors.card : ℝ) :=
            Finset.sum_le_sum fun d hd => by
              exact_mod_cast omegaResM_le_card_divisors a d
                (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1)
        _ ≤ ∑ d ∈ Finset.Icc 1 z, (d.divisors.card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have h2 : ∑ d ∈ Finset.Icc 1 z, d.divisors.card = ∑ u ∈ Finset.Icc 1 z, z / u := by
      have hL : ∑ d ∈ Finset.Icc 1 z, d.divisors.card =
          ∑ d ∈ Finset.Icc 1 z, ∑ u ∈ Finset.Icc 1 z, if u ∣ d then 1 else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have ⟨hd1, hdz⟩ := Finset.mem_Icc.mp hd
        have heq : d.divisors = (Finset.Icc 1 z).filter (fun u => u ∣ d) := by
          ext u; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨hud, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hud hd1, (Nat.le_of_dvd hd1 hud).trans hdz⟩, hud⟩,
                 fun ⟨_, hud⟩ => ⟨hud, by omega⟩⟩
        rw [heq, Finset.card_filter]
      rw [hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      have ⟨hu1, _⟩ := Finset.mem_Icc.mp hu
      rw [← Finset.card_filter]
      have hcard_eq : (Finset.Icc 1 (z / u)).card = z / u := by simp
      rw [← hcard_eq]
      refine Finset.card_bij (fun d _ => d / u) ?_ ?_ ?_
      · intro d hd
        have ⟨hdI, hud⟩ := Finset.mem_filter.mp hd
        rw [Finset.mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hdI).1 hud) hu1,
               Nat.div_le_div_right (Finset.mem_Icc.mp hdI).2⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2, heq]
      · intro q hq
        have ⟨hq1, hqz⟩ := Finset.mem_Icc.mp hq
        refine ⟨u * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hu1 hq1,
          by have := (Nat.le_div_iff_mul_le hu1).mp hqz; linarith⟩, dvd_mul_right u q⟩,
          Nat.mul_div_cancel_left q hu1⟩
    have h3 : (∑ u ∈ Finset.Icc 1 z, ((z / u : ℕ) : ℝ)) ≤
        (z : ℝ) * (Real.log (z : ℝ) + 1) := by
      calc ∑ u ∈ Finset.Icc 1 z, ((z / u : ℕ) : ℝ)
          ≤ ∑ u ∈ Finset.Icc 1 z, (z : ℝ) / (u : ℝ) :=
            Finset.sum_le_sum fun u _ => Nat.cast_div_le
        _ = (z : ℝ) * ∑ u ∈ Finset.Icc 1 z, ((u : ℝ))⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        _ = (z : ℝ) * (harmonic z : ℝ) := by
            rw [harmonic_eq_sum_Icc]; push_cast; rfl
        _ ≤ (z : ℝ) * (1 + Real.log (z : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_le_one_add_log z) (Nat.cast_nonneg z)
        _ = (z : ℝ) * (Real.log (z : ℝ) + 1) := by ring
    have h2R : (∑ d ∈ Finset.Icc 1 z, (d.divisors.card : ℝ)) =
        ∑ u ∈ Finset.Icc 1 z, ((z / u : ℕ) : ℝ) := by exact_mod_cast h2
    exact h1.trans (h2R.le.trans h3)
  calc (((Finset.Ioc M (2 * M)).filter (fun n => n.Prime ∧ (a * n + 1).Prime)).card : ℝ)
      = ∑ _n ∈ (Finset.Ioc M (2 * M)).filter (fun n => n.Prime ∧ (a * n + 1).Prime), (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ (Finset.Ioc M (2 * M)).filter (fun n => n.Prime ∧ (a * n + 1).Prime),
          (∑ d ∈ (Dset z).filter (fun d => d ∣ n * (a * n + 1)), lamSel a z d) ^ 2 :=
        Finset.sum_le_sum hsq_bound
    _ ≤ ∑ n ∈ Finset.Ioc M (2 * M),
          (∑ d ∈ (Dset z).filter (fun d => d ∣ n * (a * n + 1)), lamSel a z d) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ (M : ℝ) / GSel a z + (∑ d ∈ Dset z, (omegaResM a d : ℝ)) ^ 2 := by
        rw [hsum_expand]; exact hmain_and_err
    _ ≤ (M : ℝ) / GSel a z + ((z : ℝ) * (Real.log (z : ℝ) + 1)) ^ 2 := by
        gcongr
    _ = (M : ℝ) / GSel a z + (z : ℝ) ^ 2 * (Real.log (z : ℝ) + 1) ^ 2 := by ring

/-- Product over primes dividing `a`: `∏_{q ∣ a} (1 - 1/q)⁻¹ = a / φ(a)`. -/
lemma prod_inv_one_sub_prime_eq_div_totient {a : ℕ} (ha : 0 < a) :
    ∏ q ∈ a.primeFactors, ((1 : ℝ) - 1 / (q : ℝ))⁻¹ = (a : ℝ) / (Nat.totient a : ℝ) := by
  have hphi := Nat.totient_eq_mul_prod_factors a
  have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ha)
  have hphi' : (Nat.totient a : ℝ) = (a : ℝ) * ∏ q ∈ a.primeFactors, ((1 : ℝ) - 1 / (q : ℝ)) := by
    have hq := congrArg (fun x : ℚ => (x : ℝ)) hphi
    push_cast at hq
    simpa [one_div] using hq
  rw [Finset.prod_inv_distrib]
  have hprod_ne : (∏ q ∈ a.primeFactors, ((1 : ℝ) - 1 / (q : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hq).1.two_le
    have : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  field_simp [hphi_pos.ne', hprod_ne]
  linarith [hphi']


/-- Geometric sum helper: `(1 - x) * ∑ k ∈ range m, x^k = 1 - x^m`. -/
lemma one_sub_mul_sum_range_pow (x : ℝ) (m : ℕ) :
    (1 - x) * ∑ k ∈ Finset.range m, x ^ k = 1 - x ^ m := by
  induction m with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

lemma sum_range_pow_le_inv_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, x ^ k ≤ (1 - x)⁻¹ := by
  rw [← one_div, le_div_iff₀' (by linarith), one_sub_mul_sum_range_pow]
  linarith [pow_nonneg hx0 m]

/-- Universal finite Euler product upper bound:
for any nonnegative multiplicative `f` (`f 1 = 1`), finite set of primes `P`, and cutoff `z`,
`∑ n ∈ (Icc 1 z).filter (·.primeFactors ⊆ P), f n ≤ ∏ p ∈ P, ∑ k ∈ range (z + 1), f (p ^ k)`. -/
lemma sum_smooth_le_euler_prod (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℕ)
    (f : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hfmul : ∀ x y, Nat.Coprime x y → f (x * y) = f x * f y) :
    ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors ⊆ P), f n ≤
      ∏ p ∈ P, ∑ k ∈ Finset.range (z + 1), f (p ^ k) := by
  -- Induction on `P`! Zero dependent `Fin` tuples, zero `Fintype.prod_sum` overhead!
  induction P using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 z).filter (fun n => n.primeFactors ⊆ ∅) ⊆ {1} := by
      intro n hn
      have ⟨hnI, hpf⟩ := Finset.mem_filter.mp hn
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne
      have : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by
        have := (Finset.mem_Icc.mp hnI).1; omega⟩
      exact Finset.notMem_empty p (hpf this)
    calc ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors ⊆ ∅), f n
        ≤ ∑ n ∈ ({1} : Finset ℕ), f n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hf_nn n
      _ = 1 := by simp [hf1]
  | cons p T hpT ih =>
    have hpp : p.Prime := hP p (Finset.mem_cons_self _ _)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hP q (Finset.mem_cons_of_mem hq)
    rw [Finset.prod_cons]
    let S := (Finset.Icc 1 z).filter (fun n => n.primeFactors ⊆ insert p T)
    let S_T := (Finset.Icc 1 z).filter (fun n => n.primeFactors ⊆ T)
    have hpart : S ⊆ (Finset.range (z + 1) ×ˢ S_T).image (fun km => p ^ km.1 * km.2) := by
      intro n hn
      have ⟨hnI, hpf⟩ := Finset.mem_filter.mp hn
      have hn1 := (Finset.mem_Icc.mp hnI).1
      have hnz := (Finset.mem_Icc.mp hnI).2
      let k := n.factorization p
      let m := n / p ^ k
      have hpow_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpow_dvd
      have hkle : k < z + 1 := by
        have h1 : k < p ^ k := Nat.lt_pow_self hpp.one_lt
        have h2 : p ^ k ≤ n := Nat.le_of_dvd hn1 hpow_dvd
        omega
      have hm_pos : 1 ≤ m := by
        rcases m with _ | m'
        · simp at hmul; omega
        · omega
      have hm_le : m ≤ z := (Nat.div_le_self n (p ^ k)).trans hnz
      have hmpf : m.primeFactors ⊆ T := by
        intro q hq
        have ⟨hqp, hqm, _⟩ := Nat.mem_primeFactors.mp hq
        have hqn : q ∣ n := hqm.trans ⟨p ^ k, by rw [← hmul, mul_comm]⟩
        have hqmem : q ∈ insert p T := hpf (Nat.mem_primeFactors.mpr ⟨hqp, hqn, by omega⟩)
        rcases Finset.mem_insert.mp hqmem with hqp_eq | hqT
        · exfalso
          have h1 : p ^ (k + 1) ∣ n := by
            rw [pow_succ, ← hmul]; exact Nat.mul_dvd_mul_left (p ^ k) (hqp_eq ▸ hqm)
          have h2 : k + 1 ≤ n.factorization p :=
            (hpp.pow_dvd_iff_le_factorization (by omega)).mp h1
          omega
        · exact hqT
      refine Finset.mem_image.mpr ⟨(k, m), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hkle, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hmpf⟩⟩,
        hmul⟩
    have hcop_km : ∀ k m, m ∈ S_T → Nat.Coprime (p ^ k) m := by
      intro k m hm
      refine (hpp.coprime_iff_not_dvd.mpr fun hpm => ?_).pow_left k
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      exact hpT ((Finset.mem_filter.mp hm).2 (Nat.mem_primeFactors.mpr ⟨hpp, hpm, by omega⟩))
    calc ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors ⊆ Finset.cons p T hpT), f n
        = ∑ n ∈ S, f n := by simp [S, Finset.cons_eq_insert]
      _ ≤ ∑ n ∈ (Finset.range (z + 1) ×ˢ S_T).image (fun km => p ^ km.1 * km.2), f n :=
          Finset.sum_le_sum_of_subset_of_nonneg hpart fun n _ _ => hf_nn n
      _ ≤ ∑ km ∈ Finset.range (z + 1) ×ˢ S_T, f (p ^ km.1 * km.2) :=
          Finset.sum_image_le_of_nonneg fun km _ => hf_nn _
      _ = ∑ k ∈ Finset.range (z + 1), ∑ m ∈ S_T, f (p ^ k) * f m := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m hm =>
            hfmul (p ^ k) m (hcop_km k m hm)
      _ = (∑ k ∈ Finset.range (z + 1), f (p ^ k)) * ∑ m ∈ S_T, f m := by
          rw [Finset.sum_mul_sum]
      _ ≤ (∑ k ∈ Finset.range (z + 1), f (p ^ k)) * ∏ q ∈ T, ∑ k ∈ Finset.range (z + 1), f (q ^ k) :=
          mul_le_mul_of_nonneg_left (ih hT) (Finset.sum_nonneg fun k _ => hf_nn _)

/-- Number of prime factors of `r` (with multiplicity) not dividing `a`. -/
noncomputable def omegaAvoid (a r : ℕ) : ℕ :=
  ∑ q ∈ r.primeFactors.filter (fun q => ¬ q ∣ a), r.factorization q

lemma omegaAvoid_one (a : ℕ) : omegaAvoid a 1 = 0 := by simp [omegaAvoid]

lemma omegaAvoid_mul_of_coprime {a x y : ℕ} (hcop : Nat.Coprime x y) :
    omegaAvoid a (x * y) = omegaAvoid a x + omegaAvoid a y := by
  by_cases hx : x = 0
  · subst hx
    have hy1 : y = 1 := by simpa [Nat.Coprime] using hcop
    subst hy1; simp [omegaAvoid]
  by_cases hy : y = 0
  · subst hy
    have hx1 : x = 1 := by simpa [Nat.Coprime] using hcop
    subst hx1; simp [omegaAvoid]
  unfold omegaAvoid
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.filter_union,
      Finset.sum_union (hcop.disjoint_primeFactors.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hqx := (Finset.mem_filter.mp hq).1
    have hqy : q ∉ y.primeFactors := fun h => Finset.disjoint_left.mp hcop.disjoint_primeFactors hqx h
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
    have : y.factorization q = 0 := by
      rw [← Nat.support_factorization] at hqy
      exact Finsupp.notMem_support_iff.mp hqy
    omega
  · refine Finset.sum_congr rfl fun q hq => ?_
    have hqy := (Finset.mem_filter.mp hq).1
    have hqx : q ∉ x.primeFactors := fun h => Finset.disjoint_right.mp hcop.disjoint_primeFactors hqy h
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
    have : x.factorization q = 0 := by
      rw [← Nat.support_factorization] at hqx
      exact Finsupp.notMem_support_iff.mp hqx
    omega

lemma omegaAvoid_prime_pow {a q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    omegaAvoid a (q ^ k) = if q ∣ a then 0 else k := by
  unfold omegaAvoid
  have hknz : k ≠ 0 := by omega
  have hpf : (q ^ k).primeFactors = {q} := by
    rw [Nat.primeFactors_pow q hknz, hq.primeFactors]
  rw [hpf]
  by_cases hqa : q ∣ a
  · simp [hqa]
  · simp [hqa, Finset.filter_singleton, hq.factorization_self]

lemma omegaAvoid_mul {a x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    omegaAvoid a (x * y) = omegaAvoid a x + omegaAvoid a y := by
  unfold omegaAvoid
  have h1 : (x * y).primeFactors = x.primeFactors ∪ y.primeFactors := Nat.primeFactors_mul hx hy
  rw [h1, Finset.filter_union]
  have heq : ∑ q ∈ x.primeFactors.filter (fun q => ¬ q ∣ a) ∪ y.primeFactors.filter (fun q => ¬ q ∣ a),
      (x * y).factorization q =
      ∑ q ∈ x.primeFactors.filter (fun q => ¬ q ∣ a) ∪ y.primeFactors.filter (fun q => ¬ q ∣ a),
        (x.factorization q + y.factorization q) := by
    refine Finset.sum_congr rfl fun q _ => by rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
  rw [heq, Finset.sum_add_distrib]
  congr 1
  · refine (Finset.sum_subset Finset.subset_union_left fun q hq hnot => ?_).symm
    have hq_not_x : q ∉ x.primeFactors := fun hx' => hnot (Finset.mem_filter.mpr ⟨hx', (Finset.mem_filter.mp (Finset.mem_union.mp hq |>.resolve_left hnot)).2⟩)
    rw [← Nat.support_factorization] at hq_not_x
    exact Finsupp.notMem_support_iff.mp hq_not_x
  · refine (Finset.sum_subset Finset.subset_union_right fun q hq hnot => ?_).symm
    have hq_not_y : q ∉ y.primeFactors := fun hy' => hnot (Finset.mem_filter.mpr ⟨hy', (Finset.mem_filter.mp (Finset.mem_union.mp hq |>.resolve_right hnot)).2⟩)
    rw [← Nat.support_factorization] at hq_not_y
    exact Finsupp.notMem_support_iff.mp hq_not_y

/-- Lower bound on `∑ r ∈ Icc 1 z, 2^(omegaAvoid a r) / r ≤ GSel a z`. -/
lemma sum_fSel_le_GSel {a z : ℕ} (ha : Even a) (_hz : 1 ≤ z) :
    ∑ r ∈ Finset.Icc 1 z, (2 : ℝ) ^ omegaAvoid a r / (r : ℝ) ≤ GSel a z := by
  let fSel : ℕ → ℝ := fun r => (2 : ℝ) ^ omegaAvoid a r / (r : ℝ)
  have hf_nn : ∀ n, 0 ≤ fSel n := fun n => by dsimp [fSel]; positivity
  have hf1 : fSel 1 = 1 := by simp [fSel, omegaAvoid_one]
  have hfmul_all : ∀ x y, x ≠ 0 → y ≠ 0 → fSel (x * y) = fSel x * fSel y := by
    intro x y hx hy; dsimp [fSel]
    rw [omegaAvoid_mul hx hy, pow_add, Nat.cast_mul]; ring
  have hfmul : ∀ x y, Nat.Coprime x y → fSel (x * y) = fSel x * fSel y := by
    intro x y hcop; dsimp [fSel]
    rw [omegaAvoid_mul_of_coprime hcop, pow_add, Nat.cast_mul]; ring
  have hpart : Finset.Icc 1 z =
      (Dset z).biUnion (fun d => (Finset.Icc 1 z).filter (fun r => (∏ q ∈ r.primeFactors, q) = d)) := by
    ext r; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Dset]
    constructor
    · intro hr
      let d := ∏ q ∈ r.primeFactors, q
      have hddvd : d ∣ r := Nat.prod_primeFactors_dvd r
      have hdpos : 1 ≤ d := Finset.prod_pos fun q hq => (Nat.mem_primeFactors.mp hq).1.pos
      have hdle : d ≤ z := (Nat.le_of_dvd hr.1 hddvd).trans hr.2
      have hdsq : Squarefree d := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hdvd
        have hge2 : 2 ≤ d.factorization p :=
          (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa [sq] using hdvd)
        have hfac1 : d.factorization p ≤ 1 := by
          change (∏ q ∈ r.primeFactors, q).factorization p ≤ 1
          rw [Nat.factorization_prod (fun q hq => (Nat.mem_primeFactors.mp hq).1.ne_zero),
              Finsupp.finsetSum_apply]
          have : ∀ q ∈ r.primeFactors, q.factorization p = if q = p then 1 else 0 := by
            intro q hq
            have hqp := (Nat.mem_primeFactors.mp hq).1
            by_cases h : q = p
            · subst h; simp [hp.factorization_self]
            · simp [h, Nat.factorization_eq_zero_of_not_dvd (fun hd' =>
                h ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hd').symm)]
          rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
          split_ifs <;> omega
        omega
      exact ⟨d, ⟨⟨hdpos, hdle⟩, hdsq⟩, hr, rfl⟩
    · rintro ⟨_, _, hr, _⟩; exact hr
  have hrad : ∀ d ∈ Dset z,
      ∑ r ∈ (Finset.Icc 1 z).filter (fun r => (∏ q ∈ r.primeFactors, q) = d), fSel r ≤ hSel a d := by
    intro d hd
    have ⟨hdIcc, hdsq⟩ := Finset.mem_filter.mp hd
    have hd1 := (Finset.mem_Icc.mp hdIcc).1
    have hfd_eq : fSel d = gSel a d := by
      have hd_eq : d = ∏ q ∈ d.primeFactors, q := (prod_primeFactors_eq_of_squarefree hdsq).symm
      dsimp [fSel, gSel, omegaResM, omegaAvoid]
      have hnum : (2 : ℝ) ^ (∑ q ∈ d.primeFactors.filter (fun q => ¬ q ∣ a), d.factorization q) =
          (∏ q ∈ d.primeFactors, omegaRes a q : ℕ) := by
        have hfac1 : ∀ q ∈ d.primeFactors, d.factorization q = 1 := by
          intro q hq
          have ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
          have hle1 : d.factorization q ≤ 1 := by
            by_contra hgt; have hge2 : 2 ≤ d.factorization q := by omega
            exact hqp.ne_one (Nat.isUnit_iff.mp (hdsq q (by
              simpa [sq] using (hqp.pow_dvd_iff_le_factorization (by omega)).mpr hge2)))
          have hge1 : 1 ≤ d.factorization q :=
            (hqp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hqd)
          omega
        rw [Finset.sum_congr rfl fun q hq => hfac1 q (Finset.mem_filter.mp hq).1]
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.cast_prod]
        rw [← Finset.prod_filter_mul_prod_filter_not d.primeFactors (fun q => q ∣ a)]
        have h1 : ∏ q ∈ d.primeFactors.filter (fun q => q ∣ a), (omegaRes a q : ℝ) = 1 :=
          Finset.prod_eq_one fun q hq => by simp [omegaRes, (Finset.mem_filter.mp hq).2]
        have h2 : ∏ q ∈ d.primeFactors.filter (fun q => ¬ q ∣ a), (omegaRes a q : ℝ) =
            (2 : ℝ) ^ (d.primeFactors.filter (fun q => ¬ q ∣ a)).card := by
          calc _ = ∏ _q ∈ d.primeFactors.filter (fun q => ¬ q ∣ a), (2 : ℝ) :=
                Finset.prod_congr rfl fun q hq => by simp [omegaRes, (Finset.mem_filter.mp hq).2]
            _ = _ := by simp
        rw [h1, one_mul, h2]
      rw [hnum]
    have hmap : ∑ r ∈ (Finset.Icc 1 z).filter (fun r => (∏ q ∈ r.primeFactors, q) = d), fSel r ≤
        fSel d * ∑ m ∈ (Finset.Icc 1 z).filter (fun m => m.primeFactors ⊆ d.primeFactors), fSel m := by
      rw [Finset.mul_sum]
      let S := (Finset.Icc 1 z).filter (fun r => (∏ q ∈ r.primeFactors, q) = d)
      let M := (Finset.Icc 1 z).filter (fun m => m.primeFactors ⊆ d.primeFactors)
      have hsub : S.image (fun r => r / d) ⊆ M := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
        have ⟨hrI, hrad_r⟩ := Finset.mem_filter.mp hr
        have hr1 := (Finset.mem_Icc.mp hrI).1
        have hddvd : d ∣ r := hrad_r ▸ Nat.prod_primeFactors_dvd r
        have hm1 : 1 ≤ r / d := Nat.div_pos (Nat.le_of_dvd hr1 hddvd) hd1
        have hmz : r / d ≤ z := (Nat.div_le_self r d).trans (Finset.mem_Icc.mp hrI).2
        have hmpf : (r / d).primeFactors ⊆ d.primeFactors := by
          intro q hq
          have ⟨hqp, hqm, _⟩ := Nat.mem_primeFactors.mp hq
          have hqr : q ∣ r := hqm.trans (Nat.div_dvd_of_dvd hddvd)
          have hq_in_r : q ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqr, by omega⟩
          have hqd : q ∣ d := hrad_r ▸ Finset.dvd_prod_of_mem _ hq_in_r
          exact Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmz⟩, hmpf⟩
      have hinj : Set.InjOn (fun r => r / d) S := by
        intro r₁ hr₁ r₂ hr₂ heq
        dsimp at heq
        have hd1' : d ∣ r₁ := (Finset.mem_filter.mp hr₁).2 ▸ Nat.prod_primeFactors_dvd r₁
        have hd2' : d ∣ r₂ := (Finset.mem_filter.mp hr₂).2 ▸ Nat.prod_primeFactors_dvd r₂
        rw [← Nat.mul_div_cancel' hd1', ← Nat.mul_div_cancel' hd2', heq]
      have hterm : ∀ r ∈ S, fSel r = fSel d * fSel (r / d) := by
        intro r hr
        have ⟨hrI, hrad_r⟩ := Finset.mem_filter.mp hr
        have hddvd : d ∣ r := hrad_r ▸ Nat.prod_primeFactors_dvd r
        have hm1 : 1 ≤ r / d := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hrI).1 hddvd) hd1
        conv_lhs => rw [← Nat.mul_div_cancel' hddvd]
        exact hfmul_all d (r / d) (by omega) (by omega)
      calc ∑ r ∈ S, fSel r
          = ∑ r ∈ S, fSel d * fSel (r / d) := Finset.sum_congr rfl hterm
        _ = ∑ m ∈ S.image (fun r => r / d), fSel d * fSel m :=
            (Finset.sum_image (f := fun m => fSel d * fSel m) hinj).symm
        _ ≤ ∑ m ∈ M, fSel d * fSel m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => mul_nonneg (hf_nn d) (hf_nn m)
    have heuler := sum_smooth_le_euler_prod d.primeFactors
      (fun q hq => (Nat.mem_primeFactors.mp hq).1) z fSel hf_nn hf1 hfmul
    have hprod_le : ∏ q ∈ d.primeFactors, ∑ k ∈ Finset.range (z + 1), fSel (q ^ k) ≤
        ∏ q ∈ d.primeFactors, (1 - gSel a q)⁻¹ := by
      refine Finset.prod_le_prod (fun q _ => Finset.sum_nonneg fun k _ => hf_nn _) fun q hq => ?_
      have hqp := (Nat.mem_primeFactors.mp hq).1
      have hterm : ∀ k : ℕ, fSel (q ^ k) = (gSel a q) ^ k := by
        intro k
        rcases k with _ | k'
        · simp [hf1]
        · dsimp [fSel, gSel]
          rw [omegaAvoid_prime_pow hqp (by omega), omegaResM_prime hqp]
          by_cases hqa : q ∣ a
          · simp [omegaRes, hqa, Nat.cast_pow, one_div, inv_pow]
          · simp [omegaRes, hqa, Nat.cast_pow, div_pow]
      rw [Finset.sum_congr rfl fun k _ => hterm k]
      exact sum_range_pow_le_inv_one_sub (gSel_pos hqp.pos).le (gSel_lt_one ha hqp) (z + 1)
    calc ∑ r ∈ (Finset.Icc 1 z).filter (fun r => (∏ q ∈ r.primeFactors, q) = d), fSel r
        ≤ fSel d * ∑ m ∈ (Finset.Icc 1 z).filter (fun m => m.primeFactors ⊆ d.primeFactors), fSel m := hmap
      _ ≤ gSel a d * ∏ q ∈ d.primeFactors, (1 - gSel a q)⁻¹ := by
          rw [hfd_eq]
          exact mul_le_mul_of_nonneg_left (heuler.trans hprod_le) (gSel_pos (a := a) hd1).le
      _ = hSel a d := by
          rw [gSel_eq_prod_primeFactors_of_squarefree hdsq, hSel_eq_prod_primeFactors,
              ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun q hq => ?_
          have hqp := (Nat.mem_primeFactors.mp hq).1
          rw [hSel_prime hqp, gSel, omegaResM_prime hqp]
          have h2 : (omegaRes a q : ℝ) < (q : ℝ) := by exact_mod_cast omegaRes_lt_prime ha hqp
          have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqp.ne_zero
          have hsub : (q : ℝ) - (omegaRes a q : ℝ) ≠ 0 := by linarith
          field_simp [hq0, hsub]
  calc ∑ r ∈ Finset.Icc 1 z, fSel r
      = ∑ d ∈ Dset z, ∑ r ∈ (Finset.Icc 1 z).filter (fun r => (∏ q ∈ r.primeFactors, q) = d), fSel r := by
        conv_lhs => rw [hpart]
        refine Finset.sum_biUnion fun d₁ _ d₂ _ hne => ?_
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        exact hne ((Finset.mem_filter.mp hr1).2.symm.trans (Finset.mem_filter.mp hr2).2)
    _ ≤ ∑ d ∈ Dset z, hSel a d := Finset.sum_le_sum hrad

/-- `∑_{e ∈ Icc 1 z, e.primeFactors ⊆ a.primeFactors} 1/e ≤ a / φ(a)`. -/
lemma sum_smooth_inv_le_div_totient {a z : ℕ} (ha : 0 < a) :
    ∑ e ∈ (Finset.Icc 1 z).filter (fun e => e.primeFactors ⊆ a.primeFactors), (1 : ℝ) / (e : ℝ) ≤
      (a : ℝ) / (Nat.totient a : ℝ) := by
  have heuler := sum_smooth_le_euler_prod a.primeFactors
    (fun q hq => (Nat.mem_primeFactors.mp hq).1) z (fun e => (1 : ℝ) / (e : ℝ))
    (fun _ => by positivity) (by norm_num)
    (fun x y _ => by rw [Nat.cast_mul]; ring)
  rw [← prod_inv_one_sub_prime_eq_div_totient ha]
  refine heuler.trans (Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    fun q hq => ?_)
  have hqp := (Nat.mem_primeFactors.mp hq).1
  have hterm : ∀ k : ℕ, (1 : ℝ) / ((q ^ k : ℕ) : ℝ) = ((1 : ℝ) / (q : ℝ)) ^ k := fun k => by
    rw [Nat.cast_pow, one_div, one_div, inv_pow]
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  exact sum_range_pow_le_inv_one_sub (by positivity)
    (by rw [div_lt_one (Nat.cast_pos.mpr hqp.pos)]; exact_mod_cast hqp.one_lt) (z + 1)

/-- Lower bound on `GSel a z`:
`GSel a z ≥ (φ(a) / (4 * a)) * (log z)^2` for all even `a ≥ 2` and `z ≥ 1`. -/
lemma GSel_ge {a z : ℕ} (ha : Even a) (ha2 : 2 ≤ a) (hz : 1 ≤ z) :
    (Nat.totient a : ℝ) / (4 * (a : ℝ)) * (Real.log (z : ℝ)) ^ 2 ≤ GSel a z := by
  have ha_pos : 0 < a := by omega
  have ha_posR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
  have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ha_pos)
  let smoothA := (Finset.Icc 1 z).filter (fun e => e.primeFactors ⊆ a.primeFactors)
  let fSel : ℕ → ℝ := fun r => (2 : ℝ) ^ omegaAvoid a r / (r : ℝ)
  let pairs := (Finset.Icc 1 z ×ˢ Finset.Icc 1 z).filter (fun p => p.1 * p.2 ≤ z)
  let splitA : ℕ → ℕ := fun u => ∏ q ∈ u.primeFactors.filter (fun q => q ∣ a), q ^ u.factorization q
  let roughA : ℕ → ℕ := fun u => ∏ q ∈ u.primeFactors.filter (fun q => ¬ q ∣ a), q ^ u.factorization q
  have hsplit_mul : ∀ u : ℕ, 1 ≤ u → splitA u * roughA u = u := by
    intro u hu; dsimp [splitA, roughA]
    rw [Finset.prod_filter_mul_prod_filter_not, ← Nat.support_factorization,
        ← Finsupp.prod, Nat.prod_factorization_pow_eq_self (by omega)]
  have htau_le : ∑ p ∈ pairs, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ≤
      (∑ e ∈ smoothA, (1 : ℝ) / (e : ℝ)) * (∑ r ∈ Finset.Icc 1 z, fSel r) := by
    -- Reuse roughA factorization: for fixed `(e, r)`, number of `(u, v)` is `≤ τ(roughA r) ≤ 2^(omegaAvoid a r)`.
    have hrough_nz : ∀ u, roughA u ≠ 0 := fun u => Finset.prod_ne_zero_iff.mpr fun q hq =>
      pow_ne_zero _ (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1.ne_zero
    have hsplit_nz : ∀ u, splitA u ≠ 0 := fun u => Finset.prod_ne_zero_iff.mpr fun q hq =>
      pow_ne_zero _ (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1.ne_zero
    have hrough_pf : ∀ r : ℕ, 1 ≤ r → (roughA r).primeFactors = r.primeFactors.filter (fun q => ¬ q ∣ a) := by
      intro r hr; ext q; simp only [Nat.mem_primeFactors, Finset.mem_filter, roughA]
      constructor
      · rintro ⟨hq, hdvd, _⟩
        rw [hq.prime.dvd_finsetProd_iff] at hdvd
        rcases hdvd with ⟨p, hp, hqp⟩
        have ⟨hpr, hpa⟩ := Finset.mem_filter.mp hp
        have hpp := (Nat.mem_primeFactors.mp hpr).1
        have heq := (Nat.prime_dvd_prime_iff_eq hq hpp).mp (hq.dvd_of_dvd_pow hqp)
        subst heq; exact ⟨Nat.mem_primeFactors.mp hpr, hpa⟩
      · rintro ⟨⟨hq, hqr, hr0⟩, hqa⟩
        refine ⟨hq, ?_, hrough_nz r⟩
        have hmem : q ∈ r.primeFactors.filter (fun p => ¬ p ∣ a) :=
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqr, hr0⟩, hqa⟩
        have h1 : 1 ≤ r.factorization q := (hq.pow_dvd_iff_le_factorization hr0).mp (by simpa using hqr)
        exact (dvd_pow_self q (by omega)).trans (Finset.dvd_prod_of_mem _ hmem)
    have hfib : ∀ e ∈ smoothA, ∀ r ∈ Finset.Icc 1 z,
        ((pairs.filter (fun p => splitA p.1 = e ∧ roughA p.1 * p.2 = r)).card : ℝ) ≤
          (2 : ℝ) ^ omegaAvoid a r := by
      intro e _ r hr
      have hr1 := (Finset.mem_Icc.mp hr).1
      let m := roughA r
      have hm_le : m.divisors.card ≤ 2 ^ omegaAvoid a r := by
        rw [Nat.card_divisors (hrough_nz r)]
        calc ∏ q ∈ m.primeFactors, (m.factorization q + 1)
            ≤ ∏ q ∈ m.primeFactors, 2 ^ m.factorization q :=
              Finset.prod_le_prod' fun _ _ => Nat.lt_two_pow_self
          _ = 2 ^ (∑ q ∈ m.primeFactors, m.factorization q) := Finset.prod_pow_eq_pow_sum _ _ _
          _ = 2 ^ omegaAvoid a r := by
              congr 1
              rw [hrough_pf r hr1]
              refine Finset.sum_congr rfl fun q hq => ?_
              have ⟨hqr, hqa⟩ := Finset.mem_filter.mp hq
              have hqp := (Nat.mem_primeFactors.mp hqr).1
              have heq : m * splitA r = r := by rw [mul_comm]; exact hsplit_mul r hr1
              have hnd : ¬ q ∣ splitA r := fun hqs => by
                dsimp [splitA] at hqs
                rw [hqp.prime.dvd_finsetProd_iff] at hqs
                rcases hqs with ⟨p, hp, hqp'⟩
                have ⟨hpr, hpa⟩ := Finset.mem_filter.mp hp
                have := (Nat.prime_dvd_prime_iff_eq hqp (Nat.mem_primeFactors.mp hpr).1).mp (hqp.dvd_of_dvd_pow hqp')
                exact hqa (this ▸ hpa)
              have := congrArg (fun x => x.factorization q) heq
              rw [Nat.factorization_mul (hrough_nz r) (hsplit_nz r), Finsupp.add_apply,
                  Nat.factorization_eq_zero_of_not_dvd hnd] at this
              omega
      have hinj_card : (pairs.filter (fun p => splitA p.1 = e ∧ roughA p.1 * p.2 = r)).card ≤
          m.divisors.card := by
        refine Finset.card_le_card_of_injOn (fun p => roughA p.1) ?_ ?_
        · intro ⟨u, v⟩ hp
          have ⟨hpP, _, huv⟩ := Finset.mem_filter.mp hp
          have hu1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).1).1
          rw [Finset.mem_coe, Nat.mem_divisors]
          refine ⟨?_, hrough_nz r⟩
          rw [← Nat.factorization_le_iff_dvd (hrough_nz u) (hrough_nz r)]
          intro q
          by_cases hq : q ∈ (roughA u).primeFactors
          · rw [hrough_pf u hu1, Finset.mem_filter] at hq
            have hqp := (Nat.mem_primeFactors.mp hq.1).1
            have heq : m * splitA r = r := by rw [mul_comm]; exact hsplit_mul r hr1
            have hnd : ¬ q ∣ splitA r := fun hqs => by
              dsimp [splitA] at hqs
              rw [hqp.prime.dvd_finsetProd_iff] at hqs
              rcases hqs with ⟨p, hp', hqp'⟩
              have ⟨hpr', hpa'⟩ := Finset.mem_filter.mp hp'
              exact hq.2 ((Nat.prime_dvd_prime_iff_eq hqp (Nat.mem_primeFactors.mp hpr').1).mp (hqp.dvd_of_dvd_pow hqp') ▸ hpa')
            have hfac_m : m.factorization q = r.factorization q := by
              have := congrArg (fun x => x.factorization q) heq
              rw [Nat.factorization_mul (hrough_nz r) (hsplit_nz r), Finsupp.add_apply,
                  Nat.factorization_eq_zero_of_not_dvd hnd] at this
              omega
            rw [hfac_m]
            exact (Nat.factorization_le_iff_dvd (hrough_nz u) (by omega)).mpr ⟨v, huv.symm⟩ q
          · rw [← Nat.support_factorization] at hq
            rw [Finsupp.notMem_support_iff.mp hq]; exact Nat.zero_le _
        · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
          have ⟨hP₁, he₁, hr₁⟩ := Finset.mem_filter.mp h₁
          have ⟨hP₂, he₂, hr₂⟩ := Finset.mem_filter.mp h₂
          have hu₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hP₁).1).1).1
          have hu₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hP₂).1).1).1
          dsimp at heq
          have hu_eq : u₁ = u₂ := by rw [← hsplit_mul u₁ hu₁, ← hsplit_mul u₂ hu₂, he₁, he₂, heq]
          exact Prod.ext hu_eq (mul_left_cancel₀ (hrough_nz u₁) (hr₁.trans (heq ▸ hr₂.symm)))
      exact_mod_cast hinj_card.trans hm_le
    have hmap : ∀ p ∈ pairs, (splitA p.1, roughA p.1 * p.2) ∈ smoothA ×ˢ Finset.Icc 1 z := by
      intro ⟨u, v⟩ hp
      have ⟨hprod, hle⟩ := Finset.mem_filter.mp hp
      have ⟨huI, hvI⟩ := Finset.mem_product.mp hprod
      have hu1 := (Finset.mem_Icc.mp huI).1
      have hv1 := (Finset.mem_Icc.mp hvI).1
      have he1 : 1 ≤ splitA u := Nat.pos_of_ne_zero (hsplit_nz u)
      have hr1 : 1 ≤ roughA u * v := Nat.mul_pos (Nat.pos_of_ne_zero (hrough_nz u)) hv1
      have hmul : splitA u * (roughA u * v) = u * v := by rw [← mul_assoc, hsplit_mul u hu1]
      have hpf : (splitA u).primeFactors ⊆ a.primeFactors := by
        intro q hq
        have ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
        dsimp [splitA] at hqd
        rw [hqp.prime.dvd_finsetProd_iff] at hqd
        rcases hqd with ⟨p', hp', hqp'⟩
        have ⟨hpu, hpa⟩ := Finset.mem_filter.mp hp'
        have := (Nat.prime_dvd_prime_iff_eq hqp (Nat.mem_primeFactors.mp hpu).1).mp (hqp.dvd_of_dvd_pow hqp')
        exact Nat.mem_primeFactors.mpr ⟨hqp, this ▸ hpa, ha_pos.ne'⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he1,
        (Nat.le_of_dvd hu1 ⟨roughA u, (hsplit_mul u hu1).symm⟩).trans (Finset.mem_Icc.mp huI).2⟩, hpf⟩,
        Finset.mem_Icc.mpr ⟨hr1, (Nat.le_mul_of_pos_left _ he1).trans (hmul.le.trans hle)⟩⟩
    have hbi : (smoothA ×ˢ Finset.Icc 1 z).biUnion
        (fun er => pairs.filter (fun p => splitA p.1 = er.1 ∧ roughA p.1 * p.2 = er.2)) = pairs := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨(splitA p.1, roughA p.1 * p.2), hmap p hp, hp, rfl, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑(smoothA ×ˢ Finset.Icc 1 z) : Set (ℕ × ℕ))
        (fun er => pairs.filter (fun p => splitA p.1 = er.1 ∧ roughA p.1 * p.2 = er.2)) := by
      intro er₁ _ er₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro p hp1 hp2
      have ⟨h11, h12⟩ := (Finset.mem_filter.mp hp1).2
      have ⟨h21, h22⟩ := (Finset.mem_filter.mp hp2).2
      exact hne (Prod.ext (h11.symm.trans h21) (h12.symm.trans h22))
    rw [Finset.sum_mul_sum]
    calc ∑ p ∈ pairs, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))
        = ∑ er ∈ smoothA ×ˢ Finset.Icc 1 z,
            ∑ p ∈ pairs.filter (fun p => splitA p.1 = er.1 ∧ roughA p.1 * p.2 = er.2),
              (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by conv_lhs => rw [← hbi]; exact Finset.sum_biUnion hdisj
      _ = ∑ er ∈ smoothA ×ˢ Finset.Icc 1 z,
            ((pairs.filter (fun p => splitA p.1 = er.1 ∧ roughA p.1 * p.2 = er.2)).card : ℝ) *
              ((1 : ℝ) / ((er.1 : ℝ) * (er.2 : ℝ))) := by
          refine Finset.sum_congr rfl fun er _ => ?_
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun ⟨u, v⟩ hp => ?_
          have ⟨hpP, heu, huv⟩ := Finset.mem_filter.mp hp
          have hu1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpP).1).1).1
          have : (u : ℝ) * (v : ℝ) = (er.1 : ℝ) * (er.2 : ℝ) := by
            exact_mod_cast (show u * v = er.1 * er.2 by rw [← huv, ← heu, ← mul_assoc, hsplit_mul u hu1])
          rw [this]
      _ ≤ ∑ er ∈ smoothA ×ˢ Finset.Icc 1 z,
            ((2 : ℝ) ^ omegaAvoid a er.2) * ((1 : ℝ) / ((er.1 : ℝ) * (er.2 : ℝ))) :=
          Finset.sum_le_sum fun ⟨e, r⟩ her => mul_le_mul_of_nonneg_right
            (hfib e (Finset.mem_product.mp her).1 r (Finset.mem_product.mp her).2) (by positivity)
      _ = ∑ e ∈ smoothA, ∑ r ∈ Finset.Icc 1 z, (1 : ℝ) / (e : ℝ) * fSel r := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ => by
            dsimp [fSel]; ring
  have hlog_sq_le : (Real.log (z : ℝ)) ^ 2 / 4 ≤
      ∑ p ∈ pairs, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
    let s := Nat.sqrt z
    have hsub : Finset.Icc 1 s ×ˢ Finset.Icc 1 s ⊆ pairs := by
      intro ⟨u, v⟩ huv
      have ⟨hu, hv⟩ := Finset.mem_product.mp huv
      have ⟨hu1, hus⟩ := Finset.mem_Icc.mp hu
      have ⟨hv1, hvs⟩ := Finset.mem_Icc.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hu1, hus.trans (Nat.sqrt_le_self z)⟩,
         Finset.mem_Icc.mpr ⟨hv1, hvs.trans (Nat.sqrt_le_self z)⟩⟩,
        (Nat.mul_le_mul hus hvs).trans (Nat.sqrt_le z)⟩
    have hharm : Real.log (z : ℝ) / 2 ≤ ∑ u ∈ Finset.Icc 1 s, (1 : ℝ) / (u : ℝ) := by
      have h1 : Real.log ((s + 1 : ℕ) : ℝ) ≤ (harmonic s : ℝ) := log_add_one_le_harmonic s
      have h2 : (harmonic s : ℝ) = ∑ u ∈ Finset.Icc 1 s, (1 : ℝ) / (u : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; refine Finset.sum_congr rfl fun u _ => (one_div _).symm
      have h3 : √(z : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
        have hltR : (z : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast (show z ≤ (s + 1) ^ 2 by simpa [sq] using (Nat.lt_succ_sqrt z).le)
        exact (Real.sqrt_le_sqrt hltR).trans_eq (Real.sqrt_sq (by positivity))
      rw [(Real.log_sqrt (by positivity)).symm, ← h2]
      exact (Real.log_le_log (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) h3).trans h1
    have hlog_nn : 0 ≤ Real.log (z : ℝ) / 2 := div_nonneg (Real.log_natCast_nonneg z) (by norm_num)
    calc (Real.log (z : ℝ)) ^ 2 / 4
        ≤ (∑ u ∈ Finset.Icc 1 s, (1 : ℝ) / (u : ℝ)) ^ 2 := by nlinarith
      _ = ∑ p ∈ Finset.Icc 1 s ×ˢ Finset.Icc 1 s, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
          rw [sq, Finset.sum_mul_sum, Finset.sum_product]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ p ∈ pairs, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hcomb : (Real.log (z : ℝ)) ^ 2 / 4 ≤ (a : ℝ) / (Nat.totient a : ℝ) * GSel a z :=
    hlog_sq_le.trans (htau_le.trans (mul_le_mul (sum_smooth_inv_le_div_totient ha_pos)
      (sum_fSel_le_GSel ha hz) (Finset.sum_nonneg fun _ _ => by dsimp [fSel]; positivity)
      (div_nonneg ha_posR.le hphi_pos.le)))
  calc (Nat.totient a : ℝ) / (4 * (a : ℝ)) * (Real.log (z : ℝ)) ^ 2
      = ((Nat.totient a : ℝ) / (a : ℝ)) * ((Real.log (z : ℝ)) ^ 2 / 4) := by ring
    _ ≤ ((Nat.totient a : ℝ) / (a : ℝ)) * ((a : ℝ) / (Nat.totient a : ℝ) * GSel a z) :=
        mul_le_mul_of_nonneg_left hcomb (div_nonneg hphi_pos.le ha_posR.le)
    _ = GSel a z := by field_simp [hphi_pos.ne', ha_posR.ne']

/-- Uniform Selberg upper bound for prime pairs `(b, a*b + 1)` on `Ioc M (2 * M)`:
for all even `a ≥ 2` and `M ≥ 27`. -/
lemma selberg_pair_Ioc_le {a M : ℕ} (ha : Even a) (ha2 : 2 ≤ a) (hM : 27 ≤ M) :
    (((Finset.Ioc M (2 * M)).filter (fun b => b.Prime ∧ (a * b + 1).Prime)).card : ℝ) ≤
      21000 * ((a : ℝ) / (Nat.totient a : ℝ)) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := by
  have ha_pos : 0 < a := by omega
  have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ha_pos)
  have hratio_ge1 : (1 : ℝ) ≤ (a : ℝ) / (Nat.totient a : ℝ) := by
    rw [le_div_iff₀ hphi_pos, one_mul]; exact_mod_cast Nat.totient_le a
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  -- Choose `z = ⌊M^(1/3)⌋₊`, using `Nat.pow_le` directly via `z^3 ≤ M < (z+1)^3`!
  let z := Nat.floor ((M : ℝ) ^ ((1 : ℝ) / 3))
  have hM_rpow_ge3 : (3 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (27 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    calc (3 : ℝ) = ((27 : ℝ)) ^ ((1 : ℝ) / 3) := by
          rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (M : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
  have hz_ge3 : 3 ≤ z := Nat.le_floor hM_rpow_ge3
  have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_le_rpow : (z : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hz_sq_le : (z : ℝ) ^ 2 ≤ (M : ℝ) ^ ((2 : ℝ) / 3) := by
    calc (z : ℝ) ^ 2 ≤ ((M : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by gcongr
      _ = (M : ℝ) ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
  have hz_le_M : z ≤ M := by
    have h1 : (z : ℝ) ≤ (M : ℝ) := by
      calc (z : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 3) := hz_le_rpow
        _ ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ M by omega)) (by norm_num)
        _ = (M : ℝ) := Real.rpow_one _
    exact_mod_cast h1
  have hlogz_ge : Real.log (M : ℝ) / 4 ≤ Real.log (z : ℝ) := by
    have h1 : (M : ℝ) ^ ((1 : ℝ) / 3) ≤ (z : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have h2 : (z : ℝ) + 1 ≤ (z : ℝ) ^ (4 / 3 : ℝ) := by
      have hz3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge3
      have h43 : (4 / 3 : ℝ) * (z : ℝ) ≤ (z : ℝ) ^ (4 / 3 : ℝ) := by
        have h : (4 / 3 : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / 3) := by
          calc (4 / 3 : ℝ) ≤ (3 : ℝ) ^ ((1 : ℝ) / 3) := by
                have hcb : (4 / 3 : ℝ) ^ 3 ≤ (3 : ℝ) := by norm_num
                calc (4 / 3 : ℝ) = ((4 / 3 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
                      rw [← Real.rpow_mul (by norm_num)]; norm_num
                  _ ≤ (3 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) (by norm_cast) (by norm_num)
            _ ≤ (z : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) hz3 (by norm_num)
        calc (4 / 3 : ℝ) * (z : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / 3) * (z : ℝ) := by gcongr
          _ = (z : ℝ) ^ ((1 : ℝ) / 3) * (z : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (z : ℝ) ^ (4 / 3 : ℝ) := by rw [← Real.rpow_add hz_pos]; norm_num
      linarith
    have h3 : Real.log ((M : ℝ) ^ ((1 : ℝ) / 3)) ≤ Real.log ((z : ℝ) ^ (4 / 3 : ℝ)) :=
      Real.log_le_log (by positivity) (h1.trans h2)
    rw [Real.log_rpow hM_pos, Real.log_rpow hz_pos] at h3
    linarith
  have hlogz_le : Real.log (z : ℝ) ≤ Real.log (M : ℝ) / 3 := by
    have := Real.log_le_log hz_pos hz_le_rpow
    rw [Real.log_rpow hM_pos] at this
    linarith
  have hG_ge : (Nat.totient a : ℝ) / (64 * (a : ℝ)) * (Real.log (M : ℝ)) ^ 2 ≤ GSel a z := by
    have h1 := GSel_ge ha ha2 (by omega : 1 ≤ z)
    have h2 : (Real.log (M : ℝ)) ^ 2 / 16 ≤ (Real.log (z : ℝ)) ^ 2 := by nlinarith
    calc (Nat.totient a : ℝ) / (64 * (a : ℝ)) * (Real.log (M : ℝ)) ^ 2
        = (Nat.totient a : ℝ) / (4 * (a : ℝ)) * ((Real.log (M : ℝ)) ^ 2 / 16) := by ring
      _ ≤ (Nat.totient a : ℝ) / (4 * (a : ℝ)) * (Real.log (z : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ GSel a z := h1
  have hmain : (M : ℝ) / GSel a z ≤
      64 * ((a : ℝ) / (Nat.totient a : ℝ)) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := by
    have hden_pos : 0 < (Nat.totient a : ℝ) / (64 * (a : ℝ)) * (Real.log (M : ℝ)) ^ 2 := by positivity
    calc (M : ℝ) / GSel a z
        ≤ (M : ℝ) / ((Nat.totient a : ℝ) / (64 * (a : ℝ)) * (Real.log (M : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_left hM_pos.le hden_pos hG_ge
      _ = 64 * ((a : ℝ) / (Nat.totient a : ℝ)) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := by
          have ha0 : (a : ℝ) ≠ 0 := by positivity
          have hp0 : (Nat.totient a : ℝ) ≠ 0 := hphi_pos.ne'
          have hl0 : Real.log (M : ℝ) ≠ 0 := hlogM_pos.ne'
          field_simp [ha0, hp0, hl0]
  have herr : (z : ℝ) ^ 2 * (Real.log (z : ℝ) + 1) ^ 2 ≤
      20736 * ((a : ℝ) / (Nat.totient a : ℝ)) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := by
    have hlogM_ge3 : (3 : ℝ) ≤ Real.log (M : ℝ) := by
      have h1 : (27 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have h2 : Real.exp 3 ≤ (27 : ℝ) := by
        have hlt := Real.exp_one_lt_d9
        have hpos := Real.exp_pos 1
        have hsq : Real.exp 1 ^ 2 < 9 := by nlinarith
        have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith
      calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
        _ ≤ Real.log (M : ℝ) := Real.log_le_log (Real.exp_pos 3) (h2.trans h1)
    have hlogz_plus : Real.log (z : ℝ) + 1 ≤ Real.log (M : ℝ) := by linarith
    have hlog_pow4 : (Real.log (M : ℝ)) ^ 4 ≤ 20736 * (M : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : Real.log (M : ℝ) = 12 * Real.log ((M : ℝ) ^ ((1 : ℝ) / 12)) := by
        rw [Real.log_rpow hM_pos]; ring
      have h2 : Real.log ((M : ℝ) ^ ((1 : ℝ) / 12)) ≤ (M : ℝ) ^ ((1 : ℝ) / 12) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hM_pos ((1 : ℝ) / 12))]
      have h3 : Real.log (M : ℝ) ≤ 12 * (M : ℝ) ^ ((1 : ℝ) / 12) := by linarith
      calc (Real.log (M : ℝ)) ^ 4
          ≤ (12 * (M : ℝ) ^ ((1 : ℝ) / 12)) ^ 4 := by gcongr
        _ = 20736 * ((M : ℝ) ^ ((1 : ℝ) / 12)) ^ 4 := by ring
        _ = 20736 * (M : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
    have hM_split : (M : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3) = (M : ℝ) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    rw [le_div_iff₀ (pow_pos hlogM_pos 2)]
    calc (z : ℝ) ^ 2 * (Real.log (z : ℝ) + 1) ^ 2 * (Real.log (M : ℝ)) ^ 2
        ≤ (M : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (M : ℝ)) ^ 2 * (Real.log (M : ℝ)) ^ 2 := by
          gcongr
      _ = (M : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (M : ℝ)) ^ 4 := by ring
      _ ≤ (M : ℝ) ^ ((2 : ℝ) / 3) * (20736 * (M : ℝ) ^ ((1 : ℝ) / 3)) := by gcongr
      _ = 20736 * ((M : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      _ = 20736 * (M : ℝ) := by rw [hM_split]
      _ = 20736 * 1 * (M : ℝ) := by ring
      _ ≤ 20736 * ((a : ℝ) / (Nat.totient a : ℝ)) * (M : ℝ) := by gcongr
  calc (((Finset.Ioc M (2 * M)).filter (fun b => b.Prime ∧ (a * b + 1).Prime)).card : ℝ)
      ≤ (M : ℝ) / GSel a z + (z : ℝ) ^ 2 * (Real.log (z : ℝ) + 1) ^ 2 :=
        selberg_pair_count_le ha (by omega) hz_le_M
    _ ≤ 21000 * ((a : ℝ) / (Nat.totient a : ℝ)) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := by
        have hsum_pos : 0 ≤ ((a : ℝ) / (Nat.totient a : ℝ)) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 := by
          positivity
        have h1 : 64 * ((a : ℝ) / (Nat.totient a : ℝ)) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 +
            20736 * ((a : ℝ) / (Nat.totient a : ℝ)) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 =
            20800 * (((a : ℝ) / (Nat.totient a : ℝ)) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2) := by ring
        have h2 : 21000 * ((a : ℝ) / (Nat.totient a : ℝ)) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2 =
            21000 * (((a : ℝ) / (Nat.totient a : ℝ)) * (M : ℝ) / (Real.log (M : ℝ)) ^ 2) := by ring
        linarith [hmain, herr, h1, h2]

/-- Uniform dyadic reciprocal sum bound for primes `b ∈ [L, U]` with `a*b + 1` prime:
for all even `a ≥ 2`, `L ≥ 64`, and any `U`:
`∑_{b ∈ Icc L U, b.Prime ∧ (a*b+1).Prime} 1/b ≤ 168000 * (a / φ(a)) / log L`. -/
lemma selberg_dyadic_sum_bound {a L U : ℕ} (ha : Even a) (ha2 : 2 ≤ a) (hL : 64 ≤ L) :
    ∑ b ∈ (Finset.Icc L U).filter (fun b => b.Prime ∧ (a * b + 1).Prime), (1 : ℝ) / (b : ℝ) ≤
      168000 * ((a : ℝ) / (Nat.totient a : ℝ)) / Real.log (L : ℝ) := by
  have ha_pos : 0 < a := by omega
  have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ha_pos)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := log_two_ge_half
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hlogL_pos : (0 : ℝ) < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  let J := Nat.log 2 L
  have hJ_ge6 : 6 ≤ J := by
    have : 2 ^ 6 ≤ L := by norm_num; omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hblock : ∀ j : ℕ, J ≤ j →
      ∑ b ∈ (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun b => b.Prime ∧ (a * b + 1).Prime),
        (1 : ℝ) / (b : ℝ) ≤
      21000 * ((a : ℝ) / (Nat.totient a : ℝ)) / (((j : ℝ) * Real.log 2) ^ 2) := by
    intro j hj
    have h2j_ge27 : 27 ≤ 2 ^ j :=
      le_trans (by norm_num : 27 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) (hJ_ge6.trans hj))
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hlog2j : Real.log ((2 ^ j : ℕ) : ℝ) = (j : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    calc ∑ b ∈ (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun b => b.Prime ∧ (a * b + 1).Prime),
            (1 : ℝ) / (b : ℝ)
        ≤ ∑ _b ∈ (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun b => b.Prime ∧ (a * b + 1).Prime),
            (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) :=
          Finset.sum_le_sum fun b hb => by
            have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1
            exact div_le_div_of_nonneg_left (by norm_num) h2j_pos (by exact_mod_cast hgt.le)
      _ = (((Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun b => b.Prime ∧ (a * b + 1).Prime)).card : ℝ) /
            ((2 ^ j : ℕ) : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ (21000 * ((a : ℝ) / (Nat.totient a : ℝ)) * ((2 ^ j : ℕ) : ℝ) /
            (Real.log ((2 ^ j : ℕ) : ℝ)) ^ 2) / ((2 ^ j : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (selberg_pair_Ioc_le ha ha2 h2j_ge27) h2j_pos.le
      _ = 21000 * ((a : ℝ) / (Nat.totient a : ℝ)) / (((j : ℝ) * Real.log 2) ^ 2) := by
          rw [hlog2j]; field_simp [h2j_pos.ne']
  have hpart : (Finset.Icc L U).filter (fun b => b.Prime ∧ (a * b + 1).Prime) ⊆
      (Finset.Icc J (Nat.log 2 U + 1)).biUnion
        (fun j => (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun b => b.Prime ∧ (a * b + 1).Prime)) := by
    intro b hb
    have ⟨hbI, hbp, habp⟩ := Finset.mem_filter.mp hb
    have ⟨hbL, hbU⟩ := Finset.mem_Icc.mp hbI
    have hb_ne_pow : 2 ^ Nat.log 2 b ≠ b ∨ 2 ^ Nat.log 2 b = b := ne_or_eq _ _
    rcases hb_ne_pow with hne | heq
    · have hb_lt : b < 2 * 2 ^ Nat.log 2 b := by
        have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
        rwa [pow_succ'] at hlt
      exact Finset.mem_biUnion.mpr ⟨Nat.log 2 b, Finset.mem_Icc.mpr
        ⟨Nat.log_mono_right hbL, (Nat.log_mono_right hbU).trans (Nat.le_succ _)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne (Nat.pow_log_le_self 2 hbp.ne_zero) hne,
          hb_lt.le⟩, hbp, habp⟩⟩
    · -- `b` is a power of 2 and prime, so `b = 2 < 64 ≤ L`, contradiction!
      exfalso
      have hb_ge64 : 64 ≤ b := hL.trans hbL
      have : b = 2 := by
        have h1 : 2 ∣ b := heq ▸ dvd_pow_self 2 (by
          have := Nat.log_pos (by norm_num) (show 2 ≤ b by omega); omega)
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hbp).mp h1).symm
      omega
  have htel : ∀ M : ℕ, J ≤ M →
      ∑ j ∈ Finset.Icc J M, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / ((J - 1 : ℕ) : ℝ) - 1 / (M : ℝ) := by
    intro M hJM
    induction M with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hJM with hEq | hlt
      · rw [← hEq, Finset.Icc_self, Finset.sum_singleton]
        have hJm1 : (J : ℝ) - 1 = ((J - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hpos1 : (0 : ℝ) < ((J - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpos2 : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
        have heq : 1 / ((J - 1 : ℕ) : ℝ) - 1 / (J : ℝ) = 1 / (((J - 1 : ℕ) : ℝ) * (J : ℝ)) := by
          field_simp [hpos1.ne', hpos2.ne']; linarith [hJm1]
        rw [heq]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [hJm1])
      · rw [Finset.sum_Icc_succ_top (by omega)]
        have hk := ih (by omega)
        have hp1 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hp2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          have heq : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) = 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
            field_simp [hp1.ne', hp2.ne']; push_cast; ring
          rw [heq]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast; nlinarith)
        linarith
  have hlogL_le : Real.log (L : ℝ) ≤ 2 * (J : ℝ) * Real.log 2 := by
    have hlt : L < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
    have h1 : Real.log (L : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * Real.log 2 := by
      have := Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hlt.le : (L : ℝ) ≤ ((2 ^ (J + 1) : ℕ) : ℝ))
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
    have : ((J + 1 : ℕ) : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast (show J + 1 ≤ 2 * J by omega)
    nlinarith
  have hJm1_ge : (J : ℝ) / 2 ≤ ((J - 1 : ℕ) : ℝ) := by
    have : J ≤ 2 * (J - 1) := by omega
    have hR : (J : ℝ) ≤ 2 * ((J - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  calc ∑ b ∈ (Finset.Icc L U).filter (fun b => b.Prime ∧ (a * b + 1).Prime), (1 : ℝ) / (b : ℝ)
      ≤ ∑ b ∈ (Finset.Icc J (Nat.log 2 U + 1)).biUnion
          (fun j => (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun b => b.Prime ∧ (a * b + 1).Prime)),
          (1 : ℝ) / (b : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ => by positivity
    _ = ∑ j ∈ Finset.Icc J (Nat.log 2 U + 1),
          ∑ b ∈ (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun b => b.Prime ∧ (a * b + 1).Prime),
            (1 : ℝ) / (b : ℝ) := by
        refine Finset.sum_biUnion fun i _ j _ hij => ?_
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro b hb1 hb2
        have ⟨hi1, hi2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb1).1
        have ⟨hj1, hj2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb2).1
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : 2 * 2 ^ i ≤ 2 ^ j := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hlt
          omega
        · have : 2 * 2 ^ j ≤ 2 ^ i := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hgt
          omega
    _ ≤ ∑ j ∈ Finset.Icc J (Nat.log 2 U + 1),
          21000 * ((a : ℝ) / (Nat.totient a : ℝ)) / (((j : ℝ) * Real.log 2) ^ 2) :=
        Finset.sum_le_sum fun j hj => hblock j (Finset.mem_Icc.mp hj).1
    _ = (21000 * ((a : ℝ) / (Nat.totient a : ℝ)) / (Real.log 2) ^ 2) *
          ∑ j ∈ Finset.Icc J (Nat.log 2 U + 1), (1 : ℝ) / (j : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (21000 * ((a : ℝ) / (Nat.totient a : ℝ)) / (Real.log 2) ^ 2) *
          (1 / ((J - 1 : ℕ) : ℝ)) := by
        by_cases hJU : J ≤ Nat.log 2 U + 1
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := htel _ hJU
          linarith [show (0 : ℝ) ≤ 1 / ((Nat.log 2 U + 1 : ℕ) : ℝ) by positivity]
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          rw [mul_zero]
          exact mul_nonneg (by positivity) (div_nonneg zero_le_one (Nat.cast_nonneg _))
    _ ≤ (21000 * ((a : ℝ) / (Nat.totient a : ℝ)) / (Real.log 2) ^ 2) * (2 / (J : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : (0 : ℝ) < ((J - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h2 : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_div_iff₀ h1 h2]
        linarith
    _ = 42000 * ((a : ℝ) / (Nat.totient a : ℝ)) / ((J : ℝ) * (Real.log 2) ^ 2) := by ring
    _ ≤ 168000 * ((a : ℝ) / (Nat.totient a : ℝ)) / Real.log (L : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hlogL_pos]
        have h1 : Real.log (L : ℝ) ≤ 4 * ((J : ℝ) * (Real.log 2) ^ 2) := by nlinarith
        nlinarith [div_nonneg (Nat.cast_nonneg a) hphi_pos.le]

end SelbergSieve


/-!
## Section 3: Rankin and Hall–Tenenbaum bounds for `Ω(n; z)`
-/
section OmegaBounds

/-- Total number of prime factors of `n` counted with multiplicity (`Ω(n)`). -/
noncomputable def bigOmega (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p

/-- Number of prime factors `p ≤ z` of `n` counted with multiplicity (`Ω(n; z)`). -/
noncomputable def bigOmegaLE (z n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors.filter (· ≤ z), n.factorization p

lemma bigOmega_one : bigOmega 1 = 0 := by simp [bigOmega]
lemma bigOmegaLE_one (z : ℕ) : bigOmegaLE z 1 = 0 := by simp [bigOmegaLE]

lemma bigOmegaLE_mul {z x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    bigOmegaLE z (x * y) = bigOmegaLE z x + bigOmegaLE z y := by
  unfold bigOmegaLE
  rw [Nat.primeFactors_mul hx hy, Finset.filter_union]
  have heq : ∑ p ∈ x.primeFactors.filter (· ≤ z) ∪ y.primeFactors.filter (· ≤ z),
      (x * y).factorization p =
      ∑ p ∈ x.primeFactors.filter (· ≤ z) ∪ y.primeFactors.filter (· ≤ z),
        (x.factorization p + y.factorization p) :=
    Finset.sum_congr rfl fun p _ => by rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
  rw [heq, Finset.sum_add_distrib]
  congr 1
  · refine (Finset.sum_subset Finset.subset_union_left fun p hp hnot => ?_).symm
    have hpx : p ∉ x.primeFactors := fun h => hnot (Finset.mem_filter.mpr
      ⟨h, (Finset.mem_filter.mp (Finset.mem_union.mp hp |>.resolve_left hnot)).2⟩)
    rw [← Nat.support_factorization] at hpx
    exact Finsupp.notMem_support_iff.mp hpx
  · refine (Finset.sum_subset Finset.subset_union_right fun p hp hnot => ?_).symm
    have hpy : p ∉ y.primeFactors := fun h => hnot (Finset.mem_filter.mpr
      ⟨h, (Finset.mem_filter.mp (Finset.mem_union.mp hp |>.resolve_right hnot)).2⟩)
    rw [← Nat.support_factorization] at hpy
    exact Finsupp.notMem_support_iff.mp hpy

lemma bigOmega_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    bigOmega (x * y) = bigOmega x + bigOmega y := by
  have h2 : ∀ n m, n ≤ m → bigOmega n = bigOmegaLE m n := fun n m hnm => by
    unfold bigOmega bigOmegaLE
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun hp => ⟨hp, (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
      (Nat.mem_primeFactors.mp hp).2.1).trans hnm⟩, fun hp => hp.1⟩
  rw [h2 (x * y) (x * y) le_rfl, bigOmegaLE_mul hx hy,
      ← h2 x (x * y) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hy)),
      ← h2 y (x * y) (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hx))]

lemma bigOmegaLE_eq_bigOmega_of_le {z n : ℕ} (hnz : n ≤ z) :
    bigOmegaLE z n = bigOmega n := by
  unfold bigOmegaLE bigOmega
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p; simp only [Finset.mem_filter]
  exact ⟨fun hp => hp.1, fun hp => ⟨hp, (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
    (Nat.mem_primeFactors.mp hp).2.1).trans hnz⟩⟩

lemma bigOmegaLE_prime_pow {z p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    bigOmegaLE z (p ^ k) = if p ≤ z then k else 0 := by
  unfold bigOmegaLE
  rw [Nat.primeFactors_pow p (show k ≠ 0 by omega), hp.primeFactors]
  by_cases hpz : p ≤ z
  · simp [hpz, Finset.filter_singleton, hp.factorization_self]
  · simp [hpz, Finset.filter_singleton]

lemma bigOmega_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    bigOmega (p ^ k) = k := by
  rw [← bigOmegaLE_eq_bigOmega_of_le le_rfl, bigOmegaLE_prime_pow hp hk]
  have : p ≤ p ^ k := le_trans (by simp) (Nat.le_self_pow (by omega) p)
  simp [this]

lemma bigOmega_le_implies_large_prime {n r : ℕ} {B : ℝ}
    (hn : 1 ≤ n) (hB1 : 1 ≤ B) (hom : bigOmega n ≤ r) (hB : B ^ r < (n : ℝ)) :
    ∃ p ∈ n.primeFactors, B < (p : ℝ) := by
  by_contra h
  push Not at h
  have hprod : (n : ℝ) ≤ B ^ bigOmega n := by
    have hn_eq : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      have h0 : n ≠ 0 := by omega
      calc n = n.factorization.prod (fun p e => p ^ e) := (Nat.prod_factorization_pow_eq_self h0).symm
        _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by rw [Finsupp.prod, Nat.support_factorization]
    conv_lhs => rw [hn_eq]
    rw [Nat.cast_prod]
    calc ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ)
        = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p :=
          Finset.prod_congr rfl fun _ _ => Nat.cast_pow _ _
      _ ≤ ∏ p ∈ n.primeFactors, B ^ n.factorization p :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun p hp =>
            pow_le_pow_left₀ (Nat.cast_nonneg p) (h p hp) _
      _ = B ^ (∑ p ∈ n.primeFactors, n.factorization p) := Finset.prod_pow_eq_pow_sum _ _ _
  have : B ^ bigOmega n ≤ B ^ r := pow_le_pow_right₀ hB1 hom
  linarith

/-- Multiplicativity of divisor sums `∑_{d ∣ n} g d` for multiplicative `g`. -/
lemma sum_divisors_mul_of_coprime (g : ℕ → ℝ) (hg_mul : ∀ x y, Nat.Coprime x y → g (x * y) = g x * g y)
    {x y : ℕ} (hcop : Nat.Coprime x y) :
    ∑ d ∈ (x * y).divisors, g d = (∑ a ∈ x.divisors, g a) * (∑ b ∈ y.divisors, g b) := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  rw [Finset.sum_mul_sum]
  symm
  calc ∑ a ∈ x.divisors, ∑ b ∈ y.divisors, g a * g b
      = ∑ ab ∈ x.divisors ×ˢ y.divisors, g (ab.1 * ab.2) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        have hax := (Nat.mem_divisors.mp ha).1
        have hby := (Nat.mem_divisors.mp hb).1
        exact (hg_mul a b ((hcop.coprime_dvd_left hax).coprime_dvd_right hby)).symm
    _ = ∑ d ∈ (x.divisors ×ˢ y.divisors).image (fun ab => ab.1 * ab.2), g d := by
        refine (Finset.sum_image ?_).symm
        intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
        have ha₁ := (Nat.mem_divisors.mp h₁.1).1
        have hb₁ := (Nat.mem_divisors.mp h₁.2).1
        have ha₂ := (Nat.mem_divisors.mp h₂.1).1
        have hb₂ := (Nat.mem_divisors.mp h₂.2).1
        dsimp at heq
        have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
          (((hcop.coprime_dvd_left ha₁).coprime_dvd_right hb₂).dvd_of_dvd_mul_right (by rw [← heq]; exact dvd_mul_right a₁ b₁))
          (((hcop.coprime_dvd_left ha₂).coprime_dvd_right hb₁).dvd_of_dvd_mul_right (by rw [heq]; exact dvd_mul_right a₂ b₂))
        have ha₁_nz : a₁ ≠ 0 := (Nat.pos_of_dvd_of_pos ha₁ (Nat.pos_of_ne_zero hx)).ne'
        exact Prod.ext ha_eq (mul_left_cancel₀ ha₁_nz (ha_eq ▸ heq))
    _ = ∑ d ∈ (x * y).divisors, g d := by
        congr 1; ext d
        simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨a, b⟩, ⟨⟨hax, _⟩, ⟨hby, _⟩⟩, rfl⟩
          exact ⟨Nat.mul_dvd_mul hax hby, mul_ne_zero hx hy⟩
        · rintro ⟨hd, _⟩
          have hd_eq : Nat.gcd d x * Nat.gcd d y = d := by
            have hc := (hcop.coprime_dvd_left (Nat.gcd_dvd_right d x)).coprime_dvd_right (Nat.gcd_dvd_right d y)
            refine Nat.dvd_antisymm (hc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) ?_
            have h1 : ∀ p : ℕ, p.Prime → d.factorization p ≤ (Nat.gcd d x * Nat.gcd d y).factorization p := by
              intro p hp
              have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd (Nat.mul_pos (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy))).ne'
              have hgx0 : Nat.gcd d x ≠ 0 := (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero hx)).ne'
              have hgy0 : Nat.gcd d y ≠ 0 := (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero hy)).ne'
              rw [Nat.factorization_mul hgx0 hgy0, Finsupp.add_apply,
                  Nat.factorization_gcd hd0 hx, Nat.factorization_gcd hd0 hy,
                  Finsupp.inf_apply, Finsupp.inf_apply]
              have hle := (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero hx hy)).mpr hd p
              rw [Nat.factorization_mul hx hy, Finsupp.add_apply] at hle
              by_cases hpx : p ∣ x
              · have hpy : ¬ p ∣ y := fun hy' => hp.ne_one (Nat.isUnit_iff.mp
                  (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hpx hy') ▸ isUnit_one))
                rw [Nat.factorization_eq_zero_of_not_dvd hpy] at hle ⊢; omega
              · rw [Nat.factorization_eq_zero_of_not_dvd hpx] at hle ⊢; omega
            have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd (Nat.mul_pos (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy))).ne'
            have hgx0 : Nat.gcd d x ≠ 0 := (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero hx)).ne'
            have hgy0 : Nat.gcd d y ≠ 0 := (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero hy)).ne'
            rw [← Nat.factorization_le_iff_dvd hd0 (mul_ne_zero hgx0 hgy0)]
            intro p
            by_cases hp : p ∈ d.primeFactors
            · exact h1 p (Nat.mem_primeFactors.mp hp).1
            · rw [← Nat.support_factorization] at hp
              rw [Finsupp.notMem_support_iff.mp hp]; exact Nat.zero_le _
          exact ⟨(Nat.gcd d x, Nat.gcd d y), ⟨⟨Nat.gcd_dvd_right _ _, hx⟩, ⟨Nat.gcd_dvd_right _ _, hy⟩⟩, hd_eq⟩

/-- Equality `∑ d ∈ Icc 1 Y, g d * (Y / d) = ∑ m ∈ Icc 1 Y, ∑ d ∈ m.divisors, g d`. -/
lemma sum_divisors_swap (Y : ℕ) (g : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 Y, ∑ d ∈ m.divisors, g d =
      ∑ d ∈ Finset.Icc 1 Y, ((Y / d : ℕ) : ℝ) * g d := by
  have hL : ∑ m ∈ Finset.Icc 1 Y, ∑ d ∈ m.divisors, g d =
      ∑ m ∈ Finset.Icc 1 Y, ∑ d ∈ Finset.Icc 1 Y, if d ∣ m then g d else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have ⟨hm1, hmY⟩ := Finset.mem_Icc.mp hm
    have heq : m.divisors = (Finset.Icc 1 Y).filter (fun d => d ∣ m) := by
      ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hdm, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdm hm1, (Nat.le_of_dvd hm1 hdm).trans hmY⟩, hdm⟩,
             fun ⟨_, hdm⟩ => ⟨hdm, by omega⟩⟩
    rw [heq, Finset.sum_filter]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  exact_mod_cast (by
    have hcard : (Finset.Icc 1 (Y / d)).card = Y / d := by simp
    rw [← hcard]
    refine Finset.card_bij (fun m _ => m / d) ?_ ?_ ?_
    · intro m hm
      have ⟨hmI, hdm⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hmI).1 hdm) hd1,
        Nat.div_le_div_right (Finset.mem_Icc.mp hmI).2⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2, heq]
    · intro q hq
      have ⟨hq1, hqY⟩ := Finset.mem_Icc.mp hq
      exact ⟨d * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hq1,
        by have := (Nat.le_div_iff_mul_le hd1).mp hqY; linarith⟩, dvd_mul_right d q⟩,
        Nat.mul_div_cancel_left q hd1⟩ :
    ((Finset.Icc 1 Y).filter (fun m => d ∣ m)).card = Y / d)

/-- Event 1 Rankin upper bound: for `α = 4/3` and any `Y ≥ 1`, `z ≥ 2`, `r : ℝ`:
`#{m ∈ Icc 1 Y : Ω(m; z) > r} ≤ Y * exp 20 * (4/3)^(-r) * (log z)^(1/3)`. -/
lemma card_bigOmegaLE_gt_le {Y z : ℕ} (_hY : 1 ≤ Y) (hz : 2 ≤ z) (r : ℝ) :
    (((Finset.Icc 1 Y).filter (fun m => r < (bigOmegaLE z m : ℝ))).card : ℝ) ≤
      (Y : ℝ) * Real.exp 20 * ((4 / 3 : ℝ) ^ (-r)) * (Real.log (z : ℝ)) ^ ((1 : ℝ) / 3) := by
  let α : ℝ := 4 / 3
  have hα_pos : 0 < α := by norm_num [α]
  let g : ℕ → ℝ := fun d =>
    if d.primeFactors ⊆ primesLE z then
      ∏ p ∈ d.primeFactors, (α - 1) * α ^ (d.factorization p - 1)
    else 0
  have hg_nn : ∀ d, 0 ≤ g d := fun d => by
    dsimp [g]; split_ifs
    · exact Finset.prod_nonneg fun _ _ => mul_nonneg (by norm_num [α]) (pow_nonneg hα_pos.le _)
    · norm_num
  have hg1 : g 1 = 1 := by simp [g]
  have hg_mul : ∀ x y, Nat.Coprime x y → g (x * y) = g x * g y := by
    intro x y hcop
    by_cases hx : x = 0
    · subst hx
      have hy1 : y = 1 := by exact (Nat.coprime_iff_gcd_eq_one.mp hcop) |> fun h => by simpa using h
      rw [hy1, zero_mul, hg1, mul_one]
    by_cases hy : y = 0
    · subst hy
      have hx1 : x = 1 := by exact (Nat.coprime_iff_gcd_eq_one.mp hcop) |> fun h => by simpa using h
      rw [hx1, mul_zero, hg1, one_mul]
    have hpf := Nat.Coprime.primeFactors_mul hcop
    dsimp [g]
    by_cases hxy : (x * y).primeFactors ⊆ primesLE z
    · have hxy' := hxy
      rw [hpf, Finset.union_subset_iff] at hxy
      simp only [hxy', hxy.1, hxy.2, ↓reduceIte]
      rw [hpf, Finset.prod_union hcop.disjoint_primeFactors]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hpy : y.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp fun h => Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
            (by rwa [Nat.support_factorization] at h)
        rw [Nat.factorization_mul hx hy, Finsupp.add_apply, hpy, add_zero]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hpx : x.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp fun h => Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
            (by rwa [Nat.support_factorization] at h)
        rw [Nat.factorization_mul hx hy, Finsupp.add_apply, hpx, zero_add]
    · simp only [hxy, ↓reduceIte]
      by_cases hx' : x.primeFactors ⊆ primesLE z
      · have hy' : ¬ y.primeFactors ⊆ primesLE z := fun h => hxy (hpf ▸ Finset.union_subset hx' h)
        simp [hy']
      · simp [hx']
  have hconv : ∀ m : ℕ, 1 ≤ m → ∑ d ∈ m.divisors, g d = α ^ bigOmegaLE z m := by
    intro m hm
    induction m using Nat.strongRecOn with
    | _ n ih =>
      by_cases hn1 : n = 1
      · subst hn1; simp [hg1, bigOmegaLE_one]
      · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
        let k := n.factorization p
        have hk1 : 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hpn)
        let m' := n / p ^ k
        have hmul : p ^ k * m' = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
        have hm'_pos : 1 ≤ m' := by
          rcases eq_or_ne m' 0 with hm0 | hmnz
          · rw [hm0, mul_zero] at hmul; omega
          · exact Nat.pos_of_ne_zero hmnz
        have hm'_lt : m' < n := by
          have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
          nlinarith
        have hcop : Nat.Coprime (p ^ k) m' := by
          refine (hp.coprime_iff_not_dvd.mpr fun hpm => ?_).pow_left k
          have h1 : p ^ (k + 1) ∣ n := by rw [pow_succ, ← hmul]; exact Nat.mul_dvd_mul_left _ hpm
          have := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1; omega
        rw [← hmul, sum_divisors_mul_of_coprime g hg_mul hcop,
            bigOmegaLE_mul (pow_ne_zero k hp.ne_zero) (by omega), pow_add,
            ih m' hm'_lt hm'_pos]
        congr 1
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        have hpk_eval : ∑ j ∈ Finset.range (k + 1), g (p ^ j) = α ^ bigOmegaLE z (p ^ k) := by
          rw [bigOmegaLE_prime_pow hp hk1]
          by_cases hpz : p ≤ z
          · simp only [hpz, ↓reduceIte]
            have hterm : ∀ j : ℕ, 1 ≤ j → g (p ^ j) = (α - 1) * α ^ (j - 1) := fun j hj => by
              dsimp [g]
              have hpfj : (p ^ j).primeFactors = {p} := by
                rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
              have hp_mem : p ∈ primesLE z := mem_primesLE'.mpr ⟨hp, hpz⟩
              simp [hpfj, hp_mem, hp.factorization_self]
            have htel : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), g (p ^ j) = α ^ m := by
              intro m; induction m with
              | zero => simp [hg1]
              | succ t iht =>
                rw [Finset.sum_range_succ, iht, hterm (t + 1) (by omega)]
                simp [pow_succ]; ring
            exact htel k
          · simp only [hpz, ↓reduceIte, pow_zero]
            have hzero : ∀ j : ℕ, 1 ≤ j → g (p ^ j) = 0 := fun j hj => by
              dsimp [g]
              have hpfj : (p ^ j).primeFactors = {p} := by
                rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
              have hns : ¬ (p ^ j).primeFactors ⊆ primesLE z := by
                rw [hpfj, Finset.singleton_subset_iff]; intro hm; exact hpz (mem_primesLE'.mp hm).2
              simp [hns]
            rw [Finset.sum_range_succ']
            simp only [pow_zero, hg1]
            have : ∑ t ∈ Finset.range k, g (p ^ (t + 1)) = 0 :=
              Finset.sum_eq_zero fun t _ => hzero (t + 1) (by omega)
            rw [this, zero_add]
        exact hpk_eval
  have hsum_α : ∑ m ∈ Finset.Icc 1 Y, α ^ bigOmegaLE z m ≤
      (Y : ℝ) * Real.exp 20 * (Real.log (z : ℝ)) ^ ((1 : ℝ) / 3) := by
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have h1 : ∑ m ∈ Finset.Icc 1 Y, α ^ bigOmegaLE z m ≤
        (Y : ℝ) * ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => d.primeFactors ⊆ primesLE z),
          g d / (d : ℝ) := by
      calc ∑ m ∈ Finset.Icc 1 Y, α ^ bigOmegaLE z m
          = ∑ m ∈ Finset.Icc 1 Y, ∑ d ∈ m.divisors, g d :=
            Finset.sum_congr rfl fun m hm => (hconv m (Finset.mem_Icc.mp hm).1).symm
        _ = ∑ d ∈ Finset.Icc 1 Y, ((Y / d : ℕ) : ℝ) * g d := sum_divisors_swap Y g
        _ ≤ ∑ d ∈ Finset.Icc 1 Y, ((Y : ℝ) / (d : ℝ)) * g d :=
            Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right Nat.cast_div_le (hg_nn d)
        _ = (Y : ℝ) * ∑ d ∈ Finset.Icc 1 Y, g d / (d : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
        _ = (Y : ℝ) * ∑ d ∈ (Finset.Icc 1 Y).filter (fun d => d.primeFactors ⊆ primesLE z),
              g d / (d : ℝ) := by
            congr 1; symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
            have hns : ¬ d.primeFactors ⊆ primesLE z := fun h => hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
            simp [g, hns]
    have heuler := sum_smooth_le_euler_prod (primesLE z) (fun p hp => (mem_primesLE'.mp hp).1)
      Y (fun d => g d / (d : ℝ)) (fun d => div_nonneg (hg_nn d) (Nat.cast_nonneg d))
      (by simp [hg1])
      (fun x y hcop => by rw [hg_mul x y hcop, Nat.cast_mul]; ring)
    have hprod_le : ∏ p ∈ primesLE z, ∑ k ∈ Finset.range (Y + 1), g (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤
        Real.exp 20 * (Real.log (z : ℝ)) ^ ((1 : ℝ) / 3) := by
      have hfac : ∀ p ∈ primesLE z,
          ∑ k ∈ Finset.range (Y + 1), g (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤
            Real.exp ((1 / 3 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        intro p hp
        have ⟨hpp, hpz⟩ := mem_primesLE'.mp hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        have hsum_eq : ∑ k ∈ Finset.range (Y + 1), g (p ^ k) / ((p ^ k : ℕ) : ℝ) =
            1 + ((α - 1) / (p : ℝ)) * ∑ t ∈ Finset.range Y, (α / (p : ℝ)) ^ t := by
          rw [Finset.sum_range_succ']
          simp only [pow_zero, hg1, Nat.cast_one, div_one, Finset.mul_sum]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          have hpfj : (p ^ (t + 1)).primeFactors = {p} := by
            rw [Nat.primeFactors_pow p (Nat.succ_ne_zero t), hpp.primeFactors]
          have hsub : (p ^ (t + 1)).primeFactors ⊆ primesLE z := by
            rw [hpfj, Finset.singleton_subset_iff]; exact hp
          have hgt : g (p ^ (t + 1)) = (α - 1) * α ^ t := by
            dsimp [g]; simp [hpfj, hp, hpp.factorization_self]
          rw [hgt, Nat.cast_pow, pow_succ]
          have hα_eq : (4 : ℝ) ^ t / (3 : ℝ) ^ t = α ^ t := by dsimp [α]; rw [div_pow]
          rw [div_pow]; rw [hα_eq]; ring
        have hgeom := sum_range_pow_le_inv_one_sub (x := α / (p : ℝ)) (by positivity)
          (by rw [div_lt_one (by linarith)]; norm_num [α]; linarith) Y
        have hbound : 1 + ((α - 1) / (p : ℝ)) * (1 - α / (p : ℝ))⁻¹ ≤
            1 + (1 / 3 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          have hsub : (p : ℝ) - α > 0 := by norm_num [α]; linarith
          have hpm1 : (p : ℝ) - 1 > 0 := by linarith
          have hsub' : 3 * (p : ℝ) - 4 ≠ 0 := by norm_num [α] at hsub; linarith
          have heq : ((α - 1) / (p : ℝ)) * (1 - α / (p : ℝ))⁻¹ = (α - 1) / ((p : ℝ) - α) := by
            field_simp [hp0, hsub.ne']
          rw [heq]
          have hdiff : (α - 1) / ((p : ℝ) - α) - (1 / 3 : ℝ) / (p : ℝ) =
              (4 / 9 : ℝ) / ((p : ℝ) * ((p : ℝ) - 4 / 3)) := by
            dsimp only [α]; field_simp [hp0, hsub']; ring
          have htail : (4 / 9 : ℝ) / ((p : ℝ) * ((p : ℝ) - 4 / 3)) ≤
              1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
            nlinarith
          linarith
        calc ∑ k ∈ Finset.range (Y + 1), g (p ^ k) / ((p ^ k : ℕ) : ℝ)
            ≤ 1 + ((α - 1) / (p : ℝ)) * (1 - α / (p : ℝ))⁻¹ := by
              rw [hsum_eq]; gcongr
          _ ≤ 1 + ((1 / 3 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by linarith
          _ ≤ Real.exp ((1 / 3 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
              linarith [Real.add_one_le_exp ((1 / 3 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))]
      have hm := (abs_le.mp (sum_one_div_prime_approx z hz)).2
      have hsq := sum_one_div_prime_mul_sub_one_le z
      calc ∏ p ∈ primesLE z, ∑ k ∈ Finset.range (Y + 1), g (p ^ k) / ((p ^ k : ℕ) : ℝ)
          ≤ ∏ p ∈ primesLE z, Real.exp ((1 / 3 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => div_nonneg (hg_nn _) (by positivity)) hfac
        _ = Real.exp (∑ p ∈ primesLE z, ((1 / 3 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp ((1 / 3 : ℝ) * ∑ p ∈ primesLE z, (1 : ℝ) / (p : ℝ) +
              ∑ p ∈ primesLE z, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ Real.exp (20 + (1 / 3 : ℝ) * Real.log (Real.log (z : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 20 * (Real.log (z : ℝ)) ^ ((1 : ℝ) / 3) := by
            rw [Real.exp_add, Real.rpow_def_of_pos hlogz_pos, mul_comm (Real.log (Real.log (z : ℝ)))]
    exact h1.trans ((mul_le_mul_of_nonneg_left (heuler.trans hprod_le) (Nat.cast_nonneg Y)).trans_eq (by ring))
  -- Markov's inequality
  have hmarkov : (((Finset.Icc 1 Y).filter (fun m => r < (bigOmegaLE z m : ℝ))).card : ℝ) * α ^ r ≤
      ∑ m ∈ Finset.Icc 1 Y, α ^ bigOmegaLE z m := by
    calc (((Finset.Icc 1 Y).filter (fun m => r < (bigOmegaLE z m : ℝ))).card : ℝ) * α ^ r
        = ∑ _m ∈ (Finset.Icc 1 Y).filter (fun m => r < (bigOmegaLE z m : ℝ)), α ^ r := by simp
      _ ≤ ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => r < (bigOmegaLE z m : ℝ)), α ^ bigOmegaLE z m := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hlt := (Finset.mem_filter.mp hm).2
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num [α]) hlt.le
      _ ≤ ∑ m ∈ Finset.Icc 1 Y, α ^ bigOmegaLE z m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have hαr_pos : 0 < α ^ r := Real.rpow_pos_of_pos hα_pos r
  calc (((Finset.Icc 1 Y).filter (fun m => r < (bigOmegaLE z m : ℝ))).card : ℝ)
      = ((((Finset.Icc 1 Y).filter (fun m => r < (bigOmegaLE z m : ℝ))).card : ℝ) * α ^ r) * α ^ (-r) := by
        rw [mul_assoc, ← Real.rpow_add hα_pos]; simp
    _ ≤ ((Y : ℝ) * Real.exp 20 * (Real.log (z : ℝ)) ^ ((1 : ℝ) / 3)) * α ^ (-r) :=
        mul_le_mul_of_nonneg_right (hmarkov.trans hsum_α) (Real.rpow_pos_of_pos hα_pos _).le
    _ = (Y : ℝ) * Real.exp 20 * ((4 / 3 : ℝ) ^ (-r)) * (Real.log (z : ℝ)) ^ ((1 : ℝ) / 3) := by
        dsimp [α]; ring

/-- Event 2 Rankin bound for `∑_{a ∈ Icc 1 z, Ω(a) < r} 1 / φ(a)` with `β = 2/3`. -/
lemma sum_inv_totient_bigOmega_lt_le {z : ℕ} (hz : 2 ≤ z) (r : ℝ) :
    ∑ a ∈ (Finset.Icc 1 z).filter (fun a => (bigOmega a : ℝ) < r), (1 : ℝ) / (Nat.totient a : ℝ) ≤
      Real.exp 36 * ((2 / 3 : ℝ) ^ (-r)) * (Real.log (z : ℝ)) ^ ((2 : ℝ) / 3) := by
  let β : ℝ := 2 / 3
  have hβ_pos : 0 < β := by norm_num [β]
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  let f : ℕ → ℝ := fun a => β ^ bigOmega a / (Nat.totient a : ℝ)
  have hf_nn : ∀ n, 0 ≤ f n := fun n => by dsimp [f]; positivity
  have hf1 : f 1 = 1 := by simp [f, bigOmega_one]
  have hf_mul : ∀ x y, Nat.Coprime x y → f (x * y) = f x * f y := by
    intro x y hcop
    by_cases hx : x = 0
    · subst hx
      have hy1 : y = 1 := by exact (Nat.coprime_iff_gcd_eq_one.mp hcop) |> fun h => by simpa using h
      rw [hy1, zero_mul, hf1, mul_one]
    by_cases hy : y = 0
    · subst hy
      have hx1 : x = 1 := by exact (Nat.coprime_iff_gcd_eq_one.mp hcop) |> fun h => by simpa using h
      rw [hx1, mul_zero, hf1, one_mul]
    dsimp [f]
    rw [bigOmega_mul hx hy, pow_add, Nat.totient_mul hcop, Nat.cast_mul]; ring
  have hpf_sub : (Finset.Icc 1 z).filter (fun a => a.primeFactors ⊆ primesLE z) = Finset.Icc 1 z := by
    ext a; simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro ⟨ha1, haz⟩ p hp
    exact mem_primesLE'.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
      (Nat.le_of_dvd ha1 (Nat.mem_primeFactors.mp hp).2.1).trans haz⟩
  have heuler := sum_smooth_le_euler_prod (primesLE z) (fun p hp => (mem_primesLE'.mp hp).1)
    z f hf_nn hf1 hf_mul
  rw [hpf_sub] at heuler
  have hprod_le : ∏ p ∈ primesLE z, ∑ k ∈ Finset.range (z + 1), f (p ^ k) ≤
      Real.exp 36 * (Real.log (z : ℝ)) ^ ((2 : ℝ) / 3) := by
    have hfac : ∀ p ∈ primesLE z,
        ∑ k ∈ Finset.range (z + 1), f (p ^ k) ≤
          Real.exp ((2 / 3 : ℝ) / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hpp := (mem_primesLE'.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hsum_eq : ∑ k ∈ Finset.range (z + 1), f (p ^ k) =
          1 + (β / ((p : ℝ) - 1)) * ∑ t ∈ Finset.range z, (β / (p : ℝ)) ^ t := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, hf1, Finset.mul_sum]
        rw [add_comm]; congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp [f]
        rw [bigOmega_prime_pow hpp (by omega), Nat.totient_prime_pow hpp (Nat.succ_pos t)]
        rw [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hpp.one_le, Nat.cast_one,
            pow_succ', div_pow]
        have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h2 : (p : ℝ) ^ t ≠ 0 := pow_ne_zero t (by linarith)
        have hβt : β ^ t = (2 : ℝ) ^ t / (3 : ℝ) ^ t := by dsimp [β]; rw [div_pow]
        rw [← hβt]; field_simp [h1, h2]
        rw [show (β / (p : ℝ)) ^ t = β ^ t / (p : ℝ) ^ t from div_pow β (p : ℝ) t,
            mul_div_cancel₀ _ h2, hβt]
      have hgeom := sum_range_pow_le_inv_one_sub (x := β / (p : ℝ)) (by positivity)
        (by rw [div_lt_one (by linarith)]; norm_num [β]; linarith) z
      have hbound : (β / ((p : ℝ) - 1)) * (1 - β / (p : ℝ))⁻¹ ≤
          (2 / 3 : ℝ) / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hpm1 : (p : ℝ) - 1 > 0 := by linarith
        have hsub : (p : ℝ) - β > 0 := by norm_num [β]; linarith
        have hsub' : 3 * (p : ℝ) - 2 ≠ 0 := by norm_num [β] at hsub; linarith
        have heq : (β / ((p : ℝ) - 1)) * (1 - β / (p : ℝ))⁻¹ = β * (p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - β)) := by
          field_simp [hp0, hpm1.ne', hsub.ne']
        rw [heq]
        have h1 : β * (p : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - β)) - (2 / 3 : ℝ) / (p : ℝ) =
            (2 / 3 : ℝ) * ((5 / 3 : ℝ) * (p : ℝ) - 2 / 3) / ((p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) - 2 / 3)) := by
          dsimp only [β]; field_simp [hp0, hpm1.ne', hsub']; ring
        have h2 : (2 / 3 : ℝ) * ((5 / 3 : ℝ) * (p : ℝ) - 2 / 3) / ((p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) - 2 / 3)) ≤
            2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have hd1 : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) * ((p : ℝ) - 2 / 3) := by
            norm_num [β] at hsub; positivity
          rw [div_le_div_iff₀ hd1 (by positivity)]
          norm_num [β] at hsub
          have hfac : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by positivity
          nlinarith [mul_pos hfac (show (0 : ℝ) < (8 / 9 : ℝ) * (p : ℝ) - 8 / 9 by linarith)]
        linarith
      calc ∑ k ∈ Finset.range (z + 1), f (p ^ k)
          ≤ 1 + (β / ((p : ℝ) - 1)) * (1 - β / (p : ℝ))⁻¹ := by
            rw [hsum_eq]; gcongr
            exact div_nonneg hβ_pos.le (by linarith)
        _ ≤ 1 + ((2 / 3 : ℝ) / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by linarith
        _ ≤ Real.exp ((2 / 3 : ℝ) / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1))) := by
            linarith [Real.add_one_le_exp ((2 / 3 : ℝ) / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1)))]
    have hm := (abs_le.mp (sum_one_div_prime_approx z hz)).2
    have hsq := sum_one_div_prime_mul_sub_one_le z
    calc ∏ p ∈ primesLE z, ∑ k ∈ Finset.range (z + 1), f (p ^ k)
        ≤ ∏ p ∈ primesLE z, Real.exp ((2 / 3 : ℝ) / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => hf_nn _) hfac
      _ = Real.exp (∑ p ∈ primesLE z, ((2 / 3 : ℝ) / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1)))) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp ((2 / 3 : ℝ) * ∑ p ∈ primesLE z, (1 : ℝ) / (p : ℝ) +
            2 * ∑ p ∈ primesLE z, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1; congr 1
          · exact Finset.sum_congr rfl fun _ _ => by ring
          · exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Real.exp (36 + (2 / 3 : ℝ) * Real.log (Real.log (z : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 36 * (Real.log (z : ℝ)) ^ ((2 : ℝ) / 3) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hlogz_pos, mul_comm (Real.log (Real.log (z : ℝ)))]
  have hmarkov : β ^ r * ∑ a ∈ (Finset.Icc 1 z).filter (fun a => (bigOmega a : ℝ) < r),
      (1 : ℝ) / (Nat.totient a : ℝ) ≤ ∑ a ∈ Finset.Icc 1 z, f a := by
    rw [Finset.mul_sum]
    calc ∑ a ∈ (Finset.Icc 1 z).filter (fun a => (bigOmega a : ℝ) < r), β ^ r * ((1 : ℝ) / (Nat.totient a : ℝ))
        ≤ ∑ a ∈ (Finset.Icc 1 z).filter (fun a => (bigOmega a : ℝ) < r), f a := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hlt := (Finset.mem_filter.mp ha).2
          dsimp [f]
          rw [← Real.rpow_natCast, mul_one_div]
          exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_ge hβ_pos (by norm_num [β]) hlt.le) (Nat.cast_nonneg _)
      _ ≤ ∑ a ∈ Finset.Icc 1 z, f a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hf_nn _
  calc ∑ a ∈ (Finset.Icc 1 z).filter (fun a => (bigOmega a : ℝ) < r), (1 : ℝ) / (Nat.totient a : ℝ)
      = β ^ (-r) * (β ^ r * ∑ a ∈ (Finset.Icc 1 z).filter (fun a => (bigOmega a : ℝ) < r),
          (1 : ℝ) / (Nat.totient a : ℝ)) := by
        rw [← mul_assoc, ← Real.rpow_add hβ_pos]; simp
    _ ≤ β ^ (-r) * (Real.exp 36 * (Real.log (z : ℝ)) ^ ((2 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left (hmarkov.trans (heuler.trans hprod_le))
          (Real.rpow_pos_of_pos hβ_pos _).le
    _ = Real.exp 36 * ((2 / 3 : ℝ) ^ (-r)) * (Real.log (z : ℝ)) ^ ((2 : ℝ) / 3) := by
        dsimp [β]; ring

/-- Hall–Tenenbaum upper bound for any completely multiplicative `0 ≤ f ≤ 1`:
`∑_{n ∈ Icc 1 W} f n ≤ (6 * W / log W) * ∑_{m ∈ Icc 1 W} f m / m + W / log W` for `W ≥ 2`. -/
lemma sum_comp_mul_le_div_log {W : ℕ} (hW : 2 ≤ W) (f : ℕ → ℝ)
    (hf_nn : ∀ n, 0 ≤ f n) (hf_le1 : ∀ n, f n ≤ 1)
    (hf_mul : ∀ x y, 1 ≤ x → 1 ≤ y → f (x * y) = f x * f y) :
    ∑ n ∈ Finset.Icc 1 W, f n ≤
      (6 * (W : ℝ) / Real.log (W : ℝ)) * ∑ m ∈ Finset.Icc 1 W, f m / (m : ℝ) +
      (W : ℝ) / Real.log (W : ℝ) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogW_pos : 0 < Real.log (W : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < W by omega))
  -- Step 1: `∑_{n ≤ W} f n * log n ≤ 6 * W * ∑_{m ≤ W} f m / m`
  have hlog_sum : ∑ n ∈ Finset.Icc 1 W, f n * Real.log (n : ℝ) ≤
      6 * (W : ℝ) * ∑ m ∈ Finset.Icc 1 W, f m / (m : ℝ) := by
    have hlog_von : ∀ n : ℕ, 1 ≤ n →
        Real.log (n : ℝ) = ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d := fun n _ =>
      (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
    have hpsi_le : ∀ x : ℕ, Chebyshev.psi (x : ℝ) ≤ 6 * (x : ℝ) := by
      intro x
      have hx_nn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
      have h := Chebyshev.psi_le_const_mul_self hx_nn
      calc Chebyshev.psi (x : ℝ) ≤ (Real.log 4 + 4) * (x : ℝ) := h
        _ ≤ 6 * (x : ℝ) := mul_le_mul_of_nonneg_right (by linarith [log_four_le_two]) hx_nn
    -- Substitute `vonMangoldt` into `∑ f n * log n`
    calc ∑ n ∈ Finset.Icc 1 W, f n * Real.log (n : ℝ)
        = ∑ n ∈ Finset.Icc 1 W, ∑ d ∈ n.divisors, f n * ArithmeticFunction.vonMangoldt d := by
          refine Finset.sum_congr rfl fun n hn => by
            rw [hlog_von n (Finset.mem_Icc.mp hn).1, Finset.mul_sum]
      _ = ∑ m ∈ Finset.Icc 1 W, f m * ∑ d ∈ Finset.Icc 1 (W / m),
            f d * ArithmeticFunction.vonMangoldt d := by
          have hL : ∑ n ∈ Finset.Icc 1 W, ∑ d ∈ n.divisors, f n * ArithmeticFunction.vonMangoldt d =
              ∑ n ∈ Finset.Icc 1 W, ∑ m ∈ Finset.Icc 1 W,
                if m ∣ n then f n * ArithmeticFunction.vonMangoldt (n / m) else 0 := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have ⟨hn1, hnW⟩ := Finset.mem_Icc.mp hn
            have hbij : ∑ d ∈ n.divisors, f n * ArithmeticFunction.vonMangoldt d =
                ∑ m ∈ n.divisors, f n * ArithmeticFunction.vonMangoldt (n / m) := by
              refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
              · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩
              · intro d₁ hd₁ d₂ hd₂ heq
                have h1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₁).1
                have h2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₂).1
                have : d₁ * (n / d₁) = d₂ * (n / d₁) := by rw [h1, heq, h2]
                have hnz : n / d₁ ≠ 0 := by
                  intro h0; rw [h0, mul_zero] at h1; omega
                exact mul_right_cancel₀ hnz this
              · intro m hm
                refine ⟨n / m, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1, by omega⟩, ?_⟩
                exact Nat.div_div_self (Nat.mem_divisors.mp hm).1 (by omega)
              · intro d hd; rw [Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)]
            rw [hbij]
            have heq : n.divisors = (Finset.Icc 1 W).filter (fun m => m ∣ n) := by
              ext m; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
              exact ⟨fun ⟨hmn, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hmn hn1, (Nat.le_of_dvd hn1 hmn).trans hnW⟩, hmn⟩,
                     fun ⟨_, hmn⟩ => ⟨hmn, by omega⟩⟩
            rw [heq, Finset.sum_filter]
          rw [hL, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm1 := (Finset.mem_Icc.mp hm).1
          rw [← Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_bij (fun n _ => n / m) ?_ ?_ ?_ ?_
          · intro n hn
            have ⟨hnI, hmn⟩ := Finset.mem_filter.mp hn
            exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hmn) hm1,
              Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩
          · intro n₁ hn₁ n₂ hn₂ heq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
                ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq]
          · intro d hd
            have ⟨hd1, hdW⟩ := Finset.mem_Icc.mp hd
            exact ⟨m * d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hd1,
              by have := (Nat.le_div_iff_mul_le hm1).mp hdW; linarith⟩, dvd_mul_right m d⟩,
              Nat.mul_div_cancel_left d hm1⟩
          · intro n hn
            have ⟨hnI, hmn⟩ := Finset.mem_filter.mp hn
            have hd1 : 1 ≤ n / m := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hnI).1 hmn) hm1
            have hmul_eq : m * (n / m) = n := Nat.mul_div_cancel' hmn
            calc f n * ArithmeticFunction.vonMangoldt (n / m)
                = f (m * (n / m)) * ArithmeticFunction.vonMangoldt (n / m) := by rw [hmul_eq]
              _ = f m * f (n / m) * ArithmeticFunction.vonMangoldt (n / m) := by
                  rw [hf_mul m (n / m) hm1 hd1]
              _ = f m * (f (n / m) * ArithmeticFunction.vonMangoldt (n / m)) := by ring
      _ ≤ ∑ m ∈ Finset.Icc 1 W, f m * Chebyshev.psi ((W / m : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (hf_nn m)
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
          calc ∑ d ∈ Finset.Icc 1 (W / m), f d * ArithmeticFunction.vonMangoldt d
              ≤ ∑ d ∈ Finset.Icc 1 (W / m), ArithmeticFunction.vonMangoldt d :=
                Finset.sum_le_sum fun d _ => by
                  nlinarith [hf_le1 d, ArithmeticFunction.vonMangoldt_nonneg (n := d)]
            _ ≤ ∑ d ∈ Finset.Icc 0 (W / m), ArithmeticFunction.vonMangoldt d :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.zero_le 1))
                  fun d _ _ => ArithmeticFunction.vonMangoldt_nonneg (n := d)
      _ ≤ ∑ m ∈ Finset.Icc 1 W, f m * (6 * ((W / m : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hpsi_le _) (hf_nn m)
      _ ≤ 6 * (W : ℝ) * ∑ m ∈ Finset.Icc 1 W, f m / (m : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun m _ => ?_
          have := Nat.cast_div_le (α := ℝ) (m := W) (n := m)
          have hfm := hf_nn m
          calc f m * (6 * ((W / m : ℕ) : ℝ)) ≤ f m * (6 * ((W : ℝ) / (m : ℝ))) := by gcongr
            _ = 6 * (W : ℝ) * (f m / (m : ℝ)) := by ring
  -- Step 2: `∑_{n ≤ W} f n * log(W/n) ≤ ∑_{n ≤ W} log(W/n) = W log W - log(W!) ≤ W`
  have hrem : ∑ n ∈ Finset.Icc 1 W, f n * Real.log ((W : ℝ) / (n : ℝ)) ≤ (W : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 W, f n * Real.log ((W : ℝ) / (n : ℝ))
        ≤ ∑ n ∈ Finset.Icc 1 W, Real.log ((W : ℝ) / (n : ℝ)) :=
          Finset.sum_le_sum fun n hn => by
            have ⟨hn1, hnW⟩ := Finset.mem_Icc.mp hn
            have hlog_nn : 0 ≤ Real.log ((W : ℝ) / (n : ℝ)) :=
              Real.log_nonneg (by rw [one_le_div (Nat.cast_pos.mpr hn1)]; exact_mod_cast hnW)
            nlinarith [hf_le1 n]
      _ = (W : ℝ) * Real.log (W : ℝ) - Real.log (W.factorial : ℝ) := by
          have h1 : ∑ n ∈ Finset.Icc 1 W, Real.log ((W : ℝ) / (n : ℝ)) =
              ∑ n ∈ Finset.Icc 1 W, (Real.log (W : ℝ) - Real.log (n : ℝ)) :=
            Finset.sum_congr rfl fun n hn =>
              Real.log_div hW_pos.ne' (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega))
          rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          congr 1
          rw [← Real.log_prod (fun n hn => Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega))]
          congr 1
          rw [← Nat.cast_prod]
          have hfac : ∀ m : ℕ, ∏ x ∈ Finset.Icc 1 m, x = m.factorial := by
            intro m; induction m with
            | zero => simp
            | succ k ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
          rw [hfac W]
      _ ≤ (W : ℝ) := by linarith [log_factorial_ge W (by omega)]
  have hsplit : Real.log (W : ℝ) * ∑ n ∈ Finset.Icc 1 W, f n =
      ∑ n ∈ Finset.Icc 1 W, f n * Real.log (n : ℝ) +
      ∑ n ∈ Finset.Icc 1 W, f n * Real.log ((W : ℝ) / (n : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    rw [Real.log_div hW_pos.ne' hn_ne]; ring
  rw [show (6 * (W : ℝ) / Real.log (W : ℝ)) * ∑ m ∈ Finset.Icc 1 W, f m / (m : ℝ) +
        (W : ℝ) / Real.log (W : ℝ) =
      (6 * (W : ℝ) * ∑ m ∈ Finset.Icc 1 W, f m / (m : ℝ) + (W : ℝ)) / Real.log (W : ℝ) by ring]
  rw [le_div_iff₀ hlogW_pos, mul_comm]
  linarith [hsplit, hlog_sum, hrem]

/-- Event 3 Rankin lower-tail bound: for `μ = 2/3`, `W ≥ 2`, `z ≥ 2`, and `r : ℝ`:
`#{t ∈ Icc 1 W : Ω(t; z) ≤ r} ≤ W * (2/3)^(-r) * (exp 90 * (log (min z W))^(-(1/3)) + 1 / log W)`. -/
lemma card_bigOmegaLE_le_le {W z : ℕ} (hW : 2 ≤ W) (hz : 2 ≤ z) (r : ℝ) :
    (((Finset.Icc 1 W).filter (fun t => (bigOmegaLE z t : ℝ) ≤ r)).card : ℝ) ≤
      (W : ℝ) * ((2 / 3 : ℝ) ^ (-r)) *
        (Real.exp 90 * (Real.log ((min z W : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) + 1 / Real.log (W : ℝ)) := by
  let μ : ℝ := 2 / 3
  have hμ_pos : 0 < μ := by norm_num [μ]
  let f : ℕ → ℝ := fun n => μ ^ bigOmegaLE z n
  have hf_nn : ∀ n, 0 ≤ f n := fun n => by dsimp [f]; positivity
  have hf_le1 : ∀ n, f n ≤ 1 := fun n => pow_le_one₀ hμ_pos.le (by norm_num [μ])
  have hf_mul : ∀ x y, 1 ≤ x → 1 ≤ y → f (x * y) = f x * f y := fun x y hx hy => by
    dsimp [f]; rw [bigOmegaLE_mul (by omega) (by omega), pow_add]
  have hf_cop : ∀ x y, Nat.Coprime x y → (f x / (x : ℝ)) * (f y / (y : ℝ)) = f (x * y) / ((x * y : ℕ) : ℝ) := by
    intro x y hcop
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    rw [hf_mul x y (by omega) (by omega), Nat.cast_mul]; ring
  have hHT := sum_comp_mul_le_div_log hW f hf_nn hf_le1 hf_mul
  have hpf_sub : (Finset.Icc 1 W).filter (fun m => m.primeFactors ⊆ primesLE W) = Finset.Icc 1 W := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro ⟨hm1, hmW⟩ p hp
    exact mem_primesLE'.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
      (Nat.le_of_dvd hm1 (Nat.mem_primeFactors.mp hp).2.1).trans hmW⟩
  have heuler := sum_smooth_le_euler_prod (primesLE W) (fun p hp => (mem_primesLE'.mp hp).1)
    W (fun m => f m / (m : ℝ)) (fun m => div_nonneg (hf_nn m) (Nat.cast_nonneg m))
    (by simp [f, bigOmegaLE_one])
    (fun x y hcop => (hf_cop x y hcop).symm)
  rw [hpf_sub] at heuler
  have hlogW_pos : 0 < Real.log (W : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < W by omega))
  have hmin_ge2 : 2 ≤ min z W := le_min hz hW
  have hlogm_pos : 0 < Real.log ((min z W : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < min z W by omega))
  have hprod_le : ∏ p ∈ primesLE W, ∑ k ∈ Finset.range (W + 1), f (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤
      Real.exp 88 * Real.log (W : ℝ) * (Real.log ((min z W : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) := by
    have h1 : ∏ p ∈ primesLE W, ∑ k ∈ Finset.range (W + 1), f (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤
        (∏ p ∈ primesLE W, ((1 : ℝ) - 1 / (p : ℝ))⁻¹) *
        (∏ p ∈ primesLE (min z W), ((1 : ℝ) - 1 / (p : ℝ)) / ((1 : ℝ) - μ / (p : ℝ))) := by
      have hsub : primesLE (min z W) ⊆ primesLE W := fun p hp =>
        mem_primesLE'.mpr ⟨(mem_primesLE'.mp hp).1, (mem_primesLE'.mp hp).2.trans (Nat.min_le_right _ _)⟩
      have hfac_eq : ∀ p ∈ primesLE W,
          ∑ k ∈ Finset.range (W + 1), f (p ^ k) / ((p ^ k : ℕ) : ℝ) ≤
            ((1 : ℝ) - 1 / (p : ℝ))⁻¹ *
              (if p ≤ min z W then ((1 : ℝ) - 1 / (p : ℝ)) / ((1 : ℝ) - μ / (p : ℝ)) else 1) := by
        intro p hp
        have ⟨hpp, hpW⟩ := mem_primesLE'.mp hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
        by_cases hpz : p ≤ min z W
        · have hpz' : p ≤ z := hpz.trans (Nat.min_le_left _ _)
          simp only [hpz, ↓reduceIte]
          have hterm : ∀ k : ℕ, f (p ^ k) / ((p ^ k : ℕ) : ℝ) = (μ / (p : ℝ)) ^ k := fun k => by
            rcases k with _ | k'
            · simp [f, bigOmegaLE_one]
            · dsimp [f]
              rw [bigOmegaLE_prime_pow hpp (by omega), if_pos hpz', Nat.cast_pow, ← div_pow]
          rw [Finset.sum_congr rfl fun k _ => hterm k]
          have hgeom := sum_range_pow_le_inv_one_sub (x := μ / (p : ℝ)) (by positivity)
            (by rw [div_lt_one (by linarith)]; norm_num [μ]; linarith) (W + 1)
          have heq : ((1 : ℝ) - 1 / (p : ℝ))⁻¹ * (((1 : ℝ) - 1 / (p : ℝ)) / ((1 : ℝ) - μ / (p : ℝ))) =
              ((1 : ℝ) - μ / (p : ℝ))⁻¹ := by
            have h1 : (1 : ℝ) - 1 / (p : ℝ) ≠ 0 := by
              have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
              linarith
            have h2 : (1 : ℝ) - μ / (p : ℝ) ≠ 0 := by
              have : μ / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; norm_num [μ]; linarith
              linarith
            have h3 : (p : ℝ) - μ ≠ 0 := by norm_num [μ]; linarith
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hp0, hpm1, h1, h2, h3]
          rw [heq]; exact hgeom
        · have hp_gt : ¬ p ≤ z := fun h => hpz (le_min h hpW)
          simp only [hpz, ↓reduceIte, mul_one]
          have hterm : ∀ k : ℕ, f (p ^ k) / ((p ^ k : ℕ) : ℝ) = ((1 : ℝ) / (p : ℝ)) ^ k := fun k => by
            rcases k with _ | k'
            · simp [f, bigOmegaLE_one]
            · dsimp [f]; rw [bigOmegaLE_prime_pow hpp (by omega), if_neg hp_gt, pow_zero,
                Nat.cast_pow, one_div, one_div, inv_pow]
          rw [Finset.sum_congr rfl fun k _ => hterm k]
          exact sum_range_pow_le_inv_one_sub (by positivity)
            (by rw [div_lt_one (by linarith)]; linarith) (W + 1)
      calc ∏ p ∈ primesLE W, ∑ k ∈ Finset.range (W + 1), f (p ^ k) / ((p ^ k : ℕ) : ℝ)
          ≤ ∏ p ∈ primesLE W, (((1 : ℝ) - 1 / (p : ℝ))⁻¹ *
              (if p ≤ min z W then ((1 : ℝ) - 1 / (p : ℝ)) / ((1 : ℝ) - μ / (p : ℝ)) else 1)) :=
            Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => div_nonneg (hf_nn _) (by positivity)) hfac_eq
        _ = (∏ p ∈ primesLE W, ((1 : ℝ) - 1 / (p : ℝ))⁻¹) *
            (∏ p ∈ primesLE W, if p ≤ min z W then ((1 : ℝ) - 1 / (p : ℝ)) / ((1 : ℝ) - μ / (p : ℝ)) else 1) :=
            Finset.prod_mul_distrib
        _ = (∏ p ∈ primesLE W, ((1 : ℝ) - 1 / (p : ℝ))⁻¹) *
            (∏ p ∈ primesLE (min z W), ((1 : ℝ) - 1 / (p : ℝ)) / ((1 : ℝ) - μ / (p : ℝ))) := by
            congr 1; rw [← Finset.prod_filter]
            congr 1; ext p; simp only [Finset.mem_filter, mem_primesLE']
            exact ⟨fun ⟨⟨hp, _⟩, hle⟩ => ⟨hp, hle⟩, fun ⟨hp, hle⟩ => ⟨⟨hp, hle.trans (Nat.min_le_right _ _)⟩, hle⟩⟩
    have h2 : ∏ p ∈ primesLE (min z W), ((1 : ℝ) - 1 / (p : ℝ)) / ((1 : ℝ) - μ / (p : ℝ)) ≤
        Real.exp 14 * (Real.log ((min z W : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) := by
      have hterm : ∀ p ∈ primesLE (min z W),
          ((1 : ℝ) - 1 / (p : ℝ)) / ((1 : ℝ) - μ / (p : ℝ)) ≤ Real.exp (-(1 / 3 : ℝ) / (p : ℝ)) := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE'.mp hp).1.two_le
        have hden : (0 : ℝ) < 1 - μ / (p : ℝ) := by
          have : μ / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; norm_num [μ]; linarith
          linarith
        have hle1 : ((1 : ℝ) - 1 / (p : ℝ)) / ((1 : ℝ) - μ / (p : ℝ)) ≤ 1 - (1 / 3 : ℝ) / (p : ℝ) := by
          rw [div_le_iff₀ hden]
          norm_num [μ]
          have : (0 : ℝ) < (p : ℝ) := by linarith
          have : (0 : ℝ) ≤ 1 / (3 * (p : ℝ)) * (2 / (3 * (p : ℝ))) := by positivity
          field_simp; nlinarith
        calc ((1 : ℝ) - 1 / (p : ℝ)) / ((1 : ℝ) - μ / (p : ℝ))
            ≤ 1 - (1 / 3 : ℝ) / (p : ℝ) := hle1
          _ = (-(1 / 3 : ℝ) / (p : ℝ)) + 1 := by ring
          _ ≤ Real.exp (-(1 / 3 : ℝ) / (p : ℝ)) := Real.add_one_le_exp _
      have hm := (abs_le.mp (sum_one_div_prime_approx (min z W) hmin_ge2)).1
      calc ∏ p ∈ primesLE (min z W), ((1 : ℝ) - 1 / (p : ℝ)) / ((1 : ℝ) - μ / (p : ℝ))
          ≤ ∏ p ∈ primesLE (min z W), Real.exp (-(1 / 3 : ℝ) / (p : ℝ)) :=
            Finset.prod_le_prod (fun p hp => by
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE'.mp hp).1.two_le
              have h1 : 0 < 1 - 1 / (p : ℝ) := by
                have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
                linarith
              have h2 : 0 < 1 - μ / (p : ℝ) := by
                have : μ / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; norm_num [μ]; linarith
                linarith
              exact div_nonneg h1.le h2.le) hterm
        _ = Real.exp (∑ p ∈ primesLE (min z W), (-(1 / 3 : ℝ) / (p : ℝ))) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (-(1 / 3 : ℝ) * ∑ p ∈ primesLE (min z W), (1 : ℝ) / (p : ℝ)) := by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ Real.exp (14 + (-(1 / 3 : ℝ)) * Real.log (Real.log ((min z W : ℕ) : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 14 * (Real.log ((min z W : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) := by
            rw [Real.exp_add, Real.rpow_def_of_pos hlogm_pos,
                show -(1 : ℝ) / 3 = -(1 / 3 : ℝ) by ring,
                mul_comm (Real.log (Real.log ((min z W : ℕ) : ℝ)))]
    have hM := prod_inv_one_sub_prime_le W hW
    calc ∏ p ∈ primesLE W, ∑ k ∈ Finset.range (W + 1), f (p ^ k) / ((p ^ k : ℕ) : ℝ)
        ≤ (Real.exp 46 * Real.log (W : ℝ)) *
            (Real.exp 14 * (Real.log ((min z W : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3)) :=
          h1.trans (mul_le_mul hM h2
            (Finset.prod_nonneg fun p hp => by
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_primesLE'.mp hp).1.two_le
              have h1' : 0 ≤ 1 - 1 / (p : ℝ) := by
                have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
                linarith
              have h2' : 0 ≤ 1 - μ / (p : ℝ) := by
                have : μ / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; norm_num [μ]; linarith
                linarith
              exact div_nonneg h1' h2')
            (by positivity))
      _ = Real.exp 60 * Real.log (W : ℝ) * (Real.log ((min z W : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) := by
          rw [show Real.exp 60 = Real.exp 46 * Real.exp 14 by rw [← Real.exp_add]; norm_num]; ring
      _ ≤ Real.exp 88 * Real.log (W : ℝ) * (Real.log ((min z W : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) := by
          have : Real.exp 60 ≤ Real.exp 88 := Real.exp_le_exp.mpr (by norm_num)
          gcongr
  have hsum_f : ∑ t ∈ Finset.Icc 1 W, f t ≤
      (W : ℝ) * (Real.exp 90 * (Real.log ((min z W : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) + 1 / Real.log (W : ℝ)) := by
    have h6 : 6 * Real.exp 88 ≤ Real.exp 90 := by
      have : (6 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.exp_one_gt_d9
        have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith
      calc 6 * Real.exp 88 ≤ Real.exp 2 * Real.exp 88 := by gcongr
        _ = Real.exp 90 := by rw [← Real.exp_add]; norm_num
    calc ∑ t ∈ Finset.Icc 1 W, f t
        ≤ (6 * (W : ℝ) / Real.log (W : ℝ)) *
            (Real.exp 88 * Real.log (W : ℝ) * (Real.log ((min z W : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3)) +
            (W : ℝ) / Real.log (W : ℝ) := hHT.trans (by gcongr; exact heuler.trans hprod_le)
      _ = (W : ℝ) * (6 * Real.exp 88 * (Real.log ((min z W : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) +
            1 / Real.log (W : ℝ)) := by field_simp [hlogW_pos.ne']
      _ ≤ (W : ℝ) * (Real.exp 90 * (Real.log ((min z W : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) +
            1 / Real.log (W : ℝ)) := by gcongr
  have hmarkov : μ ^ r * (((Finset.Icc 1 W).filter (fun t => (bigOmegaLE z t : ℝ) ≤ r)).card : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 W, f t := by
    calc μ ^ r * (((Finset.Icc 1 W).filter (fun t => (bigOmegaLE z t : ℝ) ≤ r)).card : ℝ)
        = ∑ _t ∈ (Finset.Icc 1 W).filter (fun t => (bigOmegaLE z t : ℝ) ≤ r), μ ^ r := by
          simp [mul_comm]
      _ ≤ ∑ t ∈ (Finset.Icc 1 W).filter (fun t => (bigOmegaLE z t : ℝ) ≤ r), f t :=
          Finset.sum_le_sum fun t ht => by
            dsimp [f]; rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hμ_pos (by norm_num [μ]) (Finset.mem_filter.mp ht).2
      _ ≤ ∑ t ∈ Finset.Icc 1 W, f t :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hf_nn _
  calc (((Finset.Icc 1 W).filter (fun t => (bigOmegaLE z t : ℝ) ≤ r)).card : ℝ)
      = μ ^ (-r) * (μ ^ r * (((Finset.Icc 1 W).filter (fun t => (bigOmegaLE z t : ℝ) ≤ r)).card : ℝ)) := by
        rw [← mul_assoc, ← Real.rpow_add hμ_pos]; simp
    _ ≤ μ ^ (-r) * ((W : ℝ) * (Real.exp 90 * (Real.log ((min z W : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) +
          1 / Real.log (W : ℝ))) :=
        mul_le_mul_of_nonneg_left (hmarkov.trans hsum_f) (Real.rpow_pos_of_pos hμ_pos _).le
    _ = (W : ℝ) * ((2 / 3 : ℝ) ^ (-r)) *
          (Real.exp 90 * (Real.log ((min z W : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) + 1 / Real.log (W : ℝ)) := by
        dsimp [μ]; ring

end OmegaBounds

/-!
## Section 4: Erdős–Wagstaff (1980) Theorem 2 tail bound
-/
section ErdosWagstaff

open Classical

/-- Elementary numerical inequality `exp (7 / 25) ≤ 4 / 3`. -/
lemma exp_seven_div_25_le : Real.exp (7 / 25 : ℝ) ≤ 4 / 3 := by
  have h := Real.exp_bound (x := (7 / 25 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 4, (7 / 25 : ℝ) ^ m / (m.factorial : ℝ) =
      1 + 7 / 25 + (7 / 25) ^ 2 / 2 + (7 / 25) ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have h1 := (abs_le.mp h).2
  norm_num at h1 ⊢
  linarith

/-- Elementary numerical inequality `3 / 2 ≤ exp (11 / 25)`. -/
lemma three_halves_le_exp_eleven_div_25 : (3 / 2 : ℝ) ≤ Real.exp (11 / 25 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := (11 / 25 : ℝ)) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h ⊢
  linarith

/-- Event 1 decay constant: `(4 / 3)^(-4/3) * exp (1 / 3) ≤ exp (-(1 / 25))`. -/
lemma event1_base_le : (4 / 3 : ℝ) ^ (-(4 / 3 : ℝ)) * Real.exp (1 / 3 : ℝ) ≤ Real.exp (-(1 / 25 : ℝ)) := by
  have h1 : Real.exp (7 / 25 : ℝ) ≤ 4 / 3 := exp_seven_div_25_le
  have hlog : (7 / 25 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
    calc (7 / 25 : ℝ) = Real.log (Real.exp (7 / 25 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log (4 / 3 : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 3), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Event 2 & 3 decay constant: `(2 / 3)^(-2/3) * exp (-(1 / 3)) ≤ exp (-(1 / 25))`. -/
lemma event23_base_le : (2 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (-(1 / 3 : ℝ)) ≤ Real.exp (-(1 / 25 : ℝ)) := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (11 / 25 : ℝ) := three_halves_le_exp_eleven_div_25
  have hlog : Real.log (3 / 2 : ℝ) ≤ 11 / 25 := by
    calc Real.log (3 / 2 : ℝ) ≤ Real.log (Real.exp (11 / 25 : ℝ)) := Real.log_le_log (by norm_num) h1
      _ = 11 / 25 := Real.log_exp _
  have hlog' : -Real.log (2 / 3 : ℝ) = Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2 / 3), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Scale sequence `zScale k = ⌊exp (exp k)⌋₊`. -/
noncomputable def zScale (k : ℕ) : ℕ := Nat.floor (Real.exp (Real.exp (k : ℝ)))

lemma exp_ge_sq_bound (k : ℕ) : 1 + (k : ℝ) + (k : ℝ) ^ 2 / 2 ≤ Real.exp (k : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := (k : ℝ)) (Nat.cast_nonneg k) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h ⊢
  linarith

lemma zScale_ge_half_exp {k : ℕ} (hk : 2 ≤ k) :
    Real.exp (Real.exp (k : ℝ)) / 2 ≤ (zScale k : ℝ) := by
  have h1 : 2 ≤ Real.exp (Real.exp (k : ℝ)) := by
    have hek : (2 : ℝ) ≤ Real.exp (k : ℝ) := by
      have := exp_ge_sq_bound k
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have := Real.add_one_le_exp (Real.exp (k : ℝ))
    linarith
  have hlt := Nat.lt_floor_add_one (Real.exp (Real.exp (k : ℝ)))
  change Real.exp (Real.exp (k : ℝ)) < (zScale k : ℝ) + 1 at hlt
  linarith

lemma zScale_le_exp (k : ℕ) : (zScale k : ℝ) ≤ Real.exp (Real.exp (k : ℝ)) :=
  Nat.floor_le (Real.exp_pos _).le

lemma zScale_ge_64 {k : ℕ} (hk : 2 ≤ k) : 64 ≤ zScale k := by
  have h1 := zScale_ge_half_exp hk
  have hek : (5 : ℝ) ≤ Real.exp (k : ℝ) := by
    have := exp_ge_sq_bound k
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have he5 : (128 : ℝ) ≤ Real.exp 5 := by
    have h1' : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (2.7 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by nlinarith
    have hcb : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by nlinarith
    have h4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by nlinarith
    nlinarith
  have h2 : (64 : ℝ) ≤ (zScale k : ℝ) := by
    linarith [Real.exp_le_exp.mpr hek]
  exact_mod_cast h2

lemma log_zScale_le (k : ℕ) (hk : 2 ≤ k) : Real.log (zScale k : ℝ) ≤ Real.exp (k : ℝ) := by
  have hzpos : (0 : ℝ) < (zScale k : ℝ) := Nat.cast_pos.mpr (by have := zScale_ge_64 hk; omega)
  calc Real.log (zScale k : ℝ) ≤ Real.log (Real.exp (Real.exp (k : ℝ))) :=
        Real.log_le_log hzpos (zScale_le_exp k)
    _ = Real.exp (k : ℝ) := Real.log_exp _

lemma log_zScale_ge {k : ℕ} (hk : 2 ≤ k) : Real.exp (k : ℝ) - 1 ≤ Real.log (zScale k : ℝ) := by
  have h1 := zScale_ge_half_exp hk
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith

lemma log_zScale_ge_half_exp {k : ℕ} (hk : 2 ≤ k) :
    Real.exp (k : ℝ) / 2 ≤ Real.log (zScale k : ℝ) := by
  have h1 := log_zScale_ge hk
  have h2 : (2 : ℝ) ≤ Real.exp (k : ℝ) := by
    have := exp_ge_sq_bound k
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  linarith

/-- Geometric series upper bound: `∑ k ∈ Icc K M, exp (-c * k) ≤ exp (-c * K) / (1 - exp (-c))`. -/
lemma sum_exp_neg_le {c : ℝ} (hc : 0 < c) (K M : ℕ) :
    ∑ k ∈ Finset.Icc K M, Real.exp (-c * (k : ℝ)) ≤
      Real.exp (-c * (K : ℝ)) / (1 - Real.exp (-c)) := by
  by_cases hKM : K ≤ M
  · have hq_pos : 0 < Real.exp (-c) := Real.exp_pos _
    have hq_lt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hrew : ∑ k ∈ Finset.Icc K M, Real.exp (-c * (k : ℝ)) =
        Real.exp (-c * (K : ℝ)) * ∑ t ∈ Finset.range (M - K + 1), (Real.exp (-c)) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - K) ?_ ?_ ?_ ?_
      · intro k hk; have ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_Icc.mp hk₁).1
        have h2 := (Finset.mem_Icc.mp hk₂).1
        omega
      · intro t ht; have hlt := Finset.mem_range.mp ht
        exact ⟨K + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have h1 := (Finset.mem_Icc.mp hk).1
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have : ((k - K : ℕ) : ℝ) = (k : ℝ) - (K : ℝ) := Nat.cast_sub h1
        rw [this]; ring
    rw [hrew, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (sum_range_pow_le_inv_one_sub hq_pos.le hq_lt1 (M - K + 1)) (Real.exp_pos _).le
  · rw [Finset.Icc_eq_empty hKM, Finset.sum_empty]
    have hq_lt1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact div_nonneg (Real.exp_pos _).le (by linarith)

/-- Elementary bound `k * exp (-c * k) ≤ (2 / c) * exp (-(c / 2) * k)`. -/
lemma mul_exp_neg_le {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (k : ℝ) * Real.exp (-c * (k : ℝ)) ≤ (2 / c) * Real.exp (-(c / 2) * (k : ℝ)) := by
  have h1 : (c / 2) * (k : ℝ) ≤ Real.exp ((c / 2) * (k : ℝ)) := by
    linarith [Real.add_one_le_exp ((c / 2) * (k : ℝ))]
  have h2 : (k : ℝ) ≤ (2 / c) * Real.exp ((c / 2) * (k : ℝ)) := by
    calc (k : ℝ) = (2 / c) * ((c / 2) * (k : ℝ)) := by field_simp [hc.ne']
      _ ≤ (2 / c) * Real.exp ((c / 2) * (k : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc (k : ℝ) * Real.exp (-c * (k : ℝ))
      ≤ (2 / c) * Real.exp ((c / 2) * (k : ℝ)) * Real.exp (-c * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (2 / c) * Real.exp (-(c / 2) * (k : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Mertens interval reciprocal sum bound: `∑_{q ∈ Ioc z_k z_{k+1}, q.Prime} 1 / (q - 1) ≤ 172`
for `k ≥ 2`. -/
lemma sum_one_div_prime_sub_one_scale_le {k : ℕ} (hk : 2 ≤ k) :
    ∑ q ∈ (Finset.Ioc (zScale k) (zScale (k + 1))).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1) ≤ 172 := by
  have hzk_ge : 2 ≤ zScale k := by have := zScale_ge_64 hk; omega
  have hzk1_ge : 2 ≤ zScale (k + 1) := by have := zScale_ge_64 (by omega : 2 ≤ k + 1); omega
  have hsub : (Finset.Ioc (zScale k) (zScale (k + 1))).filter Nat.Prime =
      primesLE (zScale (k + 1)) \ primesLE (zScale k) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, mem_primesLE']
    exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨hp, h2⟩, fun ⟨_, hle⟩ => by omega⟩,
           fun ⟨⟨hp, h2⟩, hnot⟩ => ⟨⟨by by_contra h; exact hnot ⟨hp, by omega⟩, h2⟩, hp⟩⟩
  have hprimes_sub : primesLE (zScale k) ⊆ primesLE (zScale (k + 1)) := fun q hq =>
    mem_primesLE'.mpr ⟨(mem_primesLE'.mp hq).1,
      (mem_primesLE'.mp hq).2.trans (Nat.floor_mono (Real.exp_le_exp.mpr
        (Real.exp_le_exp.mpr (by exact_mod_cast Nat.le_succ k))))⟩
  have hsum_sdiff : ∑ q ∈ (Finset.Ioc (zScale k) (zScale (k + 1))).filter Nat.Prime, (1 : ℝ) / (q : ℝ) ≤ 86 := by
    rw [hsub]
    have hadd := Finset.sum_sdiff (s₁ := primesLE (zScale k)) (s₂ := primesLE (zScale (k + 1)))
      (f := fun q => (1 : ℝ) / (q : ℝ)) hprimes_sub
    have hm1 := (abs_le.mp (sum_one_div_prime_approx (zScale (k + 1)) hzk1_ge)).2
    have hm2 := (abs_le.mp (sum_one_div_prime_approx (zScale k) hzk_ge)).1
    have hlog_hi : Real.log (Real.log (zScale (k + 1) : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
      have hp : 0 < Real.log (zScale (k + 1) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < zScale (k + 1) by omega))
      calc Real.log (Real.log (zScale (k + 1) : ℝ))
          ≤ Real.log (Real.exp ((k + 1 : ℕ) : ℝ)) := Real.log_le_log hp (log_zScale_le (k + 1) (by omega))
        _ = ((k + 1 : ℕ) : ℝ) := Real.log_exp _
    have hlog_lo : (k : ℝ) - 1 ≤ Real.log (Real.log (zScale k : ℝ)) := by
      have hp : 0 < Real.exp (k : ℝ) / 2 := by positivity
      have h := Real.log_le_log hp (log_zScale_ge_half_exp hk)
      rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      linarith
    push_cast at hlog_hi
    linarith
  calc ∑ q ∈ (Finset.Ioc (zScale k) (zScale (k + 1))).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1)
      ≤ ∑ q ∈ (Finset.Ioc (zScale k) (zScale (k + 1))).filter Nat.Prime, 2 * ((1 : ℝ) / (q : ℝ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqp := (Finset.mem_filter.mp hq).2
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    _ = 2 * ∑ q ∈ (Finset.Ioc (zScale k) (zScale (k + 1))).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * 86 := mul_le_mul_of_nonneg_left hsum_sdiff (by norm_num)
    _ = 172 := by norm_num

set_option maxHeartbeats 1600000 in
/-- **Erdős–Wagstaff (1980) Theorem 2**:
for every `ε > 0`, there exist `T X₀ : ℕ` such that for all `Y ≥ X₀`,
`#{m ∈ Icc 1 Y : ∃ q > T, q.Prime ∧ q - 1 ∣ m} ≤ ε * Y`. -/
lemma erdos_wagstaff_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ T X₀ : ℕ, ∀ Y ≥ X₀,
      (((Finset.Icc 1 Y).filter (fun m => ∃ q : ℕ, T < q ∧ q.Prime ∧ q - 1 ∣ m)).card : ℝ) ≤
        ε * (Y : ℝ) := by
  -- Step 1: Choose `δ ∈ (0, 1/4]` for Regime I (`q > Y^(1 - δ)`)
  let δ : ℝ := min (1 / 4) (ε / 256)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_eps : 256 * δ ≤ ε := by
    have : δ ≤ ε / 256 := min_le_right _ _
    linarith
  -- Step 2: Uniform constants for Events 1, 2, 3 (in scale `k ≥ K`)
  let c : ℝ := 1 / 50
  have hc_pos : 0 < c := by norm_num [c]
  have hc_denom : 0 < 1 - Real.exp (-c) := by
    have : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  let C1 : ℝ := Real.exp 20
  let C2 : ℝ := 336000 * Real.exp 37 * 50
  let C3 : ℝ := 172 * Real.exp 90 * ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * ((8 / δ) ^ ((1 : ℝ) / 3))
  let Ctot : ℝ := C1 + C2 + C3
  have hCtot_pos : 0 < Ctot := by positivity
  -- Choose `K ≥ 6` so that `(Ctot / (1 - exp (-c))) * exp (-c * K) ≤ ε / 4`
  have hexK : ∃ K : ℕ, 6 ≤ K ∧
      Ctot / (1 - Real.exp (-c)) * Real.exp (-c * (K : ℝ)) ≤ ε / 4 := by
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((Real.log (4 * Ctot / (ε * (1 - Real.exp (-c))))) / c)
    refine ⟨max 6 K₀, le_max_left _ _, ?_⟩
    have hK_ge : (Real.log (4 * Ctot / (ε * (1 - Real.exp (-c))))) / c ≤ ((max 6 K₀ : ℕ) : ℝ) := by
      have : (K₀ : ℝ) ≤ ((max 6 K₀ : ℕ) : ℝ) := by exact_mod_cast le_max_right 6 K₀
      linarith
    have harg : -c * ((max 6 K₀ : ℕ) : ℝ) ≤ -Real.log (4 * Ctot / (ε * (1 - Real.exp (-c)))) := by
      have : Real.log (4 * Ctot / (ε * (1 - Real.exp (-c)))) ≤ c * ((max 6 K₀ : ℕ) : ℝ) := by
        rwa [div_le_iff₀' hc_pos] at hK_ge
      linarith
    have hexp_le : Real.exp (-c * ((max 6 K₀ : ℕ) : ℝ)) ≤ ε * (1 - Real.exp (-c)) / (4 * Ctot) := by
      calc Real.exp (-c * ((max 6 K₀ : ℕ) : ℝ))
          ≤ Real.exp (-Real.log (4 * Ctot / (ε * (1 - Real.exp (-c))))) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log (4 * Ctot / (ε * (1 - Real.exp (-c))))))⁻¹ := Real.exp_neg _
        _ = (4 * Ctot / (ε * (1 - Real.exp (-c))))⁻¹ := by
            rw [Real.exp_log (by positivity)]
        _ = ε * (1 - Real.exp (-c)) / (4 * Ctot) := by field_simp [hε.ne', hc_denom.ne', hCtot_pos.ne']
    calc Ctot / (1 - Real.exp (-c)) * Real.exp (-c * ((max 6 K₀ : ℕ) : ℝ))
        ≤ Ctot / (1 - Real.exp (-c)) * (ε * (1 - Real.exp (-c)) / (4 * Ctot)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ε / 4 := by field_simp [hc_denom.ne', hCtot_pos.ne']
  obtain ⟨K, hK6, hK_bound⟩ := hexK
  let T : ℕ := zScale K
  -- Step 3: Choose `X₀` large enough for Regime I and Event 3's `1 / log W` error term
  let C3err : ℝ := 172 * ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * (4 / δ)
  have hC3err_pos : 0 < C3err := by positivity
  obtain ⟨L0, hL0⟩ := exists_nat_gt (max (16 * Real.exp 1 * C3err / ε) (4 / δ))
  let X₀ : ℕ := max (Nat.ceil (Real.exp (((L0 + 2 : ℕ) : ℝ) ^ 3))) (Nat.ceil (Real.exp (4 / δ)))
  refine ⟨T, X₀, fun Y hY => ?_⟩
  have hY_ge_exp_L : Real.exp (((L0 + 2 : ℕ) : ℝ) ^ 3) ≤ (Y : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hY)
  have hY_ge_exp_d : Real.exp (4 / δ) ≤ (Y : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hY)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hY_ge_exp_L
  have hY_ge1 : 1 ≤ Y := by
    have : (1 : ℝ) ≤ (Y : ℝ) := (Real.one_le_exp (by positivity)).trans hY_ge_exp_L
    exact_mod_cast this
  have hlogY_ge_L3 : ((L0 + 2 : ℕ) : ℝ) ^ 3 ≤ Real.log (Y : ℝ) := by
    calc ((L0 + 2 : ℕ) : ℝ) ^ 3 = Real.log (Real.exp (((L0 + 2 : ℕ) : ℝ) ^ 3)) := (Real.log_exp _).symm
      _ ≤ Real.log (Y : ℝ) := Real.log_le_log (Real.exp_pos _) hY_ge_exp_L
  have hlogY_ge_d : 4 / δ ≤ Real.log (Y : ℝ) := by
    calc 4 / δ = Real.log (Real.exp (4 / δ)) := (Real.log_exp _).symm
      _ ≤ Real.log (Y : ℝ) := Real.log_le_log (Real.exp_pos _) hY_ge_exp_d
  have hlogY_ge16 : (16 : ℝ) ≤ Real.log (Y : ℝ) := by
    have : (16 : ℝ) ≤ 4 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    linarith
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hY_d_ge4 : (4 : ℝ) ≤ (Y : ℝ) ^ δ := by
    have : δ * Real.log (Y : ℝ) ≥ 4 := by
      calc δ * Real.log (Y : ℝ) ≥ δ * (4 / δ) := mul_le_mul_of_nonneg_left hlogY_ge_d hδ_pos.le
        _ = 4 := by field_simp [hδ_pos.ne']
    calc (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
      _ ≤ Real.exp (δ * Real.log (Y : ℝ)) := Real.exp_le_exp.mpr this
      _ = (Y : ℝ) ^ δ := by rw [Real.rpow_def_of_pos hY_pos, mul_comm]
  have hY_1d_ge4 : (4 : ℝ) ≤ (Y : ℝ) ^ (1 - δ) := by
    calc (4 : ℝ) ≤ (Y : ℝ) ^ δ := hY_d_ge4
      _ ≤ (Y : ℝ) ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hY_ge1) (by linarith)
  -- Split target set into Regime I (`q > Y^(1-δ)`) and Regime II (`T < q ≤ Y^(1-δ)`)
  let Ycut : ℕ := Nat.floor ((Y : ℝ) ^ (1 - δ))
  let badAll := (Finset.Icc 1 Y).filter (fun m => ∃ q : ℕ, T < q ∧ q.Prime ∧ q - 1 ∣ m)
  let badI := (Finset.Icc 1 Y).filter (fun m => ∃ q : ℕ, Ycut < q ∧ q.Prime ∧ q - 1 ∣ m)
  let badII := (Finset.Icc 1 Y).filter (fun m => ∃ q : ℕ, T < q ∧ q ≤ Ycut ∧ q.Prime ∧ q - 1 ∣ m)
  have hsplit_I_II : (badAll.card : ℝ) ≤ (badI.card : ℝ) + (badII.card : ℝ) := by
    have hsub : badAll ⊆ badI ∪ badII := by
      intro m hm
      have ⟨hmI, q, hqT, hqp, hqm⟩ := Finset.mem_filter.mp hm
      by_cases hqY : q ≤ Ycut
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmI, q, hqT, hqY, hqp, hqm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, q, by omega, hqp, hqm⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- === REGIME I: `badI.card ≤ (ε / 4) * Y` ===
  have hbadI : (badI.card : ℝ) ≤ (ε / 4) * (Y : ℝ) := by
    let Tmax : ℕ := Nat.floor (2 * (Y : ℝ) ^ δ)
    have hYcut_ge : (Y : ℝ) ^ (1 - δ) / 2 ≤ (Ycut : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((Y : ℝ) ^ (1 - δ))
      change (Y : ℝ) ^ (1 - δ) < (Ycut : ℝ) + 1 at hlt
      linarith
    have hsub_I : badI ⊆ (Finset.Icc 1 Tmax).biUnion (fun t =>
        ((Finset.Icc 1 (Y / t + 1)).filter Nat.Prime).image (fun q => t * (q - 1))) := by
      intro m hm
      have ⟨hmI, q, hqY, hqp, hqm⟩ := Finset.mem_filter.mp hm
      obtain ⟨t, hmt⟩ := hqm
      have ⟨hm1, hmY⟩ := Finset.mem_Icc.mp hmI
      have ht1 : 1 ≤ t := by
        rcases t with _ | _
        · simp at hmt; omega
        · omega
      have hq_ge : (Y : ℝ) ^ (1 - δ) / 2 ≤ ((q - 1 : ℕ) : ℝ) := by
        have : Ycut ≤ q - 1 := by omega
        exact hYcut_ge.trans (by exact_mod_cast this)
      have ht_le : t ≤ Tmax := by
        refine Nat.le_floor ?_
        have hmulR : ((q - 1 : ℕ) : ℝ) * (t : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (hmt ▸ hmY)
        have hprod : (Y : ℝ) ^ (1 - δ) * (Y : ℝ) ^ δ = (Y : ℝ) := by
          rw [← Real.rpow_add hY_pos]; norm_num
        have hpos_qm : 0 < (Y : ℝ) ^ (1 - δ) / 2 := by positivity
        nlinarith
      have hq_le : q ≤ Y / t + 1 := by
        have : q - 1 ≤ Y / t := (Nat.le_div_iff_mul_le ht1).mpr (by linarith [hmt, hmY])
        omega
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le⟩,
        Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_le, hq_le⟩, hqp⟩,
          by rw [mul_comm, ← hmt]⟩⟩
    have hcard_I : (badI.card : ℝ) ≤ ∑ t ∈ Finset.Icc 1 Tmax, (Nat.primeCounting (Y / t + 1) : ℝ) := by
      have h1 : badI.card ≤ ∑ t ∈ Finset.Icc 1 Tmax,
          (((Finset.Icc 1 (Y / t + 1)).filter Nat.Prime).image (fun q => t * (q - 1))).card :=
        (Finset.card_le_card hsub_I).trans Finset.card_biUnion_le
      calc (badI.card : ℝ)
          ≤ ∑ t ∈ Finset.Icc 1 Tmax,
              ((((Finset.Icc 1 (Y / t + 1)).filter Nat.Prime).image (fun q => t * (q - 1))).card : ℝ) := by
            exact_mod_cast h1
        _ ≤ ∑ t ∈ Finset.Icc 1 Tmax, (((Finset.Icc 1 (Y / t + 1)).filter Nat.Prime).card : ℝ) :=
            Finset.sum_le_sum fun t _ => by exact_mod_cast Finset.card_image_le
        _ = ∑ t ∈ Finset.Icc 1 Tmax, (Nat.primeCounting (Y / t + 1) : ℝ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            congr 1
            have : (Finset.Icc 1 (Y / t + 1)).filter Nat.Prime = (Y / t + 1).primesLE := by
              rw [← primesLE_eq_chebyshev]; rfl
            rw [this]
            rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
            congr 1
    have hterm_I : ∀ t ∈ Finset.Icc 1 Tmax,
        (Nat.primeCounting (Y / t + 1) : ℝ) ≤ 32 * (Y : ℝ) / ((t : ℝ) * Real.log (Y : ℝ)) := by
      intro t ht
      have ⟨ht1, htM⟩ := Finset.mem_Icc.mp ht
      have htR : (t : ℝ) ≤ 2 * (Y : ℝ) ^ δ :=
        (Nat.cast_le.mpr htM).trans (Nat.floor_le (by positivity))
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
      have hYt_ge : (Y : ℝ) ^ (1 - δ) / 2 ≤ (Y : ℝ) / (t : ℝ) := by
        have hprod : (Y : ℝ) ^ (1 - δ) * (Y : ℝ) ^ δ = (Y : ℝ) := by
          rw [← Real.rpow_add hY_pos]; norm_num
        rw [div_le_div_iff₀ (by norm_num) ht_pos]; nlinarith
      have hYt_ge2 : 2 ≤ Y / t + 1 := by
        have : (2 : ℝ) ≤ (Y : ℝ) / (t : ℝ) := by linarith
        have hfl : (Y : ℝ) / (t : ℝ) - 1 ≤ ((Y / t : ℕ) : ℝ) := by
          have := Nat.lt_div_mul_add ht1 (a := Y)
          have : (Y : ℝ) < ((Y / t : ℕ) : ℝ) * (t : ℝ) + (t : ℝ) := by exact_mod_cast this
          rw [sub_le_iff_le_add, div_le_iff₀ ht_pos]; linarith
        have : (1 : ℝ) ≤ ((Y / t : ℕ) : ℝ) := by linarith
        have : 1 ≤ Y / t := by exact_mod_cast this
        omega
      have hpi := primeCounting_le_eight_mul_div_log (Y / t + 1) hYt_ge2
      have hnum_le : ((Y / t + 1 : ℕ) : ℝ) ≤ 2 * (Y : ℝ) / (t : ℝ) := by
        have h1 : ((Y / t : ℕ) : ℝ) ≤ (Y : ℝ) / (t : ℝ) := Nat.cast_div_le
        have h2 : (1 : ℝ) ≤ (Y : ℝ) / (t : ℝ) := by linarith
        have heq : 2 * (Y : ℝ) / (t : ℝ) = (Y : ℝ) / (t : ℝ) + (Y : ℝ) / (t : ℝ) := by ring
        push_cast; linarith
      have hlog_ge : Real.log (Y : ℝ) / 2 ≤ Real.log ((Y / t + 1 : ℕ) : ℝ) := by
        have h1 : (Y : ℝ) ^ (1 - δ) / 2 ≤ ((Y / t + 1 : ℕ) : ℝ) := by
          have hfl : (Y : ℝ) / (t : ℝ) ≤ ((Y / t : ℕ) : ℝ) + 1 := by
            have := Nat.lt_div_mul_add ht1 (a := Y)
            have : (Y : ℝ) < ((Y / t : ℕ) : ℝ) * (t : ℝ) + (t : ℝ) := by exact_mod_cast this
            rw [div_le_iff₀ ht_pos]; linarith
          push_cast; linarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_div (Real.rpow_pos_of_pos hY_pos _).ne' (by norm_num), Real.log_rpow hY_pos] at h2
        have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        nlinarith
      have hprod_pos : 0 < (Y : ℝ) ^ (1 - δ) * (Y : ℝ) ^ δ := by positivity
      calc (Nat.primeCounting (Y / t + 1) : ℝ)
          ≤ 8 * ((Y / t + 1 : ℕ) : ℝ) / Real.log ((Y / t + 1 : ℕ) : ℝ) := hpi
        _ ≤ 8 * (2 * (Y : ℝ) / (t : ℝ)) / (Real.log (Y : ℝ) / 2) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hlog_ge
        _ = 32 * (Y : ℝ) / ((t : ℝ) * Real.log (Y : ℝ)) := by
            field_simp [ht_pos.ne', hlogY_pos.ne']; ring
    have hharm_T : ∑ t ∈ Finset.Icc 1 Tmax, (1 : ℝ) / (t : ℝ) ≤ 2 * δ * Real.log (Y : ℝ) := by
      have h1 : ∑ t ∈ Finset.Icc 1 Tmax, (1 : ℝ) / (t : ℝ) = (harmonic Tmax : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; exact Finset.sum_congr rfl fun _ _ => one_div _
      have h2 := harmonic_le_one_add_log Tmax
      have hTpos : 1 ≤ Tmax := Nat.le_floor (by push_cast; linarith)
      have hlogT : Real.log (Tmax : ℝ) ≤ 1 + δ * Real.log (Y : ℝ) := by
        calc Real.log (Tmax : ℝ)
            ≤ Real.log (2 * (Y : ℝ) ^ δ) :=
              Real.log_le_log (Nat.cast_pos.mpr hTpos) (Nat.floor_le (by positivity))
          _ = Real.log 2 + δ * Real.log (Y : ℝ) := by
              rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hY_pos _).ne', Real.log_rpow hY_pos]
          _ ≤ 1 + δ * Real.log (Y : ℝ) := by
              linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have hδlog : 2 ≤ δ * Real.log (Y : ℝ) := by
        calc (2 : ℝ) ≤ 4 := by norm_num
          _ = δ * (4 / δ) := by field_simp [hδ_pos.ne']
          _ ≤ δ * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hlogY_ge_d hδ_pos.le
      rw [h1]; linarith
    calc (badI.card : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 Tmax, 32 * (Y : ℝ) / ((t : ℝ) * Real.log (Y : ℝ)) :=
          hcard_I.trans (Finset.sum_le_sum hterm_I)
      _ = (32 * (Y : ℝ) / Real.log (Y : ℝ)) * ∑ t ∈ Finset.Icc 1 Tmax, (1 : ℝ) / (t : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (32 * (Y : ℝ) / Real.log (Y : ℝ)) * (2 * δ * Real.log (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left hharm_T (by positivity)
      _ = 64 * δ * (Y : ℝ) := by field_simp [hlogY_pos.ne']; ring
      _ ≤ (ε / 4) * (Y : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hY_pos.le
  -- === REGIME II: split across scales `k ∈ [K, Kmax]` ===
  let Kmax : ℕ := Nat.floor (Real.log (Real.log (Y : ℝ))) + 1
  have hlogY_lt_exp_Kmax : Real.log (Y : ℝ) < Real.exp (Kmax : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log (Real.log (Y : ℝ)))
    have h1 : Real.log (Real.log (Y : ℝ)) < (Kmax : ℝ) := by dsimp [Kmax]; push_cast; linarith
    calc Real.log (Y : ℝ) = Real.exp (Real.log (Real.log (Y : ℝ))) := (Real.exp_log hlogY_pos).symm
      _ < Real.exp (Kmax : ℝ) := Real.exp_lt_exp.mpr h1
  have hYcut_le_zKmax : Ycut ≤ zScale (Kmax + 1) := by
    have h1 : (Ycut : ℝ) ≤ (Y : ℝ) ^ (1 - δ) := Nat.floor_le (by positivity)
    have h2 : (Y : ℝ) ^ (1 - δ) ≤ (Y : ℝ) :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast hY_ge1) (by linarith)
    have h3 : (Y : ℝ) ≤ Real.exp (Real.exp ((Kmax + 1 : ℕ) : ℝ)) / 2 := by
      have hlog_ge : Real.log (Y : ℝ) ≤ Real.exp ((Kmax + 1 : ℕ) : ℝ) - 1 := by
        have hstep : Real.exp (Kmax : ℝ) + 1 ≤ Real.exp ((Kmax + 1 : ℕ) : ℝ) := by
          have hadd : Real.exp ((Kmax + 1 : ℕ) : ℝ) = Real.exp (Kmax : ℝ) * Real.exp 1 := by
            rw [Nat.cast_add, Nat.cast_one, Real.exp_add]
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hk : (1 : ℝ) ≤ Real.exp (Kmax : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
          have hm : Real.exp (Kmax : ℝ) * 2 ≤ Real.exp (Kmax : ℝ) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
          rw [hadd]; linarith
        have hlt_exp : Real.log (Y : ℝ) < Real.exp (Kmax : ℝ) := hlogY_lt_exp_Kmax
        linarith
      calc (Y : ℝ) = Real.exp (Real.log (Y : ℝ)) := (Real.exp_log hY_pos).symm
        _ ≤ Real.exp (Real.exp ((Kmax + 1 : ℕ) : ℝ) - 1) := Real.exp_le_exp.mpr hlog_ge
        _ = Real.exp (Real.exp ((Kmax + 1 : ℕ) : ℝ)) / Real.exp 1 := by rw [Real.exp_sub]
        _ ≤ Real.exp (Real.exp ((Kmax + 1 : ℕ) : ℝ)) / 2 :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith [Real.exp_one_gt_d9])
    have h4 := zScale_ge_half_exp (k := Kmax + 1) (by omega)
    exact_mod_cast h1.trans (h2.trans (h3.trans h4))
  -- Cover `badII` by scales `k ∈ Icc K Kmax`
  by_cases hKK : Kmax + 1 < K
  · have hbadII_empty : badII = ∅ := by
      ext m; simp only [Finset.notMem_empty, iff_false]
      intro hm
      have ⟨_, q, hqT, hqY, _, _⟩ := Finset.mem_filter.mp hm
      have hzk_mono : zScale (Kmax + 1) ≤ zScale K :=
        Nat.floor_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by exact_mod_cast hKK.le)))
      have : Ycut ≤ T := hYcut_le_zKmax.trans hzk_mono
      omega
    have hbadII0 : (badII.card : ℝ) = 0 := by simp [hbadII_empty]
    linarith [hsplit_I_II, hbadI, hbadII0, mul_pos hε hY_pos]
  have hKK_le : K ≤ Kmax + 1 := not_lt.mp hKK
  have hbadII_cover : badII ⊆ (Finset.Icc K Kmax).biUnion (fun k =>
      (Finset.Icc 1 Y).filter (fun m =>
        ∃ q ∈ Finset.Ioc (zScale k) (min (zScale (k + 1)) Ycut), q.Prime ∧ q - 1 ∣ m)) := by
    intro m hm
    have ⟨hmI, q, hqT, hqY, hqp, hqm⟩ := Finset.mem_filter.mp hm
    let S := (Finset.Icc K (Kmax + 1)).filter (fun j => q ≤ zScale j)
    have hSne : S.Nonempty := ⟨Kmax + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hKK_le, le_rfl⟩, hqY.trans hYcut_le_zKmax⟩⟩
    let j := S.min' hSne
    have hjS := Finset.min'_mem S hSne
    have ⟨hjI, hqj⟩ := Finset.mem_filter.mp hjS
    have hj_gt : K < j := by
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hjI).1 with hEq | hlt
      · have hqj' : q ≤ zScale K := by rw [hEq]; exact hqj
        exact absurd hqj' (not_le.mpr hqT)
      · exact hlt
    have hj_prev : zScale (j - 1) < q := by
      by_contra hle; push Not at hle
      have hmem : j - 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hjI).2; omega⟩, hle⟩
      have := Finset.min'_le S (j - 1) hmem
      omega
    refine Finset.mem_biUnion.mpr ⟨j - 1, Finset.mem_Icc.mpr
      ⟨by omega, by have := (Finset.mem_Icc.mp hjI).2; omega⟩,
      Finset.mem_filter.mpr ⟨hmI, q, Finset.mem_Ioc.mpr ⟨hj_prev,
        le_min (by rwa [Nat.sub_add_cancel (by omega)]) hqY⟩, hqp, hqm⟩⟩
  -- For each scale `k ∈ Icc K Kmax`, bound the scale count by `E1 + E2 + E3_main + E3_err`
  have hscale : ∀ k ∈ Finset.Icc K Kmax,
      (((Finset.Icc 1 Y).filter (fun m =>
          ∃ q ∈ Finset.Ioc (zScale k) (min (zScale (k + 1)) Ycut), q.Prime ∧ q - 1 ∣ m)).card : ℝ) ≤
      (Y : ℝ) * (Ctot * Real.exp (-c * (k : ℝ)) +
        C3err * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) := by
    intro k hk
    have hkK : K ≤ k := (Finset.mem_Icc.mp hk).1
    have hk6 : 6 ≤ k := hK6.trans hkK
    have hk2 : 2 ≤ k := by omega
    have hzk1_ge2 : 2 ≤ zScale (k + 1) := by have := zScale_ge_64 (by omega : 2 ≤ k + 1); omega
    let E1 := (Finset.Icc 1 Y).filter (fun m =>
      (4 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) < (bigOmegaLE (zScale (k + 1)) m : ℝ))
    let E2 := (Finset.Icc 1 Y).filter (fun m =>
      ∃ q ∈ Finset.Ioc (zScale k) (min (zScale (k + 1)) Ycut),
        q.Prime ∧ q - 1 ∣ m ∧ (bigOmega (q - 1) : ℝ) < (2 / 3 : ℝ) * (k : ℝ))
    let E3 := (Finset.Icc 1 Y).filter (fun m =>
      (bigOmegaLE (zScale (k + 1)) m : ℝ) ≤ (4 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) ∧
      ∃ q ∈ Finset.Ioc (zScale k) (min (zScale (k + 1)) Ycut),
        q.Prime ∧ q - 1 ∣ m ∧ (2 / 3 : ℝ) * (k : ℝ) ≤ (bigOmega (q - 1) : ℝ))
    have hsub_k : (Finset.Icc 1 Y).filter (fun m =>
        ∃ q ∈ Finset.Ioc (zScale k) (min (zScale (k + 1)) Ycut), q.Prime ∧ q - 1 ∣ m) ⊆
        E1 ∪ E2 ∪ E3 := by
      intro m hm
      have ⟨hmI, q, hqI, hqp, hqm⟩ := Finset.mem_filter.mp hm
      by_cases h1 : (4 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ) < (bigOmegaLE (zScale (k + 1)) m : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, h1⟩))
      · by_cases h2 : (bigOmega (q - 1) : ℝ) < (2 / 3 : ℝ) * (k : ℝ)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hmI, q, hqI, hqp, hqm, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hmI, not_lt.mp h1, q, hqI, hqp, hqm, not_lt.mp h2⟩)
    -- Bound E1
    have hE1 : (E1.card : ℝ) ≤ (Y : ℝ) * (C1 * Real.exp (-c * (k : ℝ))) := by
      have h1 := card_bigOmegaLE_gt_le hY_ge1 hzk1_ge2 ((4 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ))
      have hlog_le := log_zScale_le (k + 1) (by omega)
      have hpow : ((4 / 3 : ℝ) ^ (-((4 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ)))) *
          (Real.log (zScale (k + 1) : ℝ)) ^ ((1 : ℝ) / 3) ≤
          Real.exp (-(1 / 25 : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        calc ((4 / 3 : ℝ) ^ (-((4 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ)))) *
              (Real.log (zScale (k + 1) : ℝ)) ^ ((1 : ℝ) / 3)
            ≤ ((4 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) ^ (k + 1) *
              (Real.exp ((k + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) := by
              have hbase : (4 / 3 : ℝ) ^ (-((4 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ))) =
                  ((4 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) ^ (k + 1) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
              rw [hbase]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (show 1 ≤ zScale (k + 1) by omega)))
                  hlog_le (by norm_num)) (by positivity)
          _ = ((4 / 3 : ℝ) ^ (-(4 / 3 : ℝ)) * Real.exp (1 / 3 : ℝ)) ^ (k + 1) := by
              rw [← Real.exp_mul,
                  show Real.exp (((k + 1 : ℕ) : ℝ) * (1 / 3 : ℝ)) = (Real.exp (1 / 3 : ℝ)) ^ (k + 1) by
                    rw [← Real.exp_nat_mul],
                  ← mul_pow]
          _ ≤ (Real.exp (-(1 / 25 : ℝ))) ^ (k + 1) :=
              pow_le_pow_left₀ (by positivity) event1_base_le (k + 1)
          _ = Real.exp (-(1 / 25 : ℝ) * ((k + 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hexp_cmp : Real.exp (-(1 / 25 : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ Real.exp (-c * (k : ℝ)) :=
        Real.exp_le_exp.mpr (by dsimp [c]; push_cast; linarith)
      calc (E1.card : ℝ)
          ≤ (Y : ℝ) * Real.exp 20 *
              ((4 / 3 : ℝ) ^ (-((4 / 3 : ℝ) * ((k + 1 : ℕ) : ℝ))) *
                (Real.log (zScale (k + 1) : ℝ)) ^ ((1 : ℝ) / 3)) := by
            have := h1; rw [mul_assoc] at this; exact this
        _ ≤ (Y : ℝ) * C1 * Real.exp (-c * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (hpow.trans hexp_cmp) (mul_nonneg hY_pos.le (Real.exp_pos 20).le)
        _ = (Y : ℝ) * (C1 * Real.exp (-c * (k : ℝ))) := by ring
    -- Bound E2
    have hE2 : (E2.card : ℝ) ≤ (Y : ℝ) * (C2 * Real.exp (-c * (k : ℝ))) := by
      have hnum_le : (1 : ℝ) ≤ (2 / 3 : ℝ) * (k : ℝ) := by
        have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
        linarith
      let rK : ℕ := Nat.floor ((2 / 3 : ℝ) * (k : ℝ))
      have hrK_pos : 1 ≤ rK := Nat.le_floor (by exact_mod_cast hnum_le)
      have hrK_le : (rK : ℝ) ≤ (2 / 3 : ℝ) * (k : ℝ) := Nat.floor_le (by positivity)
      let B : ℝ := Real.exp (Real.exp (k : ℝ) / (2 * (rK : ℝ)))
      let L : ℕ := Nat.ceil B
      have hlogL_ge : Real.exp (k : ℝ) / (2 * (k : ℝ)) ≤ Real.log (L : ℝ) := by
        have h1 : Real.exp (k : ℝ) / (2 * (rK : ℝ)) ≤ Real.log (L : ℝ) := by
          calc Real.exp (k : ℝ) / (2 * (rK : ℝ)) = Real.log B := (Real.log_exp _).symm
            _ ≤ Real.log (L : ℝ) := Real.log_le_log (Real.exp_pos _) (Nat.le_ceil B)
        have h2 : Real.exp (k : ℝ) / (2 * (k : ℝ)) ≤ Real.exp (k : ℝ) / (2 * (rK : ℝ)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
        exact h2.trans h1
      have hL_ge64 : 64 ≤ L := by
        have h1 : (5 : ℝ) ≤ Real.exp (k : ℝ) / (2 * (k : ℝ)) := by
          rw [le_div_iff₀ (by exact_mod_cast (show 0 < 2 * k by omega))]
          have hdeg4 := Real.sum_le_exp_of_nonneg (x := (k : ℝ)) (Nat.cast_nonneg k) 4
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hdeg4
          norm_num at hdeg4
          have hkR : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
          have hk2 : 6 * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          have hk3 : 6 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
          have hpoly : 10 * (k : ℝ) ≤ 1 + (k : ℝ) + (k : ℝ) ^ 2 / 2 + (k : ℝ) ^ 3 / 6 := by linarith
          linarith
        have h2 : (64 : ℝ) ≤ B := by
          have he5 : (64 : ℝ) ≤ Real.exp 5 := by
            have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h5]
            have h2' : (2.7 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by nlinarith
            have h3' : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by nlinarith
            have h4' : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by nlinarith
            nlinarith
          have hmono : Real.exp 5 ≤ B := Real.exp_le_exp.mpr
            (h1.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)))
          exact he5.trans hmono
        exact_mod_cast h2.trans (Nat.le_ceil B)
      let Aset := (Finset.Icc 1 (zScale (k + 1))).filter
        (fun a => Even a ∧ 2 ≤ a ∧ (bigOmega a : ℝ) < (2 / 3 : ℝ) * (k : ℝ))
      have hsub_E2 : E2 ⊆ Aset.biUnion (fun a =>
          ((Finset.Icc L (zScale (k + 1))).filter (fun b => b.Prime ∧ (a * b + 1).Prime)).biUnion
            (fun b => ((Finset.Icc 1 (Y / (a * b))).image (fun t => a * b * t)))) := by
        intro m hm
        have ⟨hmI, q, hqI, hqp, hqm, hqom⟩ := Finset.mem_filter.mp hm
        have hqgt := (Finset.mem_Ioc.mp hqI).1
        have hqle := (Finset.mem_Ioc.mp hqI).2.trans (Nat.min_le_left _ _)
        have hqm1_ge : 1 ≤ q - 1 := by have := zScale_ge_64 hk2; omega
        have hBr : B ^ rK < ((q - 1 : ℕ) : ℝ) := by
          have h1 : B ^ rK = Real.exp (Real.exp (k : ℝ) / 2) := by
            dsimp [B]; rw [← Real.exp_nat_mul]; congr 1
            have hr0 : (rK : ℝ) ≠ 0 := by positivity
            field_simp [hr0]
          have h2 : Real.exp (Real.exp (k : ℝ) / 2) < Real.exp (Real.exp (k : ℝ) - 1) :=
            Real.exp_lt_exp.mpr (by
              have := exp_ge_sq_bound k
              have hkR : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
              nlinarith)
          have h3 : Real.exp (Real.exp (k : ℝ) - 1) ≤ (zScale k : ℝ) := by
            calc Real.exp (Real.exp (k : ℝ) - 1) = Real.exp (Real.exp (k : ℝ)) / Real.exp 1 := Real.exp_sub _ _
              _ ≤ Real.exp (Real.exp (k : ℝ)) / 2 :=
                  div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) (by linarith [Real.exp_one_gt_d9])
              _ ≤ (zScale k : ℝ) := zScale_ge_half_exp hk2
          have h4 : (zScale k : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show zScale k ≤ q - 1 by omega)
          linarith
        have hqom_le : bigOmega (q - 1) ≤ rK := Nat.le_floor hqom.le
        have hB1 : 1 ≤ B := Real.one_le_exp (by positivity)
        obtain ⟨b, hbpf, hbB⟩ := bigOmega_le_implies_large_prime hqm1_ge hB1 hqom_le hBr
        have ⟨hbp, hbdvd, _⟩ := Nat.mem_primeFactors.mp hbpf
        have hbL : L ≤ b := Nat.ceil_le.mpr hbB.le
        have hb_le : b ≤ zScale (k + 1) := (Nat.le_of_dvd hqm1_ge hbdvd).trans (by omega)
        let a := (q - 1) / b
        have hab : a * b = q - 1 := by rw [mul_comm]; exact Nat.mul_div_cancel' hbdvd
        have ha1 : 1 ≤ a := by
          rcases eq_or_ne a 0 with h0 | hnz
          · rw [h0, zero_mul] at hab; omega
          · exact Nat.pos_of_ne_zero hnz
        have hq_odd : Odd q := hqp.odd_of_ne_two (by have := zScale_ge_64 hk2; omega)
        have hqm1_even : Even (q - 1) := by
          obtain ⟨u, hu⟩ := hq_odd; exact ⟨u, by omega⟩
        have hb_odd : Odd b := hbp.odd_of_ne_two (by have : 64 ≤ b := hL_ge64.trans hbL; omega)
        have ha_even : Even a := by
          by_contra hnot
          have ha_odd : Odd a := Nat.not_even_iff_odd.mp hnot
          have : Odd (q - 1) := hab ▸ ha_odd.mul hb_odd
          exact Nat.not_even_iff_odd.mpr this hqm1_even
        have ha_ge2 : 2 ≤ a := by obtain ⟨u, hu⟩ := ha_even; omega
        have ha_le : a ≤ zScale (k + 1) := (Nat.div_le_self _ _).trans (by omega)
        have ha_om : (bigOmega a : ℝ) < (2 / 3 : ℝ) * (k : ℝ) := by
          have : bigOmega a + 1 = bigOmega (q - 1) := by
            have := bigOmega_mul (show a ≠ 0 by omega) hbp.ne_zero
            rw [hab, show b = b ^ 1 by simp, bigOmega_prime_pow hbp le_rfl] at this
            omega
          have : (bigOmega a : ℝ) < (bigOmega (q - 1) : ℝ) := by exact_mod_cast (by omega : bigOmega a < bigOmega (q - 1))
          linarith
        have hq_eq : a * b + 1 = q := by omega
        obtain ⟨t, hmt⟩ := hqm
        have ⟨hm1, hmY⟩ := Finset.mem_Icc.mp hmI
        have ht1 : 1 ≤ t := by
          rcases eq_or_ne t 0 with h0 | hnz
          · rw [h0, mul_zero] at hmt; omega
          · exact Nat.pos_of_ne_zero hnz
        have ht_le : t ≤ Y / (a * b) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [hab, mul_comm, ← hmt]; exact hmY)
        refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, ha_le⟩, ha_even, ha_ge2, ha_om⟩,
          Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hbL, hb_le⟩, hbp, hq_eq ▸ hqp⟩,
            Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, by rw [hab, ← hmt]⟩⟩⟩
      have hcard_E2 : (E2.card : ℝ) ≤
          (Y : ℝ) * ∑ a ∈ Aset, (1 : ℝ) / (a : ℝ) *
            ∑ b ∈ (Finset.Icc L (zScale (k + 1))).filter (fun b => b.Prime ∧ (a * b + 1).Prime),
              (1 : ℝ) / (b : ℝ) := by
        have h1 : E2.card ≤ ∑ a ∈ Aset,
            ∑ b ∈ (Finset.Icc L (zScale (k + 1))).filter (fun b => b.Prime ∧ (a * b + 1).Prime),
              ((Finset.Icc 1 (Y / (a * b))).image (fun t => a * b * t)).card :=
          (Finset.card_le_card hsub_E2).trans (Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
        calc (E2.card : ℝ)
            ≤ ∑ a ∈ Aset, ∑ b ∈ (Finset.Icc L (zScale (k + 1))).filter (fun b => b.Prime ∧ (a * b + 1).Prime),
                ((Y / (a * b) : ℕ) : ℝ) := by
              refine (Nat.cast_le.mpr h1).trans ?_; push_cast
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
              have : ((Finset.Icc 1 (Y / (a * b))).image (fun t => a * b * t)).card ≤ Y / (a * b) :=
                Finset.card_image_le.trans (by simp)
              exact_mod_cast this
          _ ≤ ∑ a ∈ Aset, ∑ b ∈ (Finset.Icc L (zScale (k + 1))).filter (fun b => b.Prime ∧ (a * b + 1).Prime),
                (Y : ℝ) / ((a : ℝ) * (b : ℝ)) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
                have := Nat.cast_div_le (α := ℝ) (m := Y) (n := a * b)
                push_cast at this; exact this
          _ = _ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have hsel_sum : ∑ a ∈ Aset, (1 : ℝ) / (a : ℝ) *
          ∑ b ∈ (Finset.Icc L (zScale (k + 1))).filter (fun b => b.Prime ∧ (a * b + 1).Prime),
            (1 : ℝ) / (b : ℝ) ≤
          (336000 * (k : ℝ) * Real.exp (-(k : ℝ))) *
            ∑ a ∈ (Finset.Icc 1 (zScale (k + 1))).filter (fun a => (bigOmega a : ℝ) < (2 / 3 : ℝ) * (k : ℝ)),
              (1 : ℝ) / (Nat.totient a : ℝ) := by
        calc _ ≤ ∑ a ∈ Aset, (1 : ℝ) / (a : ℝ) *
                (168000 * ((a : ℝ) / (Nat.totient a : ℝ)) / Real.log (L : ℝ)) := by
              refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (by positivity)
              have ⟨_, hae, ha2, _⟩ := Finset.mem_filter.mp ha
              exact selberg_dyadic_sum_bound hae ha2 hL_ge64
          _ ≤ ∑ a ∈ Aset, (336000 * (k : ℝ) * Real.exp (-(k : ℝ))) * ((1 : ℝ) / (Nat.totient a : ℝ)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha2 := (Finset.mem_filter.mp ha).2.2.1
              have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
              have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) :=
                Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
              have hdiv : 168000 / Real.log (L : ℝ) ≤ 336000 * (k : ℝ) * Real.exp (-(k : ℝ)) := by
                have hpos : 0 < Real.exp (k : ℝ) / (2 * (k : ℝ)) := by positivity
                calc 168000 / Real.log (L : ℝ)
                    ≤ 168000 / (Real.exp (k : ℝ) / (2 * (k : ℝ))) :=
                      div_le_div_of_nonneg_left (by norm_num) hpos hlogL_ge
                  _ = 336000 * (k : ℝ) * Real.exp (-(k : ℝ)) := by
                      rw [Real.exp_neg]; field_simp [(Real.exp_pos (k : ℝ)).ne']; ring
              calc (1 : ℝ) / (a : ℝ) * (168000 * ((a : ℝ) / (Nat.totient a : ℝ)) / Real.log (L : ℝ))
                  = (168000 / Real.log (L : ℝ)) * ((1 : ℝ) / (Nat.totient a : ℝ)) := by
                    field_simp [ha_pos.ne', hphi_pos.ne']
                _ ≤ (336000 * (k : ℝ) * Real.exp (-(k : ℝ))) * ((1 : ℝ) / (Nat.totient a : ℝ)) :=
                    mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ = (336000 * (k : ℝ) * Real.exp (-(k : ℝ))) * ∑ a ∈ Aset, (1 : ℝ) / (Nat.totient a : ℝ) := by
              rw [Finset.mul_sum]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
              intro a ha; have ⟨haI, _, _, hom⟩ := Finset.mem_filter.mp ha
              exact Finset.mem_filter.mpr ⟨haI, hom⟩
      have hrankin2 := sum_inv_totient_bigOmega_lt_le hzk1_ge2 ((2 / 3 : ℝ) * (k : ℝ))
      have hlog_le := log_zScale_le (k + 1) (by omega)
      have hdecay2 : Real.exp (-(k : ℝ)) * ((2 / 3 : ℝ) ^ (-((2 / 3 : ℝ) * (k : ℝ)))) *
          (Real.log (zScale (k + 1) : ℝ)) ^ ((2 : ℝ) / 3) ≤
          Real.exp 1 * Real.exp (-(1 / 25 : ℝ) * (k : ℝ)) := by
        have hlog_pow : (Real.log (zScale (k + 1) : ℝ)) ^ ((2 : ℝ) / 3) ≤
            Real.exp 1 * (Real.exp (-(1 / 3 : ℝ)) * Real.exp (1 : ℝ)) ^ k := by
          calc (Real.log (zScale (k + 1) : ℝ)) ^ ((2 : ℝ) / 3)
              ≤ (Real.exp ((k + 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) :=
                Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (show 1 ≤ zScale (k + 1) by omega)))
                  hlog_le (by norm_num)
            _ = Real.exp ((2 / 3 : ℝ) * (k : ℝ) + 2 / 3) := by
                rw [← Real.exp_mul]; congr 1; push_cast; ring
            _ ≤ Real.exp 1 * Real.exp ((2 / 3 : ℝ) * (k : ℝ)) := by
                rw [Real.exp_add]; rw [mul_comm (Real.exp ((2 / 3 : ℝ) * (k : ℝ)))]
                exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) (Real.exp_pos _).le
            _ = Real.exp 1 * (Real.exp (-(1 / 3 : ℝ)) * Real.exp 1) ^ k := by
                congr 1; rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
        calc Real.exp (-(k : ℝ)) * ((2 / 3 : ℝ) ^ (-((2 / 3 : ℝ) * (k : ℝ)))) *
              (Real.log (zScale (k + 1) : ℝ)) ^ ((2 : ℝ) / 3)
            ≤ Real.exp (-(k : ℝ)) * (((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k) *
              (Real.exp 1 * (Real.exp (-(1 / 3 : ℝ)) * Real.exp 1) ^ k) := by
              have hb : (2 / 3 : ℝ) ^ (-((2 / 3 : ℝ) * (k : ℝ))) = ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
              rw [hb]
              exact mul_le_mul_of_nonneg_left hlog_pow (by positivity)
          _ = Real.exp 1 * ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (-(1 / 3 : ℝ))) ^ k := by
              have hcancel : Real.exp (-(k : ℝ)) * (Real.exp 1) ^ k = 1 := by
                rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
              calc _ = Real.exp 1 * (Real.exp (-(k : ℝ)) * (Real.exp 1) ^ k) *
                      ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (-(1 / 3 : ℝ))) ^ k := by
                    rw [mul_pow, mul_pow]; ring
                _ = _ := by rw [hcancel, mul_one]
          _ ≤ Real.exp 1 * (Real.exp (-(1 / 25 : ℝ))) ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) event23_base_le k) (Real.exp_pos _).le
          _ = Real.exp 1 * Real.exp (-(1 / 25 : ℝ) * (k : ℝ)) := by
              rw [← Real.exp_nat_mul]; ring_nf
      have hk_absorb : (k : ℝ) * Real.exp (-(1 / 25 : ℝ) * (k : ℝ)) ≤ 50 * Real.exp (-c * (k : ℝ)) := by
        have := mul_exp_neg_le (c := (1 / 25 : ℝ)) (by norm_num) k
        convert this using 2 <;> norm_num [c]
      calc (E2.card : ℝ)
          ≤ (Y : ℝ) * ((336000 * (k : ℝ) * Real.exp (-(k : ℝ))) *
              (Real.exp 36 * ((2 / 3 : ℝ) ^ (-((2 / 3 : ℝ) * (k : ℝ)))) *
                (Real.log (zScale (k + 1) : ℝ)) ^ ((2 : ℝ) / 3))) :=
            hcard_E2.trans (mul_le_mul_of_nonneg_left (hsel_sum.trans (mul_le_mul_of_nonneg_left hrankin2 (by positivity))) hY_pos.le)
        _ = (Y : ℝ) * (336000 * Real.exp 36 * (k : ℝ) *
              (Real.exp (-(k : ℝ)) * ((2 / 3 : ℝ) ^ (-((2 / 3 : ℝ) * (k : ℝ)))) *
                (Real.log (zScale (k + 1) : ℝ)) ^ ((2 : ℝ) / 3))) := by ring
        _ ≤ (Y : ℝ) * (336000 * Real.exp 36 * (k : ℝ) *
              (Real.exp 1 * Real.exp (-(1 / 25 : ℝ) * (k : ℝ)))) := by gcongr
        _ = (Y : ℝ) * (336000 * Real.exp 37 * ((k : ℝ) * Real.exp (-(1 / 25 : ℝ) * (k : ℝ)))) := by
            rw [show Real.exp 37 = Real.exp 36 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; ring
        _ ≤ (Y : ℝ) * (336000 * Real.exp 37 * (50 * Real.exp (-c * (k : ℝ)))) := by gcongr
        _ = (Y : ℝ) * (C2 * Real.exp (-c * (k : ℝ))) := by dsimp [C2]; ring
    -- Bound E3
    have hE3 : (E3.card : ℝ) ≤
        (Y : ℝ) * (C3 * Real.exp (-c * (k : ℝ)) +
          C3err * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) := by
      let Qk := (Finset.Ioc (zScale k) (min (zScale (k + 1)) Ycut)).filter Nat.Prime
      let r3 : ℝ := (2 / 3 : ℝ) * (k : ℝ) + 4 / 3
      have hsub_E3 : E3 ⊆ Qk.biUnion (fun q =>
          ((Finset.Icc 1 (Y / (q - 1))).filter
            (fun t => (bigOmegaLE (zScale (k + 1)) t : ℝ) ≤ r3)).image (fun t => (q - 1) * t)) := by
        intro m hm
        have ⟨hmI, hm_om, q, hqI, hqp, hqm, hq_om⟩ := Finset.mem_filter.mp hm
        obtain ⟨t, hmt⟩ := hqm
        have ⟨hm1, hmY⟩ := Finset.mem_Icc.mp hmI
        have hqgt := (Finset.mem_Ioc.mp hqI).1
        have hqm1_pos : 1 ≤ q - 1 := by have := zScale_ge_64 hk2; omega
        have ht1 : 1 ≤ t := by
          rcases eq_or_ne t 0 with h0 | hnz
          · rw [h0, mul_zero] at hmt; omega
          · exact Nat.pos_of_ne_zero hnz
        have ht_le : t ≤ Y / (q - 1) := (Nat.le_div_iff_mul_le hqm1_pos).mpr (by linarith [hmt, hmY])
        have hq_le_z1 : q - 1 ≤ zScale (k + 1) := by
          have := (Finset.mem_Ioc.mp hqI).2.trans (Nat.min_le_left _ _); omega
        have hom_add : bigOmegaLE (zScale (k + 1)) m = bigOmega (q - 1) + bigOmegaLE (zScale (k + 1)) t := by
          rw [hmt, bigOmegaLE_mul (by omega) (by omega), bigOmegaLE_eq_bigOmega_of_le hq_le_z1]
        have ht_om : (bigOmegaLE (zScale (k + 1)) t : ℝ) ≤ r3 := by
          have : (bigOmegaLE (zScale (k + 1)) m : ℝ) =
              (bigOmega (q - 1) : ℝ) + (bigOmegaLE (zScale (k + 1)) t : ℝ) := by exact_mod_cast hom_add
          dsimp [r3]; push_cast at hm_om; linarith
        refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqI, hqp⟩,
          Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, ht_om⟩, hmt.symm⟩⟩
      have hterm_E3 : ∀ q ∈ Qk,
          (((Finset.Icc 1 (Y / (q - 1))).filter
            (fun t => (bigOmegaLE (zScale (k + 1)) t : ℝ) ≤ r3)).card : ℝ) ≤
          ((Y : ℝ) / ((q : ℝ) - 1)) *
            (Real.exp 90 * ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * ((8 / δ) ^ ((1 : ℝ) / 3)) * Real.exp (-c * (k : ℝ)) +
             ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * (4 / δ) * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) := by
        intro q hq
        have ⟨hqI, hqp⟩ := Finset.mem_filter.mp hq
        have hqgt := (Finset.mem_Ioc.mp hqI).1
        have hq_le_Ycut : q ≤ Ycut := (Finset.mem_Ioc.mp hqI).2.trans (Nat.min_le_right _ _)
        have hqm1_pos : 1 ≤ q - 1 := by have := zScale_ge_64 hk2; omega
        have hqm1_le_Ycut : ((q - 1 : ℕ) : ℝ) ≤ (Y : ℝ) ^ (1 - δ) :=
          (by exact_mod_cast (show q - 1 ≤ Ycut by omega) : ((q - 1 : ℕ) : ℝ) ≤ (Ycut : ℝ)).trans
            (Nat.floor_le (by positivity))
        have hW_ge_half : (Y : ℝ) ^ δ / 2 ≤ ((Y / (q - 1) : ℕ) : ℝ) := by
          have h1 : (Y : ℝ) ^ δ ≤ (Y : ℝ) / ((q - 1 : ℕ) : ℝ) := by
            have hprod : (Y : ℝ) ^ (1 - δ) * (Y : ℝ) ^ δ = (Y : ℝ) := by
              rw [← Real.rpow_add hY_pos]; norm_num
            rw [le_div_iff₀ (Nat.cast_pos.mpr hqm1_pos)]; nlinarith
          have h2 : (Y : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 ≤ ((Y / (q - 1) : ℕ) : ℝ) := by
            have := Nat.lt_div_mul_add hqm1_pos (a := Y)
            have : (Y : ℝ) < ((Y / (q - 1) : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) + ((q - 1 : ℕ) : ℝ) := by exact_mod_cast this
            rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hqm1_pos)]; linarith
          linarith
        have hW_ge2 : 2 ≤ Y / (q - 1) := by
          have : (2 : ℝ) ≤ ((Y / (q - 1) : ℕ) : ℝ) := by linarith
          exact_mod_cast this
        have hlogW_ge : δ * Real.log (Y : ℝ) / 4 ≤ Real.log ((Y / (q - 1) : ℕ) : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hW_ge_half
          rw [Real.log_div (Real.rpow_pos_of_pos hY_pos _).ne' (by norm_num), Real.log_rpow hY_pos] at h1
          have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
          have hδlog : 4 ≤ δ * Real.log (Y : ℝ) := by
            calc (4 : ℝ) = δ * (4 / δ) := by field_simp [hδ_pos.ne']
              _ ≤ δ * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hlogY_ge_d hδ_pos.le
          linarith
        have hmin_log_ge : (δ / 8) * Real.exp (k : ℝ) ≤
            Real.log ((min (zScale (k + 1)) (Y / (q - 1)) : ℕ) : ℝ) := by
          by_cases hcmp : zScale (k + 1) ≤ Y / (q - 1)
          · rw [Nat.min_eq_left hcmp]
            have h1 := log_zScale_ge_half_exp (k := k + 1) (by omega)
            have h2 : Real.exp (k : ℝ) ≤ Real.exp ((k + 1 : ℕ) : ℝ) :=
              Real.exp_le_exp.mpr (by push_cast; linarith)
            calc (δ / 8) * Real.exp (k : ℝ)
                ≤ (1 / 2) * Real.exp (k : ℝ) :=
                  mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
              _ ≤ Real.exp ((k + 1 : ℕ) : ℝ) / 2 := by linarith
              _ ≤ Real.log (zScale (k + 1) : ℝ) := h1
          · rw [Nat.min_eq_right (le_of_not_ge hcmp)]
            have hzk_le_logY : Real.exp (k : ℝ) / 2 ≤ Real.log (Y : ℝ) := by
              have h1 := log_zScale_ge_half_exp hk2
              have h2 : (zScale k : ℝ) ≤ (Y : ℝ) := by
                have : zScale k ≤ Y := by
                  have h1' : ((q - 1 : ℕ) : ℝ) ≤ (Y : ℝ) := hqm1_le_Ycut.trans
                    (Real.rpow_le_self_of_one_le (by exact_mod_cast hY_ge1) (by linarith))
                  have : q - 1 ≤ Y := by exact_mod_cast h1'
                  omega
                exact_mod_cast this
              exact h1.trans (Real.log_le_log (Nat.cast_pos.mpr (by have := zScale_ge_64 hk2; omega)) h2)
            calc (δ / 8) * Real.exp (k : ℝ)
                = (δ / 4) * (Real.exp (k : ℝ) / 2) := by ring
              _ ≤ (δ / 4) * Real.log (Y : ℝ) :=
                  mul_le_mul_of_nonneg_left hzk_le_logY (by positivity)
              _ = δ * Real.log (Y : ℝ) / 4 := by ring
              _ ≤ Real.log ((Y / (q - 1) : ℕ) : ℝ) := hlogW_ge
        have hHT := card_bigOmegaLE_le_le hW_ge2 hzk1_ge2 r3
        have hW_le : ((Y / (q - 1) : ℕ) : ℝ) ≤ (Y : ℝ) / ((q : ℝ) - 1) := by
          have := Nat.cast_div_le (α := ℝ) (m := Y) (n := q - 1)
          rwa [Nat.cast_sub hqp.one_le, Nat.cast_one] at this
        have hpow_r3 : (2 / 3 : ℝ) ^ (-r3) =
            (2 / 3 : ℝ) ^ (-(4 / 3 : ℝ)) * ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k := by
          dsimp [r3]
          rw [neg_add, Real.rpow_add (by norm_num), mul_comm]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        have hterm1 : ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k *
            (Real.log ((min (zScale (k + 1)) (Y / (q - 1)) : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) ≤
            ((8 / δ) ^ ((1 : ℝ) / 3)) * Real.exp (-c * (k : ℝ)) := by
          have hlog_inv : (Real.log ((min (zScale (k + 1)) (Y / (q - 1)) : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) ≤
              ((8 / δ) ^ ((1 : ℝ) / 3)) * (Real.exp (-(1 / 3 : ℝ))) ^ k := by
            have hbase_pos : 0 < (δ / 8) * Real.exp (k : ℝ) := by positivity
            have h1 := Real.rpow_le_rpow_of_nonpos hbase_pos hmin_log_ge (by norm_num : -(1 : ℝ) / 3 ≤ 0)
            calc (Real.log ((min (zScale (k + 1)) (Y / (q - 1)) : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3)
                ≤ ((δ / 8) * Real.exp (k : ℝ)) ^ (-(1 : ℝ) / 3) := h1
              _ = (δ / 8) ^ (-(1 : ℝ) / 3) * (Real.exp (k : ℝ)) ^ (-(1 : ℝ) / 3) :=
                  Real.mul_rpow (div_nonneg hδ_pos.le (by norm_num)) (Real.exp_pos _).le
              _ = ((8 / δ) ^ ((1 : ℝ) / 3)) * (Real.exp (-(1 / 3 : ℝ))) ^ k := by
                  congr 1
                  · rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring,
                        Real.rpow_neg (div_nonneg hδ_pos.le (by norm_num)),
                        ← Real.inv_rpow (div_nonneg hδ_pos.le (by norm_num)), inv_div]
                  · rw [← Real.exp_mul, ← Real.exp_nat_mul]; congr 1; ring
          calc ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k *
                (Real.log ((min (zScale (k + 1)) (Y / (q - 1)) : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3)
              ≤ ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k *
                (((8 / δ) ^ ((1 : ℝ) / 3)) * (Real.exp (-(1 / 3 : ℝ))) ^ k) :=
                mul_le_mul_of_nonneg_left hlog_inv (by positivity)
            _ = ((8 / δ) ^ ((1 : ℝ) / 3)) *
                ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.exp (-(1 / 3 : ℝ))) ^ k := by
                rw [mul_pow]; ring
            _ ≤ ((8 / δ) ^ ((1 : ℝ) / 3)) * (Real.exp (-(1 / 25 : ℝ))) ^ k :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) event23_base_le k) (by positivity)
            _ = ((8 / δ) ^ ((1 : ℝ) / 3)) * Real.exp (-(1 / 25 : ℝ) * (k : ℝ)) := by
                rw [← Real.exp_nat_mul]; ring_nf
            _ ≤ ((8 / δ) ^ ((1 : ℝ) / 3)) * Real.exp (-c * (k : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [c]; linarith)) (by positivity)
        have hterm2 : ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k / Real.log ((Y / (q - 1) : ℕ) : ℝ) ≤
            (4 / δ) * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ) := by
          have h1 : (2 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ Real.exp (1 / 3 : ℝ) := by
            have := event23_base_le
            have h2 := mul_le_mul_of_nonneg_right this (Real.exp_pos (1 / 3 : ℝ)).le
            rw [mul_assoc, ← Real.exp_add, show -(1 / 3 : ℝ) + 1 / 3 = 0 by ring, Real.exp_zero, mul_one] at h2
            rw [← Real.exp_add] at h2
            exact h2.trans (Real.exp_le_exp.mpr (by norm_num))
          have h2 : ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k ≤ Real.exp ((1 / 3 : ℝ) * (k : ℝ)) := by
            calc ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k
                ≤ (Real.exp (1 / 3 : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
              _ = Real.exp ((1 / 3 : ℝ) * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
          calc ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k / Real.log ((Y / (q - 1) : ℕ) : ℝ)
              ≤ Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / (δ * Real.log (Y : ℝ) / 4) :=
                div_le_div₀ (by positivity) h2 (by positivity) hlogW_ge
            _ = (4 / δ) * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ) := by
                field_simp [hδ_pos.ne', hlogY_pos.ne']
        calc (((Finset.Icc 1 (Y / (q - 1))).filter
                (fun t => (bigOmegaLE (zScale (k + 1)) t : ℝ) ≤ r3)).card : ℝ)
            ≤ ((Y / (q - 1) : ℕ) : ℝ) * ((2 / 3 : ℝ) ^ (-r3)) *
                (Real.exp 90 * (Real.log ((min (zScale (k + 1)) (Y / (q - 1)) : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) +
                 1 / Real.log ((Y / (q - 1) : ℕ) : ℝ)) := hHT
          _ ≤ ((Y : ℝ) / ((q : ℝ) - 1)) * ((2 / 3 : ℝ) ^ (-r3)) *
                (Real.exp 90 * (Real.log ((min (zScale (k + 1)) (Y / (q - 1)) : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) +
                 1 / Real.log ((Y / (q - 1) : ℕ) : ℝ)) := by
              have hlog_min_nn : (0 : ℝ) ≤
                  (Real.log ((min (zScale (k + 1)) (Y / (q - 1)) : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3) :=
                Real.rpow_nonneg (Real.log_nonneg (by
                  have h1 : 1 ≤ min (zScale (k + 1)) (Y / (q - 1)) := by omega
                  exact_mod_cast h1)) _
              have hlogW_pos : (0 : ℝ) < Real.log ((Y / (q - 1) : ℕ) : ℝ) :=
                Real.log_pos (by exact_mod_cast hW_ge2 : (1 : ℝ) < ((Y / (q - 1) : ℕ) : ℝ))
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hW_le (by positivity))
                (by positivity)
          _ = ((Y : ℝ) / ((q : ℝ) - 1)) *
                (Real.exp 90 * ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) *
                  (((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k *
                    (Real.log ((min (zScale (k + 1)) (Y / (q - 1)) : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3)) +
                 ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) *
                  (((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k / Real.log ((Y / (q - 1) : ℕ) : ℝ))) := by
              rw [hpow_r3]; ring
          _ ≤ ((Y : ℝ) / ((q : ℝ) - 1)) *
                (Real.exp 90 * ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * ((8 / δ) ^ ((1 : ℝ) / 3)) * Real.exp (-c * (k : ℝ)) +
                 ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * (4 / δ) * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) := by
              have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
                have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
                linarith
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (div_nonneg hY_pos.le hq1_pos.le)
              · calc Real.exp 90 * ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) *
                      (((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k *
                        (Real.log ((min (zScale (k + 1)) (Y / (q - 1)) : ℕ) : ℝ)) ^ (-(1 : ℝ) / 3))
                    ≤ Real.exp 90 * ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) *
                      (((8 / δ) ^ ((1 : ℝ) / 3)) * Real.exp (-c * (k : ℝ))) :=
                      mul_le_mul_of_nonneg_left hterm1 (by positivity)
                  _ = _ := by ring
              · calc ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) *
                      (((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k / Real.log ((Y / (q - 1) : ℕ) : ℝ))
                    ≤ ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) *
                      ((4 / δ) * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) :=
                      mul_le_mul_of_nonneg_left hterm2 (by positivity)
                  _ = _ := by ring
      have hQ_sum : ∑ q ∈ Qk, (1 : ℝ) / ((q : ℝ) - 1) ≤ 172 := by
        calc ∑ q ∈ Qk, (1 : ℝ) / ((q : ℝ) - 1)
            ≤ ∑ q ∈ (Finset.Ioc (zScale k) (zScale (k + 1))).filter Nat.Prime, (1 : ℝ) / ((q : ℝ) - 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => by
                have ⟨hqI, hqp⟩ := Finset.mem_filter.mp hq
                exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
                  ⟨(Finset.mem_Ioc.mp hqI).1, (Finset.mem_Ioc.mp hqI).2.trans (Nat.min_le_left _ _)⟩, hqp⟩)
                fun q hq _ => by
                  have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
                  exact div_nonneg one_pos.le (by linarith)
          _ ≤ 172 := sum_one_div_prime_sub_one_scale_le hk2
      have hcard_E3 : (E3.card : ℝ) ≤
          ∑ q ∈ Qk, (((Finset.Icc 1 (Y / (q - 1))).filter
            (fun t => (bigOmegaLE (zScale (k + 1)) t : ℝ) ≤ r3)).card : ℝ) := by
        have h1 : E3.card ≤ ∑ q ∈ Qk,
            (((Finset.Icc 1 (Y / (q - 1))).filter
              (fun t => (bigOmegaLE (zScale (k + 1)) t : ℝ) ≤ r3)).image (fun t => (q - 1) * t)).card :=
          (Finset.card_le_card hsub_E3).trans Finset.card_biUnion_le
        exact (Nat.cast_le.mpr h1).trans (by
          push_cast; exact Finset.sum_le_sum fun _ _ => by exact_mod_cast Finset.card_image_le)
      calc (E3.card : ℝ)
          ≤ (∑ q ∈ Qk, (1 : ℝ) / ((q : ℝ) - 1)) * (Y : ℝ) *
              (Real.exp 90 * ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * ((8 / δ) ^ ((1 : ℝ) / 3)) * Real.exp (-c * (k : ℝ)) +
               ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * (4 / δ) * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) := by
            calc (E3.card : ℝ)
                ≤ ∑ q ∈ Qk, ((Y : ℝ) / ((q : ℝ) - 1)) *
                    (Real.exp 90 * ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * ((8 / δ) ^ ((1 : ℝ) / 3)) * Real.exp (-c * (k : ℝ)) +
                     ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * (4 / δ) * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) :=
                  hcard_E3.trans (Finset.sum_le_sum hterm_E3)
              _ = _ := by
                  rw [← Finset.sum_mul]; congr 1
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 172 * (Y : ℝ) *
              (Real.exp 90 * ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * ((8 / δ) ^ ((1 : ℝ) / 3)) * Real.exp (-c * (k : ℝ)) +
               ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * (4 / δ) * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) := by
            gcongr
        _ ≤ (Y : ℝ) * (C3 * Real.exp (-c * (k : ℝ)) +
              C3err * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) := by
            have hA : 172 * (Y : ℝ) * (Real.exp 90 * ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) *
                ((8 / δ) ^ ((1 : ℝ) / 3)) * Real.exp (-c * (k : ℝ))) =
                (Y : ℝ) * (C3 * Real.exp (-c * (k : ℝ))) := by dsimp [C3]; ring
            have hB : 172 * (Y : ℝ) * (((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * (4 / δ) *
                Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) ≤
                (Y : ℝ) * (C3err * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) :=
              le_of_eq (by dsimp [C3err]; ring)
            calc 172 * (Y : ℝ) * (Real.exp 90 * ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) *
                    ((8 / δ) ^ ((1 : ℝ) / 3)) * Real.exp (-c * (k : ℝ)) +
                    ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * (4 / δ) *
                    Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ))
                = 172 * (Y : ℝ) * (Real.exp 90 * ((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) *
                    ((8 / δ) ^ ((1 : ℝ) / 3)) * Real.exp (-c * (k : ℝ))) +
                  172 * (Y : ℝ) * (((2 / 3 : ℝ) ^ (-(4 / 3 : ℝ))) * (4 / δ) *
                    Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) := by ring
              _ ≤ (Y : ℝ) * (C3 * Real.exp (-c * (k : ℝ))) +
                  (Y : ℝ) * (C3err * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) := by
                  rw [hA]; exact add_le_add le_rfl hB
              _ = (Y : ℝ) * (C3 * Real.exp (-c * (k : ℝ)) +
                  C3err * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) := by ring
    have hc123 : (((Finset.Icc 1 Y).filter (fun m =>
        ∃ q ∈ Finset.Ioc (zScale k) (min (zScale (k + 1)) Ycut), q.Prime ∧ q - 1 ∣ m)).card : ℝ) ≤
        (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_k).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    calc (((Finset.Icc 1 Y).filter (fun m =>
          ∃ q ∈ Finset.Ioc (zScale k) (min (zScale (k + 1)) Ycut), q.Prime ∧ q - 1 ∣ m)).card : ℝ)
        ≤ (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) := hc123
      _ ≤ (Y : ℝ) * (C1 * Real.exp (-c * (k : ℝ))) +
          (Y : ℝ) * (C2 * Real.exp (-c * (k : ℝ))) +
          (Y : ℝ) * (C3 * Real.exp (-c * (k : ℝ)) +
            C3err * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) :=
          add_le_add (add_le_add hE1 hE2) hE3
      _ = (Y : ℝ) * (Ctot * Real.exp (-c * (k : ℝ)) +
            C3err * Real.exp ((1 / 3 : ℝ) * (k : ℝ)) / Real.log (Y : ℝ)) := by
          dsimp [Ctot]; ring
  -- Sum over `k ∈ Icc K Kmax`
  have hsum_err : C3err / Real.log (Y : ℝ) *
      ∑ k ∈ Finset.Icc K Kmax, Real.exp ((1 / 3 : ℝ) * (k : ℝ)) ≤ ε / 4 := by
    have hKmax_le : Real.exp ((1 / 3 : ℝ) * (Kmax : ℝ)) ≤ Real.exp 1 * (Real.log (Y : ℝ)) ^ ((1 : ℝ) / 3) := by
      have h1 : (Kmax : ℝ) ≤ Real.log (Real.log (Y : ℝ)) + 1 := by
        dsimp [Kmax]; push_cast
        linarith [Nat.floor_le (Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (Y : ℝ)))]
      calc Real.exp ((1 / 3 : ℝ) * (Kmax : ℝ))
          ≤ Real.exp (1 / 3 + (1 / 3 : ℝ) * Real.log (Real.log (Y : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (1 / 3) * (Real.log (Y : ℝ)) ^ ((1 : ℝ) / 3) := by
            rw [Real.exp_add, Real.rpow_def_of_pos hlogY_pos, mul_comm (Real.log (Real.log (Y : ℝ)))]
        _ ≤ Real.exp 1 * (Real.log (Y : ℝ)) ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) (Real.rpow_nonneg hlogY_pos.le _)
    have hgeom_up : ∑ k ∈ Finset.Icc K Kmax, Real.exp ((1 / 3 : ℝ) * (k : ℝ)) ≤
        4 * Real.exp ((1 / 3 : ℝ) * (Kmax : ℝ)) := by
      have hq : Real.exp (-(1 / 3 : ℝ)) ≤ 3 / 4 := by
        have h1 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3 : ℝ) := by
          linarith [Real.add_one_le_exp (1 / 3 : ℝ)]
        rw [Real.exp_neg]
        exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
      have hrew : ∑ k ∈ Finset.Icc K Kmax, Real.exp ((1 / 3 : ℝ) * (k : ℝ)) ≤
          Real.exp ((1 / 3 : ℝ) * (Kmax : ℝ)) *
            ∑ t ∈ Finset.range (Kmax + 1), (Real.exp (-(1 / 3 : ℝ))) ^ t := by
        calc ∑ k ∈ Finset.Icc K Kmax, Real.exp ((1 / 3 : ℝ) * (k : ℝ))
            = ∑ k ∈ Finset.Icc K Kmax,
                Real.exp ((1 / 3 : ℝ) * (Kmax : ℝ)) * (Real.exp (-(1 / 3 : ℝ))) ^ (Kmax - k) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hle := (Finset.mem_Icc.mp hk).2
              rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
              rw [Nat.cast_sub hle]; ring
          _ = Real.exp ((1 / 3 : ℝ) * (Kmax : ℝ)) *
                ∑ k ∈ Finset.Icc K Kmax, (Real.exp (-(1 / 3 : ℝ))) ^ (Kmax - k) := by
              rw [Finset.mul_sum]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              calc ∑ k ∈ Finset.Icc K Kmax, (Real.exp (-(1 / 3 : ℝ))) ^ (Kmax - k)
                  = ∑ t ∈ (Finset.Icc K Kmax).image (fun k => Kmax - k),
                      (Real.exp (-(1 / 3 : ℝ))) ^ t := by
                    symm; refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq => by
                      have := (Finset.mem_Icc.mp hk₁).2; have := (Finset.mem_Icc.mp hk₂).2; omega
                _ ≤ ∑ t ∈ Finset.range (Kmax + 1), (Real.exp (-(1 / 3 : ℝ))) ^ t := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
                    intro t ht; rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩
                    exact Finset.mem_range.mpr (by omega)
      have hg := sum_range_pow_le_inv_one_sub (x := Real.exp (-(1 / 3 : ℝ))) (by positivity)
        (by linarith) (Kmax + 1)
      have hinv : (1 - Real.exp (-(1 / 3 : ℝ)))⁻¹ ≤ 4 := by
        have hpos : 0 < 1 - Real.exp (-(1 / 3 : ℝ)) := by linarith
        exact (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)
      calc _ ≤ Real.exp ((1 / 3 : ℝ) * (Kmax : ℝ)) * (1 - Real.exp (-(1 / 3 : ℝ)))⁻¹ :=
            hrew.trans (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le)
        _ ≤ Real.exp ((1 / 3 : ℝ) * (Kmax : ℝ)) * 4 :=
            mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
        _ = 4 * Real.exp ((1 / 3 : ℝ) * (Kmax : ℝ)) := by ring
    have hlogY_pow : ((L0 + 2 : ℕ) : ℝ) ≤ (Real.log (Y : ℝ)) ^ ((2 : ℝ) / 3) := by
      have h1 : (((L0 + 2 : ℕ) : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤ (Real.log (Y : ℝ)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hlogY_ge_L3 (by norm_num)
      have h2 : (((L0 + 2 : ℕ) : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = ((L0 + 2 : ℕ) : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [h2] at h1
      have h3 : (1 : ℝ) ≤ ((L0 + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ L0 + 2 by omega)
      nlinarith
    have hsplit_log : (Real.log (Y : ℝ)) ^ ((1 : ℝ) / 3) / Real.log (Y : ℝ) =
        ((Real.log (Y : ℝ)) ^ ((2 : ℝ) / 3))⁻¹ := by
      have hprod : (Real.log (Y : ℝ)) ^ ((1 : ℝ) / 3) * (Real.log (Y : ℝ)) ^ ((2 : ℝ) / 3) =
          Real.log (Y : ℝ) := by
        rw [← Real.rpow_add hlogY_pos]; norm_num
      have hne1 : (Real.log (Y : ℝ)) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hlogY_pos _).ne'
      field_simp [hlogY_pos.ne', hne1]; linarith [hprod]
    calc C3err / Real.log (Y : ℝ) * ∑ k ∈ Finset.Icc K Kmax, Real.exp ((1 / 3 : ℝ) * (k : ℝ))
        ≤ C3err / Real.log (Y : ℝ) * (4 * (Real.exp 1 * (Real.log (Y : ℝ)) ^ ((1 : ℝ) / 3))) := by
          gcongr; exact hgeom_up.trans (mul_le_mul_of_nonneg_left hKmax_le (by norm_num))
      _ = 4 * Real.exp 1 * C3err * ((Real.log (Y : ℝ)) ^ ((1 : ℝ) / 3) / Real.log (Y : ℝ)) := by ring
      _ = 4 * Real.exp 1 * C3err / (Real.log (Y : ℝ)) ^ ((2 : ℝ) / 3) := by rw [hsplit_log]; ring
      _ ≤ 4 * Real.exp 1 * C3err / ((L0 + 2 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogY_pow
      _ ≤ ε / 4 := by
          have hL0' : 16 * Real.exp 1 * C3err / ε ≤ ((L0 + 2 : ℕ) : ℝ) := by
            have := (le_max_left _ _).trans hL0.le
            have : (L0 : ℝ) ≤ ((L0 + 2 : ℕ) : ℝ) := by exact_mod_cast (show L0 ≤ L0 + 2 by omega)
            linarith
          rw [div_le_iff₀ (by positivity)] at hL0' ⊢
          nlinarith
  have hbadII : (badII.card : ℝ) ≤ (ε / 2) * (Y : ℝ) := by
    have h1 : (badII.card : ℝ) ≤ ∑ k ∈ Finset.Icc K Kmax,
        (((Finset.Icc 1 Y).filter (fun m =>
          ∃ q ∈ Finset.Ioc (zScale k) (min (zScale (k + 1)) Ycut), q.Prime ∧ q - 1 ∣ m)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbadII_cover).trans Finset.card_biUnion_le
    calc (badII.card : ℝ)
        ≤ (Y : ℝ) * (Ctot * ∑ k ∈ Finset.Icc K Kmax, Real.exp (-c * (k : ℝ)) +
            C3err / Real.log (Y : ℝ) * ∑ k ∈ Finset.Icc K Kmax, Real.exp ((1 / 3 : ℝ) * (k : ℝ))) := by
          refine h1.trans ((Finset.sum_le_sum hscale).trans_eq ?_)
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (Y : ℝ) * (Ctot / (1 - Real.exp (-c)) * Real.exp (-c * (K : ℝ)) + ε / 4) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hsum_err) hY_pos.le
          calc Ctot * ∑ k ∈ Finset.Icc K Kmax, Real.exp (-c * (k : ℝ))
              ≤ Ctot * (Real.exp (-c * (K : ℝ)) / (1 - Real.exp (-c))) :=
                mul_le_mul_of_nonneg_left (sum_exp_neg_le hc_pos K Kmax) hCtot_pos.le
            _ = Ctot / (1 - Real.exp (-c)) * Real.exp (-c * (K : ℝ)) := by ring
      _ ≤ (Y : ℝ) * (ε / 4 + ε / 4) := mul_le_mul_of_nonneg_left (by linarith [hK_bound]) hY_pos.le
      _ = (ε / 2) * (Y : ℝ) := by ring
  linarith [hsplit_I_II, hbadI, hbadII]

end ErdosWagstaff

/-!
## Section 5: Finite Behrend / Harris inequality
-/
section Behrend

/-- 1D Chebyshev sum inequality for two antitone nonnegative functions on `Fin m`. -/
lemma chebyshev_antitone_fin {m : ℕ} (w f g : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : Antitone f) (hg : Antitone g) :
    (∑ i : Fin m, w i * f i) * (∑ j : Fin m, w j * g j) ≤
      (∑ i : Fin m, w i) * (∑ j : Fin m, w j * (f j * g j)) := by
  have hdiff : (0 : ℝ) ≤ ∑ i : Fin m, ∑ j : Fin m, w i * w j * (f i - f j) * (g i - g j) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hfg : 0 ≤ (f i - f j) * (g i - g j) := by
      rcases le_total i j with hij | hji
      · exact mul_nonneg (sub_nonneg.mpr (hf hij)) (sub_nonneg.mpr (hg hij))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf hji)) (sub_nonpos.mpr (hg hji))
    have : w i * w j * (f i - f j) * (g i - g j) = (w i * w j) * ((f i - f j) * (g i - g j)) := by ring
    rw [this]; exact mul_nonneg (mul_nonneg (hw i) (hw j)) hfg
  have hexpand : ∑ i : Fin m, ∑ j : Fin m, w i * w j * (f i - f j) * (g i - g j) =
      2 * ((∑ i : Fin m, w i) * (∑ j : Fin m, w j * (f j * g j)) -
           (∑ i : Fin m, w i * f i) * (∑ j : Fin m, w j * g j)) := by
    calc ∑ i : Fin m, ∑ j : Fin m, w i * w j * (f i - f j) * (g i - g j)
        = ∑ i : Fin m, ∑ j : Fin m,
            ((w j * (w i * (f i * g i)) + w i * (w j * (f j * g j))) -
             ((w i * f i) * (w j * g j) + (w j * f j) * (w i * g i))) := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ i, ∑ j, w j * (w i * (f i * g i)) + ∑ i, ∑ j, w i * (w j * (f j * g j))) -
          (∑ i, ∑ j, (w i * f i) * (w j * g j) + ∑ i, ∑ j, (w j * f j) * (w i * g i)) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 2 * ((∑ i : Fin m, w i) * (∑ j : Fin m, w j * (f j * g j)) -
               (∑ i : Fin m, w i * f i) * (∑ j : Fin m, w j * g j)) := by
          have h1 : ∑ i : Fin m, ∑ j : Fin m, w j * (w i * (f i * g i)) =
              (∑ j : Fin m, w j) * (∑ i : Fin m, w i * (f i * g i)) := by
            rw [Finset.sum_comm, Finset.sum_mul_sum]
          have h2 : ∑ i : Fin m, ∑ j : Fin m, w i * (w j * (f j * g j)) =
              (∑ i : Fin m, w i) * (∑ j : Fin m, w j * (f j * g j)) := (Finset.sum_mul_sum _ _ _ _).symm
          have h3 : ∑ i : Fin m, ∑ j : Fin m, (w i * f i) * (w j * g j) =
              (∑ i : Fin m, w i * f i) * (∑ j : Fin m, w j * g j) := (Finset.sum_mul_sum _ _ _ _).symm
          have h4 : ∑ i : Fin m, ∑ j : Fin m, (w j * f j) * (w i * g i) =
              (∑ j : Fin m, w j * f j) * (∑ i : Fin m, w i * g i) := by
            rw [Finset.sum_comm, Finset.sum_mul_sum]
          rw [h1, h2, h3, h4]; ring
  linarith [hdiff, hexpand]

/-- Finite Harris / FKG inequality for coordinatewise-antitone functions on `∀ i : Fin r, Fin (e i)`. -/
lemma harris_antitone : ∀ (r : ℕ) (e : Fin r → ℕ)
    (w : ∀ i : Fin r, Fin (e i) → ℝ) (_hw : ∀ i a, 0 ≤ w i a)
    (f g : (∀ i : Fin r, Fin (e i)) → ℝ)
    (_hf : ∀ x y, (∀ i, x i ≤ y i) → f y ≤ f x)
    (_hg : ∀ x y, (∀ i, x i ≤ y i) → g y ≤ g x),
    (∑ x : ∀ i : Fin r, Fin (e i), (∏ i, w i (x i)) * f x) *
      (∑ x : ∀ i : Fin r, Fin (e i), (∏ i, w i (x i)) * g x) ≤
      (∑ x : ∀ i : Fin r, Fin (e i), ∏ i, w i (x i)) *
        (∑ x : ∀ i : Fin r, Fin (e i), (∏ i, w i (x i)) * (f x * g x)) := by
  intro r
  induction r with
  | zero =>
    intro e w _ f g _ _
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have hprod : ∀ x : ∀ i : Fin 0, Fin (e i), (∏ i : Fin 0, w i (x i)) = 1 := fun _ => Finset.prod_empty
    simp_rw [hprod, one_mul]
    exact le_rfl
  | succ k ih =>
    intro e w hw f g hf hg
    let e' : Fin k → ℕ := fun i => e i.succ
    let w' : ∀ i : Fin k, Fin (e' i) → ℝ := fun i => w i.succ
    let μ' : (∀ i : Fin k, Fin (e' i)) → ℝ := fun y => ∏ i : Fin k, w' i (y i)
    have hμ'_nn : ∀ y, 0 ≤ μ' y := fun y => Finset.prod_nonneg fun i _ => hw i.succ (y i)
    let W' : ℝ := ∑ y, μ' y
    have hW'_nn : 0 ≤ W' := Finset.sum_nonneg fun y _ => hμ'_nn y
    let equiv : (Fin (e 0) × (∀ i : Fin k, Fin (e' i))) ≃ (∀ i : Fin (k + 1), Fin (e i)) :=
      { toFun := fun ⟨a, y⟩ => Fin.cons a y
        invFun := fun x => (x 0, fun i => x i.succ)
        left_inv := fun ⟨a, y⟩ => by ext <;> simp
        right_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hrew : ∀ (H : (∀ i : Fin (k + 1), Fin (e i)) → ℝ),
        ∑ x, (∏ i, w i (x i)) * H x =
          ∑ a : Fin (e 0), w 0 a * ∑ y, μ' y * H (Fin.cons a y) := by
      intro H
      rw [← Equiv.sum_comp equiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [equiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, μ', w']
      ring
    have hW_eq : ∑ x : ∀ i : Fin (k + 1), Fin (e i), ∏ i, w i (x i) = (∑ a : Fin (e 0), w 0 a) * W' := by
      have := hrew (fun _ => 1)
      simp only [mul_one] at this
      rw [this, ← Finset.sum_mul]
    let F : Fin (e 0) → ℝ := fun a => ∑ y, μ' y * f (Fin.cons a y)
    let G : Fin (e 0) → ℝ := fun a => ∑ y, μ' y * g (Fin.cons a y)
    have hF_anti : Antitone F := fun a₁ a₂ hle =>
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (hf (Fin.cons a₁ y) (Fin.cons a₂ y) fun i => Fin.cases hle (fun _ => le_rfl) i) (hμ'_nn y)
    have hG_anti : Antitone G := fun a₁ a₂ hle =>
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (hg (Fin.cons a₁ y) (Fin.cons a₂ y) fun i => Fin.cases hle (fun _ => le_rfl) i) (hμ'_nn y)
    have hih_a : ∀ a : Fin (e 0),
        F a * G a ≤ W' * ∑ y, μ' y * (f (Fin.cons a y) * g (Fin.cons a y)) := fun a =>
      ih e' w' (fun i => hw i.succ) (fun y => f (Fin.cons a y)) (fun y => g (Fin.cons a y))
        (fun y₁ y₂ hle => hf (Fin.cons a y₁) (Fin.cons a y₂) fun i => Fin.cases le_rfl hle i)
        (fun y₁ y₂ hle => hg (Fin.cons a y₁) (Fin.cons a y₂) fun i => Fin.cases le_rfl hle i)
    have hcheb := chebyshev_antitone_fin (w 0) F G (hw 0) hF_anti hG_anti
    rw [hrew f, hrew g, hrew (fun x => f x * g x), hW_eq]
    calc (∑ a : Fin (e 0), w 0 a * F a) * (∑ a : Fin (e 0), w 0 a * G a)
        ≤ (∑ a : Fin (e 0), w 0 a) * (∑ a : Fin (e 0), w 0 a * (F a * G a)) := hcheb
      _ ≤ (∑ a : Fin (e 0), w 0 a) *
            (∑ a : Fin (e 0), w 0 a * (W' * ∑ y, μ' y * (f (Fin.cons a y) * g (Fin.cons a y)))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hih_a a) (hw 0 a))
            (Finset.sum_nonneg fun a _ => hw 0 a)
      _ = (∑ a : Fin (e 0), w 0 a) * W' *
            ∑ a : Fin (e 0), w 0 a * ∑ y, μ' y * (f (Fin.cons a y) * g (Fin.cons a y)) := by
          rw [mul_assoc]; congr 1
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 400000 in
/-- **Finite Behrend inequality**:
for any finite sets `A, B ⊆ ℕ` of integers `≥ 2`, and any `M ≥ 1` divisible by all `s ∈ A ∪ B`,
`M * #{t < M : ∀ s ∈ A ∪ B, ¬ s ∣ t} ≥ #{t < M : ∀ s ∈ A, ¬ s ∣ t} * #{t < M : ∀ s ∈ B, ¬ s ∣ t}`. -/
lemma behrend_inequality (A B : Finset ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hA : ∀ s ∈ A, s ∣ M) (hB : ∀ s ∈ B, s ∣ M) :
    (((Finset.range M).filter (fun t => ∀ s ∈ A, ¬ s ∣ t)).card : ℝ) *
      (((Finset.range M).filter (fun t => ∀ s ∈ B, ¬ s ∣ t)).card : ℝ) ≤
      (M : ℝ) * (((Finset.range M).filter (fun t => ∀ s ∈ A ∪ B, ¬ s ∣ t)).card : ℝ) := by
  let P := M.primeFactors
  let r := P.card
  let pEquiv : Fin r ≃ P := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let pVal : Fin r → ℕ := fun i => (pEquiv i).1
  let e : Fin r → ℕ := fun i => M.factorization (pVal i) + 1
  let valVec : ℕ → (∀ i : Fin r, Fin (e i)) := fun t i =>
    if t = 0 then ⟨M.factorization (pVal i), Nat.lt_succ_self _⟩
    else ⟨min (t.factorization (pVal i)) (M.factorization (pVal i)), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let w : ∀ i : Fin r, Fin (e i) → ℝ := fun i a =>
    (((Finset.range (pVal i ^ M.factorization (pVal i))).filter
      (fun x => (if x = 0 then M.factorization (pVal i)
                 else min (x.factorization (pVal i)) (M.factorization (pVal i))) = a.val)).card : ℝ)
  have hw_nn : ∀ i a, 0 ≤ w i a := fun _ _ => Nat.cast_nonneg _
  let avoidFn : Finset ℕ → (∀ i : Fin r, Fin (e i)) → ℝ := fun S v =>
    if ∀ s ∈ S, ∃ i : Fin r, (v i).val < s.factorization (pVal i) then 1 else 0
  have havoid_anti : ∀ S x y, (∀ i, x i ≤ y i) → avoidFn S y ≤ avoidFn S x := by
    intro S x y hle; dsimp [avoidFn]
    by_cases hy : ∀ s ∈ S, ∃ i : Fin r, (y i).val < s.factorization (pVal i)
    · have hx : ∀ s ∈ S, ∃ i : Fin r, (x i).val < s.factorization (pVal i) := fun s hs => by
        obtain ⟨i, hi⟩ := hy s hs
        exact ⟨i, lt_of_le_of_lt (hle i) hi⟩
      rw [if_pos hy, if_pos hx]
    · rw [if_neg hy]; split_ifs <;> norm_num
  have hdiv_iff : ∀ t s : ℕ, s ∣ M →
      (¬ s ∣ t ↔ ∃ i : Fin r, (valVec t i).val < s.factorization (pVal i)) := by
    intro t s hsM
    have hs0 : s ≠ 0 := Nat.pos_of_dvd_of_pos hsM hM |>.ne'
    have hs_le : ∀ i : Fin r, s.factorization (pVal i) ≤ M.factorization (pVal i) := fun i =>
      (Nat.factorization_le_iff_dvd hs0 (by omega)).mpr hsM (pVal i)
    by_cases ht0 : t = 0
    · subst ht0
      simp only [dvd_zero, not_true_eq_false, false_iff, not_exists, not_lt, valVec, ↓reduceIte]
      exact hs_le
    · constructor
      · intro hnd
        rw [← Nat.factorization_le_iff_dvd hs0 ht0] at hnd
        have hex : ∃ p : ℕ, t.factorization p < s.factorization p := by
          by_contra hall; apply hnd; intro p; by_contra hlt; exact hall ⟨p, by omega⟩
        obtain ⟨p, hp⟩ := hex
        have hps : p ∈ s.primeFactors := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
        have hpM : p ∈ P := Nat.primeFactors_mono hsM (by omega) hps
        let i := pEquiv.symm ⟨p, hpM⟩
        have hip : pVal i = p := by simp [pVal, i]
        refine ⟨i, ?_⟩
        simp only [valVec, ht0, ↓reduceIte, hip]
        have := hs_le i; rw [hip] at this
        omega
      · rintro ⟨i, hi⟩ hst
        have h1 : s.factorization (pVal i) ≤ t.factorization (pVal i) :=
          (Nat.factorization_le_iff_dvd hs0 ht0).mpr hst (pVal i)
        have h2 := hs_le i
        simp only [valVec, ht0, ↓reduceIte] at hi
        omega
  have hsum_eq : ∀ (f : (∀ i : Fin r, Fin (e i)) → ℝ),
      ∑ v, (∏ i, w i (v i)) * f v = ∑ t ∈ Finset.range M, f (valVec t) := by
    intro f
    -- Bijection via CRT: `t ∈ range M ↦ (t % p_i^{e_i - 1})_{i : Fin r}`
    let qPow : Fin r → ℕ := fun i => pVal i ^ M.factorization (pVal i)
    have hM_prod : ∏ i : Fin r, qPow i = M := by
      dsimp [qPow, pVal]
      calc ∏ i : Fin r, (pEquiv i).1 ^ M.factorization (pEquiv i).1
          = ∏ p : P, p.1 ^ M.factorization p.1 :=
            Equiv.prod_comp pEquiv (fun p : P => p.1 ^ M.factorization p.1)
        _ = ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
            exact Finset.prod_coe_sort M.primeFactors (fun p => p ^ M.factorization p)
        _ = M := by
            calc ∏ p ∈ M.primeFactors, p ^ M.factorization p
                = M.factorization.prod (fun p k => p ^ k) := by rw [Finsupp.prod, Nat.support_factorization]
              _ = M := Nat.prod_factorization_pow_eq_self (by omega)
    have hcop : Pairwise (fun i j : Fin r => Nat.Coprime (qPow i) (qPow j)) := by
      intro i j hij
      have hp1 := (Nat.mem_primeFactors.mp (pEquiv i).2).1
      have hp2 := (Nat.mem_primeFactors.mp (pEquiv j).2).1
      have hne : pVal i ≠ pVal j := fun h => hij (pEquiv.injective (Subtype.ext h))
      exact ((hp1.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp1 hp2).mp hd)).pow_left _).pow_right _
    have hval_mod : ∀ t : ℕ, ∀ i : Fin r,
        (valVec t i).val =
          if t % qPow i = 0 then M.factorization (pVal i)
          else min ((t % qPow i).factorization (pVal i)) (M.factorization (pVal i)) := by
      intro t i
      have hpp := (Nat.mem_primeFactors.mp (pEquiv i).2).1
      set ep := M.factorization (pVal i)
      by_cases ht0 : t = 0
      · subst ht0; simp [valVec, qPow, ep]
      · simp only [valVec, ht0, ↓reduceIte]
        by_cases hmod0 : t % qPow i = 0
        · simp only [hmod0, ↓reduceIte]
          have hdvd : pVal i ^ ep ∣ t := Nat.dvd_of_mod_eq_zero hmod0
          exact Nat.min_eq_right ((hpp.pow_dvd_iff_le_factorization ht0).mp hdvd)
        · simp only [hmod0, ↓reduceIte]
          have hnd : ¬ pVal i ^ ep ∣ t := fun hd => hmod0 (Nat.mod_eq_zero_of_dvd hd)
          have hlt_t : t.factorization (pVal i) < ep := by
            by_contra hge; push Not at hge
            exact hnd ((hpp.pow_dvd_iff_le_factorization ht0).mpr hge)
          have hlt_m : (t % qPow i).factorization (pVal i) < ep := by
            by_contra hge; push Not at hge
            have hd : pVal i ^ ep ∣ t % qPow i := (hpp.pow_dvd_iff_le_factorization hmod0).mpr hge
            have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hmod0) hd
            have hlt : t % qPow i < pVal i ^ ep := Nat.mod_lt t (pow_pos hpp.pos ep)
            omega
          have heq_fac : (t % qPow i).factorization (pVal i) = t.factorization (pVal i) := by
            refine le_antisymm ?_ ?_
            · have hd : pVal i ^ (t % qPow i).factorization (pVal i) ∣ t := by
                have hd1 : pVal i ^ (t % qPow i).factorization (pVal i) ∣ t % qPow i := Nat.ordProj_dvd _ _
                have hd2 : pVal i ^ (t % qPow i).factorization (pVal i) ∣ qPow i :=
                  Nat.pow_dvd_pow _ hlt_m.le
                have hdiv := Nat.mod_add_div t (qPow i)
                have hdsum := Nat.dvd_add hd1 (hd2.trans (dvd_mul_right _ (t / qPow i)))
                rwa [hdiv] at hdsum
              exact (hpp.pow_dvd_iff_le_factorization ht0).mp hd
            · have hd : pVal i ^ t.factorization (pVal i) ∣ t % qPow i := by
                have hd1 : pVal i ^ t.factorization (pVal i) ∣ t := Nat.ordProj_dvd _ _
                have hd2 : pVal i ^ t.factorization (pVal i) ∣ qPow i :=
                  Nat.pow_dvd_pow _ hlt_t.le
                have := Nat.mod_add_div t (qPow i)
                exact (Nat.dvd_add_left (hd2.trans (dvd_mul_right _ _))).mp (by rwa [this])
              exact (hpp.pow_dvd_iff_le_factorization hmod0).mp hd
          rw [Nat.min_eq_left hlt_t.le, Nat.min_eq_left hlt_m.le, heq_fac]
    -- Direct CRT bijection via `Fintype.bijective_iff_injective_and_card` (zero ZMod friction!)
    let modVec : Fin M → (∀ i : Fin r, Fin (qPow i)) := fun t i =>
      ⟨t.val % qPow i, Nat.mod_lt t.val (pow_pos (Nat.mem_primeFactors.mp (pEquiv i).2).1.pos _)⟩
    have hmod_inj : Function.Injective modVec := by
      intro t₁ t₂ heq
      apply Fin.ext
      have hmod_all : ∀ i : Fin r, t₁.val ≡ t₂.val [MOD qPow i] := fun i => by
        exact congrArg Fin.val (congrFun heq i)
      have hmod_prod : ∀ S : Finset (Fin r), t₁.val ≡ t₂.val [MOD ∏ i ∈ S, qPow i] := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp [Nat.ModEq, Nat.mod_one]
        | cons i T hiT ih =>
          rw [Finset.prod_cons]
          have hci : Nat.Coprime (qPow i) (∏ j ∈ T, qPow j) :=
            Nat.Coprime.prod_right fun j hj => hcop (fun h => hiT (h ▸ hj))
          exact (Nat.modEq_and_modEq_iff_modEq_mul hci).mp ⟨hmod_all i, ih⟩
      have hmodM : t₁.val ≡ t₂.val [MOD M] := by
        have h1 := hmod_prod Finset.univ
        dsimp only [Nat.ModEq] at h1 ⊢
        rwa [hM_prod] at h1
      exact Nat.ModEq.eq_of_lt_of_lt hmodM t₁.isLt t₂.isLt
    have hmod_bij : Function.Bijective modVec := by
      refine (Fintype.bijective_iff_injective_and_card modVec).mpr ⟨hmod_inj, ?_⟩
      simp [Fintype.card_pi, hM_prod]
    let vOfX : (∀ i : Fin r, Fin (qPow i)) → (∀ i : Fin r, Fin (e i)) := fun x i =>
      ⟨if (x i).val = 0 then M.factorization (pVal i)
       else min ((x i).val.factorization (pVal i)) (M.factorization (pVal i)), by
         by_cases h0 : (x i).val = 0
         · simp [h0, e]
         · simp [h0, e, Nat.lt_succ_of_le (Nat.min_le_right _ _)]⟩
    have hbij : ∑ t ∈ Finset.range M, f (valVec t) = ∑ x : ∀ i : Fin r, Fin (qPow i), f (vOfX x) := by
      calc ∑ t ∈ Finset.range M, f (valVec t)
          = ∑ t : Fin M, f (valVec t.val) := by
            rw [Finset.sum_fin_eq_sum_range]
            refine Finset.sum_congr rfl fun t ht => by simp [Finset.mem_range.mp ht]
        _ = ∑ t : Fin M, f (vOfX (modVec t)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            congr 1; funext i; apply Fin.ext; exact hval_mod t.val i
        _ = ∑ x : ∀ i : Fin r, Fin (qPow i), f (vOfX x) :=
            Equiv.sum_comp (Equiv.ofBijective modVec hmod_bij) (fun x => f (vOfX x))
    rw [hbij]
    calc ∑ v, (∏ i, w i (v i)) * f v
        = ∑ v, ∑ x ∈ Finset.univ.filter (fun x => vOfX x = v), f v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hprod_card : ∏ i : Fin r, w i (v i) =
              ((Finset.univ.filter (fun x : ∀ i : Fin r, Fin (qPow i) => vOfX x = v)).card : ℝ) := by
            have heq_f : (Finset.univ.filter (fun x : ∀ i : Fin r, Fin (qPow i) => vOfX x = v)) =
                Fintype.piFinset (fun i : Fin r => Finset.univ.filter (fun xi : Fin (qPow i) =>
                  (if xi.val = 0 then M.factorization (pVal i)
                   else min (xi.val.factorization (pVal i)) (M.factorization (pVal i))) = (v i).val)) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
                funext_iff, Fin.ext_iff, vOfX]
            rw [heq_f, Fintype.card_piFinset, Nat.cast_prod]
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp only [w]
            rw [Nat.cast_inj]
            refine Finset.card_bij (fun k _ => (⟨k, ?_⟩ : Fin (qPow i))) ?_ ?_ ?_
            · exact Finset.mem_range.mp (Finset.mem_filter.mp ‹_›).1
            · intro k hk
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
            · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
            · intro xi hxi
              exact ⟨xi.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr xi.isLt, (Finset.mem_filter.mp hxi).2⟩, rfl⟩
          exact hprod_card
      _ = ∑ v, ∑ x ∈ Finset.univ.filter (fun x => vOfX x = v), f (vOfX x) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x hx => by
            rw [(Finset.mem_filter.mp hx).2]
      _ = ∑ x : ∀ i : Fin r, Fin (qPow i), f (vOfX x) := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext x; simp
          · intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hcount : ∀ S : Finset ℕ, (∀ s ∈ S, s ∣ M) →
      (((Finset.range M).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ) =
        ∑ v, (∏ i, w i (v i)) * avoidFn S v := by
    intro S hS
    rw [hsum_eq (avoidFn S)]
    have heq : ∀ t : ℕ, avoidFn S (valVec t) = if ∀ s ∈ S, ¬ s ∣ t then 1 else 0 := fun t => by
      dsimp [avoidFn]
      by_cases h : ∀ s ∈ S, ¬ s ∣ t
      · rw [if_pos (fun s hs => (hdiv_iff t s (hS s hs)).mp (h s hs)), if_pos h]
      · have h' : ¬ ∀ s ∈ S, ∃ i : Fin r, (valVec t i).val < s.factorization (pVal i) := fun hh =>
          h fun s hs => (hdiv_iff t s (hS s hs)).mpr (hh s hs)
        rw [if_neg h', if_neg h]
    simp_rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hprod_fn : ∀ v, avoidFn A v * avoidFn B v = avoidFn (A ∪ B) v := fun v => by
    dsimp [avoidFn]
    by_cases h1 : ∀ s ∈ A, ∃ i : Fin r, (v i).val < s.factorization (pVal i)
    · by_cases h2 : ∀ s ∈ B, ∃ i : Fin r, (v i).val < s.factorization (pVal i)
      · have h12 : ∀ s ∈ A ∪ B, ∃ i : Fin r, (v i).val < s.factorization (pVal i) := fun s hs =>
          (Finset.mem_union.mp hs).elim (h1 s) (h2 s)
        rw [if_pos h1, if_pos h2, if_pos h12, one_mul]
      · have h12 : ¬ ∀ s ∈ A ∪ B, ∃ i : Fin r, (v i).val < s.factorization (pVal i) := fun hh =>
          h2 fun s hs => hh s (Finset.mem_union_right A hs)
        rw [if_pos h1, if_neg h2, if_neg h12, mul_zero]
    · have h12 : ¬ ∀ s ∈ A ∪ B, ∃ i : Fin r, (v i).val < s.factorization (pVal i) := fun hh =>
        h1 fun s hs => hh s (Finset.mem_union_left B hs)
      rw [if_neg h1, if_neg h12, zero_mul]
  have hM_eq : ∑ v : ∀ i : Fin r, Fin (e i), ∏ i, w i (v i) = (M : ℝ) := by
    have := hsum_eq (fun _ => 1)
    simpa [mul_one] using this
  have hAB : ∀ s ∈ A ∪ B, s ∣ M := fun s hs => (Finset.mem_union.mp hs).elim (hA s) (hB s)
  rw [hcount A hA, hcount B hB, hcount (A ∪ B) hAB, ← hM_eq]
  have hhar := harris_antitone r e w hw_nn (avoidFn A) (avoidFn B) (havoid_anti A) (havoid_anti B)
  simp_rw [hprod_fn] at hhar
  exact hhar

end Behrend

/-!
## Section 6: Two-threshold assembly & main theorem
-/
section MainAssembly

open Classical

/-- LCM of a finite set of positive natural numbers. -/
def finsetLcm (S : Finset ℕ) : ℕ := S.lcm id

lemma dvd_finsetLcm {S : Finset ℕ} {s : ℕ} (hs : s ∈ S) : s ∣ finsetLcm S :=
  Finset.dvd_lcm hs

lemma finsetLcm_pos {S : Finset ℕ} (hS : ∀ s ∈ S, 1 ≤ s) : 1 ≤ finsetLcm S := by
  have hnz : finsetLcm S ≠ 0 := by
    unfold finsetLcm
    rw [Finset.lcm_ne_zero_iff]
    intro s hs; have := hS s hs; change s ≠ 0; omega
  exact Nat.pos_of_ne_zero hnz

/-- Periodicity invariance: `#{t < M : ∀ s ∈ S, ¬ s ∣ t} / M` is independent of `M`
(as long as `∀ s ∈ S, s ∣ M` and `1 ≤ M`). -/
lemma avoid_count_mul (S : Finset ℕ) (M Q : ℕ) (hM : 1 ≤ M) (_hQ : 1 ≤ Q)
    (hS : ∀ s ∈ S, s ∣ M) :
    ((Finset.range (M * Q)).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card =
      Q * ((Finset.range M).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card := by
  have hdvd_mod : ∀ t : ℕ, (∀ s ∈ S, ¬ s ∣ t) ↔ (∀ s ∈ S, ¬ s ∣ (t % M)) := fun t => by
    refine forall₂_congr fun s hs => not_congr ?_
    have hsM := hS s hs
    have h := Nat.mod_add_div t M
    exact ⟨fun ht => (Nat.dvd_add_left (hsM.trans (dvd_mul_right M _))).mp (by rwa [h]),
           fun hm => by rw [← h]; exact Nat.dvd_add hm (hsM.trans (dvd_mul_right M _))⟩
  have hbij : (Finset.range (M * Q)).filter (fun t => ∀ s ∈ S, ¬ s ∣ t) =
      (Finset.range Q ×ˢ (Finset.range M).filter (fun r => ∀ s ∈ S, ¬ s ∣ r)).image
        (fun qr => qr.1 * M + qr.2) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨htlt, hnot⟩
      refine ⟨(t / M, t % M), ⟨(Nat.div_lt_iff_lt_mul hM).mpr (by linarith),
        Nat.mod_lt t hM, (hdvd_mod t).mp hnot⟩, by rw [mul_comm, Nat.div_add_mod]⟩
    · rintro ⟨⟨q, r⟩, ⟨hqlt, hrlt, hnot⟩, rfl⟩
      refine ⟨by nlinarith, (hdvd_mod (q * M + r)).mpr ?_⟩
      rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
  rw [hbij, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  intro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at h₁ h₂
  have hr₁ := Finset.mem_range.mp h₁.2.1
  have hr₂ := Finset.mem_range.mp h₂.2.1
  dsimp at heq
  have hr_eq : r₁ = r₂ := by
    have := congrArg (· % M) heq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at this
    exact this
  have hq_eq : q₁ = q₂ := by
    have hmul : q₁ * M = q₂ * M := by omega
    exact mul_right_cancel₀ (by omega) hmul
  exact Prod.ext hq_eq hr_eq

lemma avoid_density_eq (S : Finset ℕ) (M₁ M₂ : ℕ) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (h1 : ∀ s ∈ S, s ∣ M₁) (h2 : ∀ s ∈ S, s ∣ M₂) :
    (((Finset.range M₁).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ) / (M₁ : ℝ) =
      (((Finset.range M₂).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ) / (M₂ : ℝ) := by
  have hc1 := avoid_count_mul S M₁ M₂ hM₁ hM₂ h1
  have hc2 := avoid_count_mul S M₂ M₁ hM₂ hM₁ h2
  rw [mul_comm M₂ M₁] at hc2
  have heq : (M₂ : ℝ) * (((Finset.range M₁).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ) =
      (M₁ : ℝ) * (((Finset.range M₂).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ) := by
    exact_mod_cast (hc1.symm.trans hc2)
  have h1p : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2p : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff h1p h2p]; linarith

/-- Finite window lower bound from exact periodicity mod `M`. -/
lemma avoid_Icc_ge (S : Finset ℕ) (M Y : ℕ) (hM : 1 ≤ M) (hMY : M ≤ Y)
    (hS : ∀ s ∈ S, 2 ≤ s ∧ s ∣ M) :
    ((((Finset.range M).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ) / (M : ℝ)) *
      ((Y : ℝ) - (M : ℝ)) ≤
      (((Finset.Icc 1 Y).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ) := by
  let Q := Y / M
  have hQ1 : 1 ≤ Q := Nat.div_pos hMY hM
  have hMQ_le : M * Q ≤ Y := by rw [mul_comm]; exact Nat.div_mul_le_self Y M
  have hQ_ge : ((Y : ℝ) - (M : ℝ)) / (M : ℝ) ≤ (Q : ℝ) := by
    have hlt := Nat.lt_div_mul_add hM (a := Y)
    have : (Y : ℝ) < (Q : ℝ) * (M : ℝ) + (M : ℝ) := by exact_mod_cast hlt
    rw [div_le_iff₀ (Nat.cast_pos.mpr hM)]; linarith
  by_cases hSne : S.Nonempty
  · have hsub' : (Finset.range (M * Q)).filter (fun t => ∀ s ∈ S, ¬ s ∣ t) ⊆
        (Finset.Icc 1 Y).filter (fun t => ∀ s ∈ S, ¬ s ∣ t) := by
      intro t ht
      have ⟨htlt, hnot⟩ := Finset.mem_filter.mp ht
      have ht_pos : 1 ≤ t := by
        rcases eq_or_ne t 0 with rfl | hnz
        · obtain ⟨s, hs⟩ := hSne; exact absurd (dvd_zero s) (hnot s hs)
        · exact Nat.pos_of_ne_zero hnz
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht_pos, (Finset.mem_range.mp htlt).le.trans hMQ_le⟩, hnot⟩
    have hcard : (Q : ℝ) * (((Finset.range M).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ) ≤
        (((Finset.Icc 1 Y).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ) := by
      have heq_c : ((Finset.range (M * Q)).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card =
          Q * ((Finset.range M).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card :=
        avoid_count_mul S M Q hM hQ1 (fun s hs => (hS s hs).2)
      calc (Q : ℝ) * (((Finset.range M).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ)
          = (((Finset.range (M * Q)).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ) := by
            exact_mod_cast heq_c.symm
        _ ≤ _ := by exact_mod_cast Finset.card_le_card hsub'
    calc ((((Finset.range M).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ) / (M : ℝ)) * ((Y : ℝ) - (M : ℝ))
        = (((Y : ℝ) - (M : ℝ)) / (M : ℝ)) *
            (((Finset.range M).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ) := by ring
      _ ≤ (Q : ℝ) * (((Finset.range M).filter (fun t => ∀ s ∈ S, ¬ s ∣ t)).card : ℝ) :=
          mul_le_mul_of_nonneg_right hQ_ge (Nat.cast_nonneg _)
      _ ≤ _ := hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
      Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel]
    have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_self hMp, one_mul]; linarith

/-- Key divisibility equivalence: `q - 1 ∣ k * t ↔ (q - 1) / gcd(q - 1, k) ∣ t`. -/
lemma sub_one_dvd_mul_iff (k q t : ℕ) (hk : 0 < k) :
    q - 1 ∣ k * t ↔ (q - 1) / Nat.gcd (q - 1) k ∣ t := by
  let g := Nat.gcd (q - 1) k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (q - 1) hk
  have hd1 : g ∣ q - 1 := Nat.gcd_dvd_left (q - 1) k
  have hd2 : g ∣ k := Nat.gcd_dvd_right (q - 1) k
  have hcop : Nat.Coprime ((q - 1) / g) (k / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have heq : q - 1 ∣ k * t ↔ g * ((q - 1) / g) ∣ g * ((k / g) * t) := by
    rw [Nat.mul_div_cancel' hd1, ← mul_assoc, Nat.mul_div_cancel' hd2]
  rw [heq, Nat.mul_dvd_mul_iff_left hg_pos]
  exact ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

/-- Bad divisor set `{d_q : q ∈ Icc 1 U, q.Prime ∧ ¬ (q - 1 ∣ k)}`. -/
def badDivs (k a b : ℕ) : Finset ℕ :=
  ((Finset.Ioc a b).filter (fun q => q.Prime ∧ ¬ q - 1 ∣ k)).image
    (fun q => (q - 1) / Nat.gcd (q - 1) k)

lemma badDivs_ge_two {k a b s : ℕ} (hk : 0 < k) (hs : s ∈ badDivs k a b) : 2 ≤ s := by
  rcases Finset.mem_image.mp hs with ⟨q, hq, rfl⟩
  have ⟨_, hqp, hnd⟩ := Finset.mem_filter.mp hq
  have hg_pos : 0 < Nat.gcd (q - 1) k := Nat.gcd_pos_of_pos_right (q - 1) hk
  have hqm1_pos : 0 < q - 1 := by have := hqp.two_le; omega
  have hd_pos : 0 < (q - 1) / Nat.gcd (q - 1) k :=
    Nat.div_pos (Nat.le_of_dvd hqm1_pos (Nat.gcd_dvd_left _ _)) hg_pos
  by_contra hlt
  have hd1 : (q - 1) / Nat.gcd (q - 1) k = 1 := by omega
  have : q - 1 = Nat.gcd (q - 1) k := by
    calc q - 1 = Nat.gcd (q - 1) k * ((q - 1) / Nat.gcd (q - 1) k) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ = Nat.gcd (q - 1) k := by rw [hd1, mul_one]
  exact hnd (this ▸ Nat.gcd_dvd_right (q - 1) k)

lemma badDivs_union (k a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    badDivs k a b ∪ badDivs k b c = badDivs k a c := by
  unfold badDivs
  rw [← Finset.image_union]
  congr 1; ext q
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  · rintro ⟨⟨h1, h2⟩, hp⟩
    by_cases hqb : q ≤ b
    · left; exact ⟨⟨h1, hqb⟩, hp⟩
    · right; exact ⟨⟨by omega, h2⟩, hp⟩

/-- **Main Theorem (Pomerance–Wagstaff 2021, Lemma 1)**:
`OMA.R_arxiv_2511_19744_R3.H1`. -/
theorem main : OMA.R_arxiv_2511_19744_R3.H1 := by
  intro n hn
  let k : ℕ := 4 * n
  have hk : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  -- Threshold 1: choose `y₀` so that `tail(y₀) ≤ 1 / (4 k)`
  obtain ⟨y₀, X₁, htail1⟩ := erdos_wagstaff_tail (ε := 1 / (4 * (k : ℝ))) (by positivity)
  let A : Finset ℕ := badDivs k 0 y₀
  let M_A : ℕ := finsetLcm A
  have hM_A : 1 ≤ M_A := finsetLcm_pos fun s hs => by have := badDivs_ge_two hk hs; omega
  have hA_ne : ((Finset.range M_A).filter (fun t => ∀ s ∈ A, ¬ s ∣ t)).Nonempty := by
    by_cases h1lt : 1 < M_A
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1lt, fun s hs h => by
        have := badDivs_ge_two hk hs; have := Nat.le_of_dvd one_pos h; omega⟩⟩
    · have hMA1 : M_A = 1 := by omega
      have hA_empty : A = ∅ := by
        ext s; simp only [Finset.notMem_empty, iff_false]
        intro hs; have h1 := badDivs_ge_two hk hs
        have h2 := Nat.le_of_dvd (by omega) (dvd_finsetLcm hs); omega
      exact ⟨0, by simp [hMA1, hA_empty]⟩
  let cA : ℝ := (((Finset.range M_A).filter (fun t => ∀ s ∈ A, ¬ s ∣ t)).card : ℝ) / (M_A : ℝ)
  have hcA_pos : 0 < cA := by
    apply div_pos _ (Nat.cast_pos.mpr hM_A)
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hA_ne)
  -- Threshold 2: choose `T ≥ y₀` so that `tail(T) ≤ cA / (4 k)`
  obtain ⟨T₀, X₂, htail2⟩ := erdos_wagstaff_tail (ε := cA / (4 * (k : ℝ))) (by positivity)
  let T : ℕ := max y₀ T₀
  have hT_ge_y₀ : y₀ ≤ T := le_max_left _ _
  let B : Finset ℕ := badDivs k y₀ T
  let AB : Finset ℕ := A ∪ B
  have hAB_eq : AB = badDivs k 0 T := badDivs_union k 0 y₀ T (Nat.zero_le y₀) hT_ge_y₀
  let M : ℕ := finsetLcm AB
  have hM_pos : 1 ≤ M := finsetLcm_pos fun s hs => by
    rw [hAB_eq] at hs; have := badDivs_ge_two hk hs; omega
  -- Density of B is ≥ 3/4 (evaluate on a large multiple `M * (X₁ + 1) ≥ X₁`)
  have hdens_B : (3 / 4 : ℝ) ≤
      (((Finset.range M).filter (fun t => ∀ s ∈ B, ¬ s ∣ t)).card : ℝ) / (M : ℝ) := by
    let Q := X₁ + 1
    have hMQ_ge : X₁ ≤ k * (M * Q) := by
      have h1 : X₁ ≤ M * Q := by
        calc X₁ ≤ X₁ + 1 := Nat.le_succ _
          _ = 1 * Q := by simp [Q]
          _ ≤ M * Q := Nat.mul_le_mul_right Q hM_pos
      calc X₁ ≤ M * Q := h1
        _ = 1 * (M * Q) := by simp
        _ ≤ k * (M * Q) := Nat.mul_le_mul_right _ hk
    have hbad_B : (((Finset.Icc 1 (M * Q)).filter (fun t => ∃ s ∈ B, s ∣ t)).card : ℝ) ≤
        (1 / 4 : ℝ) * ((M * Q : ℕ) : ℝ) := by
      have hsub : ((Finset.Icc 1 (M * Q)).filter (fun t => ∃ s ∈ B, s ∣ t)).image (fun t => k * t) ⊆
          (Finset.Icc 1 (k * (M * Q))).filter (fun m => ∃ q : ℕ, y₀ < q ∧ q.Prime ∧ q - 1 ∣ m) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
        have ⟨htI, s, hsB, hst⟩ := Finset.mem_filter.mp ht
        rcases Finset.mem_image.mp hsB with ⟨q, hq, rfl⟩
        have ⟨hqI, hqp, _⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.mul_pos hk (Finset.mem_Icc.mp htI).1, Nat.mul_le_mul_left k (Finset.mem_Icc.mp htI).2⟩,
          q, (Finset.mem_Ioc.mp hqI).1, hqp, (sub_one_dvd_mul_iff k q t hk).mpr hst⟩
      have hinj : Function.Injective (fun t : ℕ => k * t) := fun _ _ h => mul_left_cancel₀ hk.ne' h
      calc (((Finset.Icc 1 (M * Q)).filter (fun t => ∃ s ∈ B, s ∣ t)).card : ℝ)
          = ((((Finset.Icc 1 (M * Q)).filter (fun t => ∃ s ∈ B, s ∣ t)).image (fun t => k * t)).card : ℝ) := by
            exact_mod_cast (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (((Finset.Icc 1 (k * (M * Q))).filter (fun m => ∃ q : ℕ, y₀ < q ∧ q.Prime ∧ q - 1 ∣ m)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ (1 / (4 * (k : ℝ))) * ((k * (M * Q) : ℕ) : ℝ) := htail1 (k * (M * Q)) hMQ_ge
        _ = (1 / 4 : ℝ) * ((M * Q : ℕ) : ℝ) := by push_cast; field_simp [hkR.ne']
    have hcomp : ((Finset.Icc 1 (M * Q)).filter (fun t => ∀ s ∈ B, ¬ s ∣ t)).card +
        ((Finset.Icc 1 (M * Q)).filter (fun t => ∃ s ∈ B, s ∣ t)).card = M * Q := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (M * Q))
        (p := fun t => ∀ s ∈ B, ¬ s ∣ t)
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
      have heq_f : (Finset.Icc 1 (M * Q)).filter (fun t => ∃ s ∈ B, s ∣ t) =
          (Finset.Icc 1 (M * Q)).filter (fun t => ¬ ∀ s ∈ B, ¬ s ∣ t) := by
        ext t; simp only [Finset.mem_filter]; constructor
        · rintro ⟨h1, s, hs, hst⟩; exact ⟨h1, fun hall => hall s hs hst⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by by_contra hno; exact h2 fun s hs hst => hno ⟨s, hs, hst⟩⟩
      rw [heq_f]; exact h
    have hcompR : (((Finset.Icc 1 (M * Q)).filter (fun t => ∀ s ∈ B, ¬ s ∣ t)).card : ℝ) =
        (((Finset.range (M * Q)).filter (fun t => ∀ s ∈ B, ¬ s ∣ t)).card : ℝ) := by
      by_cases hBne : B.Nonempty
      · congr 1
        refine Finset.card_bij (fun t _ => if t = M * Q then 0 else t) ?_ ?_ ?_
        · intro t ht
          have ⟨htI, hnot⟩ := Finset.mem_filter.mp ht
          have ⟨ht1, htM⟩ := Finset.mem_Icc.mp htI
          by_cases heq : t = M * Q
          · simp only [heq, ↓reduceIte, Finset.mem_filter, Finset.mem_range]
            refine ⟨by positivity, fun s hs h0 => ?_⟩
            have hsM : s ∣ M * Q := (dvd_finsetLcm (Finset.mem_union_right A hs)).trans (dvd_mul_right M Q)
            exact hnot s hs (heq ▸ hsM)
          · simp only [heq, ↓reduceIte, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hnot⟩
        · intro t₁ ht₁ t₂ ht₂ heq
          have ⟨h1a, h1b⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ht₁).1
          have ⟨h2a, h2b⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ht₂).1
          by_cases e1 : t₁ = M * Q <;> by_cases e2 : t₂ = M * Q
          · exact e1.trans e2.symm
          · simp [e1, e2] at heq; omega
          · simp [e1, e2] at heq; omega
          · simpa [e1, e2] using heq
        · intro r hr
          have ⟨hrlt, hnot⟩ := Finset.mem_filter.mp hr
          by_cases hr0 : r = 0
          · exfalso; obtain ⟨s, hs⟩ := hBne; exact hnot s hs (hr0 ▸ dvd_zero s)
          · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_range.mp hrlt).le⟩, hnot⟩,
              if_neg (ne_of_lt (Finset.mem_range.mp hrlt))⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hBne]; simp
    have hdens_eq : (((Finset.range M).filter (fun t => ∀ s ∈ B, ¬ s ∣ t)).card : ℝ) / (M : ℝ) =
        (((Finset.range (M * Q)).filter (fun t => ∀ s ∈ B, ¬ s ∣ t)).card : ℝ) / ((M * Q : ℕ) : ℝ) := by
      have hc := avoid_count_mul B M Q hM_pos (by omega : 1 ≤ Q)
        (fun s hs => dvd_finsetLcm (Finset.mem_union_right A hs))
      push_cast; rw [show (((Finset.range (M * Q)).filter (fun t => ∀ s ∈ B, ¬ s ∣ t)).card : ℝ) =
        (Q : ℝ) * (((Finset.range M).filter (fun t => ∀ s ∈ B, ¬ s ∣ t)).card : ℝ) by exact_mod_cast hc]
      have hQp : (Q : ℝ) ≠ 0 := by positivity
      have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hQp, hMp]
    rw [hdens_eq, le_div_iff₀ (by positivity)]
    have hcomp_eq : (((Finset.Icc 1 (M * Q)).filter (fun t => ∀ s ∈ B, ¬ s ∣ t)).card : ℝ) +
        (((Finset.Icc 1 (M * Q)).filter (fun t => ∃ s ∈ B, s ∣ t)).card : ℝ) = ((M * Q : ℕ) : ℝ) := by
      exact_mod_cast hcomp
    linarith
  -- Apply Behrend's inequality to `A` and `B` mod `M`
  have hdens_A : cA = (((Finset.range M).filter (fun t => ∀ s ∈ A, ¬ s ∣ t)).card : ℝ) / (M : ℝ) :=
    avoid_density_eq A M_A M hM_A hM_pos (fun s hs => dvd_finsetLcm hs)
      (fun s hs => dvd_finsetLcm (Finset.mem_union_left B hs))
  have hdens_AB : (3 / 4 : ℝ) * cA ≤
      (((Finset.range M).filter (fun t => ∀ s ∈ AB, ¬ s ∣ t)).card : ℝ) / (M : ℝ) := by
    have hbeh := behrend_inequality A B M hM_pos
      (fun s hs => dvd_finsetLcm (Finset.mem_union_left B hs))
      (fun s hs => dvd_finsetLcm (Finset.mem_union_right A hs))
    have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hmul : ((((Finset.range M).filter (fun t => ∀ s ∈ A, ¬ s ∣ t)).card : ℝ) / (M : ℝ)) *
        ((((Finset.range M).filter (fun t => ∀ s ∈ B, ¬ s ∣ t)).card : ℝ) / (M : ℝ)) ≤
        (((Finset.range M).filter (fun t => ∀ s ∈ AB, ¬ s ∣ t)).card : ℝ) / (M : ℝ) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hMp hMp) hMp]
      nlinarith
    calc (3 / 4 : ℝ) * cA = cA * (3 / 4) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hdens_B hcA_pos.le).trans (by rw [hdens_A]; exact hmul)
  -- Final constants `C` and `X₀`
  let C : ℕ := Nat.ceil (16 * (n : ℝ) / (3 * cA))
  let Y₀ : ℕ := max (8 * M) X₂
  let X₀ : ℕ := n * (Y₀ + 1)
  refine ⟨C, X₀, fun X hX => ?_⟩
  let Y : ℕ := X / n
  have hY_ge : Y₀ ≤ Y :=
    (Nat.le_div_iff_mul_le hn).mpr (by
      have hle : n * (Y₀ + 1) ≤ X := hX
      calc Y₀ * n = n * Y₀ := mul_comm _ _
        _ ≤ n * (Y₀ + 1) := Nat.mul_le_mul_left n (Nat.le_succ _)
        _ ≤ X := hle)
  have hY_ge_8M : 8 * M ≤ Y := (le_max_left _ _).trans hY_ge
  have hY_ge_X2 : X₂ ≤ Y := (le_max_right _ _).trans hY_ge
  have hgood_AB : (5 / 8 : ℝ) * cA * (Y : ℝ) ≤
      (((Finset.Icc 1 Y).filter (fun t => ∀ s ∈ AB, ¬ s ∣ t)).card : ℝ) := by
    have hwin := avoid_Icc_ge AB M Y hM_pos (by omega) fun s hs =>
      ⟨by rw [hAB_eq] at hs; exact badDivs_ge_two hk hs, dvd_finsetLcm hs⟩
    have hsub : (7 / 8 : ℝ) * (Y : ℝ) ≤ (Y : ℝ) - (M : ℝ) := by
      have : 8 * (M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_ge_8M
      linarith
    have hnum : (5 / 8 : ℝ) ≤ (3 / 4 : ℝ) * (7 / 8 : ℝ) := by norm_num
    calc (5 / 8 : ℝ) * cA * (Y : ℝ)
        ≤ (3 / 4 : ℝ) * cA * ((7 / 8 : ℝ) * (Y : ℝ)) := by nlinarith
      _ ≤ _ := (mul_le_mul hdens_AB hsub (by positivity) (by positivity)).trans hwin
  have hbad_tail : (((Finset.Icc 1 Y).filter (fun t =>
      ∃ q : ℕ, T < q ∧ q.Prime ∧ q - 1 ∣ k * t)).card : ℝ) ≤ (1 / 4 : ℝ) * cA * (Y : ℝ) := by
    have hkY_ge : X₂ ≤ k * Y := by nlinarith
    have hsub : ((Finset.Icc 1 Y).filter (fun t =>
        ∃ q : ℕ, T < q ∧ q.Prime ∧ q - 1 ∣ k * t)).image (fun t => k * t) ⊆
        (Finset.Icc 1 (k * Y)).filter (fun m => ∃ q : ℕ, T₀ < q ∧ q.Prime ∧ q - 1 ∣ m) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
      have ⟨htI, q, hqT, hqp, hqd⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hk (Finset.mem_Icc.mp htI).1, Nat.mul_le_mul_left k (Finset.mem_Icc.mp htI).2⟩,
        q, lt_of_le_of_lt (le_max_right _ _) hqT, hqp, hqd⟩
    have hinj : Function.Injective (fun t : ℕ => k * t) := fun _ _ h => mul_left_cancel₀ hk.ne' h
    calc (((Finset.Icc 1 Y).filter (fun t => ∃ q : ℕ, T < q ∧ q.Prime ∧ q - 1 ∣ k * t)).card : ℝ)
        = ((((Finset.Icc 1 Y).filter (fun t => ∃ q : ℕ, T < q ∧ q.Prime ∧ q - 1 ∣ k * t)).image (fun t => k * t)).card : ℝ) := by
          exact_mod_cast (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (((Finset.Icc 1 (k * Y)).filter (fun m => ∃ q : ℕ, T₀ < q ∧ q.Prime ∧ q - 1 ∣ m)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (cA / (4 * (k : ℝ))) * ((k * Y : ℕ) : ℝ) := htail2 (k * Y) hkY_ge
      _ = (1 / 4 : ℝ) * cA * (Y : ℝ) := by push_cast; field_simp [hkR.ne']
  let goodT := (Finset.Icc 1 Y).filter (fun t => ∀ q : ℕ, q.Prime → q - 1 ∣ k * t → q - 1 ∣ k)
  have hgoodT_ge : (3 / 8 : ℝ) * cA * (Y : ℝ) ≤ (goodT.card : ℝ) := by
    have hsub : (Finset.Icc 1 Y).filter (fun t => ∀ s ∈ AB, ¬ s ∣ t) ⊆
        goodT ∪ (Finset.Icc 1 Y).filter (fun t => ∃ q : ℕ, T < q ∧ q.Prime ∧ q - 1 ∣ k * t) := by
      intro t ht
      have ⟨htI, hnot⟩ := Finset.mem_filter.mp ht
      by_cases hex : ∃ q : ℕ, T < q ∧ q.Prime ∧ q - 1 ∣ k * t
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htI, hex⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htI, fun q hqp hqd => ?_⟩)
        by_contra hnd
        have hqle : q ≤ T := by
          by_contra hgt; exact hex ⟨q, by omega, hqp, hqd⟩
        have hsmem : (q - 1) / Nat.gcd (q - 1) k ∈ AB := by
          rw [hAB_eq]
          exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨hqp.pos, hqle⟩, hqp, hnd⟩, rfl⟩
        exact hnot _ hsmem ((sub_one_dvd_mul_iff k q t hk).mp hqd)
    have hcu : (((Finset.Icc 1 Y).filter (fun t => ∀ s ∈ AB, ¬ s ∣ t)).card : ℝ) ≤
        (goodT.card : ℝ) +
        (((Finset.Icc 1 Y).filter (fun t => ∃ q : ℕ, T < q ∧ q.Prime ∧ q - 1 ∣ k * t)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith [hgood_AB, hbad_tail, hcu]
  have hgoodM_ge : (goodT.card : ℝ) ≤
      (((Finset.Icc 1 X).filter fun m => 0 < m ∧ n ∣ m ∧ ∀ q ∈ Finset.range (4 * m + 2),
        q.Prime → q - 1 ∣ 4 * m → q - 1 ∣ 4 * n).card : ℝ) := by
    have hsub : goodT.image (fun t => n * t) ⊆
        (Finset.Icc 1 X).filter fun m => 0 < m ∧ n ∣ m ∧ ∀ q ∈ Finset.range (4 * m + 2),
          q.Prime → q - 1 ∣ 4 * m → q - 1 ∣ 4 * n := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
      have ⟨htI, hcond⟩ := Finset.mem_filter.mp ht
      have ht1 := (Finset.mem_Icc.mp htI).1
      have htY := (Finset.mem_Icc.mp htI).2
      have hnt_le : n * t ≤ X := calc n * t ≤ n * Y := Nat.mul_le_mul_left n htY
        _ ≤ X := by rw [mul_comm]; exact Nat.div_mul_le_self X n
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hn ht1, hnt_le⟩,
        Nat.mul_pos hn ht1, dvd_mul_right n t, fun q _ hqp hqd =>
          hcond q hqp (by simpa [k, mul_assoc] using hqd)⟩
    have hinj : Function.Injective (fun t : ℕ => n * t) := fun _ _ h => mul_left_cancel₀ hn.ne' h
    exact_mod_cast (Finset.card_image_of_injective goodT hinj).symm.le.trans (Finset.card_le_card hsub)
  have hX_le_2nY : (X : ℝ) ≤ 2 * (n : ℝ) * (Y : ℝ) := by
    have h1 : X < n * (Y + 1) := by
      have := Nat.lt_div_mul_add hn (a := X)
      have hcomm : X / n * n = n * Y := by dsimp [Y]; ring
      linarith
    have hY1 : 1 ≤ Y := by omega
    have h2 : X ≤ 2 * n * Y := by nlinarith
    exact_mod_cast h2
  have hC_ge : 16 * (n : ℝ) / (3 * cA) ≤ (C : ℝ) := Nat.le_ceil _
  have hfinalR : (X : ℝ) ≤ (C : ℝ) *
      (((Finset.Icc 1 X).filter fun m => 0 < m ∧ n ∣ m ∧ ∀ q ∈ Finset.range (4 * m + 2),
        q.Prime → q - 1 ∣ 4 * m → q - 1 ∣ 4 * n).card : ℝ) := by
    have hprod : (X : ℝ) ≤ (C : ℝ) * ((3 / 8 : ℝ) * cA * (Y : ℝ)) := by
      have h1 : 2 * (n : ℝ) ≤ (C : ℝ) * ((3 / 8 : ℝ) * cA) := by
        rw [div_le_iff₀ (by positivity)] at hC_ge
        linarith
      calc (X : ℝ) ≤ 2 * (n : ℝ) * (Y : ℝ) := hX_le_2nY
        _ ≤ ((C : ℝ) * ((3 / 8 : ℝ) * cA)) * (Y : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ = _ := by ring
    exact hprod.trans (mul_le_mul_of_nonneg_left (hgoodT_ge.trans hgoodM_ge) (Nat.cast_nonneg C))
  exact_mod_cast hfinalR

end MainAssembly

end OMA.P_arxiv_2511_19744_R3_H1

theorem OMA.solution : OMA.R_arxiv_2511_19744_R3.H1 := OMA.P_arxiv_2511_19744_R3_H1.main
