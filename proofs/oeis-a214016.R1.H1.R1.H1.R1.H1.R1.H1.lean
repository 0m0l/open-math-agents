import OMAReductions.R_oeis_a214016_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @Pampasgras
/-!
# A Mertens-type lower bound for the sifting density

`W N = ∏_{3 ≤ p ≤ N} (1 - 1/(p-1))` and `A N = ∑_{p ≤ N} log p / p`.
Mertens' first bound `A n ≤ log n + cM` for `n ≥ 32` comes from Legendre's formula
(`∑_{p ≤ n} ⌊n/p⌋ log p ≤ log n!`), Chebyshev's `θ(n) ≤ n log 4` and
`log n! ≤ (n+1) log n - n + 1`. The potential
`Φ N = -log W N - log log N + (cM - A N)/log N + 2/(N-1)` does not increase from `N = 32` on:
the step uses `1 - log N/log(N+1) ≤ log log (N+1) - log log N` and, at a prime `N+1`,
`-log (1 - 1/N) ≤ 1/(N-1)`. Hence `-log W N ≤ Φ 32 + log log N + 1`, and the explicit values
`W 32 = 13311/65536` and `log p ≥ a log 2 + 1 - 2^a/p` give `8k·W(2^(4k+1) - 1) ≥ 1` for `k ≥ 10`.
-/

open Finset

namespace A214016Mertens

/-- `W N = ∏_{3 ≤ p ≤ N, p prime} (1 - 1/(p-1))`. -/
noncomputable def W (N : ℕ) : ℝ :=
  ∏ p ∈ (range (N + 1)).filter (fun p => p.Prime ∧ 3 ≤ p), (1 - 1 / ((p : ℝ) - 1))

/-- `A N = ∑_{p ≤ N, p prime} log p / p`. -/
noncomputable def A (N : ℕ) : ℝ := ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p / p

/-- The constant of the Mertens bound `A n ≤ log n + cM` for `n ≥ 32`. -/
noncomputable def cM : ℝ := 2 * Real.log 2 - 1 + (1 + 5 * Real.log 2) / 32

/-- The potential, non-increasing from `N = 32` on. -/
noncomputable def Φ (N : ℕ) : ℝ :=
  -Real.log (W N) - Real.log (Real.log N) + (cM - A N) / Real.log N + 2 / ((N : ℝ) - 1)

lemma W_pos (N : ℕ) : 0 < W N := by
  unfold W
  apply Finset.prod_pos
  intro p hp
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.2
  have h1 : 1 / ((p : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

lemma W_succ (N : ℕ) (hN : 2 ≤ N) :
    W (N + 1) = W N * (if (N + 1).Prime then 1 - 1 / (N : ℝ) else 1) := by
  unfold W
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h1 h2 h2
  · rw [Finset.prod_insert (by simp), mul_comm]
    congr 1
    push_cast
    ring
  · exact absurd h1.1 h2
  · exact absurd ⟨h2, by omega⟩ h1
  · simp

lemma A_succ (N : ℕ) :
    A (N + 1) = A N + (if (N + 1).Prime then Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1) else 0) := by
  unfold A
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp), add_comm]
    push_cast
    ring
  · simp

lemma log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * Real.log n - n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have key : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h := Real.one_sub_inv_le_log_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
      have e : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      linarith
    have key' : 1 ≤ ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - Real.log n) := by
      have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
      rwa [mul_one_div_cancel (by positivity)] at this
    push_cast
    nlinarith [key', ih]

lemma div_le_factorization (n p : ℕ) (hp : p.Prime) : n / p ≤ (n.factorial).factorization p := by
  by_cases hpn : p ≤ n
  · rw [Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p n))]
    have h1 : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) :=
      Finset.mem_Ico.2 ⟨le_rfl, Nat.succ_lt_succ (Nat.log_pos hp.one_lt hpn)⟩
    calc n / p = n / p ^ 1 := by rw [pow_one]
      _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i :=
        Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1
  · rw [Nat.div_eq_of_lt (by omega)]
    exact Nat.zero_le _

lemma sum_div_mul_log_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p ≤
      Real.log (n.factorial : ℝ) := by
  have hsub : (n.factorial).factorization.support ⊆ (range (n + 1)).filter Nat.Prime := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ((hpp.dvd_factorial).1 hdvd)),
      hpp⟩
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)]
  apply Finset.sum_le_sum
  intro p hp
  have hpp := (Finset.mem_filter.1 hp).2
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
  exact_mod_cast div_le_factorization n p hpp

lemma theta_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p ≤ Real.log 4 * n := by
  have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at h
  exact h

lemma mertens1 (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * A n ≤ ((n : ℝ) + 1) * Real.log n - n + 1 + Real.log 4 * n := by
  have h1 : (n : ℝ) * A n ≤
      ∑ p ∈ (range (n + 1)).filter Nat.Prime, (((n / p : ℕ) : ℝ) + 1) * Real.log p := by
    unfold A
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Finset.mem_filter.1 hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hnat : n ≤ (n / p + 1) * p := by
      rw [Nat.add_mul, one_mul]
      exact (Nat.lt_div_mul_add hpp.pos).le
    have hdiv : (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp0]
      exact_mod_cast hnat
    calc (n : ℝ) * (Real.log p / p) = ((n : ℝ) / p) * Real.log p := by ring
      _ ≤ (((n / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right hdiv hlog
  have h2 := sum_div_mul_log_le n
  have h3 := theta_le n
  have h4 := log_factorial_le n hn
  have hsplit : ∑ p ∈ (range (n + 1)).filter Nat.Prime, (((n / p : ℕ) : ℝ) + 1) * Real.log p =
      ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p +
        ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  linarith

lemma log_two_facts : Real.log 4 = 2 * Real.log 2 ∧ Real.log 32 = 5 * Real.log 2 := by
  constructor
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  · rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num

lemma mertens1' (n : ℕ) (hn : 32 ≤ n) : A n ≤ Real.log n + cM := by
  have h := mertens1 n (by omega)
  have hnR : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have he : Real.exp 1 ≤ 32 := by linarith [Real.exp_one_lt_d9]
  have hanti : Real.log n / n ≤ Real.log 32 / 32 :=
    Real.log_div_self_antitoneOn (Set.mem_Ici.2 he) (Set.mem_Ici.2 (he.trans hnR)) hnR
  obtain ⟨h4, h32⟩ := log_two_facts
  rw [h32, div_le_iff₀ hnpos] at hanti
  have key : (n : ℝ) * A n ≤ (n : ℝ) * (Real.log n + cM) := by
    unfold cM
    rw [h4] at h
    nlinarith [hanti, hnR]
  exact le_of_mul_le_mul_left key hnpos

lemma key_ineq (N : ℕ) (hN : 32 ≤ N) :
    (cM - A N) / Real.log ((N : ℝ) + 1) - (cM - A N) / Real.log N ≤
      Real.log (Real.log ((N : ℝ) + 1)) - Real.log (Real.log N) := by
  have hNR : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hL1 : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos (by linarith)
  have hL01 : Real.log N ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have hM := mertens1' N hN
  rw [← Real.log_div hL1.ne' hL0.ne']
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hL1 hL0)
  rw [inv_div] at h1
  have hx : 0 ≤ cM - A N + Real.log N := by linarith
  have hprod : (cM - A N + Real.log N) * (Real.log N - Real.log ((N : ℝ) + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hx (by linarith)
  have e1 : (cM - A N) / Real.log ((N : ℝ) + 1) - (cM - A N) / Real.log N =
      (cM - A N) * (Real.log N - Real.log ((N : ℝ) + 1)) / (Real.log ((N : ℝ) + 1) * Real.log N) := by
    field_simp
  have e2 : 1 - Real.log N / Real.log ((N : ℝ) + 1) =
      Real.log N * (Real.log ((N : ℝ) + 1) - Real.log N) /
        (Real.log ((N : ℝ) + 1) * Real.log N) := by
    field_simp
  have h2 : (cM - A N) / Real.log ((N : ℝ) + 1) - (cM - A N) / Real.log N ≤
      1 - Real.log N / Real.log ((N : ℝ) + 1) := by
    rw [e1, e2, div_le_div_iff_of_pos_right (mul_pos hL1 hL0)]
    nlinarith [hprod]
  linarith

lemma Φ_succ_le (N : ℕ) (hN : 32 ≤ N) : Φ (N + 1) ≤ Φ N := by
  have hNR : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have hkey := key_ineq N hN
  have hW := W_succ N (by omega)
  have hA := A_succ N
  have hWpos := W_pos N
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  have hsub : ((N : ℝ) + 1) - 1 = N := by ring
  unfold Φ
  rw [hW, hA, hcast, hsub]
  have hfrac : 2 / (N : ℝ) ≤ 2 / ((N : ℝ) - 1) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  split_ifs with hp
  · have hpos : 0 < 1 - 1 / (N : ℝ) := by
      have : 1 / (N : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    rw [Real.log_mul hWpos.ne' hpos.ne']
    have hlog : -(1 / ((N : ℝ) - 1)) ≤ Real.log (1 - 1 / (N : ℝ)) := by
      have h := Real.one_sub_inv_le_log_of_pos hpos
      have e : 1 - (1 - 1 / (N : ℝ))⁻¹ = -(1 / ((N : ℝ) - 1)) := by
        have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
        have hN0 : (N : ℝ) ≠ 0 := by linarith
        field_simp
        ring
      linarith
    have hL1 : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos (by linarith)
    have hsplit : (cM - (A N + Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1))) / Real.log ((N : ℝ) + 1) =
        (cM - A N) / Real.log ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1) := by
      field_simp
      ring
    rw [hsplit]
    have e2 : (2 : ℝ) / ((N : ℝ) - 1) = 2 * (1 / ((N : ℝ) - 1)) := by ring
    rw [e2]
    have hconv : 2 / (N : ℝ) ≤ 1 / ((N : ℝ) - 1) + 1 / ((N : ℝ) + 1) := by
      rw [div_add_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by linarith) (by nlinarith)]
      nlinarith
    linarith
  · simp only [mul_one, add_zero]
    linarith

lemma Φ_le (N : ℕ) (hN : 32 ≤ N) : Φ N ≤ Φ 32 := by
  induction N, hN using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (Φ_succ_le n hn).trans ih

lemma main_bound (N : ℕ) (hN : 32 ≤ N) :
    -Real.log (W N) ≤ Φ 32 + Real.log (Real.log N) + 1 := by
  have hNR : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 < Real.log N := Real.log_pos (by linarith)
  have h := Φ_le N hN
  have hM := mertens1' N hN
  have hfrac : (A N - cM) / Real.log N ≤ 1 := by
    rw [div_le_one hL0]
    linarith
  have h2 : 0 ≤ 2 / ((N : ℝ) - 1) := by
    apply div_nonneg (by norm_num)
    linarith
  have hΦN : Φ N = -Real.log (W N) - Real.log (Real.log N) + -((A N - cM) / Real.log N) +
      2 / ((N : ℝ) - 1) := by
    unfold Φ
    ring
  rw [hΦN] at h
  linarith

lemma W32 : W 32 = 13311 / 65536 := by
  unfold W
  norm_num [Finset.prod_filter, Finset.prod_range_succ]

lemma log_lb (p a : ℕ) (hp : 2 ^ a ≤ p) :
    (a : ℝ) * Real.log 2 + 1 - 2 ^ a / p ≤ Real.log p := by
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  have hpR : (2 : ℝ) ^ a ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le h2a hpR
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hp0 h2a)
  rw [Real.log_div hp0.ne' h2a.ne', Real.log_pow, inv_div] at h
  linarith

lemma A32 : A 32 = Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7 +
    Real.log 11 / 11 + Real.log 13 / 13 + Real.log 17 / 17 + Real.log 19 / 19 + Real.log 23 / 23 +
    Real.log 29 / 29 + Real.log 31 / 31 := by
  unfold A
  norm_num [Finset.sum_filter, Finset.sum_range_succ]

/-- The value of the potential at 32, with the explicit bounds. -/
lemma Φ32_le : Φ 32 + 1 ≤ 2 * Real.log 2 + 0.776 - Real.log (5 * Real.log 2) := by
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hLpos : 0 < Real.log 2 := by linarith
  obtain ⟨h4, h32⟩ := log_two_facts
  -- the product at 32
  have hW : -Real.log (W 32) ≤ 2 * Real.log 2 + 3073 / 13311 := by
    rw [W32]
    have h := Real.one_sub_inv_le_log_of_pos (x := 4 * (13311 / 65536 : ℝ)) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), h4] at h
    norm_num at h
    linarith
  -- the sum at 32
  have l2 := log_lb 2 1 (by norm_num)
  have l3 := log_lb 3 1 (by norm_num)
  have l5 := log_lb 5 2 (by norm_num)
  have l7 := log_lb 7 2 (by norm_num)
  have l11 := log_lb 11 3 (by norm_num)
  have l13 := log_lb 13 3 (by norm_num)
  have l17 := log_lb 17 4 (by norm_num)
  have l19 := log_lb 19 4 (by norm_num)
  have l23 := log_lb 23 4 (by norm_num)
  have l29 := log_lb 29 4 (by norm_num)
  have l31 := log_lb 31 4 (by norm_num)
  norm_num at l2 l3 l5 l7 l11 l13 l17 l19 l23 l29 l31
  have hA := A32
  have hD : (cM - A 32) / (5 * Real.log 2) ≤ -0.52 := by
    rw [div_le_iff₀ (by positivity)]
    unfold cM
    rw [hA]
    linarith
  have hΦ : Φ 32 = -Real.log (W 32) - Real.log (5 * Real.log 2) + (cM - A 32) / (5 * Real.log 2) +
      2 / 31 := by
    unfold Φ
    rw [show ((32 : ℕ) : ℝ) = 32 by norm_num, h32]
    norm_num
  rw [hΦ]
  linarith

end A214016Mertens

open A214016Mertens

theorem OMA.solution : OMA.R_oeis_a214016_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨10, fun k hk => ?_⟩
  have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hLpos : 0 < Real.log 2 := by linarith
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ (4 * k + 1) = N + 1 :=
    ⟨2 ^ (4 * k + 1) - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have hN32 : 32 ≤ N := by
    have : 2 ^ 6 ≤ 2 ^ (4 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hNR : (32 : ℝ) ≤ N := by exact_mod_cast hN32
  rw [hN]
  change 1 ≤ 8 * (k : ℝ) * W N
  have hWpos := W_pos N
  have hb := main_bound N hN32
  have hΦ := Φ32_le
  -- log N ≤ (4k+1) log 2
  have hNz : ((N : ℝ) + 1) = 2 ^ (4 * k + 1) := by exact_mod_cast hN.symm
  have hlogN : Real.log N ≤ (4 * (k : ℝ) + 1) * Real.log 2 := by
    have : Real.log N ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    rw [hNz, Real.log_pow] at this
    push_cast at this
    linarith
  have hL0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hloglog : Real.log (Real.log N) ≤ Real.log (4 * (k : ℝ) + 1) + Real.log (Real.log 2) := by
    rw [← Real.log_mul (by positivity) hLpos.ne']
    exact Real.log_le_log hL0 hlogN
  have h5 : Real.log (5 * Real.log 2) = Real.log 5 + Real.log (Real.log 2) :=
    Real.log_mul (by norm_num) hLpos.ne'
  -- log (8k) + log 5 - log (4k+1) ≥ 3 log 2 + 9/50
  have hratio : 3 * Real.log 2 + 9 / 50 ≤ Real.log (8 * (k : ℝ)) + Real.log 5 - Real.log (4 * (k : ℝ) + 1) := by
    have e : Real.log (8 * (k : ℝ)) + Real.log 5 - Real.log (4 * (k : ℝ) + 1) =
        Real.log (40 * (k : ℝ) / (4 * (k : ℝ) + 1)) := by
      rw [Real.log_div (by positivity) (by positivity), ← Real.log_mul (by positivity) (by norm_num)]
      ring_nf
    rw [e]
    have hge : (400 / 41 : ℝ) ≤ 40 * (k : ℝ) / (4 * (k : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have hlo : 3 * Real.log 2 + 9 / 50 ≤ Real.log (400 / 41) := by
      have h := Real.one_sub_inv_le_log_of_pos (x := (50 / 41 : ℝ)) (by norm_num)
      rw [show (400 / 41 : ℝ) = 8 * (50 / 41) by norm_num, Real.log_mul (by norm_num) (by norm_num), h8]
      norm_num at h
      linarith
    exact hlo.trans (Real.log_le_log (by norm_num) hge)
  -- assemble: log (8k W N) ≥ 0
  have hlog : 0 ≤ Real.log (8 * (k : ℝ) * W N) := by
    rw [Real.log_mul (by positivity) hWpos.ne']
    linarith
  exact (Real.log_nonneg_iff (by positivity)).1 hlog
