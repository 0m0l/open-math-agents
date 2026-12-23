import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2

-- Step AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1.H2.R1.H2.R2.H3: hypothesis H3 of reduction AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1.H2.R1.H2.R2
-- Credit: @sturdy4days
-- H3 := ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p % 8 = 7 ∧ p ≤ 10^42) →     (∑ p ∈ s, (1:ℚ)/p) < 4

/-!
Compare the reciprocal sum with the Euler product at 1.01. The linear
loss is bounded via the factorization of N! and the Chebyshev estimate.
Removing the small primes outside the residue class then suffices.
-/
namespace AgohSeven
open Finset Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/proofs/Erdos1003.erdos_1003.variants.eps87.lean#L107-L110 (via LTS Wiki)
private noncomputable def naturalPower (s : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ s
  map_one' := by simp
  map_mul' m n := by push_cast; exact Real.mul_rpow (by positivity) (by positivity)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/proofs/Erdos1003.erdos_1003.variants.eps87.lean#L112-L113 (via LTS Wiki)
private noncomputable def smoothEuler (N : ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-s))⁻¹

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/proofs/Erdos1003.erdos_1003.variants.eps87.lean#L115-L122 (via LTS Wiki)
private theorem smoothEuler_hasSum (N : ℕ) {s : ℝ} (hs : 0 < s) :
    HasSum (fun m : N.smoothNumbers => ((m : ℕ) : ℝ) ^ (-s)) (smoothEuler N s) := by
  refine (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := naturalPower (-s)) ?_ N).2
  intro p hp
  change ‖(p : ℝ) ^ (-s)‖ < 1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/proofs/Erdos1003.erdos_1003.variants.eps87.lean#L140-L156 (via LTS Wiki)
private theorem rpow_series_bound {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
  have hsum := (Real.summable_nat_rpow (p := -s)).mpr (by linarith)
  have hAnti : AntitoneOn (fun t : ℝ => t ^ (-s)) (Set.Ici 1) := by
    intro m hm n hn hmn
    exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp hm]) hmn (by linarith)
  have hint : ∫ x in Set.Ioi (1 : ℝ), x ^ (-s) = 1 / (s - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -s < -1) zero_lt_one, Real.one_rpow]
    rw [show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg]
  have htail := AntitoneOn.tsum_comp_add_le_integral 1 (by simpa using hAnti)
    (by simpa using integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) zero_lt_one)
    (fun t ht => Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) (-s))
  have ht : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-s)) ≤ 1 / (s - 1) := by
    simpa [hint, Nat.add_assoc] using htail
  rw [← hsum.sum_add_tsum_nat_add 2]
  simpa [Finset.sum_range_succ, Real.zero_rpow (by linarith : -s ≠ 0)] using
    add_le_add_left ht (1 : ℝ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/proofs/Erdos1003.erdos_1003.variants.eps87.lean#L158-L165 (via LTS Wiki)
private theorem smoothEuler_base_le (N : ℕ) {s : ℝ} (hs : 1 < s) :
    smoothEuler N s ≤ 1 + 1 / (s - 1) := by
  have h := smoothEuler_hasSum N (zero_lt_one.trans hs)
  rw [← h.tsum_eq]
  apply le_trans _ (rpow_series_bound hs)
  exact h.summable.tsum_le_tsum_of_inj (fun n : N.smoothNumbers => n.val) Subtype.val_injective
    (fun _ _ => Real.rpow_nonneg (by positivity) _) (fun _ => le_rfl)
    ((Real.summable_nat_rpow (p := -s)).2 (by linarith))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/proofs/Erdos1003.erdos_1003.variants.eps87.lean#L167-L172 (via LTS Wiki)
private theorem smoothEuler_pos {N : ℕ} {s : ℝ} (hs : 0 < s) : 0 < smoothEuler N s := by
  apply Finset.prod_pos
  intro p hp
  have hp' := (Nat.mem_primesBelow.mp hp).2
  exact inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast hp'.one_lt) (by linarith)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/proofs/Erdos1003.erdos_1003.variants.eps87.lean#L174-L218 (via LTS Wiki)
private theorem sum_log_primes_div_le (N : ℕ) :
    ∑ p ∈ N.primesLE, log p / p ≤ log N + log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hfactor : log (N.factorial : ℝ) =
      ∑ p ∈ N.primesLE, ((N.factorial.factorization p : ℕ) : ℝ) * log p := by
    rw [Real.log_nat_eq_sum_factorization]
    apply Finsupp.sum_of_support_subset
    · intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩
    · intro p _
      simp
  have hterm (p : ℕ) (hp : p ∈ N.primesLE) : (N : ℝ) / p - 1 ≤ N.factorial.factorization p := by
    obtain ⟨hpN, hpp⟩ := Nat.mem_primesLE.mp hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hquot : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by
      exact_mod_cast Nat.lt_div_mul_add (a := N) hpp.pos
    have hfloor : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
      rw [div_sub_one hpR.ne', div_le_iff₀ hpR]
      linarith
    refine hfloor.trans ?_
    norm_cast
    rw [Nat.factorization_factorial hpp (Nat.lt_add_one (Nat.log p N))]
    have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
      exact mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le (Nat.log_pos hpp.one_lt hpN)⟩
    simpa using (Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1)
  have hsum : (∑ p ∈ N.primesLE, log p * ((N : ℝ) / p - 1)) ≤ log (N.factorial : ℝ) := by
    rw [hfactor]
    exact sum_le_sum (fun p hp => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hterm p hp)
        (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)))
  have hsplit : ∑ p ∈ N.primesLE, log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ N.primesLE, log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl (fun p _ => by ring)
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf : log (N.factorial : ℝ) ≤ N * log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) (by exact_mod_cast Nat.factorial_le_pow N)
  rw [hsplit] at hsum
  apply le_of_mul_le_mul_left _ hNr
  linarith only [hf, hth, hsum]

private theorem shifted_term {p : ℝ} (hp : 1 < p) :
    1 / p ≤ -log (1 - p ^ (-(101 / 100 : ℝ))) + (log p / p) / 100 := by
  have hpos := zero_lt_one.trans hp
  have hpow : p ^ (-(101 / 100 : ℝ)) = p⁻¹ * exp (log p * (-(1 / 100))) := by
    rw [show -(101 / 100 : ℝ) = -1 + -(1 / 100) by norm_num,
      Real.rpow_add hpos, Real.rpow_neg_one, Real.rpow_def_of_pos hpos]
  have hlin := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (log p * (-(1 / 100))))
    (inv_pos.mpr hpos).le
  rw [← hpow] at hlin
  have hlt := Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num : -(101 / 100 : ℝ) < 0)
  have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr hlt)
  simp only [div_eq_mul_inv] at hlin hlog ⊢
  linarith only [hlin, hlog]

private theorem sum_bound (N : ℕ) :
    ∑ p ∈ N.primesLE, (1 : ℝ) / p ≤ log 101 + (log N + log 4) / 100 := by
  have hE : smoothEuler (N + 1) (101 / 100) ≤ 101 := by
    convert smoothEuler_base_le (N + 1) (show (1 : ℝ) < 101 / 100 by norm_num) using 1
    norm_num
  have hpos : 0 < smoothEuler (N + 1) (101 / 100) := smoothEuler_pos (by norm_num)
  calc
    _ ≤ ∑ p ∈ N.primesLE, (-log (1 - (p : ℝ) ^ (-(101 / 100 : ℝ))) + (log p / p) / 100) :=
      sum_le_sum fun p hp => shifted_term (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt)
    _ = log (smoothEuler (N + 1) (101 / 100)) + (∑ p ∈ N.primesLE, log p / p) / 100 := by
      rw [sum_add_distrib, ← Finset.sum_div]
      unfold smoothEuler
      rw [Real.log_prod]
      · simp only [Real.log_inv, Nat.primesLE]
      · intro p hp
        have pp := (Nat.mem_primesBelow.mp hp).2
        exact inv_ne_zero (sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast pp.one_lt) (by norm_num : -(101/100 : ℝ) < 0)).ne')
    _ ≤ _ := add_le_add (Real.log_le_log hpos hE)
      (div_le_div_of_nonneg_right (sum_log_primes_div_le N) (by norm_num))

private theorem quantitative_bound (N : ℕ) (hN : N = 10 ^ 42) :
    ∑ p ∈ N.primesLE, (1 : ℚ) / p < 567 / 100 := by
  have h10 : log 10 < 231 / 100 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 3 ^ 2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_three_lt_d9]
  have h101 : log 101 < 463 / 100 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 101 / 10 ^ 2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
    norm_num at h
    linarith only [h, h10]
  have h4 : log 4 < 14 / 10 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hN' : log N = 42 * log 10 := by
    rw [hN, Nat.cast_pow, Real.log_pow]
    norm_num
  have h : ∑ p ∈ N.primesLE, (1 : ℝ) / p < 567 / 100 := by
    apply lt_of_le_of_lt (sum_bound N)
    linarith only [hN', h10, h101, h4]
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  exact h

private def excluded : Finset ℕ :=
  (Nat.primesLE 300).filter fun p => p % 8 ≠ 7

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem excluded_mass :
    (167 : ℚ) / 100 < ∑ p ∈ excluded, (1 : ℚ) / p := by
  decide +kernel

end AgohSeven

open AgohSeven Finset in
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2.H3 := by
  intro s hs
  let N : ℕ := 10 ^ 42
  have hN : 300 ≤ N := by decide
  have hdis : Disjoint s excluded := by
    apply disjoint_left.mpr
    intro p hp h
    exact (mem_filter.mp h).2 (hs p hp).2.1
  have hsub : s ∪ excluded ⊆ N.primesLE := by
    intro p hp
    rcases mem_union.mp hp with ha | hb
    · exact Nat.mem_primesLE.mpr ⟨(hs p ha).2.2, (hs p ha).1⟩
    · obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hb).1
      exact Nat.mem_primesLE.mpr ⟨hu.trans hN, hp⟩
  have hu : (∑ p ∈ s ∪ excluded, (1 : ℚ) / p) ≤ (∑ p ∈ N.primesLE, (1 : ℚ) / p) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [sum_union hdis] at hu
  linarith only [hu, quantitative_bound N rfl, excluded_mass]
