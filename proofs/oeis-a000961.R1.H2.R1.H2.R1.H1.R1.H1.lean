import OMAReductions.R_oeis_a000961_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a000961.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a000961.R1.H2.R1.H2.R1.H1.R1
-- Credit: @sturdy4days
-- H1 := ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → 2 ∉ s →     (∀ p ∈ s, p = 3 ∨ p % 3 = 2) → s.card ≤ 100000000000000 →     (∑ p ∈ s, 1 / (p : ℚ)) < 2.945

/-!
At exponent 81/80 the quotient of ζ by the L-series of χ modulo three
bounds the shifted prime sum in the desired residue class. Pairing terms
gives L ≥ 1/2. The factorial factorization bounds the cost of shifting
back to exponent one, and the cardinality assumption controls the tail.
-/
namespace PrimeMassModThree
open Finset Real Filter
open scoped Topology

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

-- Real version of https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/proofs/oeis-a084091.lean#L9 (via LTS Wiki)
private noncomputable def chi (n : ℕ) : ℝ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

private theorem chi_mul (m n : ℕ) : chi (m * n) = chi m * chi n := by
  have aux (i j : ℕ) (hi : i < 3) (hj : j < 3) : chi (i * j) = chi i * chi j := by
    interval_cases i <;> interval_cases j <;> norm_num [chi]
  have h := aux (m % 3) (n % 3) (by omega) (by omega)
  unfold chi at h ⊢
  rw [Nat.mul_mod]
  simpa only [Nat.mod_mod] using h

-- Adapted from https://github.com/lefttosolve2/open-math-agents/blob/3f346faa8727a8046dd7f574e07ab0fb4a74b095/proofs/Erdos1003.erdos_1003.variants.eps87.lean#L107-L110 (via LTS Wiki)
private noncomputable def weight : ℕ →*₀ ℝ where
  toFun n := (n : ℝ) ^ (-(81 / 80 : ℝ))
  map_zero' := by simp [Real.zero_rpow (by norm_num : -(81 / 80 : ℝ) ≠ 0)]
  map_one' := by simp
  map_mul' m n := by push_cast; exact Real.mul_rpow (by positivity) (by positivity)

private noncomputable def twist : ℕ →*₀ ℝ where
  toFun n := chi n * weight n
  map_zero' := by simp
  map_one' := by norm_num [chi]
  map_mul' m n := by rw [chi_mul, map_mul]; ring

private theorem weight_nonneg (n : ℕ) : 0 ≤ weight n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

private theorem weight_prime {p : ℕ} (hp : p.Prime) : weight p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
    (by norm_num : -(81 / 80 : ℝ) < 0)

private theorem summable_weight : Summable weight :=
  (Real.summable_nat_rpow (p := -(81 / 80 : ℝ))).mpr (by norm_num)

private theorem summable_twist : Summable (fun n => ‖twist n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ summable_weight
  intro n
  change ‖chi n * weight n‖ ≤ weight n
  rw [norm_mul, Real.norm_of_nonneg (weight_nonneg n)]
  apply mul_le_of_le_one_left (weight_nonneg n)
  unfold chi
  split_ifs <;> norm_num

private theorem twist_lower : 1 / 2 ≤ ∑' n, twist n := by
  have hlim := summable_twist.of_norm.hasSum.tendsto_sum_nat
  have hi : Tendsto (fun n : ℕ => 3 * (n+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 3 * (n+1); omega) tendsto_id
  apply ge_of_tendsto' (hlim.comp hi)
  intro n
  change 1 / 2 ≤ ∑ i ∈ range (3 * (n+1)), twist i
  induction n with
  | zero =>
    have h : weight 2 ≤ 1 / 2 := by
      change ((2 : ℕ) : ℝ) ^ (-(81 / 80 : ℝ)) ≤ 1 / 2
      push_cast
      calc
        _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := by rw [Real.rpow_neg_one, one_div]
    change 1 / 2 ≤ ∑ i ∈ range 3, twist i
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
    change 1 / 2 ≤ 0 + chi 0 * weight 0 + chi 1 * weight 1 + chi 2 * weight 2
    norm_num [chi]
    linarith
  | succ n ih =>
    let k := 3 * (n+1)
    have hm : weight (k+2) ≤ weight (k+1) := by
      apply Real.rpow_le_rpow_of_nonpos
      · positivity
      · exact_mod_cast (show k+1 ≤ k+2 by omega)
      · norm_num
    have h0 : chi k = 0 := by simp [chi, k]
    have h1 : chi (k+1) = 1 := by norm_num [chi, k, Nat.add_mod]
    have h2 : chi (k+2) = -1 := by norm_num [chi, k, Nat.add_mod]
    rw [show 3 * (n.succ+1) = k + 3 by unfold k; omega, sum_range_succ,
      sum_range_succ, sum_range_succ]
    change 1 / 2 ≤ (∑ i ∈ range k, twist i) + chi k * weight k +
      chi (k+1) * weight (k+1) + chi (k+2) * weight (k+2)
    rw [h0, h1, h2]
    change 1 / 2 ≤ ∑ i ∈ range k, twist i at ih
    linarith only [ih, hm]

private theorem ratio_ge_one {p : ℕ} (hp : p.Prime) :
    1 ≤ (1 - twist p) / (1 - weight p) := by
  rw [one_le_div (sub_pos.mpr (weight_prime hp))]
  apply sub_le_sub_left
  change chi p * weight p ≤ weight p
  apply mul_le_of_le_one_left (weight_nonneg p)
  unfold chi
  split_ifs <;> norm_num

private theorem ratio_ge_exp {p : ℕ} (hp : p.Prime) (hr : p % 3 = 2) :
    exp (2 * weight p) ≤ (1 - twist p) / (1 - weight p) := by
  apply (Real.le_log_iff_exp_le (zero_lt_one.trans_le (ratio_ge_one hp))).mp
  have ht : twist p = -weight p := by
    change chi p * weight p = -weight p
    norm_num [chi, hr]
  rw [ht, sub_neg_eq_add]
  have h := Real.sum_range_le_log_div (weight_nonneg p) (weight_prime hp) 1
  norm_num at h
  linarith only [h]

private theorem weighted_bound {N : ℕ} {s : Finset ℕ} (hs : s ⊆ N.primesLE)
    (hr : ∀ p ∈ s, p % 3 = 2) : 2 * (∑ p ∈ s, weight p) ≤ log 162 := by
  have hl := twist_lower
  have hpos : 0 < ∑' n, twist n := by linarith only [hl]
  have hz : ∑' n, weight n ≤ 81 := by
    refine (rpow_series_bound (show (1 : ℝ) < 81 / 80 by norm_num)).trans ?_
    norm_num
  have hlim := (EulerProduct.eulerProduct_completely_multiplicative
    (f := weight) summable_weight.norm).div
    (EulerProduct.eulerProduct_completely_multiplicative (f := twist) summable_twist) hpos.ne'
  have hquot : (∑' n, weight n) / (∑' n, twist n) ≤ 162 := by
    rw [div_le_iff₀ hpos]
    linarith only [hz, hl]
  apply (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 162)).mpr
  refine le_trans (ge_of_tendsto hlim ?_) hquot
  filter_upwards [eventually_gt_atTop N] with M hM
  have hsub : s ⊆ M.primesBelow := by
    intro p hp
    obtain ⟨hpn, hpp⟩ := Nat.mem_primesLE.mp (hs hp)
    exact Nat.mem_primesBelow.mpr ⟨hpn.trans_lt hM, hpp⟩
  simp only [Pi.div_apply]
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_div_distrib]
  simp only [inv_div_inv]
  refine le_trans (b := ∏ p ∈ s, (1 - twist p) / (1 - weight p)) ?_ ?_
  · apply prod_le_prod (fun p _ => Real.exp_nonneg _)
    exact fun p hp => ratio_ge_exp (Nat.prime_of_mem_primesLE (hs hp)) (hr p hp)
  · apply prod_le_prod_of_subset_of_one_le hsub
    · exact fun p hp => zero_le_one.trans (ratio_ge_one (Nat.prime_of_mem_primesLE (hs hp)))
    · exact fun p hp _ => ratio_ge_one (Nat.mem_primesBelow.mp hp).2

-- The same shift by a linear error as in our Agoh-Giuga R1.H2.R1.H3.R1.H2.R1.H2.R2.H3 proof.
private theorem shift {p : ℝ} (hp : 1 < p) :
    1 / p ≤ p ^ (-(81 / 80 : ℝ)) + (log p / p) / 80 := by
  have hpos := zero_lt_one.trans hp
  have hpow : p ^ (-(81 / 80 : ℝ)) = p⁻¹ * exp (log p * (-(1 / 80))) := by
    rw [show -(81 / 80 : ℝ) = -1 + -(1 / 80) by norm_num,
      Real.rpow_add hpos, Real.rpow_neg_one, Real.rpow_def_of_pos hpos]
  have hlin := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (log p * (-(1 / 80))))
    (inv_pos.mpr hpos).le
  rw [← hpow] at hlin
  simp only [div_eq_mul_inv] at hlin ⊢
  linarith only [hlin]

private theorem residue_bound {N : ℕ} (hN : N = 10 ^ 16) {s : Finset ℕ}
    (hs : s ⊆ N.primesLE) (hr : ∀ p ∈ s, p % 3 = 2) :
    ∑ p ∈ s, (1 : ℚ) / p < 303 / 100 := by
  have h10 : log 10 < 231 / 100 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 3 ^ 2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_three_lt_d9]
  have h162 : log 162 < 51 / 10 := by
    rw [show (162 : ℝ) = 2 * 3 ^ 4 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have h4 : log 4 < 14 / 10 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hN' : log N = 16 * log 10 := by
    rw [hN, Nat.cast_pow, Real.log_pow]
    norm_num
  have hlog : ∑ p ∈ s, log p / p ≤ log N + log 4 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs ?_) (sum_log_primes_div_le N)
    intro p hp _
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
      (Nat.cast_nonneg _)
  have hshift : ∑ p ∈ s, (1 : ℝ) / p ≤
      (∑ p ∈ s, weight p) + (∑ p ∈ s, log p / p) / 80 := by
    rw [Finset.sum_div, ← sum_add_distrib]
    exact sum_le_sum fun p hp => shift (by exact_mod_cast (Nat.prime_of_mem_primesLE (hs hp)).one_lt)
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  linarith only [h10, h162, h4, hN', hlog, hshift, weighted_bound hs hr]

private theorem small_bound {N : ℕ} (hN : N = 10 ^ 16) {s : Finset ℕ}
    (hp : ∀ p ∈ s, p.Prime) (h2 : 2 ∉ s) (hr : ∀ p ∈ s, p = 3 ∨ p % 3 = 2) :
    ∑ p ∈ s with p ≤ N, (1 : ℚ) / p < 303 / 100 + 1 / 3 - 1 / 2 := by
  let t := s.filter (fun p => p ≤ N)
  let A := N.primesLE.filter (fun p => p % 3 = 2)
  have hA := residue_bound hN (s := A) (filter_subset _ _) (fun p h => (mem_filter.mp h).2)
  have h2t : 2 ∉ t := fun h => h2 (mem_filter.mp h).1
  have h3A : 3 ∉ A := fun h => (by decide : ¬3 % 3 = 2) (mem_filter.mp h).2
  have hsub : insert 2 t ⊆ insert 3 A := by
    intro p h
    rcases mem_insert.mp h with rfl | ht
    · exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primesLE.mpr
        ⟨by rw [hN]; norm_num, Nat.prime_two⟩, by decide⟩)
    obtain ⟨hps,hpN⟩ := mem_filter.mp ht
    rcases hr p hps with rfl | hm
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpN,hp p hps⟩, hm⟩)
  have hle : (∑ p ∈ insert 2 t, (1 : ℚ) / p) ≤ ∑ p ∈ insert 3 A, (1 : ℚ) / p :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [sum_insert h2t, sum_insert h3A, Nat.cast_ofNat, Nat.cast_ofNat] at hle
  change ∑ p ∈ t, (1 : ℚ) / p < _
  linarith only [hle, hA]

private theorem tail_bound {N : ℕ} (hN : N = 10 ^ 16) {s : Finset ℕ}
    (hc : s.card ≤ 100000000000000) :
    ∑ p ∈ s with ¬p ≤ N, (1 : ℚ) / p ≤ 1 / 100 := by
  let t := s.filter (fun p => ¬p ≤ N)
  have hpos : (0 : ℚ) < N := by rw [hN]; positivity
  have hcard : (t.card : ℚ) ≤ 100000000000000 := by
    exact_mod_cast (card_le_card (filter_subset (fun p => ¬p ≤ N) s)).trans hc
  calc
    _ ≤ ∑ _p ∈ t, (1 : ℚ) / N := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hpos
        (by exact_mod_cast (lt_of_not_ge (mem_filter.mp hp).2).le)
    _ = (t.card : ℚ) * (1 / N) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 100000000000000 * (1 / (N : ℚ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 1 / 100 := by rw [hN]; norm_num

end PrimeMassModThree

open PrimeMassModThree Finset in
theorem OMA.solution : OMA.R_oeis_a000961_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro s hp h2 hr hc
  let N : ℕ := 10 ^ 16
  have hN : N = 10 ^ 16 := rfl
  rw [← sum_filter_add_sum_filter_not s (fun p => p ≤ N)]
  exact lt_of_lt_of_le (add_lt_add_of_lt_of_le (small_bound hN hp h2 hr)
    (tail_bound hN hc)) (by norm_num)
