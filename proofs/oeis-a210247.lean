import OMAStatements.S_oeis_a210247

/- Robert Israel's counterexample to Kurkov's conjecture (OEIS A210247, 2018).
First Lean disproof #28343, integer prefix computation #35792.
After 1000 pairs every further pair is nonpositive, so the even partial
sums themselves give an upper bound for the series. -/
namespace PairedPolylog
open OMA.S_oeis_a210247 Filter

private def increment (n k : ℕ) : ℤ :=
  ((2*k+2)^n : ℕ) - 3 * ((2*k+1)^n : ℕ)

private def numerator (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => 9 * numerator n k + increment n k

private noncomputable def prefixSum (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2*k), term n (i+1)

private lemma next_pair (n k : ℕ) :
    prefixSum n (k+1) = prefixSum n k + (increment n k : ℝ) / 9^(k+1) := by
  unfold prefixSum
  rw [show 2*(k+1) = 2*k+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [term, increment, pow_succ (-1/3 : ℝ), pow_mul (-1/3 : ℝ) 2 k,
    Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_succ, Nat.cast_mul]
  norm_num [show (-1/3 : ℝ)^2 = 1/9 by norm_num, div_pow, pow_succ (9 : ℝ) k]
  ring

private lemma scaled (n k : ℕ) : prefixSum n k = (numerator n k : ℝ) / 9^k := by
  induction k with
  | zero => simp [prefixSum, numerator]
  | succ k ih =>
    rw [next_pair, ih, numerator, Int.cast_add, Int.cast_mul, Int.cast_ofNat, pow_succ]
    field_simp

private lemma later (n k : ℕ) (hk : 1000 ≤ k)
    (hr : (2002:ℕ)^n ≤ 3 * 2001^n) : increment n k ≤ 0 := by
  have base : (2*k+2)*2001 ≤ 2002*(2*k+1) := by omega
  have p := Nat.pow_le_pow_left base n
  rw [mul_pow, mul_pow] at p
  have q := p.trans (Nat.mul_le_mul_right ((2*k+1)^n) hr)
  rw [mul_assoc, mul_comm (2001^n), ← mul_assoc] at q
  have h := Nat.le_of_mul_le_mul_right q (by positivity : 0 < 2001^n)
  unfold increment
  exact sub_nonpos.mpr (by exact_mod_cast h)

private lemma negative (n : ℕ) (hp : numerator n 1000 < 0)
    (hr : (2002:ℕ)^n ≤ 3 * 2001^n) : polylog n < 0 := by
  have hs : Summable (term n) :=
    summable_pow_mul_geometric_of_norm_lt_one n (r := (-1/3 : ℝ)) (by norm_num)
  have hs' := (summable_nat_add_iff 1).2 hs
  have ht : Tendsto (prefixSum n) atTop (nhds (polylog n)) :=
    hs'.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id)
  have bound : polylog n ≤ prefixSum n 1000 := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop 1000] with k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [next_pair]
      exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast later n k hk hr) (by positivity))).trans ih
  rw [scaled] at bound
  exact bound.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast hp) (by positivity))

set_option maxRecDepth 24576 in
private lemma signs : a 578 = -1 ∧ a 606 = -1 := by
  constructor
  · simp [a, negative 578 (by decide +kernel) (by decide +kernel)]
  · simp [a, negative 606 (by decide +kernel) (by decide +kernel)]

end PairedPolylog

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210247.main) := by
  intro claim
  have h := claim 578
  change OMA.S_oeis_a210247.a 606 = -OMA.S_oeis_a210247.a 578 at h
  rw [PairedPolylog.signs.1, PairedPolylog.signs.2] at h
  norm_num at h
