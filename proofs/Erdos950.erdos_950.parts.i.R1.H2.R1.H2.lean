import OMAReductions.R_Erdos950_erdos_950_parts_i_R1_H2_R1

/-!
# A logarithmic average for the cofinal upper bound in Erdős 950

Reorder the weighted sum of `f(n)/n` by the prime `p<n`. Its contribution
is bounded by `H_p/p`, since each summand is
`(1/(n-p) - 1/n)/p` and the finite harmonic sums telescope. For large
`p`, `H_p ≤ 1 + log p ≤ (1+η) log p`. The elementary upper half of
Mertens' first theorem then gives a logarithmic average upper bound
`(1+η) log X+O_η(1)`. An eventual lower bound `f(n)>1+2η` would violate
this estimate because the harmonic sum itself grows like `log X`.

The classical unweighted mean was recorded by Erdős, de Bruijn and
Turán in Erdős, *Problems and results on combinatorial number theory.
III*, §8, https://www.renyi.hu/~p_erdos/1977-27.pdf.
The short Mertens proof is adapted from @marcusbuffett's accepted
`Erdos955.erdos_955.variants.positive_density` proof, which credits
@senamakel's estimates in upstream PR #2394.
-/

open Finset Filter Real
open scoped Topology Nat.Prime

section Erdos950Cofinal

private lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

private lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

private lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

private lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤
      Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc
      (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

private lemma harmonic_mono : Monotone (fun n : ℕ => (harmonic n : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro n
  change (harmonic n : ℝ) ≤ (harmonic (n + 1) : ℝ)
  rw [harmonic_succ]
  push_cast
  exact le_add_of_nonneg_right (by positivity)

private lemma harmonic_nonnegative (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  simpa using harmonic_mono (Nat.zero_le n)

private lemma harmonic_row (p k : ℕ) (hp : 0 < p) :
    (∑ j ∈ range k, (1 : ℝ) / ((j : ℝ) + 1) / ((p : ℝ) + j + 1)) =
      ((harmonic p : ℝ) + (harmonic k : ℝ) - (harmonic (p + k) : ℝ)) / p := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hsum : p + k.succ = (p + k) + 1 := by omega
      rw [hsum, harmonic_succ k, harmonic_succ (p + k)]
      push_cast
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hpk0 : (p : ℝ) + k + 1 ≠ 0 := by positivity
      field_simp [hp0, hk0, hpk0] <;> ring

private lemma f_nonnegative (n : ℕ) : 0 ≤ Erdos950.f n := by
  unfold Erdos950.f
  refine Finset.sum_nonneg fun p hp => ?_
  have hpn := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hpn.le))

private lemma f_expand (N n : ℕ) (hn : n ∈ range (N + 1)) :
    Erdos950.f n / n =
      ∑ p ∈ Nat.primesLE N, if p < n then (1 : ℝ) / ((n : ℝ) - p) / n else 0 := by
  have hset : ((range n).filter (fun p : ℕ => Prime p)) =
      (Nat.primesLE N).filter (· < n) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primesLE, Nat.prime_iff]
    constructor
    · rintro ⟨hp, hpr⟩
      exact ⟨⟨by have := Finset.mem_range.mp hn; omega, hpr⟩, hp⟩
    · rintro ⟨⟨_, hpr⟩, hp⟩
      exact ⟨hp, hpr⟩
  unfold Erdos950.f
  rw [Finset.sum_div, hset, Finset.sum_filter]

private lemma single_prime_row (N p : ℕ) (hp : p ∈ Nat.primesLE N) :
    ∑ n ∈ range (N + 1), (if p < n then (1 : ℝ) / ((n : ℝ) - p) / n else 0)
      ≤ (harmonic p : ℝ) / p := by
  rw [← Finset.sum_filter]
  have hrow :
      (∑ n ∈ (range (N + 1)).filter (fun n => p < n),
          (1 : ℝ) / ((n : ℝ) - p) / n) =
      ∑ j ∈ range (N - p), (1 : ℝ) / ((j : ℝ) + 1) / ((p : ℝ) + j + 1) := by
    refine Finset.sum_bij (fun n _ => n - p - 1) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnN, hpn⟩ := Finset.mem_filter.mp hn
      have := Finset.mem_range.mp hnN
      exact Finset.mem_range.mpr (by omega)
    · intro n hn m hm he
      have hpn := (Finset.mem_filter.mp hn).2
      have hpm := (Finset.mem_filter.mp hm).2
      omega
    · intro j hj
      have := Finset.mem_range.mp hj
      exact ⟨p + j + 1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro n hn
      have hpn := (Finset.mem_filter.mp hn).2
      have hidx : p + (n - p - 1) + 1 = n := by omega
      have hr : (p : ℝ) + ((n - p - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hidx
      have hsub : (n : ℝ) - p = ((n - p - 1 : ℕ) : ℝ) + 1 := by linarith
      rw [hr, hsub]
  rw [hrow, harmonic_row p _ (Nat.mem_primesLE.mp hp).2.pos]
  exact div_le_div_of_nonneg_right (by
    have hm := harmonic_mono (show N - p ≤ p + (N - p) by omega)
    linarith) (Nat.cast_nonneg p)

private lemma weighted_sum_le (N : ℕ) :
    ∑ n ∈ range (N + 1), Erdos950.f n / n ≤ ∑ p ∈ Nat.primesLE N, (harmonic p : ℝ) / p := by
  calc
    _ = ∑ n ∈ range (N + 1),
        ∑ p ∈ Nat.primesLE N, if p < n then (1 : ℝ) / ((n : ℝ) - p) / n else 0 :=
      Finset.sum_congr rfl (f_expand N)
    _ = ∑ p ∈ Nat.primesLE N,
        ∑ n ∈ range (N + 1), if p < n then (1 : ℝ) / ((n : ℝ) - p) / n else 0 :=
      Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun p hp => single_prime_row N p hp

private lemma log_weighted_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ range (N + 1), Erdos950.f n / n ≤
      (1 + η) * Real.log N + C := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 (hlog.eventually_ge_atTop (1 / η))
  let K := ∑ p ∈ range L, (harmonic p : ℝ) / p
  have hscale : 0 ≤ 1 + η := by linarith
  refine ⟨(1 + η) * Real.log 4 + K, fun N => ?_⟩
  have hsmall : (∑ p ∈ Nat.primesLE N, if p < L then (harmonic p : ℝ) / p else 0) ≤ K := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    · intro p _ _
      exact div_nonneg (harmonic_nonnegative p) (Nat.cast_nonneg p)
  calc
    _ ≤ ∑ p ∈ Nat.primesLE N, (harmonic p : ℝ) / p := weighted_sum_le N
    _ ≤ ∑ p ∈ Nat.primesLE N,
        ((1 + η) * (Real.log p / p) + (if p < L then (harmonic p : ℝ) / p else 0)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Nat.mem_primesLE.mp hp).2
      have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      by_cases hpL : p < L
      · rw [if_pos hpL]
        exact le_add_of_nonneg_left (mul_nonneg hscale (div_nonneg hlogp (Nat.cast_nonneg p)))
      · rw [if_neg hpL, add_zero]
        have hlarge : (1 : ℝ) ≤ Real.log p * η :=
          (div_le_iff₀ hη).mp (hL p (Nat.le_of_not_gt hpL))
        have hH : (harmonic p : ℝ) ≤ (1 + η) * Real.log p :=
          (harmonic_le_one_add_log p).trans (by nlinarith)
        calc
          _ ≤ ((1 + η) * Real.log p) / p :=
            div_le_div_of_nonneg_right hH (Nat.cast_nonneg p)
          _ = _ := by ring
    _ = (1 + η) * (∑ p ∈ Nat.primesLE N, Real.log p / p) +
        ∑ p ∈ Nat.primesLE N, (if p < L then (harmonic p : ℝ) / p else 0) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (1 + η) * (Real.log N + Real.log 4) + K := by
      exact add_le_add (mul_le_mul_of_nonneg_left (sum_log_div_le_nat N) hscale) hsmall
    _ = _ := by ring

private lemma reciprocal_prefix (X : ℕ) :
    ∑ n ∈ range (X + 1), (1 : ℝ) / n = (harmonic X : ℝ) := by
  induction X with
  | zero => simp
  | succ X ih =>
      rw [Finset.sum_range_succ, ih, harmonic_succ]
      push_cast
      simp [one_div, Nat.succ_eq_add_one]

private lemma f_rat_cast (n : ℕ) :
    ((∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ) : ℚ) : ℝ) =
      Erdos950.f n := by
  unfold Erdos950.f
  push_cast
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp [Nat.prime_iff]

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_i_R1_H2_R1.H2 := by
  intro m hm N
  by_contra! bad
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let η : ℝ := (1 / (m : ℝ)) / 2
  have hη : 0 < η := by dsimp [η]; positivity
  let c : ℝ := 1 + 2 * η
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hbad (n : ℕ) (hn : N ≤ n) : c ≤ Erdos950.f n := by
    have h : ((1 + 1 / (m : ℚ) : ℚ) : ℝ) <
        ((∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr (bad n hn)
    rw [f_rat_cast] at h
    push_cast at h
    dsimp [c, η]
    linarith
  obtain ⟨C, hC⟩ := log_weighted_bound η hη
  let K := ∑ n ∈ range N, c / (n : ℝ)
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1
    (hlog.eventually_ge_atTop ((C + K + 1) / η))
  let X := max X₀ 1
  have hX : 1 ≤ X := le_max_right _ _
  have hX_large : C + K + 1 ≤ Real.log X * η :=
    (div_le_iff₀ hη).mp (hX₀ X (le_max_left _ _))
  have hsmall : (∑ n ∈ range (X + 1), (if n < N then c / (n : ℝ) else 0)) ≤ K := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    · intro n _ _
      exact div_nonneg hc (Nat.cast_nonneg n)
  have hlower : c * (harmonic X : ℝ) ≤ (∑ n ∈ range (X + 1), Erdos950.f n / n) + K := by
    calc
      _ = ∑ n ∈ range (X + 1), c / (n : ℝ) := by
        rw [← reciprocal_prefix, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ ∑ n ∈ range (X + 1), (Erdos950.f n / n + (if n < N then c / (n : ℝ) else 0)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hn : n < N
        · rw [if_pos hn]
          exact le_add_of_nonneg_left (div_nonneg (f_nonnegative n) (Nat.cast_nonneg n))
        · rw [if_neg hn, add_zero]
          exact div_le_div_of_nonneg_right (hbad n (Nat.le_of_not_gt hn)) (Nat.cast_nonneg n)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add le_rfl hsmall
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlogX : Real.log X ≤ (harmonic X : ℝ) :=
    (Real.log_le_log hX_pos (by exact_mod_cast Nat.le_succ X)).trans (log_add_one_le_harmonic X)
  have hcomparison : c * Real.log X ≤ (1 + η) * Real.log X + C + K :=
    ((mul_le_mul_of_nonneg_left hlogX hc).trans hlower).trans (add_le_add (hC X) le_rfl)
  dsimp [c] at hcomparison
  nlinarith

end Erdos950Cofinal
