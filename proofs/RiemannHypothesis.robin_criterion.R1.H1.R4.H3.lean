import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H1_R4

-- Source: adapted from https://github.com/kimihiro64/Robin1984 (Apache-2.0)
-- Problem: Robin's Criterion for the Riemann Hypothesis — Step R1.H1.R4.H3 (7560 <= n < 720720)
-- Upstream: lefttosolve2/open-math-agents reductions/RiemannHypothesis.robin_criterion.R1.H1.R4.lean
-- Credit: @weiyuansuisuipingan
-- Target: OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R4.H3

namespace RobinH3Proof

open Real Filter Topology
open scoped ArithmeticFunction.sigma

/-! ### Part 1: Tight lower bound `89 / 50 < exp eulerMascheroniConstant` -/

lemma log_one_add_div_one_sub_lt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) < 2 * u / (1 - u ^ 2) := by
  let f : ℝ → ℝ := fun t => 2 * t / (1 - t ^ 2) - Real.log ((1 + t) / (1 - t))
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) u,
      HasDerivAt f (4 * t ^ 2 / (1 - t ^ 2) ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := lt_trans ht.2 hu1
    have h1mt : 0 < 1 - t := by linarith
    have h1pt : 0 < 1 + t := by linarith
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
    have hd1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa using hsq.const_sub (1 : ℝ)
    have hq1 : HasDerivAt (fun x : ℝ => 2 * x / (1 - x ^ 2))
        ((2 * (1 - t ^ 2) - (2 * t) * (-(2 * t))) / (1 - t ^ 2) ^ 2) t :=
      hd1.div hd2 (ne_of_gt h1mt2)
    have hd3 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hd4 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hq2 : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
        ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
      hd3.div hd4 (ne_of_gt h1mt)
    have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
        (((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) / ((1 + t) / (1 - t))) t :=
      hq2.log (ne_of_gt (div_pos h1pt h1mt))
    refine (hq1.sub hlog).congr_deriv ?_
    field_simp [ne_of_gt h1mt, ne_of_gt h1pt, ne_of_gt h1mt2]
    ring
  have hcont : ContinuousOn f (Set.Icc 0 u) := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have h1mt : 0 < 1 - t := by linarith
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
    have hc1 : ContinuousAt (fun x : ℝ => 2 * x / (1 - x ^ 2)) t :=
      (continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub (continuousAt_id.pow 2)) (ne_of_gt h1mt2)
    have hc2 : ContinuousAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) t :=
      ((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (ne_of_gt h1mt)).log
        (ne_of_gt (div_pos h1pt h1mt))
    exact (hc1.sub hc2).continuousWithinAt
  have hmono : StrictMonoOn f (Set.Icc 0 u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 u) hcont
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t ht).deriv]
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := lt_trans ht.2 hu1
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
    positivity
  have hlt : f 0 < f u := hmono ⟨le_refl 0, le_of_lt hu0⟩ ⟨le_of_lt hu0, le_refl u⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hlt
  dsimp [f] at hlt
  linarith

lemma log_succ_div_lt (n : ℕ) (hn : 1 ≤ n) :
    Real.log (((n : ℝ) + 1) / (n : ℝ)) < 1 / (2 * (n : ℝ)) + 1 / (2 * ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℝ := 1 / (2 * (n : ℝ) + 1)
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by
    dsimp [u]; rw [div_lt_one (by linarith)]; linarith
  have h1mu : 1 - u ≠ 0 := ne_of_gt (by linarith)
  have h1mu2 : 1 - u ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hratio : (1 + u) / (1 - u) = ((n : ℝ) + 1) / (n : ℝ) := by
    dsimp [u]; field_simp; ring
  have hrhs : 2 * u / (1 - u ^ 2) = 1 / (2 * (n : ℝ)) + 1 / (2 * ((n : ℝ) + 1)) := by
    have h1 : 1 - u ^ 2 = (4 * (n : ℝ) * ((n : ℝ) + 1)) / (2 * (n : ℝ) + 1) ^ 2 := by
      dsimp [u]; field_simp; ring
    rw [h1]
    dsimp [u]
    field_simp
    ring
  rw [← hratio, ← hrhs]
  exact log_one_add_div_one_sub_lt hu0 hu1

lemma gamma_gt_5768 : (5768 / 10000 : ℝ) < Real.eulerMascheroniConstant := by
  let a : ℕ → ℝ := fun n => (harmonic (n + 1) : ℝ) - Real.log (n + 1 : ℝ) - 1 / (2 * ((n + 1 : ℕ) : ℝ))
  have hmono : StrictMono a := by
    refine strictMono_nat_of_lt_succ (fun n => ?_)
    dsimp [a]
    have hn1 : 1 ≤ n + 1 := by omega
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hstep := log_succ_div_lt (n + 1) hn1
    have hlog : Real.log ((((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) =
        Real.log (((n + 1 + 1 : ℕ) : ℝ)) - Real.log ((n + 1 : ℕ) : ℝ) := by
      rw [Real.log_div (by positivity) (by positivity)]
      push_cast; ring_nf
    rw [hlog] at hstep
    have hharm : (harmonic (n + 1 + 1) : ℝ) = (harmonic (n + 1) : ℝ) + 1 / ((n + 1 + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]; push_cast; ring
    rw [hharm]
    push_cast at hstep ⊢
    have hhalf_step : 1 / ((n : ℝ) + 1 + 1) - 1 / (2 * ((n : ℝ) + 1 + 1)) =
        1 / (2 * ((n : ℝ) + 1 + 1)) := by
      have hne : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
    linarith
  have htend : Tendsto a atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h1 : Tendsto (fun n : ℕ => (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 Real.eulerMascheroniConstant) :=
      Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hhalf : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
        hdiv.const_mul (1 / 2 : ℝ)
      rw [mul_zero] at hhalf
      refine hhalf.congr (fun n => ?_)
      push_cast; field_simp
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr (fun n => ?_)
    dsimp [a]; push_cast; rfl
  have ha15 : a 15 < Real.eulerMascheroniConstant := by
    refine (hmono (Nat.lt_succ_self 15)).trans_le ?_
    exact hmono.monotone.ge_of_tendsto htend 16
  have hH16 : (harmonic 16 : ℚ) = 2436559 / 720720 := by
    simp only [harmonic_succ, harmonic_zero]
    norm_num
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  have ha15_eq : a 15 = (2436559 / 720720 : ℝ) - 4 * Real.log 2 - 1 / 32 := by
    dsimp [a]
    norm_num [hH16]
    exact hlog16
  have hlog2 := Real.log_two_lt_d9
  linarith

lemma exp_gamma_gt : (89 / 50 : ℝ) < Real.exp Real.eulerMascheroniConstant := by
  have h1 : Real.exp (5768 / 10000 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    Real.exp_lt_exp.mpr gamma_gt_5768
  have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5768 / 10000) 7
  simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_succ,
    Nat.factorial_zero] at h2
  norm_num at h2
  linarith

/-! ### Part 2: Split-exponential helper for rigorous `log (log L)` lower bounds -/

lemma exp_split_lt {k : ℕ} {r X : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hX : (27182818286 / 10000000000 : ℝ) ^ k *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 * (7 / 4320)) < X) :
    Real.exp ((k : ℝ) + r) < X := by
  rw [Real.exp_add]
  have hk : Real.exp (k : ℝ) ≤ (27182818286 / 10000000000 : ℝ) ^ k := by
    have hpow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    have he1 : Real.exp 1 ≤ (27182818286 / 10000000000 : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    rw [hpow]
    exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he1 k
  have hr : Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 +
      r ^ 6 * (7 / 4320) := by
    have hb := Real.exp_bound' hr0 hr1 (by norm_num : 0 < 6)
    simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_succ,
      Nat.factorial_zero] at hb
    norm_num at hb ⊢
    linarith
  have hr_pos : 0 ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 +
      r ^ 6 * (7 / 4320) := by positivity
  have hprod : Real.exp (k : ℝ) * Real.exp r ≤
      (27182818286 / 10000000000 : ℝ) ^ k *
        (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 * (7 / 4320)) :=
    mul_le_mul hk hr (le_of_lt (Real.exp_pos r)) (by positivity)
  linarith

lemma lt_log_of_exp_split {k : ℕ} {r X : ℝ} (hXpos : 0 < X) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hX : (27182818286 / 10000000000 : ℝ) ^ k *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 / 120 + r ^ 6 * (7 / 4320)) < X) :
    (k : ℝ) + r < Real.log X :=
  (Real.lt_log_iff_exp_lt hXpos).mpr (exp_split_lt hr0 hr1 hX)

/-! ### Part 3: Multiplicative divisor-sum bounds and 11-smooth branch-and-bound -/

lemma sigma_prime_pow_eq (p e : ℕ) (hp : p.Prime) :
    σ 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp]
  simp [Finset.sum_map]

lemma sigma_prime_pow_mul_sub_one (p e : ℕ) (hp : p.Prime) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  rw [sigma_prime_pow_eq p e hp]
  induction e with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one]
    have := hp.two_le
    omega
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hp1 : 1 ≤ p := hp.one_le
    have hmul : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p ^ (e + 2) := by
      have : p - 1 + 1 = p := Nat.sub_add_cancel hp1
      calc (p - 1) * p ^ (e + 1) + p ^ (e + 1)
          = (p - 1 + 1) * p ^ (e + 1) := by ring
        _ = p * p ^ (e + 1) := by rw [this]
        _ = p ^ (e + 2) := by rw [← pow_succ']
    have he2 : e + 1 + 1 = e + 2 := by omega
    rw [he2]
    omega

lemma sigma_prime_pow_le (p e : ℕ) (hp : p.Prime) :
    (p - 1) * σ 1 (p ^ e) ≤ p * p ^ e := by
  have h := sigma_prime_pow_mul_sub_one p e hp
  rw [pow_succ'] at h
  omega

lemma sigma_prime_pow_ge13 (p e : ℕ) (hp : p.Prime) (hp13 : 13 ≤ p) :
    12 * σ 1 (p ^ e) ≤ 13 * p ^ e := by
  have h1 := sigma_prime_pow_le p e hp
  have h2 : 12 * ((p - 1) * σ 1 (p ^ e)) ≤ 12 * (p * p ^ e) := Nat.mul_le_mul_left 12 h1
  have h3 : 12 * p ≤ 13 * (p - 1) := by omega
  have h4 : 12 * (p * p ^ e) ≤ 13 * (p - 1) * p ^ e := by
    calc 12 * (p * p ^ e) = (12 * p) * p ^ e := by ring
      _ ≤ (13 * (p - 1)) * p ^ e := Nat.mul_le_mul_right _ h3
  have h5 : (p - 1) * (12 * σ 1 (p ^ e)) ≤ (p - 1) * (13 * p ^ e) := by
    calc (p - 1) * (12 * σ 1 (p ^ e)) = 12 * ((p - 1) * σ 1 (p ^ e)) := by ring
      _ ≤ 13 * (p - 1) * p ^ e := le_trans h2 h4
      _ = (p - 1) * (13 * p ^ e) := by ring
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

/-- For `B ≥ 1` with all prime factors `≥ 13` and `B < 13 ^ (k + 1)`, `12^k * σ 1 B ≤ 13^k * B`. -/
lemma sigma_coprime13_bound :
    ∀ k B : ℕ, 0 < B → (∀ p : ℕ, p.Prime → p ∣ B → 13 ≤ p) → B < 13 ^ (k + 1) →
      12 ^ k * σ 1 B ≤ 13 ^ k * B := by
  intro k
  induction k with
  | zero =>
    intro B hB h13 hlt
    have hB1 : B = 1 := by
      by_contra hne
      have hp : B.minFac.Prime := Nat.minFac_prime hne
      have hdvd : B.minFac ∣ B := Nat.minFac_dvd B
      have hge := h13 B.minFac hp hdvd
      have hle : B.minFac ≤ B := Nat.le_of_dvd hB hdvd
      simp only [Nat.zero_add, pow_one] at hlt
      omega
    subst hB1
    simp
  | succ k ih =>
    intro B hB h13 hlt
    by_cases hB1 : B = 1
    · subst hB1
      simp only [ArithmeticFunction.sigma_one_apply, Nat.divisors_one, Finset.sum_singleton, mul_one]
      exact Nat.pow_le_pow_left (by omega) (k + 1)
    · set p := B.minFac
      have hp : p.Prime := Nat.minFac_prime hB1
      have hp_dvd : p ∣ B := Nat.minFac_dvd B
      have hp13 : 13 ≤ p := h13 p hp hp_dvd
      set e := B.factorization p
      have he_pos : 1 ≤ e :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, ne_of_gt hB⟩))
      set B' := B / p ^ e
      have hpe_dvd : p ^ e ∣ B := Nat.ordProj_dvd B p
      have hmul : p ^ e * B' = B := Nat.mul_div_cancel' hpe_dvd
      have hB'_pos : 0 < B' := by
        by_contra h0
        have hz : B' = 0 := Nat.eq_zero_of_not_pos h0
        rw [hz, mul_zero] at hmul; omega
      have hcop : Nat.Coprime (p ^ e) B' := by
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hp (ne_of_gt hB)
      have hB'_13 : ∀ q : ℕ, q.Prime → q ∣ B' → 13 ≤ q := fun q hq hqB' =>
        h13 q hq (dvd_trans hqB' ⟨p ^ e, by rw [mul_comm, hmul]⟩)
      have hpe_ge13 : 13 ≤ p ^ e := by
        calc 13 ≤ p := hp13
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
      have hB'_lt : B' < 13 ^ (k + 1) := by
        have h13B' : 13 * B' ≤ B := by
          calc 13 * B' ≤ p ^ e * B' := Nat.mul_le_mul_right B' hpe_ge13
            _ = B := hmul
        rw [pow_succ'] at hlt
        omega
      have hsig_mul : σ 1 B = σ 1 (p ^ e) * σ 1 B' := by
        rw [← hmul]
        exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
      have h1 := sigma_prime_pow_ge13 p e hp hp13
      have h2 := ih B' hB'_pos hB'_13 hB'_lt
      rw [hsig_mul, pow_succ', pow_succ']
      calc 12 * 12 ^ k * (σ 1 (p ^ e) * σ 1 B')
          = (12 * σ 1 (p ^ e)) * (12 ^ k * σ 1 B') := by ring
        _ ≤ (13 * p ^ e) * (13 ^ k * B') := Nat.mul_le_mul h1 h2
        _ = 13 * 13 ^ k * (p ^ e * B') := by ring
        _ = 13 * 13 ^ k * B := by rw [hmul]

/-- Constant-time upper bound on the number of prime factors `≥ 13` for `maxB < 720720`. -/
def bExp (maxB : ℕ) : ℕ :=
  if maxB < 13 then 0
  else if maxB < 169 then 1
  else if maxB < 2197 then 2
  else if maxB < 28561 then 3
  else if maxB < 371293 then 4
  else 5

lemma lt_pow_bExp {maxB : ℕ} (h : maxB < 720720) : maxB < 13 ^ (bExp maxB + 1) := by
  unfold bExp
  split_ifs <;> omega

/-- Branch-and-bound check over prime powers of a single prime `p`, with fuel `fuel`. -/
def checkPrimeLoop (p : ℕ) (next : ℕ → ℕ → Bool) (hi A sA : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, pe, spe =>
    if A * pe < hi then
      next (A * pe) (sA * spe) && checkPrimeLoop p next hi A sA fuel (pe * p) (spe * p + 1)
    else true

/-- Branch-and-bound checker at a given prime stage with pruning factor `tailN / tailD`. -/
def checkStage (p tailN tailD : ℕ) (next : ℕ → ℕ → Bool)
    (hi thrN thrD A sA : ℕ) : Bool :=
  let maxB := (hi - 1) / A
  let k := bExp maxB
  if sA * tailN * 13 ^ k * thrD < thrN * A * tailD * 12 ^ k then
    true
  else
    checkPrimeLoop p next hi A sA 20 1 1

/-- Leaf checker after all 5 primes `{2, 3, 5, 7, 11}` have been fixed. -/
def checkLeaf (lo hi thrN thrD A sA : ℕ) : Bool :=
  let maxB := (hi - 1) / A
  let k := bExp maxB
  if sA * 13 ^ k * thrD < thrN * A * 12 ^ k then
    true
  else
    decide (maxB * A < lo)

/-- Complete 11-smooth branch-and-bound checker for `[lo, hi)` against `thrN / thrD`. -/
def checkInterval (lo hi thrN thrD : ℕ) : Bool :=
  let s5 := checkLeaf lo hi thrN thrD
  let s4 := checkStage 11 11 10 s5 hi thrN thrD
  let s3 := checkStage 7 77 60 s4 hi thrN thrD
  let s2 := checkStage 5 77 48 s3 hi thrN thrD
  let s1 := checkStage 3 77 32 s2 hi thrN thrD
  checkStage 2 77 16 s1 hi thrN thrD 1 1

lemma checkPrimeLoop_sound {p : ℕ} (hp : p.Prime) {next : ℕ → ℕ → Bool} {hi A sA : ℕ} :
    ∀ (fuel e : ℕ),
      checkPrimeLoop p next hi A sA fuel (p ^ e) (σ 1 (p ^ e)) = true →
      ∀ d : ℕ, e ≤ d → d < e + fuel → A * p ^ d < hi →
      next (A * p ^ d) (sA * σ 1 (p ^ d)) = true := by
  intro fuel
  induction fuel with
  | zero => intro e _ d h1 h2; omega
  | succ fuel ih =>
    intro e hchk d hed hlt hAd
    unfold checkPrimeLoop at hchk
    have hAe : A * p ^ e < hi := by
      calc A * p ^ e ≤ A * p ^ d := Nat.mul_le_mul_left A (Nat.pow_le_pow_right hp.pos hed)
        _ < hi := hAd
    rw [if_pos hAe] at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hEq : d = e
    · subst hEq; exact hchk.1
    · have hspe : σ 1 (p ^ e) * p + 1 = σ 1 (p ^ (e + 1)) := by
        rw [sigma_prime_pow_eq p e hp, sigma_prime_pow_eq p (e + 1) hp, Finset.sum_mul]
        have hmul : ∑ i ∈ Finset.range (e + 1), p ^ i * p =
            ∑ i ∈ Finset.range (e + 1), p ^ (i + 1) :=
          Finset.sum_congr rfl (fun i _ => (pow_succ p i).symm)
        rw [hmul, Finset.sum_range_succ' (fun i => p ^ i) (e + 1), pow_zero]
      have hpow : p ^ e * p = p ^ (e + 1) := (pow_succ p e).symm
      rw [hpow, hspe] at hchk
      exact ih (e + 1) hchk.2 d (by omega) (by omega) hAd

lemma pow_ge_of_exp20 {p e : ℕ} (hp : 2 ≤ p) (hlt : p ^ e < 720720) : e < 20 := by
  by_contra hge
  have h20 : 20 ≤ e := by omega
  have h1 : 2 ^ 20 ≤ p ^ e :=
    le_trans (Nat.pow_le_pow_left hp 20) (Nat.pow_le_pow_right (by omega) h20)
  omega

/-- Soundness of `checkInterval`: if `checkInterval lo hi thrN thrD = true`, then every `n ∈ [lo, hi)`
satisfies `thrD * σ 1 n < thrN * n`. -/
lemma checkInterval_sound {lo hi thrN thrD : ℕ} (hhi : hi ≤ 720720) (_hthrD : 0 < thrD)
    (hchk : checkInterval lo hi thrN thrD = true) :
    ∀ n : ℕ, lo ≤ n → n < hi → 0 < n → thrD * σ 1 n < thrN * n := by
  intro n hlo hlt hn
  -- Factor out 2, 3, 5, 7, 11 successively
  set e2 := n.factorization 2
  set n1 := n / 2 ^ e2
  have h2_dvd : 2 ^ e2 ∣ n := Nat.ordProj_dvd n 2
  have hn_eq1 : 2 ^ e2 * n1 = n := Nat.mul_div_cancel' h2_dvd
  have hcop2 : Nat.Coprime (2 ^ e2) n1 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (ne_of_gt hn))).pow_left e2
  have hn1_pos : 0 < n1 := by
    by_contra h0; have hz : n1 = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hn_eq1; omega

  set e3 := n1.factorization 3
  set n2 := n1 / 3 ^ e3
  have h3_dvd : 3 ^ e3 ∣ n1 := Nat.ordProj_dvd n1 3
  have hn_eq2 : 3 ^ e3 * n2 = n1 := Nat.mul_div_cancel' h3_dvd
  have hcop3 : Nat.Coprime (3 ^ e3) n2 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_three (ne_of_gt hn1_pos))).pow_left e3
  have hn2_pos : 0 < n2 := by
    by_contra h0; have hz : n2 = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hn_eq2; omega

  set e5 := n2.factorization 5
  set n3 := n2 / 5 ^ e5
  have h5_dvd : 5 ^ e5 ∣ n2 := Nat.ordProj_dvd n2 5
  have hn_eq3 : 5 ^ e5 * n3 = n2 := Nat.mul_div_cancel' h5_dvd
  have hcop5 : Nat.Coprime (5 ^ e5) n3 :=
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) (ne_of_gt hn2_pos))).pow_left e5
  have hn3_pos : 0 < n3 := by
    by_contra h0; have hz : n3 = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hn_eq3; omega

  set e7 := n3.factorization 7
  set n4 := n3 / 7 ^ e7
  have h7_dvd : 7 ^ e7 ∣ n3 := Nat.ordProj_dvd n3 7
  have hn_eq4 : 7 ^ e7 * n4 = n3 := Nat.mul_div_cancel' h7_dvd
  have hcop7 : Nat.Coprime (7 ^ e7) n4 :=
    ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl (by decide : Nat.Prime 7) (ne_of_gt hn3_pos))).pow_left e7
  have hn4_pos : 0 < n4 := by
    by_contra h0; have hz : n4 = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hn_eq4; omega

  set e11 := n4.factorization 11
  set B := n4 / 11 ^ e11
  have h11_dvd : 11 ^ e11 ∣ n4 := Nat.ordProj_dvd n4 11
  have hn_eq5 : 11 ^ e11 * B = n4 := Nat.mul_div_cancel' h11_dvd
  have hcop11 : Nat.Coprime (11 ^ e11) B :=
    ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl (by decide : Nat.Prime 11) (ne_of_gt hn4_pos))).pow_left e11
  have hB_pos : 0 < B := by
    by_contra h0; have hz : B = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hn_eq5; omega

  -- All prime factors of B are ≥ 13
  have hB13 : ∀ q : ℕ, q.Prime → q ∣ B → 13 ≤ q := by
    intro q hq hqB
    have hq_n4 : q ∣ n4 := dvd_trans hqB ⟨11 ^ e11, by rw [mul_comm, hn_eq5]⟩
    have hq_n3 : q ∣ n3 := dvd_trans hq_n4 ⟨7 ^ e7, by rw [mul_comm, hn_eq4]⟩
    have hq_n2 : q ∣ n2 := dvd_trans hq_n3 ⟨5 ^ e5, by rw [mul_comm, hn_eq3]⟩
    have hq_n1 : q ∣ n1 := dvd_trans hq_n2 ⟨3 ^ e3, by rw [mul_comm, hn_eq2]⟩
    have hne2 : q ≠ 2 := fun h => by subst h; exact Nat.not_dvd_ordCompl Nat.prime_two (ne_of_gt hn) hq_n1
    have hne3 : q ≠ 3 := fun h => by subst h; exact Nat.not_dvd_ordCompl Nat.prime_three (ne_of_gt hn1_pos) hq_n2
    have hne5 : q ≠ 5 := fun h => by subst h; exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) (ne_of_gt hn2_pos) hq_n3
    have hne7 : q ≠ 7 := fun h => by subst h; exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 7) (ne_of_gt hn3_pos) hq_n4
    have hne11 : q ≠ 11 := fun h => by subst h; exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 11) (ne_of_gt hn4_pos) hqB
    by_contra hlt13
    have hle12 : q ≤ 12 := by omega
    interval_cases q
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
    · exact hne2 rfl
    · exact hne3 rfl
    · exact absurd hq (by decide)
    · exact hne5 rfl
    · exact absurd hq (by decide)
    · exact hne7 rfl
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
    · exact absurd hq (by decide)
    · exact hne11 rfl
    · exact absurd hq (by decide)

  -- Multiplicative σ equations
  have hsig0 : σ 1 n = σ 1 (2 ^ e2) * σ 1 n1 := by
    rw [← hn_eq1]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2
  have hsig1 : σ 1 n1 = σ 1 (3 ^ e3) * σ 1 n2 := by
    rw [← hn_eq2]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop3
  have hsig2 : σ 1 n2 = σ 1 (5 ^ e5) * σ 1 n3 := by
    rw [← hn_eq3]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop5
  have hsig3 : σ 1 n3 = σ 1 (7 ^ e7) * σ 1 n4 := by
    rw [← hn_eq4]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop7
  have hsig4 : σ 1 n4 = σ 1 (11 ^ e11) * σ 1 B := by
    rw [← hn_eq5]; exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop11

  -- Prime-power bounds
  have hp2 : 1 * σ 1 (2 ^ e2) ≤ 2 * 2 ^ e2 := sigma_prime_pow_le 2 e2 Nat.prime_two
  have hp3 : 2 * σ 1 (3 ^ e3) ≤ 3 * 3 ^ e3 := sigma_prime_pow_le 3 e3 Nat.prime_three
  have hp5 : 4 * σ 1 (5 ^ e5) ≤ 5 * 5 ^ e5 := sigma_prime_pow_le 5 e5 (by decide)
  have hp7 : 6 * σ 1 (7 ^ e7) ≤ 7 * 7 ^ e7 := sigma_prime_pow_le 7 e7 (by decide)
  have hp11 : 10 * σ 1 (11 ^ e11) ≤ 11 * 11 ^ e11 := sigma_prime_pow_le 11 e11 (by decide)

  -- Accumulator values at each level
  set A0 := 1
  set A1 := A0 * 2 ^ e2
  set A2 := A1 * 3 ^ e3
  set A3 := A2 * 5 ^ e5
  set A4 := A3 * 7 ^ e7
  set A5 := A4 * 11 ^ e11
  set S0 := 1
  set S1 := S0 * σ 1 (2 ^ e2)
  set S2 := S1 * σ 1 (3 ^ e3)
  set S3 := S2 * σ 1 (5 ^ e5)
  set S4 := S3 * σ 1 (7 ^ e7)
  set S5 := S4 * σ 1 (11 ^ e11)

  have hA0_pos : 0 < A0 := by omega
  have hA1_pos : 0 < A1 := Nat.mul_pos hA0_pos (by positivity)
  have hA2_pos : 0 < A2 := Nat.mul_pos hA1_pos (by positivity)
  have hA3_pos : 0 < A3 := Nat.mul_pos hA2_pos (by positivity)
  have hA4_pos : 0 < A4 := Nat.mul_pos hA3_pos (by positivity)
  have hA5_pos : 0 < A5 := Nat.mul_pos hA4_pos (by positivity)

  have hn_A0 : n = A0 * n := by ring
  have hn_A1 : n = A1 * n1 := by dsimp [A1, A0]; rw [one_mul, hn_eq1]
  have hn_A2 : n = A2 * n2 := by dsimp [A2]; rw [mul_assoc, hn_eq2, ← hn_A1]
  have hn_A3 : n = A3 * n3 := by dsimp [A3]; rw [mul_assoc, hn_eq3, ← hn_A2]
  have hn_A4 : n = A4 * n4 := by dsimp [A4]; rw [mul_assoc, hn_eq4, ← hn_A3]
  have hn_A5 : n = A5 * B := by dsimp [A5]; rw [mul_assoc, hn_eq5, ← hn_A4]

  have hS_full : σ 1 n = S5 * σ 1 B := by
    dsimp [S5, S4, S3, S2, S1, S0]; rw [hsig0, hsig1, hsig2, hsig3, hsig4]; ring

  -- Helper: given an upper bound on `B` from `n = A * R < hi` and a tail ratio bound
  have hB_bound : ∀ {A R : ℕ}, 0 < A → n = A * R → B ≤ R →
      12 ^ bExp ((hi - 1) / A) * σ 1 B ≤ 13 ^ bExp ((hi - 1) / A) * B := by
    intro A R hAp hnAR hBR
    have hR_le : R ≤ (hi - 1) / A := by
      rw [Nat.le_div_iff_mul_le hAp]
      have : A * R ≤ hi - 1 := by omega
      linarith
    have hmax_lt : (hi - 1) / A < 720720 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hB_lt : B < 13 ^ (bExp ((hi - 1) / A) + 1) :=
      lt_of_le_of_lt (le_trans hBR hR_le) (lt_pow_bExp hmax_lt)
    exact sigma_coprime13_bound (bExp ((hi - 1) / A)) B hB_pos hB13 hB_lt

  -- Helper: from a pruned stage inequality `S * tailN * 13^k * thrD < thrN * A * tailD * 12^k`
  -- plus `tailD * (σ 1 R) * 12^k ≤ tailN * R * 13^k`, deduce `thrD * σ 1 n < thrN * n`
  have hPrune : ∀ {A R S tailN tailD k : ℕ},
      0 < tailN → 0 < tailD → n = A * R → σ 1 n = S * σ 1 R →
      tailD * 12 ^ k * σ 1 R ≤ tailN * 13 ^ k * R →
      S * tailN * 13 ^ k * thrD < thrN * A * tailD * 12 ^ k →
      thrD * σ 1 n < thrN * n := by
    intro A R S tailN tailD k htn htd hnAR hSR htail hlt_st
    have hfactor : 0 < tailN * 13 ^ k * (tailD * 12 ^ k) := by positivity
    have hmul_lhs : (tailN * 13 ^ k * (tailD * 12 ^ k)) * (thrD * σ 1 n) ≤
        (S * tailN * 13 ^ k * thrD) * (tailN * 13 ^ k * R) := by
      rw [hSR]
      calc (tailN * 13 ^ k * (tailD * 12 ^ k)) * (thrD * (S * σ 1 R))
          = (S * tailN * 13 ^ k * thrD) * (tailD * 12 ^ k * σ 1 R) := by ring
        _ ≤ (S * tailN * 13 ^ k * thrD) * (tailN * 13 ^ k * R) :=
            Nat.mul_le_mul_left _ htail
    have hR_pos : 0 < R := by
      by_contra h0; have : R = 0 := by omega
      rw [this, mul_zero] at hnAR; omega
    have hmul_lt : (S * tailN * 13 ^ k * thrD) * (tailN * 13 ^ k * R) <
        (thrN * A * tailD * 12 ^ k) * (tailN * 13 ^ k * R) :=
      Nat.mul_lt_mul_of_pos_right hlt_st (by positivity)
    have hmul_rhs : (thrN * A * tailD * 12 ^ k) * (tailN * 13 ^ k * R) =
        (tailN * 13 ^ k * (tailD * 12 ^ k)) * (thrN * n) := by
      rw [hnAR]; ring
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul_lhs (hmul_rhs ▸ hmul_lt))

  -- Tail divisibility inequalities `B ≤ R`
  have hB_le_n4 : B ≤ n4 := by rw [← hn_eq5]; exact Nat.le_mul_of_pos_left B (by positivity)
  have hB_le_n3 : B ≤ n3 := le_trans hB_le_n4 (by rw [← hn_eq4]; exact Nat.le_mul_of_pos_left n4 (by positivity))
  have hB_le_n2 : B ≤ n2 := le_trans hB_le_n3 (by rw [← hn_eq3]; exact Nat.le_mul_of_pos_left n3 (by positivity))
  have hB_le_n1 : B ≤ n1 := le_trans hB_le_n2 (by rw [← hn_eq2]; exact Nat.le_mul_of_pos_left n2 (by positivity))
  have hB_le_n  : B ≤ n  := le_trans hB_le_n1 (by rw [← hn_eq1]; exact Nat.le_mul_of_pos_left n1 (by positivity))

  -- Unwind the 5 stages of `checkInterval`
  dsimp only [checkInterval, checkStage] at hchk
  -- Stage 0 (prime 2, tail 77/16)
  split_ifs at hchk with hP0
  · have hB0 := hB_bound hA0_pos hn_A0 hB_le_n
    have htail0 : 16 * 12 ^ bExp ((hi - 1) / A0) * σ 1 n ≤ 77 * 13 ^ bExp ((hi - 1) / A0) * n := by
      have hprod : (1 * 2 * 4 * 6 * 10) * (12 ^ bExp ((hi - 1) / A0) * σ 1 n) ≤
          (2 * 3 * 5 * 7 * 11) * (13 ^ bExp ((hi - 1) / A0) * n) := by
        rw [hS_full]; dsimp [S5, S4, S3, S2, S1, S0]; rw [hn_A5]; dsimp [A5, A4, A3, A2, A1, A0]
        calc (1 * 2 * 4 * 6 * 10) * (12 ^ bExp ((hi - 1) / 1) *
              (1 * σ 1 (2 ^ e2) * σ 1 (3 ^ e3) * σ 1 (5 ^ e5) * σ 1 (7 ^ e7) * σ 1 (11 ^ e11) * σ 1 B))
            = (1 * σ 1 (2 ^ e2)) * (2 * σ 1 (3 ^ e3)) * (4 * σ 1 (5 ^ e5)) *
              (6 * σ 1 (7 ^ e7)) * (10 * σ 1 (11 ^ e11)) * (12 ^ bExp ((hi - 1) / 1) * σ 1 B) := by ring
          _ ≤ (2 * 2 ^ e2) * (3 * 3 ^ e3) * (5 * 5 ^ e5) *
              (7 * 7 ^ e7) * (11 * 11 ^ e11) * (13 ^ bExp ((hi - 1) / 1) * B) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul hp2 hp3) hp5) hp7) hp11) hB0
          _ = (2 * 3 * 5 * 7 * 11) * (13 ^ bExp ((hi - 1) / 1) *
              (1 * 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * B)) := by ring
      have h30 : 30 * (16 * 12 ^ bExp ((hi - 1) / A0) * σ 1 n) ≤
          30 * (77 * 13 ^ bExp ((hi - 1) / A0) * n) := by
        calc 30 * (16 * 12 ^ bExp ((hi - 1) / A0) * σ 1 n)
            = (1 * 2 * 4 * 6 * 10) * (12 ^ bExp ((hi - 1) / A0) * σ 1 n) := by ring
          _ ≤ (2 * 3 * 5 * 7 * 11) * (13 ^ bExp ((hi - 1) / A0) * n) := hprod
          _ = 30 * (77 * 13 ^ bExp ((hi - 1) / A0) * n) := by ring
      exact Nat.le_of_mul_le_mul_left h30 (by omega)
    exact hPrune (by omega) (by omega) hn_A0 (by ring : σ 1 n = S0 * σ 1 n) htail0 hP0
  · have hA1_lt : A1 < hi := by
      have : A1 ≤ n := by rw [hn_A1]; exact Nat.le_mul_of_pos_right A1 hn1_pos
      omega
    have he2_lt : e2 < 20 := pow_ge_of_exp20 (p := 2) (by omega) (by dsimp [A1, A0] at hA1_lt; omega)
    have hchk1 := checkPrimeLoop_sound Nat.prime_two 20 0
      (by simpa using hchk) e2 (Nat.zero_le _) (by omega) hA1_lt
    dsimp only [checkStage] at hchk1
    -- Stage 1 (prime 3, tail 77/32)
    split_ifs at hchk1 with hP1
    · have hB1 := hB_bound hA1_pos hn_A1 hB_le_n1
      have htail1 : 32 * 12 ^ bExp ((hi - 1) / A1) * σ 1 n1 ≤ 77 * 13 ^ bExp ((hi - 1) / A1) * n1 := by
        have hprod : (2 * 4 * 6 * 10) * (12 ^ bExp ((hi - 1) / A1) * σ 1 n1) ≤
            (3 * 5 * 7 * 11) * (13 ^ bExp ((hi - 1) / A1) * n1) := by
          rw [hsig1, hsig2, hsig3, hsig4, ← hn_eq2, ← hn_eq3, ← hn_eq4, ← hn_eq5]
          calc (2 * 4 * 6 * 10) * (12 ^ bExp ((hi - 1) / A1) *
                (σ 1 (3 ^ e3) * (σ 1 (5 ^ e5) * (σ 1 (7 ^ e7) * (σ 1 (11 ^ e11) * σ 1 B)))))
              = (2 * σ 1 (3 ^ e3)) * (4 * σ 1 (5 ^ e5)) * (6 * σ 1 (7 ^ e7)) *
                (10 * σ 1 (11 ^ e11)) * (12 ^ bExp ((hi - 1) / A1) * σ 1 B) := by ring
            _ ≤ (3 * 3 ^ e3) * (5 * 5 ^ e5) * (7 * 7 ^ e7) *
                (11 * 11 ^ e11) * (13 ^ bExp ((hi - 1) / A1) * B) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul hp3 hp5) hp7) hp11) hB1
            _ = (3 * 5 * 7 * 11) * (13 ^ bExp ((hi - 1) / A1) *
                (3 ^ e3 * (5 ^ e5 * (7 ^ e7 * (11 ^ e11 * B))))) := by ring
        have h15 : 15 * (32 * 12 ^ bExp ((hi - 1) / A1) * σ 1 n1) ≤
            15 * (77 * 13 ^ bExp ((hi - 1) / A1) * n1) := by
          calc 15 * (32 * 12 ^ bExp ((hi - 1) / A1) * σ 1 n1)
              = (2 * 4 * 6 * 10) * (12 ^ bExp ((hi - 1) / A1) * σ 1 n1) := by ring
            _ ≤ (3 * 5 * 7 * 11) * (13 ^ bExp ((hi - 1) / A1) * n1) := hprod
            _ = 15 * (77 * 13 ^ bExp ((hi - 1) / A1) * n1) := by ring
        exact Nat.le_of_mul_le_mul_left h15 (by omega)
      exact hPrune (by omega) (by omega) hn_A1 (by rw [hsig0]; ring) htail1 hP1
    · have hA2_lt : A2 < hi := by
        have : A2 ≤ n := by rw [hn_A2]; exact Nat.le_mul_of_pos_right A2 hn2_pos
        omega
      have he3_lt : e3 < 20 := pow_ge_of_exp20 (p := 3) (by omega)
        (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hA1_pos) (lt_of_lt_of_le hA2_lt hhi))
      have hchk2 := checkPrimeLoop_sound Nat.prime_three 20 0
        (by simpa using hchk1) e3 (Nat.zero_le _) (by omega) hA2_lt
      dsimp only [checkStage] at hchk2
      -- Stage 2 (prime 5, tail 77/48)
      split_ifs at hchk2 with hP2
      · have hB2 := hB_bound hA2_pos hn_A2 hB_le_n2
        have htail2 : 48 * 12 ^ bExp ((hi - 1) / A2) * σ 1 n2 ≤ 77 * 13 ^ bExp ((hi - 1) / A2) * n2 := by
          have hprod : (4 * 6 * 10) * (12 ^ bExp ((hi - 1) / A2) * σ 1 n2) ≤
              (5 * 7 * 11) * (13 ^ bExp ((hi - 1) / A2) * n2) := by
            rw [hsig2, hsig3, hsig4, ← hn_eq3, ← hn_eq4, ← hn_eq5]
            calc (4 * 6 * 10) * (12 ^ bExp ((hi - 1) / A2) *
                  (σ 1 (5 ^ e5) * (σ 1 (7 ^ e7) * (σ 1 (11 ^ e11) * σ 1 B))))
                = (4 * σ 1 (5 ^ e5)) * (6 * σ 1 (7 ^ e7)) *
                  (10 * σ 1 (11 ^ e11)) * (12 ^ bExp ((hi - 1) / A2) * σ 1 B) := by ring
              _ ≤ (5 * 5 ^ e5) * (7 * 7 ^ e7) *
                  (11 * 11 ^ e11) * (13 ^ bExp ((hi - 1) / A2) * B) :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp5 hp7) hp11) hB2
              _ = (5 * 7 * 11) * (13 ^ bExp ((hi - 1) / A2) *
                  (5 ^ e5 * (7 ^ e7 * (11 ^ e11 * B)))) := by ring
          have h5 : 5 * (48 * 12 ^ bExp ((hi - 1) / A2) * σ 1 n2) ≤
              5 * (77 * 13 ^ bExp ((hi - 1) / A2) * n2) := by
            calc 5 * (48 * 12 ^ bExp ((hi - 1) / A2) * σ 1 n2)
                = (4 * 6 * 10) * (12 ^ bExp ((hi - 1) / A2) * σ 1 n2) := by ring
              _ ≤ (5 * 7 * 11) * (13 ^ bExp ((hi - 1) / A2) * n2) := hprod
              _ = 5 * (77 * 13 ^ bExp ((hi - 1) / A2) * n2) := by ring
          exact Nat.le_of_mul_le_mul_left h5 (by omega)
        exact hPrune (by omega) (by omega) hn_A2
          (by rw [hsig0, hsig1]; ring) htail2 hP2
      · have hA3_lt : A3 < hi := by
          have : A3 ≤ n := by rw [hn_A3]; exact Nat.le_mul_of_pos_right A3 hn3_pos
          omega
        have he5_lt : e5 < 20 := pow_ge_of_exp20 (p := 5) (by omega)
          (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hA2_pos) (lt_of_lt_of_le hA3_lt hhi))
        have hchk3 := checkPrimeLoop_sound (by decide : Nat.Prime 5) 20 0
          (by simpa using hchk2) e5 (Nat.zero_le _) (by omega) hA3_lt
        dsimp only [checkStage] at hchk3
        -- Stage 3 (prime 7, tail 77/60)
        split_ifs at hchk3 with hP3
        · have hB3 := hB_bound hA3_pos hn_A3 hB_le_n3
          have htail3 : 60 * 12 ^ bExp ((hi - 1) / A3) * σ 1 n3 ≤ 77 * 13 ^ bExp ((hi - 1) / A3) * n3 := by
            rw [hsig3, hsig4, ← hn_eq4, ← hn_eq5]
            calc 60 * 12 ^ bExp ((hi - 1) / A3) * (σ 1 (7 ^ e7) * (σ 1 (11 ^ e11) * σ 1 B))
                = (6 * σ 1 (7 ^ e7)) * (10 * σ 1 (11 ^ e11)) * (12 ^ bExp ((hi - 1) / A3) * σ 1 B) := by ring
              _ ≤ (7 * 7 ^ e7) * (11 * 11 ^ e11) * (13 ^ bExp ((hi - 1) / A3) * B) :=
                  Nat.mul_le_mul (Nat.mul_le_mul hp7 hp11) hB3
              _ = 77 * 13 ^ bExp ((hi - 1) / A3) * (7 ^ e7 * (11 ^ e11 * B)) := by ring
          exact hPrune (by omega) (by omega) hn_A3
            (by rw [hsig0, hsig1, hsig2]; ring) htail3 hP3
        · have hA4_lt : A4 < hi := by
            have : A4 ≤ n := by rw [hn_A4]; exact Nat.le_mul_of_pos_right A4 hn4_pos
            omega
          have he7_lt : e7 < 20 := pow_ge_of_exp20 (p := 7) (by omega)
            (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hA3_pos) (lt_of_lt_of_le hA4_lt hhi))
          have hchk4 := checkPrimeLoop_sound (by decide : Nat.Prime 7) 20 0
            (by simpa using hchk3) e7 (Nat.zero_le _) (by omega) hA4_lt
          dsimp only [checkStage] at hchk4
          -- Stage 4 (prime 11, tail 11/10)
          split_ifs at hchk4 with hP4
          · have hB4 := hB_bound hA4_pos hn_A4 hB_le_n4
            have htail4 : 10 * 12 ^ bExp ((hi - 1) / A4) * σ 1 n4 ≤ 11 * 13 ^ bExp ((hi - 1) / A4) * n4 := by
              rw [hsig4, ← hn_eq5]
              calc 10 * 12 ^ bExp ((hi - 1) / A4) * (σ 1 (11 ^ e11) * σ 1 B)
                  = (10 * σ 1 (11 ^ e11)) * (12 ^ bExp ((hi - 1) / A4) * σ 1 B) := by ring
                _ ≤ (11 * 11 ^ e11) * (13 ^ bExp ((hi - 1) / A4) * B) :=
                    Nat.mul_le_mul hp11 hB4
                _ = 11 * 13 ^ bExp ((hi - 1) / A4) * (11 ^ e11 * B) := by ring
            exact hPrune (by omega) (by omega) hn_A4
              (by rw [hsig0, hsig1, hsig2, hsig3]; ring) htail4 hP4
          · have hA5_lt : A5 < hi := by
              have : A5 ≤ n := by rw [hn_A5]; exact Nat.le_mul_of_pos_right A5 hB_pos
              omega
            have he11_lt : e11 < 20 := pow_ge_of_exp20 (p := 11) (by omega)
              (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hA4_pos) (lt_of_lt_of_le hA5_lt hhi))
            have hchk5 := checkPrimeLoop_sound (by decide : Nat.Prime 11) 20 0
              (by simpa using hchk4) e11 (Nat.zero_le _) (by omega) hA5_lt
            -- Leaf stage
            dsimp only [checkLeaf] at hchk5
            split_ifs at hchk5 with hP5
            · have hB5 := hB_bound hA5_pos hn_A5 (le_refl B)
              have htail5 : 1 * 12 ^ bExp ((hi - 1) / A5) * σ 1 B ≤ 1 * 13 ^ bExp ((hi - 1) / A5) * B := by
                simpa using hB5
              have hP5' : S5 * 1 * 13 ^ bExp ((hi - 1) / A5) * thrD <
                  thrN * A5 * 1 * 12 ^ bExp ((hi - 1) / A5) := by
                simpa [A5, S5, S4, S3, S2, S1, S0] using hP5
              exact hPrune (by omega) (by omega) hn_A5 hS_full htail5 hP5'
            · simp only [decide_eq_true_eq] at hchk5
              have hchk5' : (hi - 1) / A5 * A5 < lo := by simpa [A5] using hchk5
              have hBle : B ≤ (hi - 1) / A5 := by
                rw [Nat.le_div_iff_mul_le hA5_pos]
                have : A5 * B ≤ hi - 1 := by omega
                linarith
              have hnle : n ≤ (hi - 1) / A5 * A5 := by
                rw [hn_A5, mul_comm]; exact Nat.mul_le_mul_right A5 hBle
              omega

/-! ### Part 4: Combine for `5040 < n < 7560` -/

lemma robin_interval_bridge {lo hi thrN thrD : ℕ} (hhi : hi ≤ 720720) (hlo3 : 3 ≤ lo)
    (hthrD : 0 < thrD) (hchk : checkInterval lo hi thrN thrD = true)
    (hloglog : (thrN : ℝ) / (thrD : ℝ) ≤ (89 / 50 : ℝ) * Real.log (Real.log (lo : ℝ))) :
    ∀ n : ℕ, lo ≤ n → n < hi →
      (σ 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  intro n hlo hlt
  have hn_pos : 0 < n := by omega
  have hnat := checkInterval_sound hhi hthrD hchk n hlo hlt hn_pos
  have hrat : (σ 1 n : ℝ) < ((thrN : ℝ) / (thrD : ℝ)) * (n : ℝ) := by
    have hD : (0 : ℝ) < thrD := by exact_mod_cast hthrD
    rw [div_mul_eq_mul_div, lt_div_iff₀ hD]
    have hcast : (thrD : ℝ) * (σ 1 n : ℝ) < (thrN : ℝ) * (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hlo_gt1 : (1 : ℝ) < Real.log (lo : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have h3 : (3 : ℝ) ≤ lo := by exact_mod_cast hlo3
    linarith [Real.exp_one_lt_three]
  have hlog_mono : Real.log (lo : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hlo)
  have hloglog_mono : Real.log (Real.log (lo : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by linarith) hlog_mono
  have hloglog_pos : 0 < Real.log (Real.log (lo : ℝ)) := Real.log_pos hlo_gt1
  have heg := exp_gamma_gt
  have h1 : (thrN : ℝ) / (thrD : ℝ) <
      Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) := by
    have hstep : (89 / 50 : ℝ) * Real.log (Real.log (lo : ℝ)) <
        Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) := by
      calc (89 / 50 : ℝ) * Real.log (Real.log (lo : ℝ))
          < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (lo : ℝ)) :=
            mul_lt_mul_of_pos_right heg hloglog_pos
        _ ≤ Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hloglog_mono (le_of_lt (Real.exp_pos _))
    linarith
  have hn_r : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have h2 := mul_lt_mul_of_pos_right h1 hn_r
  linarith

lemma check_7560_10080 : checkInterval 7560 10080 389 100 = true := by decide

lemma loglog_7560 : (389 : ℝ) / 100 ≤ (89 / 50 : ℝ) * Real.log (Real.log (7560 : ℝ)) := by
  have hb : (893 / 100 : ℝ) < Real.log (7560 : ℝ) := by
    have h := lt_log_of_exp_split (k := 8) (r := 93 / 100) (X := 7560)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hc : (2189 / 1000 : ℝ) < Real.log (893 / 100 : ℝ) := by
    have h := lt_log_of_exp_split (k := 2) (r := 189 / 1000) (X := 893 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hll : (2189 / 1000 : ℝ) < Real.log (Real.log (7560 : ℝ)) :=
    lt_trans hc (Real.log_lt_log (by norm_num) hb)
  linarith

lemma check_10080_15120 : checkInterval 10080 15120 394 100 = true := by decide

lemma loglog_10080 : (394 : ℝ) / 100 ≤ (89 / 50 : ℝ) * Real.log (Real.log (10080 : ℝ)) := by
  have hb : (4609 / 500 : ℝ) < Real.log (10080 : ℝ) := by
    have h := lt_log_of_exp_split (k := 9) (r := 109 / 500) (X := 10080)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hc : (2221 / 1000 : ℝ) < Real.log (4609 / 500 : ℝ) := by
    have h := lt_log_of_exp_split (k := 2) (r := 221 / 1000) (X := 4609 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hll : (2221 / 1000 : ℝ) < Real.log (Real.log (10080 : ℝ)) :=
    lt_trans hc (Real.log_lt_log (by norm_num) hb)
  linarith

lemma check_15120_27720 : checkInterval 15120 27720 402 100 = true := by decide

lemma loglog_15120 : (402 : ℝ) / 100 ≤ (89 / 50 : ℝ) * Real.log (Real.log (15120 : ℝ)) := by
  have hb : (9623 / 1000 : ℝ) < Real.log (15120 : ℝ) := by
    have h := lt_log_of_exp_split (k := 9) (r := 623 / 1000) (X := 15120)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hc : (283 / 125 : ℝ) < Real.log (9623 / 1000 : ℝ) := by
    have h := lt_log_of_exp_split (k := 2) (r := 33 / 125) (X := 9623 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hll : (283 / 125 : ℝ) < Real.log (Real.log (15120 : ℝ)) :=
    lt_trans hc (Real.log_lt_log (by norm_num) hb)
  linarith

lemma check_27720_55440 : checkInterval 27720 55440 413 100 = true := by decide

lemma loglog_27720 : (413 : ℝ) / 100 ≤ (89 / 50 : ℝ) * Real.log (Real.log (27720 : ℝ)) := by
  have hb : (10229 / 1000 : ℝ) < Real.log (27720 : ℝ) := by
    have h := lt_log_of_exp_split (k := 10) (r := 229 / 1000) (X := 27720)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hc : (93 / 40 : ℝ) < Real.log (10229 / 1000 : ℝ) := by
    have h := lt_log_of_exp_split (k := 2) (r := 13 / 40) (X := 10229 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hll : (93 / 40 : ℝ) < Real.log (Real.log (27720 : ℝ)) :=
    lt_trans hc (Real.log_lt_log (by norm_num) hb)
  linarith

lemma check_55440_110880 : checkInterval 55440 110880 425 100 = true := by decide

lemma loglog_55440 : (425 : ℝ) / 100 ≤ (89 / 50 : ℝ) * Real.log (Real.log (55440 : ℝ)) := by
  have hb : (10923 / 1000 : ℝ) < Real.log (55440 : ℝ) := by
    have h := lt_log_of_exp_split (k := 10) (r := 923 / 1000) (X := 55440)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hc : (239 / 100 : ℝ) < Real.log (10923 / 1000 : ℝ) := by
    have h := lt_log_of_exp_split (k := 2) (r := 39 / 100) (X := 10923 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hll : (239 / 100 : ℝ) < Real.log (Real.log (55440 : ℝ)) :=
    lt_trans hc (Real.log_lt_log (by norm_num) hb)
  linarith

lemma check_110880_166320 : checkInterval 110880 166320 435 100 = true := by decide

lemma loglog_110880 : (435 : ℝ) / 100 ≤ (89 / 50 : ℝ) * Real.log (Real.log (110880 : ℝ)) := by
  have hb : (1452 / 125 : ℝ) < Real.log (110880 : ℝ) := by
    have h := lt_log_of_exp_split (k := 11) (r := 77 / 125) (X := 110880)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hc : (613 / 250 : ℝ) < Real.log (1452 / 125 : ℝ) := by
    have h := lt_log_of_exp_split (k := 2) (r := 113 / 250) (X := 1452 / 125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hll : (613 / 250 : ℝ) < Real.log (Real.log (110880 : ℝ)) :=
    lt_trans hc (Real.log_lt_log (by norm_num) hb)
  linarith

lemma check_166320_332640 : checkInterval 166320 332640 442 100 = true := by decide

lemma loglog_166320 : (442 : ℝ) / 100 ≤ (89 / 50 : ℝ) * Real.log (Real.log (166320 : ℝ)) := by
  have hb : (12021 / 1000 : ℝ) < Real.log (166320 : ℝ) := by
    have h := lt_log_of_exp_split (k := 12) (r := 21 / 1000) (X := 166320)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hc : (1243 / 500 : ℝ) < Real.log (12021 / 1000 : ℝ) := by
    have h := lt_log_of_exp_split (k := 2) (r := 243 / 500) (X := 12021 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hll : (1243 / 500 : ℝ) < Real.log (Real.log (166320 : ℝ)) :=
    lt_trans hc (Real.log_lt_log (by norm_num) hb)
  linarith

lemma check_332640_720720 : checkInterval 332640 720720 452 100 = true := by decide

lemma loglog_332640 : (452 : ℝ) / 100 ≤ (89 / 50 : ℝ) * Real.log (Real.log (332640 : ℝ)) := by
  have hb : (6357 / 500 : ℝ) < Real.log (332640 : ℝ) := by
    have h := lt_log_of_exp_split (k := 12) (r := 357 / 500) (X := 332640)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hc : (1271 / 500 : ℝ) < Real.log (6357 / 500 : ℝ) := by
    have h := lt_log_of_exp_split (k := 2) (r := 271 / 500) (X := 6357 / 500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hll : (1271 / 500 : ℝ) < Real.log (Real.log (332640 : ℝ)) :=
    lt_trans hc (Real.log_lt_log (by norm_num) hb)
  linarith

end RobinH3Proof

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H1_R4.H3 := by
  intro n hlo hhi
  by_cases h1 : n < 10080
  · exact RobinH3Proof.robin_interval_bridge (by omega) (by omega) (by omega)
      RobinH3Proof.check_7560_10080 RobinH3Proof.loglog_7560 n hlo h1
  · by_cases h2 : n < 15120
    · exact RobinH3Proof.robin_interval_bridge (by omega) (by omega) (by omega)
        RobinH3Proof.check_10080_15120 RobinH3Proof.loglog_10080 n (by omega) h2
    · by_cases h3 : n < 27720
      · exact RobinH3Proof.robin_interval_bridge (by omega) (by omega) (by omega)
          RobinH3Proof.check_15120_27720 RobinH3Proof.loglog_15120 n (by omega) h3
      · by_cases h4 : n < 55440
        · exact RobinH3Proof.robin_interval_bridge (by omega) (by omega) (by omega)
            RobinH3Proof.check_27720_55440 RobinH3Proof.loglog_27720 n (by omega) h4
        · by_cases h5 : n < 110880
          · exact RobinH3Proof.robin_interval_bridge (by omega) (by omega) (by omega)
              RobinH3Proof.check_55440_110880 RobinH3Proof.loglog_55440 n (by omega) h5
          · by_cases h6 : n < 166320
            · exact RobinH3Proof.robin_interval_bridge (by omega) (by omega) (by omega)
                RobinH3Proof.check_110880_166320 RobinH3Proof.loglog_110880 n (by omega) h6
            · by_cases h7 : n < 332640
              · exact RobinH3Proof.robin_interval_bridge (by omega) (by omega) (by omega)
                  RobinH3Proof.check_166320_332640 RobinH3Proof.loglog_166320 n (by omega) h7
              · exact RobinH3Proof.robin_interval_bridge (by omega) (by omega) (by omega)
                  RobinH3Proof.check_332640_720720 RobinH3Proof.loglog_332640 n (by omega) hhi
