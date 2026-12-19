import OMAReductions.R_Erdos687_erdos_687_variants_iwaniec_R2_H1_R1

-- Step Erdos687.erdos_687.variants.iwaniec.R2.H1.R1.H2: hypothesis H2 of reduction Erdos687.erdos_687.variants.iwaniec.R2.H1.R1
-- Credit: @aren209
-- H2 := Tendsto (fun w : ℝ =>     (Real.log w)^2 * (∏ p ∈ (⌊w⌋₊ : ℕ).primesLE, (1 - (p : ℝ)⁻¹))) atTop atTop

/-! Elementary lower bound for the Mertens product via Chebyshev theta. -/

namespace Erdos687H2

open Filter Real
open scoped BigOperators

private lemma exp_neg_inv_pred_le_one_sub_inv {p : ℕ} (hp : 2 ≤ p) :
    exp (-((p : ℝ) - 1)⁻¹) ≤ 1 - (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpm1 : 0 < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hden : 0 < 1 + ((p : ℝ) - 1)⁻¹ := by positivity
  have h1 : 1 + ((p : ℝ) - 1)⁻¹ ≤ exp ((p : ℝ) - 1)⁻¹ := by
    rw [add_comm]
    exact add_one_le_exp _
  have h2 : (exp ((p : ℝ) - 1)⁻¹)⁻¹ ≤ (1 + ((p : ℝ) - 1)⁻¹)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hden h1
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm0 : (p : ℝ) - 1 ≠ 0 := hpm1.ne'
  have ha : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) * (p : ℝ)⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hp0, one_mul]
  have hb : 1 + ((p : ℝ) - 1)⁻¹ = (p : ℝ) * ((p : ℝ) - 1)⁻¹ := by
    calc 1 + ((p : ℝ) - 1)⁻¹
        = ((p : ℝ) - 1) * ((p : ℝ) - 1)⁻¹ + ((p : ℝ) - 1)⁻¹ := by rw [mul_inv_cancel₀ hpm0]
      _ = (p : ℝ) * ((p : ℝ) - 1)⁻¹ := by ring
  have hmul : (1 - (p : ℝ)⁻¹) * (1 + ((p : ℝ) - 1)⁻¹) = 1 := by
    rw [ha, hb]
    calc ((p : ℝ) - 1) * (p : ℝ)⁻¹ * ((p : ℝ) * ((p : ℝ) - 1)⁻¹)
        = ((p : ℝ) - 1) * ((p : ℝ) - 1)⁻¹ * ((p : ℝ)⁻¹ * (p : ℝ)) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hpm0, inv_mul_cancel₀ hp0, mul_one]
  have h3 : (1 + ((p : ℝ) - 1)⁻¹)⁻¹ = 1 - (p : ℝ)⁻¹ :=
    (eq_inv_of_mul_eq_one_left hmul).symm
  rw [exp_neg]
  exact h2.trans_eq h3

private lemma exp_neg_sum_le_prod (N : ℕ) :
    exp (-∑ p ∈ N.primesLE, ((p : ℝ) - 1)⁻¹) ≤
      ∏ p ∈ N.primesLE, (1 - (p : ℝ)⁻¹) := by
  rw [← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_le_prod (fun _ _ => (exp_pos _).le) fun p hp => ?_
  exact exp_neg_inv_pred_le_one_sub_inv (Nat.mem_primesLE.mp hp).2.two_le

private lemma sum_inv_pred_sub_inv_le (N : ℕ) :
    ∑ p ∈ N.primesLE, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) ≤ 1 := by
  let d : ℕ → ℝ := fun k => if 2 ≤ k then ((k : ℝ) - 1)⁻¹ - (k : ℝ)⁻¹ else 0
  have hd_nonneg : ∀ k, 0 ≤ d k := by
    intro k
    dsimp only [d]
    split_ifs with hk
    · have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      have hkm1 : 0 < (k : ℝ) - 1 := sub_pos.mpr hk1
      rw [sub_nonneg, ← one_div, ← one_div]
      exact one_div_le_one_div_of_le hkm1 (by linarith)
    · exact le_rfl
  have hle : ∑ p ∈ N.primesLE, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) ≤
      ∑ k ∈ Finset.range (N + 1), d k := by
    calc ∑ p ∈ N.primesLE, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹)
        = ∑ p ∈ N.primesLE, d p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          dsimp only [d]
          rw [if_pos (Nat.mem_primesLE.mp hp).2.two_le]
      _ ≤ ∑ k ∈ Finset.range (N + 1), d k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hd_nonneg k)
          intro p hp
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1
  refine hle.trans ?_
  by_cases hN : 1 ≤ N
  · have hsum : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (n + 1), d k = 1 - (n : ℝ)⁻¹ := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        simp [d, Finset.sum_range_succ]
      | succ k hk ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [d]
        rw [if_pos (by omega : 2 ≤ k + 1)]
        push_cast
        ring
    rw [hsum N hN]
    linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N)]
  · have hN0 : N = 0 := by omega
    subst hN0
    simp [d]

private lemma theta_nat_succ_sub (m : ℕ) :
    Chebyshev.theta ((m + 1 : ℕ) : ℝ) - Chebyshev.theta (m : ℝ) =
      if (m + 1).Prime then log ((m + 1 : ℕ) : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_primesLE_log (m + 1), Chebyshev.theta_eq_sum_primesLE_log m]
  by_cases hp : (m + 1).Prime
  · have hset : (m + 1).primesLE = insert (m + 1) m.primesLE := by
      ext p
      rw [Finset.mem_insert, Nat.mem_primesLE, Nat.mem_primesLE]
      constructor
      · rintro ⟨hle, hpp⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | rfl
        · exact Or.inr ⟨Nat.le_of_lt_succ hlt, hpp⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hle, hpp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨Nat.le_succ_of_le hle, hpp⟩
    have hnot : m + 1 ∉ m.primesLE := by
      intro hm
      have := (Nat.mem_primesLE.mp hm).1
      omega
    rw [if_pos hp, hset, Finset.sum_insert hnot]
    ring
  · have hset : (m + 1).primesLE = m.primesLE := by
      ext p
      rw [Nat.mem_primesLE, Nat.mem_primesLE]
      constructor
      · rintro ⟨hle, hpp⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | rfl
        · exact ⟨Nat.le_of_lt_succ hlt, hpp⟩
        · exact absurd hpp hp
      · rintro ⟨hle, hpp⟩
        exact ⟨Nat.le_succ_of_le hle, hpp⟩
    rw [if_neg hp, hset, sub_self]

private lemma sum_range_diff_mul (a f : ℕ → ℝ) (ha0 : a 0 = 0) (N : ℕ) :
    ∑ k ∈ Finset.range N, (a (k + 1) - a k) * f (k + 1) =
      a N * f N + ∑ k ∈ Finset.range N, a k * (f k - f (k + 1)) := by
  induction N with
  | zero =>
    simp [ha0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma sum_range_mul_diff (g : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) * g N + ∑ k ∈ Finset.range N, (if 2 ≤ k then (k : ℝ) * (g k - g (k + 1)) else 0) =
      2 * g 2 + ∑ k ∈ Finset.range (N + 1), (if 3 ≤ k then g k else 0) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Finset.sum_range_succ]
  | succ n hn ih =>
    rw [Finset.sum_range_succ (fun k => if 2 ≤ k then (k : ℝ) * (g k - g (k + 1)) else 0),
      if_pos hn]
    have hsplit : ((n + 1 : ℕ) : ℝ) * g (n + 1) +
        (∑ k ∈ Finset.range n, (if 2 ≤ k then (k : ℝ) * (g k - g (k + 1)) else 0) +
          (n : ℝ) * (g n - g (n + 1))) =
        ((n : ℝ) * g n + ∑ k ∈ Finset.range n,
          (if 2 ≤ k then (k : ℝ) * (g k - g (k + 1)) else 0)) + g (n + 1) := by
      push_cast
      ring
    rw [hsplit, ih, Finset.sum_range_succ (fun k => if 3 ≤ k then g k else 0) (n + 1),
      if_pos (by omega : 3 ≤ n + 1)]
    ring

private noncomputable def abelWeight (k : ℕ) : ℝ :=
  if 2 ≤ k then ((k : ℝ) * log (k : ℝ))⁻¹ else 0

private lemma abelWeight_antitone {k : ℕ} (hk : 2 ≤ k) :
    abelWeight (k + 1) ≤ abelWeight k := by
  dsimp only [abelWeight]
  rw [if_pos (by omega : 2 ≤ k + 1), if_pos hk]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hk0 : 0 < (k : ℝ) := by linarith
  have hlogk : 0 < log (k : ℝ) := log_pos hk1
  have hden : 0 < (k : ℝ) * log (k : ℝ) := mul_pos hk0 hlogk
  have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hlog_le : log (k : ℝ) ≤ log ((k + 1 : ℕ) : ℝ) := log_le_log hk0 hkle
  have hmul_le : (k : ℝ) * log (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * log ((k + 1 : ℕ) : ℝ) :=
    mul_le_mul hkle hlog_le hlogk.le (hk0.le.trans hkle)
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le hden hmul_le

private lemma inv_mul_log_le_log_log_sub {k : ℕ} (hk : 3 ≤ k) :
    ((k : ℝ) * log (k : ℝ))⁻¹ ≤
      log (log (k : ℝ)) - log (log ((k - 1 : ℕ) : ℝ)) := by
  let a : ℝ := ((k - 1 : ℕ) : ℝ)
  let b : ℝ := (k : ℝ)
  have ha2 : (2 : ℝ) ≤ a := by
    dsimp only [a]
    exact_mod_cast (by omega : 2 ≤ k - 1)
  have hab : a < b := by
    dsimp only [a, b]
    exact_mod_cast (by omega : k - 1 < k)
  have hba : b - a = 1 := by
    dsimp only [a, b]
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    ring
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => log (log s)) ((t * log t)⁻¹) t := by
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := ha2.trans ht.1
    have ht0 : t ≠ 0 := by linarith
    have ht1 : 1 < t := by linarith
    have hlogt : log t ≠ 0 := (log_pos ht1).ne'
    have h2 := (hasDerivAt_log ht0).log hlogt
    have hdiv : t⁻¹ / log t = (t * log t)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv_rev, mul_comm]
    rwa [hdiv] at h2
  have hcont : ContinuousOn (fun s => log (log s)) (Set.Icc a b) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun s => log (log s))
      (fun t => (t * log t)⁻¹) hab hcont (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
  rw [hba, div_one] at hslope
  rw [← hslope]
  have hc2 : (2 : ℝ) ≤ c := ha2.trans hc.1.le
  have hcb : c ≤ b := hc.2.le
  have hc1 : 1 < c := by linarith
  have hcpos : 0 < c := by linarith
  have hlogc_pos : 0 < log c := log_pos hc1
  have hprod_pos : 0 < c * log c := mul_pos hcpos hlogc_pos
  have hlog_le : log c ≤ log b := log_le_log hcpos hcb
  have hprod_le : c * log c ≤ b * log b :=
    mul_le_mul hcb hlog_le hlogc_pos.le (hcpos.le.trans hcb)
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le hprod_pos hprod_le

private lemma sum_log_log_diff {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
        (if 3 ≤ k then log (log (k : ℝ)) - log (log ((k - 1 : ℕ) : ℝ)) else 0) =
      log (log (N : ℝ)) - log (log 2) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Finset.sum_range_succ]
  | succ n hn ih =>
    rw [Finset.sum_range_succ, ih, if_pos (by omega : 3 ≤ n + 1)]
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub]
    ring

private lemma sum_primesLE_inv_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ ≤
      log 4 * ((log 2)⁻¹ + log (log (N : ℝ)) - log (log 2)) := by
  let a : ℕ → ℝ := fun k => Chebyshev.theta (k : ℝ)
  have ha_le1_zero : ∀ m : ℕ, m ≤ 1 → a m = 0 := by
    intro m hm
    dsimp only [a]
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp_le := (Nat.mem_primesLE.mp hp).1
    have hp_two := (Nat.mem_primesLE.mp hp).2.two_le
    omega
  have ha0 : a 0 = 0 := ha_le1_zero 0 (by omega)
  have ha1 : a 1 = 0 := ha_le1_zero 1 (by omega)
  have hprimes : N.primesLE = (Finset.range (N + 1)).filter Nat.Prime := by
    ext p
    rw [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, and_comm]
  have hsum_eq : ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ =
      ∑ k ∈ Finset.range N, (a (k + 1) - a k) * abelWeight (k + 1) := by
    rw [hprimes, Finset.sum_filter,
      Finset.sum_range_succ' (fun k => if k.Prime then (k : ℝ)⁻¹ else 0),
      if_neg Nat.not_prime_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [a, abelWeight]
    rw [theta_nat_succ_sub]
    by_cases hp : (k + 1).Prime
    · rw [if_pos hp, if_pos hp, if_pos hp.two_le]
      have hlogpos : log ((k + 1 : ℕ) : ℝ) ≠ 0 :=
        (log_pos (by exact_mod_cast hp.one_lt)).ne'
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hlogpos, one_mul]
    · rw [if_neg hp, if_neg hp, zero_mul]
  rw [hsum_eq, sum_range_diff_mul a abelWeight ha0 N]
  have hpart1 : a N * abelWeight N ≤ (log 4 * (N : ℝ)) * abelWeight N := by
    have hfN : 0 ≤ abelWeight N := by
      dsimp only [abelWeight]
      rw [if_pos hN]
      have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
      have hlogN : 0 < log (N : ℝ) := log_pos hN1
      positivity
    exact mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)) hfN
  have hpart2 : ∑ k ∈ Finset.range N, a k * (abelWeight k - abelWeight (k + 1)) ≤
      ∑ k ∈ Finset.range N,
        (if 2 ≤ k then (log 4 * (k : ℝ)) * (abelWeight k - abelWeight (k + 1)) else 0) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : 2 ≤ k
    · rw [if_pos hk]
      have hdiff : 0 ≤ abelWeight k - abelWeight (k + 1) := sub_nonneg.mpr (abelWeight_antitone hk)
      exact mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg k)) hdiff
    · rw [if_neg hk, ha_le1_zero k (by omega), zero_mul]
  have hfactor : (log 4 * (N : ℝ)) * abelWeight N +
      ∑ k ∈ Finset.range N,
        (if 2 ≤ k then (log 4 * (k : ℝ)) * (abelWeight k - abelWeight (k + 1)) else 0) =
      log 4 * ((N : ℝ) * abelWeight N +
        ∑ k ∈ Finset.range N, (if 2 ≤ k then (k : ℝ) * (abelWeight k - abelWeight (k + 1)) else 0)) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
  have hf2 : 2 * abelWeight 2 = (log 2)⁻¹ := by
    dsimp only [abelWeight]
    rw [if_pos le_rfl, show ((2 : ℕ) : ℝ) = 2 by norm_num, mul_inv_rev, mul_left_comm,
      mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one]
  have htail : ∑ k ∈ Finset.range (N + 1), (if 3 ≤ k then abelWeight k else 0) ≤
      log (log (N : ℝ)) - log (log 2) := by
    calc ∑ k ∈ Finset.range (N + 1), (if 3 ≤ k then abelWeight k else 0)
        ≤ ∑ k ∈ Finset.range (N + 1),
            (if 3 ≤ k then log (log (k : ℝ)) - log (log ((k - 1 : ℕ) : ℝ)) else 0) := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs with hk
          · dsimp only [abelWeight]
            rw [if_pos (by omega : 2 ≤ k)]
            exact inv_mul_log_le_log_log_sub hk
          · exact le_rfl
      _ = log (log (N : ℝ)) - log (log 2) := sum_log_log_diff hN
  have hlog4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  calc a N * abelWeight N + ∑ k ∈ Finset.range N, a k * (abelWeight k - abelWeight (k + 1))
      ≤ (log 4 * (N : ℝ)) * abelWeight N +
          ∑ k ∈ Finset.range N,
            (if 2 ≤ k then (log 4 * (k : ℝ)) * (abelWeight k - abelWeight (k + 1)) else 0) :=
        add_le_add hpart1 hpart2
    _ = log 4 * ((N : ℝ) * abelWeight N +
          ∑ k ∈ Finset.range N, (if 2 ≤ k then (k : ℝ) * (abelWeight k - abelWeight (k + 1)) else 0)) :=
        hfactor
    _ = log 4 * (2 * abelWeight 2 + ∑ k ∈ Finset.range (N + 1), (if 3 ≤ k then abelWeight k else 0)) := by
        rw [sum_range_mul_diff abelWeight hN]
    _ ≤ log 4 * ((log 2)⁻¹ + (log (log (N : ℝ)) - log (log 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hlog4
        rw [hf2]
        exact add_le_add le_rfl htail
    _ = log 4 * ((log 2)⁻¹ + log (log (N : ℝ)) - log (log 2)) := by
        ring

end Erdos687H2

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_iwaniec_R2_H1_R1.H2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have h2 : (4 : ℝ) < Real.exp 2 := by
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [hexp2]
    nlinarith
  have hlog4_lt : Real.log 4 < 2 := (Real.log_lt_iff_lt_exp (by positivity)).mpr h2
  let C0 : ℝ := 1 + Real.log 4 * ((Real.log 2)⁻¹ - Real.log (Real.log 2))
  have hlim : Filter.Tendsto (fun w : ℝ => Real.exp (-C0) * (Real.log w) ^ (2 - Real.log 4))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (Real.exp_pos (-C0))
      ((tendsto_rpow_atTop (sub_pos.mpr hlog4_lt)).comp Real.tendsto_log_atTop)
  have hle : (fun w : ℝ => Real.exp (-C0) * (Real.log w) ^ (2 - Real.log 4)) ≤ᶠ[Filter.atTop]
      fun w : ℝ => (Real.log w) ^ 2 * (∏ p ∈ (⌊w⌋₊ : ℕ).primesLE, (1 - (p : ℝ)⁻¹)) := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with w hw
    let N : ℕ := ⌊w⌋₊
    have hN2 : 2 ≤ N := Nat.le_floor (by push_cast; linarith)
    have hNw : (N : ℝ) ≤ w := Nat.floor_le (by linarith)
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hNpos : 0 < (N : ℝ) := by linarith
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith)
    have hlog_log_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log w) :=
      Real.log_le_log hlogN_pos (Real.log_le_log hNpos hNw)
    have hsum_split : ∑ p ∈ N.primesLE, ((p : ℝ) - 1)⁻¹ =
        ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ +
          ∑ p ∈ N.primesLE, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have hsum_bound : ∑ p ∈ N.primesLE, ((p : ℝ) - 1)⁻¹ ≤
        Real.log 4 * Real.log (Real.log w) + C0 := by
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      calc ∑ p ∈ N.primesLE, ((p : ℝ) - 1)⁻¹
          = ∑ p ∈ N.primesLE, (p : ℝ)⁻¹ +
              ∑ p ∈ N.primesLE, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) := hsum_split
        _ ≤ Real.log 4 * ((Real.log 2)⁻¹ + Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2)) + 1 :=
            add_le_add (Erdos687H2.sum_primesLE_inv_le hN2) (Erdos687H2.sum_inv_pred_sub_inv_le N)
        _ ≤ Real.log 4 * ((Real.log 2)⁻¹ + Real.log (Real.log w) - Real.log (Real.log 2)) + 1 := by
            gcongr
        _ = Real.log 4 * Real.log (Real.log w) + C0 := by
            dsimp only [C0]
            ring
    have hprod : Real.exp (-(Real.log 4 * Real.log (Real.log w) + C0)) ≤
        ∏ p ∈ N.primesLE, (1 - (p : ℝ)⁻¹) :=
      (Real.exp_le_exp.mpr (neg_le_neg hsum_bound)).trans (Erdos687H2.exp_neg_sum_le_prod N)
    have hexp_eq : Real.exp (-(Real.log 4 * Real.log (Real.log w) + C0)) =
        Real.exp (-C0) * (Real.log w) ^ (-Real.log 4) := by
      rw [Real.rpow_def_of_pos hlogw_pos]
      rw [show -(Real.log 4 * Real.log (Real.log w) + C0) = -C0 + Real.log (Real.log w) * (-Real.log 4) by ring]
      exact Real.exp_add (-C0) (Real.log (Real.log w) * (-Real.log 4))
    have hrpow_eq : (Real.log w) ^ 2 * (Real.exp (-C0) * (Real.log w) ^ (-Real.log 4)) =
        Real.exp (-C0) * (Real.log w) ^ (2 - Real.log 4) := by
      rw [← Real.rpow_two (Real.log w), mul_left_comm, ← Real.rpow_add hlogw_pos, ← sub_eq_add_neg]
    calc Real.exp (-C0) * (Real.log w) ^ (2 - Real.log 4)
        = (Real.log w) ^ 2 * (Real.exp (-C0) * (Real.log w) ^ (-Real.log 4)) := hrpow_eq.symm
      _ = (Real.log w) ^ 2 * Real.exp (-(Real.log 4 * Real.log (Real.log w) + C0)) := by
          rw [hexp_eq]
      _ ≤ (Real.log w) ^ 2 * ∏ p ∈ N.primesLE, (1 - (p : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
  exact Filter.tendsto_atTop_mono' Filter.atTop hle hlim
