import OMAStatements.S_oeis_a080735

-- Reduction oeis-a080735.R1 of A080735: a(1)=1, then a(n)=2*a(n-1) if a(n-1) is prime, a(n)=a(n-1)+1 otherwise.
-- Credit: @gawydion

/-!
This reduction eliminates the weak boundedness conjecture (deducing it from the strong limit),
proves the strong conjecture unconditionally with limit `0` in all degenerate regimes (`x = 1`
or `1 < gcd(x, y)`), and reduces the generic coprime regime (`2 ≤ x`, `1 ≤ y`, `Coprime x y`)
via a two-sided sandwich `x ^ primeCount x y n ≤ a x y n ≤ (1 + (n - 1) * y) * x ^ primeCount x y n`
to the existence of the asymptotic prime-hit density `primeCount x y n / sqrt n` split into
`y = 1` (`H1`, covering the original A080735 sequence) and `2 ≤ y` (`H2`, arithmetic progressions).
-/

namespace OMA.R_oeis_a080735_R1

open OMA.S_oeis_a080735

/-- Number of prime hits `a x y k` for `1 ≤ k < n`. -/
private def primeCount (x y n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter (fun k => (a x y k).Prime)).card

private lemma a_step (x y n : ℕ) (hn : 1 ≤ n) :
    a x y (n + 1) = if (a x y n).Prime then x * a x y n else a x y n + y := by
  cases n with
  | zero => omega
  | succ m => rfl

private lemma primeCount_one (x y : ℕ) : primeCount x y 1 = 0 := by
  simp [primeCount]

private lemma primeCount_succ (x y n : ℕ) (hn : 1 ≤ n) :
    primeCount x y (n + 1) = primeCount x y n + if (a x y n).Prime then 1 else 0 := by
  unfold primeCount
  have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnot : n ∉ Finset.Ico 1 n := by simp
  rw [hIco, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem]
    simp [hnot]
  · simp

private lemma a_ge_pow_primeCount (x y n : ℕ) (hn : 1 ≤ n) :
    x ^ primeCount x y n ≤ a x y n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp [primeCount_one, a]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      rw [a_step x y m hm1, primeCount_succ x y m hm1]
      split_ifs with hp
      · rw [pow_succ']
        exact Nat.mul_le_mul_left x (ih hm1)
      · simp only [add_zero]
        exact le_trans (ih hm1) (Nat.le_add_right _ _)

private lemma a_pos (x y n : ℕ) (hx : 0 < x) (hn : 1 ≤ n) : 0 < a x y n :=
  lt_of_lt_of_le (Nat.pow_pos hx) (a_ge_pow_primeCount x y n hn)

private lemma a_le_mul_pow_primeCount (x y n : ℕ) (hx : 0 < x) (hn : 1 ≤ n) :
    a x y n ≤ (1 + (n - 1) * y) * x ^ primeCount x y n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp [primeCount_one, a]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      rw [a_step x y m hm1, primeCount_succ x y m hm1]
      split_ifs with hp
      · calc x * a x y m
            ≤ x * ((1 + (m - 1) * y) * x ^ primeCount x y m) := Nat.mul_le_mul_left x (ih hm1)
          _ = (1 + (m - 1) * y) * x ^ (primeCount x y m + 1) := by ring
          _ ≤ (1 + m * y) * x ^ (primeCount x y m + 1) := by
              apply Nat.mul_le_mul_right
              have : (m - 1) * y ≤ m * y := Nat.mul_le_mul_right y (Nat.sub_le m 1)
              omega
      · have hstep : y ≤ y * x ^ primeCount x y m := Nat.le_mul_of_pos_right y (Nat.pow_pos hx)
        have hsub : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
        calc a x y m + y
            ≤ (1 + (m - 1) * y) * x ^ primeCount x y m + y * x ^ primeCount x y m :=
              Nat.add_le_add (ih hm1) hstep
          _ = (1 + ((m - 1) + 1) * y) * x ^ primeCount x y m := by ring
          _ = (1 + m * y) * x ^ (primeCount x y m + 0) := by rw [hsub, add_zero]

private lemma log_le_four_sqrt_sqrt {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * Real.sqrt (Real.sqrt u) := by
  have h1 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h2 : 0 < Real.sqrt (Real.sqrt u) := Real.sqrt_pos.mpr h1
  have hlog : Real.log (Real.sqrt (Real.sqrt u)) ≤ Real.sqrt (Real.sqrt u) :=
    le_trans (Real.log_le_sub_one_of_pos h2) (by linarith)
  have hsq : Real.log (Real.sqrt (Real.sqrt u)) = Real.log u / 4 := by
    rw [Real.log_sqrt h1.le, Real.log_sqrt hu.le]
    ring
  linarith

private lemma tendsto_inv_sqrt_sqrt :
    Filter.Tendsto (fun n : ℕ => (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹) Filter.atTop (nhds 0) := by
  have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hnat
  have h2 : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp h1
  exact tendsto_inv_atTop_zero.comp h2

private lemma tendsto_inv_sqrt :
    Filter.Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_log_linear_div_sqrt (y : ℕ) :
    Filter.Tendsto (fun n : ℕ => Real.log (1 + (n : ℝ) * (y : ℝ)) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds 0) := by
  set c : ℝ := 1 + (y : ℝ)
  have hc : 0 < c := by positivity
  have hupper : Filter.Tendsto
      (fun n : ℕ => (4 * Real.sqrt (Real.sqrt c)) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_sqrt_sqrt.const_mul (4 * Real.sqrt (Real.sqrt c))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hny : (0 : ℝ) ≤ (n : ℝ) * (y : ℝ) := by positivity
    have hge1 : (1 : ℝ) ≤ 1 + (n : ℝ) * (y : ℝ) := by linarith
    exact div_nonneg (Real.log_nonneg hge1) (Real.sqrt_nonneg _)
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlin_pos : (0 : ℝ) < 1 + (n : ℝ) * (y : ℝ) := by positivity
    have hlin_le : 1 + (n : ℝ) * (y : ℝ) ≤ c * (n : ℝ) := by
      dsimp [c]
      nlinarith
    have hlog1 : Real.log (1 + (n : ℝ) * (y : ℝ)) ≤ Real.log (c * (n : ℝ)) :=
      Real.log_le_log hlin_pos hlin_le
    have hlog2 : Real.log (c * (n : ℝ)) ≤ 4 * Real.sqrt (Real.sqrt (c * (n : ℝ))) :=
      log_le_four_sqrt_sqrt (mul_pos hc hn_pos)
    have hsqrt_mul : Real.sqrt (Real.sqrt (c * (n : ℝ))) =
        Real.sqrt (Real.sqrt c) * Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [Real.sqrt_mul hc.le, Real.sqrt_mul (Real.sqrt_nonneg c)]
    have hsq_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    have hinv_mul : (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ * Real.sqrt (n : ℝ) =
        Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [inv_mul_eq_iff_eq_mul₀ hsq_pos.ne', Real.mul_self_sqrt (Real.sqrt_nonneg (n : ℝ))]
    have hdiv_eq :
        4 * (Real.sqrt (Real.sqrt c) * Real.sqrt (Real.sqrt (n : ℝ))) / Real.sqrt (n : ℝ) =
        (4 * Real.sqrt (Real.sqrt c)) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne', mul_assoc, hinv_mul]
      ring
    calc Real.log (1 + (n : ℝ) * (y : ℝ)) / Real.sqrt (n : ℝ)
        ≤ (4 * Real.sqrt (Real.sqrt (c * (n : ℝ)))) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right (le_trans hlog1 hlog2) (Real.sqrt_nonneg _)
      _ = 4 * (Real.sqrt (Real.sqrt c) * Real.sqrt (Real.sqrt (n : ℝ))) / Real.sqrt (n : ℝ) := by
          rw [hsqrt_mul]
      _ = (4 * Real.sqrt (Real.sqrt c)) * (Real.sqrt (Real.sqrt (n : ℝ)))⁻¹ := hdiv_eq

private lemma tendsto_of_tendsto_primeCount (x y : ℕ) (hx : 0 < x) (L : ℝ)
    (hL : Filter.Tendsto (fun n : ℕ => (primeCount x y n : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n : ℕ => Real.log (a x y n : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds (L * Real.log (x : ℝ))) := by
  have hlow : Filter.Tendsto
      (fun n : ℕ => ((primeCount x y n : ℝ) / Real.sqrt (n : ℝ)) * Real.log (x : ℝ))
      Filter.atTop (nhds (L * Real.log (x : ℝ))) :=
    hL.mul_const (Real.log (x : ℝ))
  have hup : Filter.Tendsto
      (fun n : ℕ => ((primeCount x y n : ℝ) / Real.sqrt (n : ℝ)) * Real.log (x : ℝ) +
        Real.log (1 + (n : ℝ) * (y : ℝ)) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds (L * Real.log (x : ℝ))) := by
    simpa using hlow.add (tendsto_log_linear_div_sqrt y)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
    have hpow_pos : (0 : ℝ) < ((x ^ primeCount x y n : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pow_pos hx)
    have hle : ((x ^ primeCount x y n : ℕ) : ℝ) ≤ (a x y n : ℝ) := by
      exact_mod_cast a_ge_pow_primeCount x y n hn
    have hlog : (primeCount x y n : ℝ) * Real.log (x : ℝ) ≤ Real.log (a x y n : ℝ) := by
      have := Real.log_le_log hpow_pos hle
      rwa [Nat.cast_pow, Real.log_pow] at this
    calc ((primeCount x y n : ℝ) / Real.sqrt (n : ℝ)) * Real.log (x : ℝ)
        = ((primeCount x y n : ℝ) * Real.log (x : ℝ)) / Real.sqrt (n : ℝ) := by ring
      _ ≤ Real.log (a x y n : ℝ) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right hlog (Real.sqrt_nonneg _)
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have ha_pos : (0 : ℝ) < (a x y n : ℝ) := Nat.cast_pos.mpr (a_pos x y n hx hn)
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
    have hlin_pos : (0 : ℝ) < 1 + (n : ℝ) * (y : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < (x : ℝ) ^ primeCount x y n := pow_pos hx_pos _
    have hnat_le : a x y n ≤ (1 + n * y) * x ^ primeCount x y n := by
      refine le_trans (a_le_mul_pow_primeCount x y n hx hn) ?_
      apply Nat.mul_le_mul_right
      have : (n - 1) * y ≤ n * y := Nat.mul_le_mul_right y (Nat.sub_le n 1)
      omega
    have hreal_le : (a x y n : ℝ) ≤ (1 + (n : ℝ) * (y : ℝ)) * (x : ℝ) ^ primeCount x y n := by
      exact_mod_cast hnat_le
    have hlog : Real.log (a x y n : ℝ) ≤
        (primeCount x y n : ℝ) * Real.log (x : ℝ) + Real.log (1 + (n : ℝ) * (y : ℝ)) := by
      have := Real.log_le_log ha_pos hreal_le
      rw [Real.log_mul hlin_pos.ne' hpow_pos.ne', Real.log_pow] at this
      linarith
    calc Real.log (a x y n : ℝ) / Real.sqrt (n : ℝ)
        ≤ ((primeCount x y n : ℝ) * Real.log (x : ℝ) + Real.log (1 + (n : ℝ) * (y : ℝ))) /
            Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right hlog (Real.sqrt_nonneg _)
      _ = ((primeCount x y n : ℝ) / Real.sqrt (n : ℝ)) * Real.log (x : ℝ) +
            Real.log (1 + (n : ℝ) * (y : ℝ)) / Real.sqrt (n : ℝ) := by ring

private lemma tendsto_x_eq_one (y : ℕ) :
    Filter.Tendsto (fun n : ℕ => Real.log (a 1 y n : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_log_linear_div_sqrt y) ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have ha1 : (1 : ℝ) ≤ (a 1 y n : ℝ) := by
      exact_mod_cast a_pos 1 y n Nat.one_pos hn
    exact div_nonneg (Real.log_nonneg ha1) (Real.sqrt_nonneg _)
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have ha_pos : (0 : ℝ) < (a 1 y n : ℝ) := Nat.cast_pos.mpr (a_pos 1 y n Nat.one_pos hn)
    have hnat_le : a 1 y n ≤ 1 + n * y := by
      have h := a_le_mul_pow_primeCount 1 y n Nat.one_pos hn
      simp only [one_pow, mul_one] at h
      have : (n - 1) * y ≤ n * y := Nat.mul_le_mul_right y (Nat.sub_le n 1)
      omega
    have hreal_le : (a 1 y n : ℝ) ≤ 1 + (n : ℝ) * (y : ℝ) := by exact_mod_cast hnat_le
    exact div_le_div_of_nonneg_right (Real.log_le_log ha_pos hreal_le) (Real.sqrt_nonneg _)

private lemma gcd_dvd_and_lt_after_prime (x y n₀ : ℕ) (hx : 0 < x) (hg : 1 < Nat.gcd x y)
    (hn₀ : 1 ≤ n₀) (hp : (a x y n₀).Prime) :
    ∀ k : ℕ, 1 ≤ k → Nat.gcd x y ∣ a x y (n₀ + k) ∧ Nat.gcd x y < a x y (n₀ + k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      rw [a_step x y n₀ hn₀, if_pos hp]
      have hdvd_x : Nat.gcd x y ∣ x := Nat.gcd_dvd_left x y
      have hle_x : Nat.gcd x y ≤ x := Nat.le_of_dvd hx hdvd_x
      have hp2 : 2 ≤ a x y n₀ := hp.two_le
      refine ⟨dvd_mul_of_dvd_left hdvd_x _, ?_⟩
      nlinarith
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      rcases ih hm1 with ⟨hdvd, hlt⟩
      have hnp : ¬ (a x y (n₀ + m)).Prime := by
        intro hpr
        rcases hpr.eq_one_or_self_of_dvd _ hdvd with h1 | heq
        · omega
        · omega
      have hidx : n₀ + (m + 1) = (n₀ + m) + 1 := by omega
      rw [hidx, a_step x y (n₀ + m) (by omega), if_neg hnp]
      exact ⟨dvd_add hdvd (Nat.gcd_dvd_right x y), by omega⟩

private lemma primeCount_le_one_of_one_lt_gcd (x y : ℕ) (hx : 0 < x) (hg : 1 < Nat.gcd x y)
    (n : ℕ) : primeCount x y n ≤ 1 := by
  unfold primeCount
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_Ico] at hi hj
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have hstep := gcd_dvd_and_lt_after_prime x y i hx hg hi.1.1 hi.2 (j - i) (by omega)
    rw [Nat.add_sub_cancel' hlt.le] at hstep
    rcases hj.2.eq_one_or_self_of_dvd _ hstep.1 with h1 | h2 <;> omega
  · exact heq
  · have hstep := gcd_dvd_and_lt_after_prime x y j hx hg hj.1.1 hj.2 (i - j) (by omega)
    rw [Nat.add_sub_cancel' hgt.le] at hstep
    rcases hi.2.eq_one_or_self_of_dvd _ hstep.1 with h1 | h2 <;> omega

private lemma tendsto_one_lt_gcd (x y : ℕ) (hx : 0 < x) (hg : 1 < Nat.gcd x y) :
    Filter.Tendsto (fun n : ℕ => Real.log (a x y n : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hpc : Filter.Tendsto (fun n : ℕ => (primeCount x y n : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_sqrt ?_ ?_
    · exact Filter.Eventually.of_forall fun n =>
        div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    · exact Filter.Eventually.of_forall fun n => by
        have hle : (primeCount x y n : ℝ) ≤ 1 := by
          exact_mod_cast primeCount_le_one_of_one_lt_gcd x y hx hg n
        rw [← one_div]
        exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
  simpa using tendsto_of_tendsto_primeCount x y hx 0 hpc

private lemma bounded_of_tendsto (f : ℕ → ℝ) (C : ℝ)
    (hf : Filter.Tendsto f Filter.atTop (nhds C)) :
    ∃ B : ℝ, ∀ n : ℕ, 1 ≤ n → |f n| ≤ B := by
  rcases Metric.tendsto_atTop.mp hf 1 zero_lt_one with ⟨N, hN⟩
  refine ⟨|C| + 1 + ∑ k ∈ Finset.range N, |f k|, fun n _ => ?_⟩
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, |f k| :=
    Finset.sum_nonneg fun k _ => abs_nonneg _
  by_cases hn : N ≤ n
  · have hdist : |f n - C| < 1 := by simpa [Real.dist_eq] using hN n hn
    have htri : |f n| ≤ |f n - C| + |C| := by
      simpa [sub_add_cancel] using abs_add_le (f n - C) C
    linarith
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
    have hle : |f n| ≤ ∑ k ∈ Finset.range N, |f k| :=
      Finset.single_le_sum (f := fun k => |f k|) (fun k _ => abs_nonneg (f k)) hmem
    linarith [abs_nonneg C]

/-- Asymptotic prime-hit density at the `sqrt n` scale for `y = 1` and `x ≥ 2`
(covering the original OEIS A080735 sequence at `x = 2, y = 1`). -/
def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∃ L : ℝ,
    Filter.Tendsto (fun n : ℕ => (((Finset.Ico 1 n).filter (fun k => (a x 1 k).Prime)).card : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds L)

/-- Asymptotic prime-hit density at the `sqrt n` scale for `x ≥ 2`, `y ≥ 2` with `Coprime x y`
(prime hits in non-trivial coprime arithmetic progressions modulo `y`). -/
def H2 : Prop :=
  ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → Nat.Coprime x y → ∃ L : ℝ,
    Filter.Tendsto
      (fun n : ℕ => (((Finset.Ico 1 n).filter (fun k => (a x y k).Prime)).card : ℝ) /
        Real.sqrt (n : ℝ))
      Filter.atTop (nhds L)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080735.main := by
  intro h1 h2 x y hx hy
  have hstrong : ∃ C : ℝ,
      Filter.Tendsto (fun n : ℕ => Real.log (a x y n : ℝ) / Real.sqrt (n : ℝ))
        Filter.atTop (nhds C) := by
    by_cases hx1 : x = 1
    · subst hx1
      exact ⟨0, tendsto_x_eq_one y⟩
    · by_cases hg : 1 < Nat.gcd x y
      · exact ⟨0, tendsto_one_lt_gcd x y hx hg⟩
      · have hgcd_pos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx
        have hcop : Nat.Coprime x y := by
          unfold Nat.Coprime
          omega
        by_cases hy1 : y = 1
        · subst hy1
          rcases h1 x (by omega) with ⟨L, hL⟩
          exact ⟨L * Real.log (x : ℝ), tendsto_of_tendsto_primeCount x 1 hx L hL⟩
        · rcases h2 x y (by omega) (by omega) hcop with ⟨L, hL⟩
          exact ⟨L * Real.log (x : ℝ), tendsto_of_tendsto_primeCount x y hx L hL⟩
  rcases hstrong with ⟨C, hC⟩
  exact ⟨⟨C, hC⟩, bounded_of_tendsto _ C hC⟩

end OMA.R_oeis_a080735_R1
