import OMAStatements.S_mo_477799

/-!
# Proof of MathOverflow 477799

Proves the non-terminating `q`-series identity relating `_3φ_2(a, b, q; c, d; q, q)` and
`_3φ_2(c/a, c/b, q; c, cd/(ab); q, q)` to `_2φ_1(qa/d, qb/d; qc/d; q, q)` and
`_2φ_1(qa/d, qb/d; qab/d; q, q)` with explicit `q`-Pochhammer product coefficients `Pi1` and `Pi2`.

Proof outline:
1. Establish infinite `q`-Pochhammer convergence, non-vanishing, shift identities, uniform norm
   bounds, and entire analyticity of `a ↦ (a; q)_∞`.
2. Prove the `q`-binomial theorem for `‖q‖ < 1, ‖z‖ < 1` via its functional equation.
3. Prove the exact telescoping formula for `H_k(b, d) = ∑' n, (b; q)_n / (d; q)_n * q^((k+1)*n)`
   by induction on `k` using a finite telescoping recurrence for `P_k(b, d)`.
4. Establish the Gasper-Rahman (III.34) specialization at `C = q` in the convergence region
   `‖a‖ < 1, ‖q * a / d‖ < 1` via three absolutely convergent Fubini / double-sum swaps.
5. Extend to the disk `‖q * a / d‖ < 1` by analytic continuation in `a`, deduce the full identity
   for large non-pole `d` using the symmetry `U(a, b) = U(b, a)` and the involution
   `(a, b, c, d) ↦ (c/a, c/b, c, cd/(ab))`, and extend to all nonzero `d` avoiding poles via
   analytic continuation on `ℂ \ {0}` after clearing poles.
-/

open Filter Topology OMA.S_mo_477799

namespace OMAProof.S_mo_477799

/-! ## Section 1: `qPoch` and `qPochInf` API -/

@[simp]
lemma qPoch_zero (a q : ℂ) : qPoch a q 0 = 1 := by
  simp [qPoch]

lemma qPoch_succ (a q : ℂ) (n : ℕ) :
    qPoch a q (n + 1) = qPoch a q n * (1 - a * q ^ n) := by
  simp [qPoch, Finset.prod_range_succ]

lemma qPoch_add (a q : ℂ) (m n : ℕ) :
    qPoch a q (m + n) = qPoch a q m * qPoch (a * q ^ m) q n := by
  simp only [qPoch, Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  ring

lemma qPoch_succ_left (a q : ℂ) (n : ℕ) :
    qPoch a q (n + 1) = (1 - a) * qPoch (a * q) q n := by
  have h := qPoch_add a q 1 n
  rw [add_comm] at h
  simpa [qPoch, pow_one] using h

lemma qPoch_ne_zero {a q : ℂ} {n : ℕ} (h : ∀ k < n, a * q ^ k ≠ 1) :
    qPoch a q n ≠ 0 := by
  unfold qPoch
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  exact sub_ne_zero.mpr (Ne.symm (h k (Finset.mem_range.mp hk)))

lemma qPoch_ne_zero_of_forall {a q : ℂ} (h : ∀ k : ℕ, a * q ^ k ≠ 1) (n : ℕ) :
    qPoch a q n ≠ 0 :=
  qPoch_ne_zero (fun k _ => h k)

lemma q_mul_pow_ne_one {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : q * q ^ k ≠ 1 := by
  intro h
  have h1 : ‖q * q ^ k‖ = 1 := by rw [h, norm_one]
  have h2 : ‖q * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc
      ‖q‖ * ‖q‖ ^ k ≤ ‖q‖ * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = ‖q‖ := mul_one _
      _ < 1 := hq
  linarith

lemma qPoch_q_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : qPoch q q n ≠ 0 :=
  qPoch_ne_zero_of_forall (q_mul_pow_ne_one hq) n

lemma summable_neg_mul_pow {a q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => -(a * q ^ k)) := by
  simpa [neg_mul] using (summable_geometric_of_norm_lt_one hq).mul_left (-a)

lemma summable_norm_neg_mul_pow {a q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => ‖-(a * q ^ k)‖) := by
  have h : (fun k : ℕ => ‖-(a * q ^ k)‖) = fun k : ℕ => ‖a‖ * ‖q‖ ^ k := by
    ext k; simp [norm_neg, norm_pow]
  rw [h]
  exact (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖

lemma multipliable_qPochInf {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    Multipliable (fun k : ℕ => 1 - a * q ^ k) := by
  have h := Complex.multipliable_one_add_of_summable (summable_neg_mul_pow (a := a) hq)
  simpa [sub_eq_add_neg] using h

lemma tendsto_qPoch {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    Tendsto (fun n : ℕ => qPoch a q n) atTop (nhds (qPochInf a q)) :=
  (multipliable_qPochInf hq a).tendsto_prod_tprod_nat

lemma qPochInf_ne_zero {a q : ℂ} (hq : ‖q‖ < 1) (h : ∀ k : ℕ, a * q ^ k ≠ 1) :
    qPochInf a q ≠ 0 := by
  unfold qPochInf
  have h1 : (fun k : ℕ => 1 - a * q ^ k) = fun k : ℕ => 1 + -(a * q ^ k) := by
    ext k; ring
  rw [h1]
  apply tprod_one_add_ne_zero_of_summable
  · intro k
    have hk := h k
    intro hz
    apply hk
    linear_combination -hz
  · exact summable_norm_neg_mul_pow hq

lemma qPochInf_eq_mul_shift {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) :
    qPochInf a q = qPoch a q n * qPochInf (a * q ^ n) q := by
  have h1 : Tendsto (fun N : ℕ => qPoch a q (N + n)) atTop (nhds (qPochInf a q)) :=
    (tendsto_qPoch hq a).comp (tendsto_add_atTop_nat n)
  have h2 : Tendsto (fun N : ℕ => qPoch a q n * qPoch (a * q ^ n) q N) atTop
      (nhds (qPoch a q n * qPochInf (a * q ^ n) q)) :=
    tendsto_const_nhds.mul (tendsto_qPoch hq (a * q ^ n))
  have heq : (fun N : ℕ => qPoch a q (N + n)) =
      fun N : ℕ => qPoch a q n * qPoch (a * q ^ n) q N := by
    ext N; rw [add_comm, qPoch_add]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma qPochInf_eq_one_sub_mul {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    qPochInf a q = (1 - a) * qPochInf (a * q) q := by
  simpa [qPoch, pow_one] using qPochInf_eq_mul_shift hq a 1

lemma norm_qPoch_le {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) :
    ‖qPoch a q n‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  calc
    ‖qPoch a q n‖ = ∏ k ∈ Finset.range n, ‖1 - a * q ^ k‖ := by
      simp [qPoch]
    _ ≤ ∏ k ∈ Finset.range n, Real.exp (‖a‖ * ‖q‖ ^ k) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _
      calc
        ‖1 - a * q ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖a * q ^ k‖ := norm_sub_le _ _
        _ = 1 + ‖a‖ * ‖q‖ ^ k := by simp [norm_pow]
        _ ≤ Real.exp (‖a‖ * ‖q‖ ^ k) := by linarith [Real.add_one_le_exp (‖a‖ * ‖q‖ ^ k)]
    _ = Real.exp (∑ k ∈ Finset.range n, ‖a‖ * ‖q‖ ^ k) := by
      rw [Real.exp_sum]
    _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      have hgeom : ∑ k ∈ Finset.range n, ‖q‖ ^ k ≤ (1 - ‖q‖)⁻¹ := by
        rw [geom_sum_eq (ne_of_lt hq), ← neg_div_neg_eq, neg_sub, neg_sub]
        have hpos : 0 ≤ ‖q‖ ^ n := pow_nonneg (norm_nonneg q) n
        rw [div_eq_mul_inv]
        calc
          (1 - ‖q‖ ^ n) * (1 - ‖q‖)⁻¹ ≤ 1 * (1 - ‖q‖)⁻¹ := by
            gcongr; linarith
          _ = (1 - ‖q‖)⁻¹ := one_mul _
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hgeom (norm_nonneg a)

lemma norm_qPochInf_le {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    ‖qPochInf a q‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) :=
  le_of_tendsto ((tendsto_qPoch hq a).norm)
    (Eventually.of_forall (fun n => norm_qPoch_le hq a n))

lemma exists_bound_inv_qPoch {a q : ℂ} (hq : ‖q‖ < 1) (h : ∀ k : ℕ, a * q ^ k ≠ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖(qPoch a q n)⁻¹‖ ≤ C := by
  have hne : qPochInf a q ≠ 0 := qPochInf_ne_zero hq h
  have ht : Tendsto (fun n : ℕ => ‖(qPoch a q n)⁻¹‖) atTop (nhds ‖(qPochInf a q)⁻¹‖) :=
    ((tendsto_qPoch hq a).inv₀ hne).norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) 1 zero_lt_one
  let S := Finset.range (N + 1)
  refine ⟨max (‖(qPochInf a q)⁻¹‖ + 1) (S.sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)) (fun n => ‖(qPoch a q n)⁻¹‖)), ?_, ?_⟩
  · exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  · intro n
    by_cases hn : n ≤ N
    · exact le_trans (Finset.le_sup' (f := fun k => ‖(qPoch a q k)⁻¹‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_right _ _)
    · have := hN n (le_of_not_ge hn)
      rw [Real.dist_eq] at this
      exact le_trans (by linarith [abs_lt.mp this]) (le_max_left _ _)

private lemma norm_prod_one_add_sub_one_le {n : ℕ} (z : ℕ → ℂ) :
    ‖(∏ k ∈ Finset.range n, (1 + z k)) - 1‖ ≤
      (∏ k ∈ Finset.range n, (1 + ‖z k‖)) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    set P := ∏ k ∈ Finset.range n, (1 + z k)
    set Q := ∏ k ∈ Finset.range n, (1 + ‖z k‖)
    have hPQ : ‖P‖ ≤ Q := by
      simp only [P, Q, norm_prod]
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _
      exact norm_add_le 1 (z k) |>.trans_eq (by rw [norm_one])
    have hdecomp : P * (1 + z n) - 1 = (P - 1) + P * z n := by ring
    rw [hdecomp]
    calc
      ‖(P - 1) + P * z n‖ ≤ ‖P - 1‖ + ‖P * z n‖ := norm_add_le _ _
      _ = ‖P - 1‖ + ‖P‖ * ‖z n‖ := by rw [norm_mul]
      _ ≤ (Q - 1) + Q * ‖z n‖ := by gcongr
      _ = Q * (1 + ‖z n‖) - 1 := by ring

lemma norm_qPoch_sub_one_le {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) :
    ‖qPoch a q n - 1‖ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) - 1 := by
  have h1 := norm_prod_one_add_sub_one_le (n := n) (fun k => -(a * q ^ k))
  have heq : (∏ k ∈ Finset.range n, (1 + -(a * q ^ k))) = qPoch a q n := by
    unfold qPoch; apply Finset.prod_congr rfl; intro k _; ring
  rw [heq] at h1
  refine h1.trans (sub_le_sub_right ?_ 1)
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  calc
    ∏ k ∈ Finset.range n, (1 + ‖-(a * q ^ k)‖)
        ≤ ∏ k ∈ Finset.range n, Real.exp (‖a‖ * ‖q‖ ^ k) := by
          apply Finset.prod_le_prod (fun _ _ => by positivity)
          intro k _
          simp only [norm_neg, norm_mul, norm_pow]
          linarith [Real.add_one_le_exp (‖a‖ * ‖q‖ ^ k)]
    _ = Real.exp (∑ k ∈ Finset.range n, ‖a‖ * ‖q‖ ^ k) := by rw [Real.exp_sum]
    _ ≤ Real.exp (‖a‖ / (1 - ‖q‖)) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg a)
      rw [geom_sum_eq (ne_of_lt hq), ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
      have : 0 ≤ ‖q‖ ^ n := pow_nonneg (norm_nonneg q) n
      calc (1 - ‖q‖ ^ n) * (1 - ‖q‖)⁻¹ ≤ 1 * (1 - ‖q‖)⁻¹ := by gcongr; linarith
        _ = (1 - ‖q‖)⁻¹ := one_mul _

lemma norm_qPochInf_sub_qPoch_le {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) (N : ℕ) :
    ‖qPochInf a q - qPoch a q N‖ ≤
      Real.exp (‖a‖ / (1 - ‖q‖)) * (Real.exp (‖a‖ * ‖q‖ ^ N / (1 - ‖q‖)) - 1) := by
  rw [qPochInf_eq_mul_shift hq a N]
  have hfac : qPoch a q N * qPochInf (a * q ^ N) q - qPoch a q N =
      qPoch a q N * (qPochInf (a * q ^ N) q - 1) := by ring
  rw [hfac, norm_mul]
  have htail : ‖qPochInf (a * q ^ N) q - 1‖ ≤
      Real.exp (‖a‖ * ‖q‖ ^ N / (1 - ‖q‖)) - 1 := by
    have ht := ((tendsto_qPoch hq (a * q ^ N)).sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
    refine le_of_tendsto ht (Eventually.of_forall fun m => ?_)
    simpa [norm_mul, norm_pow] using norm_qPoch_sub_one_le hq (a * q ^ N) m
  exact mul_le_mul (norm_qPoch_le hq a N) htail (norm_nonneg _) (Real.exp_nonneg _)

lemma analyticOnNhd_qPochInf {q : ℂ} (hq : ‖q‖ < 1) :
    AnalyticOnNhd ℂ (fun a : ℂ => qPochInf a q) Set.univ := by
  have hdiff : DifferentiableOn ℂ (fun a : ℂ => qPochInf a q) Set.univ := by
    intro z _
    have hR : 0 < ‖z‖ + 1 := by positivity
    let R := ‖z‖ + 1
    have htu : TendstoUniformlyOn (fun N a => qPoch a q N) (fun a => qPochInf a q) atTop
        (Metric.ball (0 : ℂ) R) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hlim : Tendsto (fun N : ℕ =>
          Real.exp (R / (1 - ‖q‖)) * (Real.exp (R * ‖q‖ ^ N / (1 - ‖q‖)) - 1))
          atTop (nhds 0) := by
        have h0 : Tendsto (fun N : ℕ => R * ‖q‖ ^ N / (1 - ‖q‖)) atTop (nhds 0) := by
          have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul R
          simpa using this.div_const (1 - ‖q‖)
        have h1 : Tendsto (fun N : ℕ => Real.exp (R * ‖q‖ ^ N / (1 - ‖q‖)) - 1)
            atTop (nhds (Real.exp 0 - 1)) :=
          (Real.continuous_exp.tendsto 0).comp h0 |>.sub tendsto_const_nhds
        simpa [Real.exp_zero] using h1.const_mul (Real.exp (R / (1 - ‖q‖)))
      filter_upwards [eventually_atTop.mpr ((Metric.tendsto_atTop.mp hlim) ε hε)] with N hN a ha
      have haR : ‖a‖ ≤ R := (mem_ball_zero_iff.mp ha).le
      have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
      rw [dist_eq_norm]
      calc
        ‖qPochInf a q - qPoch a q N‖
            ≤ Real.exp (‖a‖ / (1 - ‖q‖)) * (Real.exp (‖a‖ * ‖q‖ ^ N / (1 - ‖q‖)) - 1) :=
              norm_qPochInf_sub_qPoch_le hq a N
        _ ≤ Real.exp (R / (1 - ‖q‖)) * (Real.exp (R * ‖q‖ ^ N / (1 - ‖q‖)) - 1) := by
          have hnonneg : 0 ≤ Real.exp (‖a‖ * ‖q‖ ^ N / (1 - ‖q‖)) - 1 := by
            have : (0 : ℝ) ≤ ‖a‖ * ‖q‖ ^ N / (1 - ‖q‖) := by positivity
            linarith [Real.one_le_exp this]
          gcongr
        _ < ε := by
          rw [Real.dist_eq, sub_zero] at hN
          exact (le_abs_self _).trans_lt hN
    have hdBall : DifferentiableOn ℂ (fun a => qPochInf a q) (Metric.ball 0 R) := by
      apply htu.tendstoLocallyUniformlyOn.differentiableOn _ Metric.isOpen_ball
      refine Eventually.of_forall fun N => ?_
      have : Differentiable ℂ (fun a : ℂ => qPoch a q N) := by
        unfold qPoch
        fun_prop
      exact this.differentiableOn
    have hz : z ∈ Metric.ball (0 : ℂ) R := by simp [R]
    exact (hdBall.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_univ

/-! ## Section 2: The `q`-binomial theorem -/

private lemma summable_qBinom {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (a : ℂ) :
    Summable (fun n : ℕ => qPoch a q n / qPoch q q n * z ^ n) := by
  obtain ⟨C, hC, hCb⟩ := exists_bound_inv_qPoch hq (q_mul_pow_ne_one hq)
  apply Summable.of_norm_bounded (g := fun n : ℕ => (Real.exp (‖a‖ / (1 - ‖q‖)) * C) * ‖z‖ ^ n)
  · exact (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _
  · intro n
    rw [norm_mul, norm_div, norm_pow, div_eq_mul_inv, ← norm_inv]
    gcongr
    · exact norm_qPoch_le hq a n
    · exact hCb n

private lemma qBinom_func_eq {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (a : ℂ) :
    (1 - z) * (∑' n : ℕ, qPoch a q n / qPoch q q n * z ^ n) =
      (1 - a * z) * (∑' n : ℕ, qPoch a q n / qPoch q q n * (q * z) ^ n) := by
  have hqz : ‖q * z‖ < 1 := by
    rw [norm_mul]
    calc ‖q‖ * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
      _ = ‖z‖ := one_mul _
      _ < 1 := hz
  have hs1 := summable_qBinom hq hz a
  have hs2 := summable_qBinom hq hqz a
  have hL : (1 - z) * (∑' n : ℕ, qPoch a q n / qPoch q q n * z ^ n) =
      1 + ∑' m : ℕ, (qPoch a q (m + 1) / qPoch q q (m + 1) - qPoch a q m / qPoch q q m) *
        z ^ (m + 1) := by
    rw [sub_mul, one_mul]
    conv_lhs => arg 1; rw [hs1.tsum_eq_zero_add]
    rw [← tsum_mul_left]
    have hs1' : Summable (fun m : ℕ => qPoch a q (m + 1) / qPoch q q (m + 1) * z ^ (m + 1)) :=
      hs1.comp_injective (add_left_injective 1)
    have hs1m : Summable (fun m : ℕ => z * (qPoch a q m / qPoch q q m * z ^ m)) :=
      hs1.mul_left z
    rw [qPoch_zero, qPoch_zero, div_one, pow_zero, mul_one, add_sub_assoc, ← hs1'.tsum_sub hs1m]
    congr 1; apply tsum_congr; intro m; ring
  have hR : (1 - a * z) * (∑' n : ℕ, qPoch a q n / qPoch q q n * (q * z) ^ n) =
      1 + ∑' m : ℕ, (qPoch a q (m + 1) / qPoch q q (m + 1) * q ^ (m + 1) -
        a * (qPoch a q m / qPoch q q m) * q ^ m) * z ^ (m + 1) := by
    rw [sub_mul, one_mul]
    conv_lhs => arg 1; rw [hs2.tsum_eq_zero_add]
    rw [← tsum_mul_left]
    have hs2' : Summable (fun m : ℕ =>
        qPoch a q (m + 1) / qPoch q q (m + 1) * (q * z) ^ (m + 1)) :=
      hs2.comp_injective (add_left_injective 1)
    have hs2m : Summable (fun m : ℕ =>
        (a * z) * (qPoch a q m / qPoch q q m * (q * z) ^ m)) :=
      hs2.mul_left (a * z)
    rw [qPoch_zero, qPoch_zero, div_one, pow_zero, mul_one, add_sub_assoc, ← hs2'.tsum_sub hs2m]
    congr 1; apply tsum_congr; intro m; ring
  rw [hL, hR]
  congr 1
  apply tsum_congr
  intro m
  have hqm : qPoch q q m ≠ 0 := qPoch_q_ne_zero hq m
  have hqm1 : 1 - q * q ^ m ≠ 0 := sub_ne_zero.mpr (Ne.symm (q_mul_pow_ne_one hq m))
  rw [qPoch_succ a q m, qPoch_succ q q m]
  set A := qPoch a q m
  set Q := qPoch q q m
  set T := 1 - q * q ^ m
  have hL1 : A * (1 - a * q ^ m) / (Q * T) - A / Q = A * (q * q ^ m - a * q ^ m) / (Q * T) := by
    rw [div_sub_div _ _ (mul_ne_zero hqm hqm1) hqm]
    have : A * (1 - a * q ^ m) * Q - Q * T * A = Q * (A * (q * q ^ m - a * q ^ m)) := by
      simp only [T]; ring
    rw [this, mul_comm (Q * T) Q, mul_div_mul_left _ _ hqm]
  have hR1 : A * (1 - a * q ^ m) / (Q * T) * q ^ (m + 1) - a * (A / Q) * q ^ m =
      A * (q * q ^ m - a * q ^ m) / (Q * T) := by
    have hpow : q ^ (m + 1) = q * q ^ m := by ring
    rw [hpow, div_mul_eq_mul_div, mul_div_assoc', div_mul_eq_mul_div,
      div_sub_div _ _ (mul_ne_zero hqm hqm1) hqm]
    have : A * (1 - a * q ^ m) * (q * q ^ m) * Q - Q * T * (a * A * q ^ m) =
        Q * (A * (q * q ^ m - a * q ^ m)) := by
      simp only [T]; ring
    rw [this, mul_comm (Q * T) Q, mul_div_mul_left _ _ hqm]
  rw [hL1, hR1]

private lemma qBinom_iter {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (a : ℂ) (N : ℕ) :
    (∑' n : ℕ, qPoch a q n / qPoch q q n * z ^ n) =
      (qPoch (a * z) q N / qPoch z q N) *
        (∑' n : ℕ, qPoch a q n / qPoch q q n * (q ^ N * z) ^ n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih]
    have hqNz : ‖q ^ N * z‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖q‖ ^ N * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
        _ = ‖z‖ := one_mul _
        _ < 1 := hz
    have hfe := qBinom_func_eq hq hqNz a
    have hne : 1 - q ^ N * z ≠ 0 := by
      intro h
      have h1 : ‖q ^ N * z‖ = 1 := by
        have : q ^ N * z = 1 := by linear_combination -h
        rw [this, norm_one]
      linarith
    have hstep : (∑' n : ℕ, qPoch a q n / qPoch q q n * (q ^ N * z) ^ n) =
        ((1 - a * (q ^ N * z)) / (1 - q ^ N * z)) *
          (∑' n : ℕ, qPoch a q n / qPoch q q n * (q * (q ^ N * z)) ^ n) := by
      rw [div_mul_eq_mul_div, eq_div_iff hne]
      linear_combination hfe
    rw [hstep, qPoch_succ (a * z) q N, qPoch_succ z q N]
    have hpow : q * (q ^ N * z) = q ^ (N + 1) * z := by ring
    rw [hpow]
    have hne1 : 1 - z * q ^ N ≠ 0 := by rwa [mul_comm]
    have hne2 : qPoch z q N ≠ 0 := qPoch_ne_zero (fun k _ => by
      intro hk
      have h1 : ‖z * q ^ k‖ = 1 := by rw [hk, norm_one]
      have h2 : ‖z * q ^ k‖ < 1 := by
        rw [norm_mul, norm_pow]
        calc ‖z‖ * ‖q‖ ^ k ≤ ‖z‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
          _ = ‖z‖ := mul_one _
          _ < 1 := hz
      linarith)
    field_simp [hne, hne1, hne2]

lemma qBinomial {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (a : ℂ) :
    (∑' n : ℕ, qPoch a q n / qPoch q q n * z ^ n) = qPochInf (a * z) q / qPochInf z q := by
  have hz_ne : ∀ k : ℕ, z * q ^ k ≠ 1 := by
    intro k hk
    have h1 : ‖z * q ^ k‖ = 1 := by rw [hk, norm_one]
    have h2 : ‖z * q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖z‖ * ‖q‖ ^ k ≤ ‖z‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
        _ = ‖z‖ := mul_one _
        _ < 1 := hz
    linarith
  have ht_ratio : Tendsto (fun N : ℕ => qPoch (a * z) q N / qPoch z q N) atTop
      (nhds (qPochInf (a * z) q / qPochInf z q)) :=
    (tendsto_qPoch hq (a * z)).div (tendsto_qPoch hq z) (qPochInf_ne_zero hq hz_ne)
  obtain ⟨C, hC, hCb⟩ := exists_bound_inv_qPoch hq (q_mul_pow_ne_one hq)
  set M := Real.exp (‖a‖ / (1 - ‖q‖)) * C
  have ht_tail : Tendsto
      (fun N : ℕ => ∑' n : ℕ, qPoch a q n / qPoch q q n * (q ^ N * z) ^ n) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim : Tendsto (fun N : ℕ => M * (‖q‖ ^ N * ‖z‖) / (1 - ‖z‖)) atTop (nhds 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖z‖
      simpa using (h0.const_mul M).div_const (1 - ‖z‖)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    have hN := hN₀ N hN
    set w := q ^ N * z
    have hw_le : ‖w‖ ≤ ‖q‖ ^ N * ‖z‖ := by simp [w, norm_pow]
    have hw_lt : ‖w‖ < 1 := by
      calc ‖w‖ ≤ ‖q‖ ^ N * ‖z‖ := hw_le
        _ ≤ 1 * ‖z‖ := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
        _ = ‖z‖ := one_mul _
        _ < 1 := hz
    have hsw := summable_qBinom hq hw_lt a
    rw [dist_eq_norm, hsw.tsum_eq_zero_add, qPoch_zero, qPoch_zero, div_one, pow_zero, mul_one,
      add_sub_cancel_left]
    have hbound : ‖∑' m : ℕ, qPoch a q (m + 1) / qPoch q q (m + 1) * w ^ (m + 1)‖ ≤
        M * ‖w‖ / (1 - ‖w‖) := by
      have hsg : Summable (fun m : ℕ => (M * ‖w‖) * ‖w‖ ^ m) :=
        (summable_geometric_of_lt_one (norm_nonneg w) hw_lt).mul_left _
      calc
        ‖∑' m : ℕ, qPoch a q (m + 1) / qPoch q q (m + 1) * w ^ (m + 1)‖
            ≤ ∑' m : ℕ, ‖qPoch a q (m + 1) / qPoch q q (m + 1) * w ^ (m + 1)‖ :=
              norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr hsw).norm
        _ ≤ ∑' m : ℕ, (M * ‖w‖) * ‖w‖ ^ m := by
          apply Summable.tsum_le_tsum _ ((summable_nat_add_iff 1).mpr hsw).norm hsg
          intro m
          rw [norm_mul, norm_div, norm_pow, pow_succ', div_eq_mul_inv, ← norm_inv]
          calc
            ‖qPoch a q (m + 1)‖ * ‖(qPoch q q (m + 1))⁻¹‖ * (‖w‖ * ‖w‖ ^ m)
                ≤ (Real.exp (‖a‖ / (1 - ‖q‖)) * C) * (‖w‖ * ‖w‖ ^ m) := by
                  gcongr
                  · exact norm_qPoch_le hq a (m + 1)
                  · exact hCb (m + 1)
            _ = (M * ‖w‖) * ‖w‖ ^ m := by ring
        _ = (M * ‖w‖) * (1 - ‖w‖)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw_lt]
        _ = M * ‖w‖ / (1 - ‖w‖) := by rw [div_eq_mul_inv]
    have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
    have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz
    have hle_z : ‖w‖ ≤ ‖z‖ := by
      calc ‖w‖ ≤ ‖q‖ ^ N * ‖z‖ := hw_le
        _ ≤ 1 * ‖z‖ := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
        _ = ‖z‖ := one_mul _
    calc
      ‖∑' m : ℕ, qPoch a q (m + 1) / qPoch q q (m + 1) * w ^ (m + 1)‖
          ≤ M * ‖w‖ / (1 - ‖w‖) := hbound
      _ ≤ M * (‖q‖ ^ N * ‖z‖) / (1 - ‖z‖) := by
        apply div_le_div₀ (by positivity)
        · gcongr
        · exact h1z
        · linarith
      _ < ε := by
        rw [Real.dist_eq, sub_zero] at hN
        exact (le_abs_self _).trans_lt hN
  have hprod := ht_ratio.mul ht_tail
  rw [mul_one] at hprod
  have hconst : Tendsto (fun _ : ℕ => ∑' n : ℕ, qPoch a q n / qPoch q q n * z ^ n) atTop
      (nhds (∑' n : ℕ, qPoch a q n / qPoch q q n * z ^ n)) := tendsto_const_nhds
  have heq : (fun _ : ℕ => ∑' n : ℕ, qPoch a q n / qPoch q q n * z ^ n) =
      fun N : ℕ => (qPoch (a * z) q N / qPoch z q N) *
        (∑' n : ℕ, qPoch a q n / qPoch q q n * (q ^ N * z) ^ n) := by
    ext N; exact qBinom_iter hq hz a N
  rw [heq] at hconst
  exact tendsto_nhds_unique hconst hprod

/-! ## Section 3: Telescoping formula for `H_k(b, d)` -/

noncomputable def H (b d q : ℂ) (k : ℕ) : ℂ :=
  ∑' n : ℕ, qPoch b q n / qPoch d q n * (q ^ (k + 1)) ^ n

noncomputable def P (b d q : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1),
    (qPoch q q k / qPoch q q (k - j)) *
      (qPoch b q j / qPoch (q * b / d) q (j + 1)) * (q / d) ^ j

lemma summable_H {b d q : ℂ} (hq : ‖q‖ < 1) (hd : ∀ k : ℕ, d * q ^ k ≠ 1) (k : ℕ) :
    Summable (fun n : ℕ => qPoch b q n / qPoch d q n * (q ^ (k + 1)) ^ n) := by
  obtain ⟨C, _, hCb⟩ := exists_bound_inv_qPoch hq hd
  have hqk : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  apply Summable.of_norm_bounded (g := fun n : ℕ =>
      (Real.exp (‖b‖ / (1 - ‖q‖)) * C) * ‖q ^ (k + 1)‖ ^ n)
  · exact (summable_geometric_of_lt_one (norm_nonneg _) hqk).mul_left _
  · intro n
    rw [norm_mul, norm_div, norm_pow, div_eq_mul_inv, ← norm_inv]
    gcongr
    · exact norm_qPoch_le hq b n
    · exact hCb n

lemma H_zero {b d q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hd0 : d ≠ 0)
    (hd : ∀ k : ℕ, d * q ^ k ≠ 1) (hqbd : 1 - q * b / d ≠ 0) :
    H b d q 0 = (1 - q / d) / (1 - q * b / d) +
      (q / d) / (1 - q * b / d) * (qPochInf b q / qPochInf d q) := by
  let u : ℕ → ℂ
    | 0 => 1 - d / q
    | n + 1 => qPoch b q (n + 1) / qPoch d q n
  have hstep : ∀ n : ℕ,
      (1 - q * b / d) * (qPoch b q n / qPoch d q n * (q ^ 1) ^ n) =
        (q / d) * (u (n + 1) - u n) := by
    intro n
    cases n with
    | zero =>
      simp only [u, qPoch_zero, qPoch_succ, pow_zero, pow_one, one_mul, div_one, mul_one]
      field_simp [hq0, hd0]
      ring
    | succ n =>
      simp only [u, pow_one]
      have hdn : qPoch d q n ≠ 0 := qPoch_ne_zero_of_forall hd n
      have hdn1 : 1 - d * q ^ n ≠ 0 := sub_ne_zero.mpr (Ne.symm (hd n))
      rw [qPoch_succ b q (n + 1), qPoch_succ d q n]
      field_simp [hq0, hd0, hdn, hdn1]
      ring
  have hsum : ∀ N : ℕ, 1 ≤ N →
      (1 - q * b / d) * (∑ n ∈ Finset.range N, qPoch b q n / qPoch d q n * (q ^ 1) ^ n) =
        (q / d) * (qPoch b q N / qPoch d q (N - 1)) + (1 - q / d) := by
    intro N hN
    rw [Finset.mul_sum]
    have : (∑ n ∈ Finset.range N,
        (1 - q * b / d) * (qPoch b q n / qPoch d q n * (q ^ 1) ^ n)) =
        (q / d) * ∑ n ∈ Finset.range N, (u (n + 1) - u n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n _ => hstep n)
    rw [this, Finset.sum_range_sub u N]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    simp only [u, Nat.add_sub_cancel]
    field_simp [hq0, hd0]
    ring
  have hs := summable_H (b := b) hq hd 0
  have htL : Tendsto (fun N : ℕ =>
      (1 - q * b / d) * ∑ n ∈ Finset.range N, qPoch b q n / qPoch d q n * (q ^ 1) ^ n)
      atTop (nhds ((1 - q * b / d) * H b d q 0)) :=
    tendsto_const_nhds.mul hs.hasSum.tendsto_sum_nat
  have htR : Tendsto (fun N : ℕ =>
      (q / d) * (qPoch b q (N + 1) / qPoch d q N) + (1 - q / d))
      atTop (nhds ((q / d) * (qPochInf b q / qPochInf d q) + (1 - q / d))) := by
    have hb := (tendsto_qPoch hq b).comp (tendsto_add_atTop_nat 1)
    have hd_t := tendsto_qPoch hq d
    exact (tendsto_const_nhds.mul (hb.div hd_t (qPochInf_ne_zero hq hd))).add tendsto_const_nhds
  have htL' : Tendsto (fun N : ℕ =>
      (1 - q * b / d) * ∑ n ∈ Finset.range (N + 1), qPoch b q n / qPoch d q n * (q ^ 1) ^ n)
      atTop (nhds ((1 - q * b / d) * H b d q 0)) :=
    htL.comp (tendsto_add_atTop_nat 1)
  have heq : (fun N : ℕ =>
      (1 - q * b / d) * ∑ n ∈ Finset.range (N + 1), qPoch b q n / qPoch d q n * (q ^ 1) ^ n) =
      fun N : ℕ => (q / d) * (qPoch b q (N + 1) / qPoch d q N) + (1 - q / d) := by
    ext N; simpa using hsum (N + 1) (Nat.succ_pos N)
  rw [heq] at htL'
  have hfin := tendsto_nhds_unique htL' htR
  apply mul_left_cancel₀ hqbd
  rw [hfin, mul_add, mul_div_cancel₀ _ hqbd, ← mul_assoc, mul_div_cancel₀ _ hqbd]
  ring

lemma H_rec {b d q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hd0 : d ≠ 0)
    (hd : ∀ k : ℕ, d * q ^ k ≠ 1) (k : ℕ) :
    (1 - q ^ (k + 2) * b / d) * H b d q (k + 1) =
      (1 - q / d) + (q / d) * (1 - q ^ (k + 1)) * H b d q k := by
  let m := k + 1
  let v : ℕ → ℂ
    | 0 => 1 - d / q
    | n + 1 => qPoch b q (n + 1) / qPoch d q n * (q ^ m) ^ (n + 1)
  have hstep : ∀ n : ℕ,
      (1 - q ^ (m + 1) * b / d) * (qPoch b q n / qPoch d q n * (q ^ (m + 1)) ^ n) -
        (q / d) * (1 - q ^ m) * (qPoch b q n / qPoch d q n * (q ^ m) ^ n) =
      (q / d) * (v (n + 1) - v n) := by
    intro n
    cases n with
    | zero =>
      simp only [v, qPoch_zero, qPoch_succ, pow_zero, one_mul, div_one, mul_one]
      field_simp [hq0, hd0]
      ring
    | succ n =>
      simp only [v]
      have hdn : qPoch d q n ≠ 0 := qPoch_ne_zero_of_forall hd n
      have hdn1 : 1 - d * q ^ n ≠ 0 := sub_ne_zero.mpr (Ne.symm (hd n))
      rw [qPoch_succ b q (n + 1), qPoch_succ d q n]
      have hp1 : (q ^ (m + 1)) ^ (n + 1) = (q ^ m) ^ (n + 1) * q ^ (n + 1) := by
        rw [pow_succ q m, mul_pow]
      have hp2 : (q ^ m) ^ (n + 2) = (q ^ m) ^ (n + 1) * q ^ m := by
        rw [pow_succ]
      rw [hp1, hp2]
      field_simp [hq0, hd0, hdn, hdn1]
      ring
  have hs1 := summable_H (b := b) hq hd (k + 1)
  have hs0 := summable_H (b := b) hq hd k
  have htL : Tendsto (fun N : ℕ =>
      (1 - q ^ (m + 1) * b / d) *
        (∑ n ∈ Finset.range (N + 1), qPoch b q n / qPoch d q n * (q ^ (m + 1)) ^ n) -
      (q / d) * (1 - q ^ m) *
        (∑ n ∈ Finset.range (N + 1), qPoch b q n / qPoch d q n * (q ^ m) ^ n))
      atTop (nhds ((1 - q ^ (m + 1) * b / d) * H b d q (k + 1) -
        (q / d) * (1 - q ^ m) * H b d q k)) :=
    ((tendsto_const_nhds.mul hs1.hasSum.tendsto_sum_nat).sub
      (tendsto_const_nhds.mul hs0.hasSum.tendsto_sum_nat)).comp (tendsto_add_atTop_nat 1)
  have htV : Tendsto (fun N : ℕ => v (N + 1)) atTop (nhds 0) := by
    have hb := (tendsto_qPoch hq b).comp (tendsto_add_atTop_nat 1)
    have hd_t := tendsto_qPoch hq d
    have hqm : ‖q ^ m‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
    have hpow : Tendsto (fun N : ℕ => (q ^ m) ^ (N + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqm).comp (tendsto_add_atTop_nat 1)
    simpa [v] using (hb.div hd_t (qPochInf_ne_zero hq hd)).mul hpow
  have htR : Tendsto (fun N : ℕ => (q / d) * (v (N + 1) - v 0)) atTop
      (nhds (1 - q / d)) := by
    have h1 := (tendsto_const_nhds (x := q / d)).mul (htV.sub (tendsto_const_nhds (x := v 0)))
    have hval : (q / d) * (0 - v 0) = 1 - q / d := by
      simp only [v]
      field_simp [hq0, hd0]
      ring
    rwa [hval] at h1
  have heq : (fun N : ℕ =>
      (1 - q ^ (m + 1) * b / d) *
        (∑ n ∈ Finset.range (N + 1), qPoch b q n / qPoch d q n * (q ^ (m + 1)) ^ n) -
      (q / d) * (1 - q ^ m) *
        (∑ n ∈ Finset.range (N + 1), qPoch b q n / qPoch d q n * (q ^ m) ^ n)) =
      fun N : ℕ => (q / d) * (v (N + 1) - v 0) := by
    ext N
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_range_sub v (N + 1),
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => hstep n)
  rw [heq] at htL
  have hfin := tendsto_nhds_unique htL htR
  linear_combination hfin

lemma P_rec {b d q : ℂ} (hq : ‖q‖ < 1)
    (hqbd : ∀ n : ℕ, (q * b / d) * q ^ n ≠ 1) (k : ℕ) :
    (1 - q ^ (k + 2) * b / d) * P b d q (k + 1) =
      1 + (q / d) * (1 - q ^ (k + 1)) * P b d q k := by
  let m := k + 1
  let W : ℕ → ℂ := fun j =>
    if j ≤ m then
      (qPoch q q m / qPoch q q (m - j)) * (qPoch b q j / qPoch (q * b / d) q j) * (q / d) ^ j
    else 0
  have hW0 : W 0 = 1 := by
    simp only [W, Nat.zero_le, ↓reduceIte, Nat.sub_zero, qPoch_zero, div_one, pow_zero, mul_one]
    exact div_self (qPoch_q_ne_zero hq m)
  have hWm1 : W (m + 1) = 0 := by
    simp [W]
  have hstep : ∀ j ∈ Finset.range (m + 1),
      W j - W (j + 1) =
        (1 - q ^ (m + 1) * b / d) *
          ((qPoch q q m / qPoch q q (m - j)) *
            (qPoch b q j / qPoch (q * b / d) q (j + 1)) * (q / d) ^ j) -
        (if j < m then
          (q / d) * (1 - q ^ m) *
            ((qPoch q q (m - 1) / qPoch q q (m - 1 - j)) *
              (qPoch b q j / qPoch (q * b / d) q (j + 1)) * (q / d) ^ j)
         else 0) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hqbdj : qPoch (q * b / d) q j ≠ 0 := qPoch_ne_zero_of_forall hqbd j
    have hqbdj1 : 1 - (q * b / d) * q ^ j ≠ 0 := sub_ne_zero.mpr (Ne.symm (hqbd j))
    by_cases hlt : j < m
    · have hj1m : j + 1 ≤ m := hlt
      simp only [W, hjm, hj1m, hlt, ↓reduceIte]
      have hsub1 : m - j = (m - (j + 1)) + 1 := by omega
      have hsub2 : m - 1 - j = m - (j + 1) := by omega
      have hqm1 : qPoch q q m = qPoch q q (m - 1) * (1 - q * q ^ (m - 1)) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        exact qPoch_succ q q (m - 1)
      have hqm_pow : q * q ^ (m - 1) = q ^ m := by
        rw [← pow_succ', show m - 1 + 1 = m by omega]
      have hqsub : qPoch q q (m - j) =
          qPoch q q (m - (j + 1)) * (1 - q * q ^ (m - (j + 1))) := by
        rw [hsub1, qPoch_succ]
      have hqsub_pow : q * q ^ (m - (j + 1)) = q ^ (m - j) := by
        rw [← pow_succ', show m - (j + 1) + 1 = m - j by omega]
      have hq_ne1 : qPoch q q (m - (j + 1)) ≠ 0 := qPoch_q_ne_zero hq _
      have hq_ne2 : 1 - q ^ (m - j) ≠ 0 := by
        rw [← hqsub_pow]; exact sub_ne_zero.mpr (Ne.symm (q_mul_pow_ne_one hq _))
      have hqpow_add : q ^ (m - j) * q ^ j = q ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hjm]
      have hcore : (1 - q * b / d * q ^ j) - (q / d) * (1 - q ^ (m - j)) * (1 - b * q ^ j) =
          (1 - q ^ (m + 1) * b / d) - (q / d) * (1 - q ^ (m - j)) := by
        have h1 : q * (q ^ (m - j) * q ^ j) = q ^ (m + 1) := by rw [hqpow_add]; ring
        have h2 : q / d * (1 - q ^ (m - j)) * (1 - b * q ^ j) =
            q / d * (1 - q ^ (m - j)) - q * b / d * q ^ j + q * (q ^ (m - j) * q ^ j) * b / d := by
          ring
        rw [h2, h1]; ring
      rw [hsub2, qPoch_succ b q j, qPoch_succ (q * b / d) q j, hqsub, hqsub_pow, hqm1, hqm_pow]
      set R1 := qPoch q q (m - 1) * (1 - q ^ m) / (qPoch q q (m - (j + 1)) * (1 - q ^ (m - j)))
      set R2 := qPoch b q j / (qPoch (q * b / d) q j * (1 - q * b / d * q ^ j))
      have hL_eq : R1 * (qPoch b q j / qPoch (q * b / d) q j) * (q / d) ^ j -
          qPoch q q (m - 1) * (1 - q ^ m) / qPoch q q (m - (j + 1)) *
            (qPoch b q j * (1 - b * q ^ j) /
              (qPoch (q * b / d) q j * (1 - q * b / d * q ^ j))) * (q / d) ^ (j + 1) =
          R1 * R2 * (q / d) ^ j *
            ((1 - q * b / d * q ^ j) - (q / d) * (1 - q ^ (m - j)) * (1 - b * q ^ j)) := by
        have h1 : qPoch b q j / qPoch (q * b / d) q j = R2 * (1 - q * b / d * q ^ j) := by
          simp only [R2]; rw [← div_div, div_mul_cancel₀ _ hqbdj1]
        have h2 : qPoch q q (m - 1) * (1 - q ^ m) / qPoch q q (m - (j + 1)) =
            R1 * (1 - q ^ (m - j)) := by
          simp only [R1]; rw [← div_div, div_mul_cancel₀ _ hq_ne2]
        rw [h1, h2, pow_succ]
        simp only [R2]
        ring
      have hR_eq : (1 - q ^ (m + 1) * b / d) * (R1 * R2 * (q / d) ^ j) -
          q / d * (1 - q ^ m) *
            (qPoch q q (m - 1) / qPoch q q (m - (j + 1)) * R2 * (q / d) ^ j) =
          R1 * R2 * (q / d) ^ j *
            ((1 - q ^ (m + 1) * b / d) - (q / d) * (1 - q ^ (m - j))) := by
        have h3 : (1 - q ^ m) * (qPoch q q (m - 1) / qPoch q q (m - (j + 1))) =
            R1 * (1 - q ^ (m - j)) := by
          simp only [R1]
          rw [mul_div_assoc', mul_comm (1 - q ^ m), ← div_div, div_mul_cancel₀ _ hq_ne2]
        calc
          (1 - q ^ (m + 1) * b / d) * (R1 * R2 * (q / d) ^ j) -
              q / d * (1 - q ^ m) *
                (qPoch q q (m - 1) / qPoch q q (m - (j + 1)) * R2 * (q / d) ^ j)
            = (1 - q ^ (m + 1) * b / d) * (R1 * R2 * (q / d) ^ j) -
              (q / d) * ((1 - q ^ m) * (qPoch q q (m - 1) / qPoch q q (m - (j + 1)))) *
                R2 * (q / d) ^ j := by ring
          _ = (1 - q ^ (m + 1) * b / d) * (R1 * R2 * (q / d) ^ j) -
              (q / d) * (R1 * (1 - q ^ (m - j))) * R2 * (q / d) ^ j := by rw [h3]
          _ = R1 * R2 * (q / d) ^ j *
              ((1 - q ^ (m + 1) * b / d) - (q / d) * (1 - q ^ (m - j))) := by ring
      rw [hL_eq, hR_eq, hcore]
    · have hjeq : j = m := le_antisymm hjm (not_lt.mp hlt)
      subst hjeq
      have hnot : ¬ (m + 1 ≤ m) := by omega
      simp only [W, le_refl, hnot, lt_irrefl, ↓reduceIte, Nat.sub_self, qPoch_zero, div_one,
        sub_zero]
      rw [qPoch_succ (q * b / d) q m]
      have hpow : 1 - q ^ (m + 1) * b / d = 1 - q * b / d * q ^ m := by ring
      rw [hpow, ← div_div]
      have hdiv : (1 - q * b / d * q ^ m) *
          (qPoch b q m / qPoch (q * b / d) q m / (1 - q * b / d * q ^ m)) =
          qPoch b q m / qPoch (q * b / d) q m := by
        rw [mul_comm, div_mul_cancel₀ _ hqbdj1]
      calc
        qPoch q q m * (qPoch b q m / qPoch (q * b / d) q m) * (q / d) ^ m
          = qPoch q q m * ((1 - q * b / d * q ^ m) *
              (qPoch b q m / qPoch (q * b / d) q m / (1 - q * b / d * q ^ m))) *
              (q / d) ^ m := by rw [hdiv]
        _ = (1 - q * b / d * q ^ m) *
              (qPoch q q m * (qPoch b q m / qPoch (q * b / d) q m / (1 - q * b / d * q ^ m)) *
                (q / d) ^ m) := by ring
  have htel : ∑ j ∈ Finset.range (m + 1), (W j - W (j + 1)) = 1 := by
    rw [Finset.sum_range_sub' W (m + 1), hW0, hWm1, sub_zero]
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.mul_sum] at htel
  have htail : (∑ j ∈ Finset.range (m + 1),
      if j < m then
        (q / d) * (1 - q ^ m) *
          ((qPoch q q (m - 1) / qPoch q q (m - 1 - j)) *
            (qPoch b q j / qPoch (q * b / d) q (j + 1)) * (q / d) ^ j)
      else 0) = (q / d) * (1 - q ^ m) * P b d q k := by
    rw [Finset.sum_range_succ]
    simp only [lt_irrefl, ↓reduceIte, add_zero, P, m, Nat.add_sub_cancel]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j < k + 1 := Finset.mem_range.mp hj
    simp [hjm]
  rw [htail] at htel
  change (1 - q ^ (k + 2) * b / d) * P b d q (k + 1) -
      (q / d) * (1 - q ^ (k + 1)) * P b d q k = 1 at htel
  linear_combination htel

lemma H_eq {b d q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hd0 : d ≠ 0)
    (hd : ∀ n : ℕ, d * q ^ n ≠ 1) (hqbd : ∀ n : ℕ, (q * b / d) * q ^ n ≠ 1) (k : ℕ) :
    H b d q k = (1 - q / d) * P b d q k +
      (qPochInf b q / qPochInf d q) *
        (qPoch q q k / qPoch (q * b / d) q (k + 1)) * (q / d) ^ (k + 1) := by
  induction k with
  | zero =>
    have h0 : 1 - q * b / d ≠ 0 := by
      have := hqbd 0
      simp only [pow_zero, mul_one] at this
      exact sub_ne_zero.mpr (Ne.symm this)
    rw [H_zero hq0 hq hd0 hd h0]
    simp [P, qPoch_zero, qPoch_succ]
    ring
  | succ k ih =>
    have hne : 1 - q ^ (k + 2) * b / d ≠ 0 := by
      have := hqbd (k + 1)
      intro h
      apply this
      have : (q * b / d) * q ^ (k + 1) = q ^ (k + 2) * b / d := by ring
      rw [this]
      linear_combination -h
    have hHr := H_rec (b := b) hq0 hq hd0 hd k
    have hPr := P_rec hq hqbd k
    rw [ih] at hHr
    have hterm : (1 - q ^ (k + 2) * b / d) *
        ((qPoch q q (k + 1) / qPoch (q * b / d) q (k + 2)) * (q / d) ^ (k + 2)) =
        (q / d) * (1 - q ^ (k + 1)) *
          ((qPoch q q k / qPoch (q * b / d) q (k + 1)) * (q / d) ^ (k + 1)) := by
      have hne2 : 1 - (q * b / d) * q ^ (k + 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hqbd (k + 1)))
      have hpow1 : 1 - q ^ (k + 2) * b / d = 1 - (q * b / d) * q ^ (k + 1) := by ring
      have hpow2 : 1 - q * q ^ k = 1 - q ^ (k + 1) := by ring
      rw [qPoch_succ q q k, qPoch_succ (q * b / d) q (k + 1), hpow1, hpow2, ← div_div,
        pow_succ' (q / d) (k + 1)]
      have hcan : (1 - q * b / d * q ^ (k + 1)) *
          (qPoch q q k * (1 - q ^ (k + 1)) / qPoch (q * b / d) q (k + 1) /
            (1 - q * b / d * q ^ (k + 1))) =
          qPoch q q k * (1 - q ^ (k + 1)) / qPoch (q * b / d) q (k + 1) := by
        rw [mul_comm, div_mul_cancel₀ _ hne2]
      calc
        (1 - q * b / d * q ^ (k + 1)) *
            (qPoch q q k * (1 - q ^ (k + 1)) / qPoch (q * b / d) q (k + 1) /
              (1 - q * b / d * q ^ (k + 1)) * (q / d * (q / d) ^ (k + 1)))
          = ((1 - q * b / d * q ^ (k + 1)) *
              (qPoch q q k * (1 - q ^ (k + 1)) / qPoch (q * b / d) q (k + 1) /
                (1 - q * b / d * q ^ (k + 1)))) * (q / d * (q / d) ^ (k + 1)) := by ring
        _ = (qPoch q q k * (1 - q ^ (k + 1)) / qPoch (q * b / d) q (k + 1)) *
              (q / d * (q / d) ^ (k + 1)) := by rw [hcan]
        _ = q / d * (1 - q ^ (k + 1)) *
              (qPoch q q k / qPoch (q * b / d) q (k + 1) * (q / d) ^ (k + 1)) := by ring
    apply mul_left_cancel₀ hne
    rw [hHr, mul_add (1 - q ^ (k + 2) * b / d)]
    have hP_step : (1 - q ^ (k + 2) * b / d) * ((1 - q / d) * P b d q (k + 1)) =
        (1 - q / d) * (1 + q / d * (1 - q ^ (k + 1)) * P b d q k) := by
      rw [← hPr]; ring
    have hterm' : (1 - q ^ (k + 2) * b / d) *
        (qPochInf b q / qPochInf d q *
          (qPoch q q (k + 1) / qPoch (q * b / d) q (k + 2)) * (q / d) ^ (k + 2)) =
        qPochInf b q / qPochInf d q *
          ((q / d) * (1 - q ^ (k + 1)) *
            ((qPoch q q k / qPoch (q * b / d) q (k + 1)) * (q / d) ^ (k + 1))) := by
      rw [← hterm]; ring
    rw [hP_step, hterm']
    ring

/-! ## Section 4: Step D in the convergence region -/

def qPochShift (a c q : ℂ) (n : ℕ) : ℂ :=
  ∏ r ∈ Finset.range n, (a - c * q ^ r)

lemma qPochShift_eq {a c q : ℂ} (ha : a ≠ 0) (n : ℕ) :
    qPochShift a c q n = qPoch (c / a) q n * a ^ n := by
  unfold qPochShift qPoch
  rw [show a ^ n = ∏ _r ∈ Finset.range n, a by simp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r _
  rw [sub_mul, one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ ha]

lemma norm_qPochShift_le {q : ℂ} (hq : ‖q‖ < 1) {r : ℝ} (hr : 0 < r) {a : ℂ} (ha : ‖a‖ ≤ r)
    (c : ℂ) (n : ℕ) :
    ‖qPochShift a c q n‖ ≤ r ^ n * Real.exp (‖c‖ / (r * (1 - ‖q‖))) := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  calc
    ‖qPochShift a c q n‖ = ∏ k ∈ Finset.range n, ‖a - c * q ^ k‖ := by simp [qPochShift]
    _ ≤ ∏ k ∈ Finset.range n, (r * Real.exp ((‖c‖ / r) * ‖q‖ ^ k)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro k _
      calc
        ‖a - c * q ^ k‖ ≤ ‖a‖ + ‖c * q ^ k‖ := norm_sub_le _ _
        _ ≤ r + ‖c‖ * ‖q‖ ^ k := by simp only [norm_mul, norm_pow]; gcongr
        _ = r * (1 + (‖c‖ / r) * ‖q‖ ^ k) := by field_simp [hr.ne']
        _ ≤ r * Real.exp ((‖c‖ / r) * ‖q‖ ^ k) := by
          gcongr; linarith [Real.add_one_le_exp ((‖c‖ / r) * ‖q‖ ^ k)]
    _ = r ^ n * Real.exp (∑ k ∈ Finset.range n, (‖c‖ / r) * ‖q‖ ^ k) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Real.exp_sum]
    _ ≤ r ^ n * Real.exp (‖c‖ / (r * (1 - ‖q‖))) := by
      gcongr
      rw [← Finset.mul_sum]
      have hgeom : ∑ k ∈ Finset.range n, ‖q‖ ^ k ≤ (1 - ‖q‖)⁻¹ := by
        rw [geom_sum_eq (ne_of_lt hq), ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
        have hpos : 0 ≤ ‖q‖ ^ n := pow_nonneg (norm_nonneg q) n
        calc (1 - ‖q‖ ^ n) * (1 - ‖q‖)⁻¹ ≤ 1 * (1 - ‖q‖)⁻¹ := by gcongr; linarith
          _ = (1 - ‖q‖)⁻¹ := one_mul _
      calc
        ‖c‖ / r * ∑ k ∈ Finset.range n, ‖q‖ ^ k ≤ ‖c‖ / r * (1 - ‖q‖)⁻¹ := by gcongr
        _ = ‖c‖ / (r * (1 - ‖q‖)) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

noncomputable def L_series (a b c d q : ℂ) : ℂ :=
  (1 - q / d) *
    ∑' j : ℕ,
      qPochShift a c q j * qPoch b q j /
        (qPoch c q j * qPoch (q * b / d) q (j + 1)) * (q / d) ^ j

noncomputable def U_expr (a b c d q : ℂ) : ℂ :=
  phi32 a b q c d q q -
    (q / d) *
      (qPochInf q q * qPochInf a q * qPochInf b q * qPochInf (q * c / d) q) /
      (qPochInf c q * qPochInf d q * qPochInf (q * a / d) q * qPochInf (q * b / d) q) *
      phi21 (q * a / d) (q * b / d) (q * c / d) q q

lemma phi32_q_eq {a b c d q : ℂ} (hq : ‖q‖ < 1) :
    phi32 a b q c d q q =
      ∑' n : ℕ, qPoch a q n * qPoch b q n / (qPoch c q n * qPoch d q n) * q ^ n := by
  unfold phi32
  apply tsum_congr
  intro n
  have hqn : qPoch q q n ≠ 0 := qPoch_q_ne_zero hq n
  have : qPoch a q n * qPoch b q n * qPoch q q n /
      (qPoch q q n * qPoch c q n * qPoch d q n) =
      qPoch a q n * qPoch b q n / (qPoch c q n * qPoch d q n) := by
    rw [mul_assoc (qPoch q q n), mul_comm (qPoch a q n * qPoch b q n),
      mul_div_mul_left _ _ hqn]
  rw [this]

private lemma summable_prod_mul {u v : ℕ → ℝ} (hu : Summable u) (hv : Summable v)
    (hu0 : ∀ n, 0 ≤ u n) (hv0 : ∀ m, 0 ≤ v m) :
    Summable (fun p : ℕ × ℕ => u p.1 * v p.2) := by
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (hu0 p.1) (hv0 p.2))]
  refine ⟨fun n => hv.mul_left (u n), ?_⟩
  have heq : (fun n : ℕ => ∑' m : ℕ, u n * v m) = fun n => u n * ∑' m : ℕ, v m := by
    ext n; exact tsum_mul_left
  rw [heq]
  exact hu.mul_right _

private def triEquiv : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.val, p.1 - p.2.val)
  invFun q := ⟨q.1 + q.2, ⟨q.1, by omega⟩⟩
  left_inv p := by
    rcases p with ⟨k, ⟨j, hj⟩⟩
    exact Sigma.ext (by dsimp; omega) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
  right_inv q := by
    rcases q with ⟨j, m⟩
    ext
    · dsimp
    · dsimp; omega

private lemma tsum_sum_range_eq_tsum_tsum {F : ℕ → ℕ → ℂ}
    (hF : Summable (Function.uncurry F)) :
    (∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), F j (k - j)) =
      ∑' j : ℕ, ∑' m : ℕ, F j m := by
  have hsig : Summable (fun p : Σ k : ℕ, Fin (k + 1) => F p.2.val (p.1 - p.2.val)) :=
    (triEquiv.summable_iff).mpr hF
  have h1 : (∑' p : Σ k : ℕ, Fin (k + 1), F p.2.val (p.1 - p.2.val)) =
      ∑' k : ℕ, ∑' j : Fin (k + 1), F j.val (k - j.val) :=
    hsig.tsum_sigma' (fun k => hasSum_fintype _ |>.summable)
  have h2 : (∑' p : Σ k : ℕ, Fin (k + 1), F p.2.val (p.1 - p.2.val)) =
      ∑' q : ℕ × ℕ, Function.uncurry F q :=
    triEquiv.tsum_eq (Function.uncurry F)
  have h3 : (∑' q : ℕ × ℕ, Function.uncurry F q) = ∑' j : ℕ, ∑' m : ℕ, F j m :=
    hF.tsum_prod' (fun j => hF.comp_injective (fun _ _ h => by simpa using h))
  rw [← h3, ← h2, h1]
  apply tsum_congr
  intro k
  rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun j => F j (k - j))]

private lemma norm_mul_pow_lt_one {x q : ℂ} (hx : ‖x‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖x * q ^ n‖ < 1 := by
  rw [norm_mul, norm_pow]
  calc ‖x‖ * ‖q‖ ^ n ≤ ‖x‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
    _ = ‖x‖ := mul_one _
    _ < 1 := hx

private lemma ne_one_of_norm_lt_one {x q : ℂ} (hx : ‖x‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    x * q ^ n ≠ 1 := by
  intro h
  have h1 : ‖x * q ^ n‖ = 1 := by rw [h, norm_one]
  linarith [norm_mul_pow_lt_one hx hq n]

lemma stepD_small {a b c d q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hd0 : d ≠ 0) (ha1 : ‖a‖ < 1) (hqad1 : ‖q * a / d‖ < 1)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (hd : ∀ n : ℕ, d * q ^ n ≠ 1)
    (hqbd : ∀ n : ℕ, (q * b / d) * q ^ n ≠ 1) (hqcd : ∀ n : ℕ, (q * c / d) * q ^ n ≠ 1) :
    U_expr a b c d q = L_series a b c d q := by
  have ha_ne : ∀ n : ℕ, a * q ^ n ≠ 1 := ne_one_of_norm_lt_one ha1 hq
  have hqad_ne : ∀ n : ℕ, (q * a / d) * q ^ n ≠ 1 := ne_one_of_norm_lt_one hqad1 hq
  obtain ⟨Cq, _, hCq⟩ := exists_bound_inv_qPoch hq (q_mul_pow_ne_one hq)
  obtain ⟨Cd, _, hCd⟩ := exists_bound_inv_qPoch hq hd
  obtain ⟨Cqbd, _, hCqbd⟩ := exists_bound_inv_qPoch hq hqbd
  -- Swap 1: express phi32 a b q c d q q in terms of H_k(b, d)
  have hR1 : phi32 a b q c d q q =
      (qPochInf a q / qPochInf c q) *
        ∑' k : ℕ, qPoch (c / a) q k / qPoch q q k * a ^ k * H b d q k := by
    rw [phi32_q_eq hq]
    let f1 : ℕ → ℕ → ℂ := fun n k =>
      (qPoch (c / a) q k / qPoch q q k * (a * q ^ n) ^ k) *
        (qPoch b q n / qPoch d q n * q ^ n)
    have hterm1 : ∀ n : ℕ,
        qPoch a q n * qPoch b q n / (qPoch c q n * qPoch d q n) * q ^ n =
          (qPochInf a q / qPochInf c q) * ∑' k : ℕ, f1 n k := by
      intro n
      have hbin := qBinomial hq (norm_mul_pow_lt_one ha1 hq n) (c / a)
      have hca : (c / a) * (a * q ^ n) = c * q ^ n := by field_simp [ha0]
      rw [hca] at hbin
      have hsplit : qPoch a q n / qPoch c q n =
          (qPochInf a q / qPochInf c q) * (qPochInf (c * q ^ n) q / qPochInf (a * q ^ n) q) := by
        have h1 := qPochInf_eq_mul_shift hq a n
        have h2 := qPochInf_eq_mul_shift hq c n
        have hcn : qPoch c q n ≠ 0 := qPoch_ne_zero_of_forall hc n
        have hci : qPochInf c q ≠ 0 := qPochInf_ne_zero hq hc
        have hcin : qPochInf (c * q ^ n) q ≠ 0 :=
          qPochInf_ne_zero hq (fun k => by rw [mul_assoc, ← pow_add]; exact hc _)
        have hai : qPochInf (a * q ^ n) q ≠ 0 :=
          qPochInf_ne_zero hq (fun k => by rw [mul_assoc, ← pow_add]; exact ha_ne _)
        rw [h1, h2]
        set Xc := qPochInf (c * q ^ n) q
        set Xa := qPochInf (a * q ^ n) q
        field_simp [hcn, hci, hcin, hai]
      rw [show qPoch a q n * qPoch b q n / (qPoch c q n * qPoch d q n) * q ^ n =
          (qPoch a q n / qPoch c q n) * (qPoch b q n / qPoch d q n * q ^ n) by ring,
        hsplit, ← hbin, mul_assoc, ← tsum_mul_right]
    have hsum1 : Summable (Function.uncurry f1) := by
      let u : ℕ → ℝ := fun n => (Real.exp (‖b‖ / (1 - ‖q‖)) * Cd) * ‖q‖ ^ n
      let v : ℕ → ℝ := fun k => (Real.exp (‖c / a‖ / (1 - ‖q‖)) * Cq) * ‖a‖ ^ k
      have hu : Summable u := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
      have hv : Summable v := (summable_geometric_of_lt_one (norm_nonneg a) ha1).mul_left _
      have hprod := summable_prod_mul hu hv
        (fun n => by dsimp [u]; positivity) (fun k => by dsimp [v]; positivity)
      apply Summable.of_norm_bounded (g := fun p : ℕ × ℕ => u p.1 * v p.2) hprod
      rintro ⟨n, k⟩
      simp only [Function.uncurry, f1, u, v]
      have hqn_le : (‖q‖ ^ n) ^ k ≤ 1 :=
        pow_le_one₀ (pow_nonneg (norm_nonneg q) n) (pow_le_one₀ (norm_nonneg q) hq.le)
      have hnd : ∀ x y : ℂ, ‖x / y‖ = ‖x‖ * ‖y⁻¹‖ := fun x y => by rw [div_eq_mul_inv, norm_mul]
      calc
        ‖qPoch (c / a) q k / qPoch q q k * (a * q ^ n) ^ k *
            (qPoch b q n / qPoch d q n * q ^ n)‖
          = (‖qPoch b q n‖ * ‖(qPoch d q n)⁻¹‖ * ‖q‖ ^ n) *
              (‖qPoch (c / a) q k‖ * ‖(qPoch q q k)⁻¹‖ * ‖a‖ ^ k * (‖q‖ ^ n) ^ k) := by
                rw [norm_mul, norm_mul, norm_mul, hnd, hnd, norm_pow, norm_pow,
                  norm_mul, norm_pow, mul_pow]
                ring
        _ ≤ (Real.exp (‖b‖ / (1 - ‖q‖)) * Cd * ‖q‖ ^ n) *
              (Real.exp (‖c / a‖ / (1 - ‖q‖)) * Cq * ‖a‖ ^ k * 1) := by
                gcongr
                · exact norm_qPoch_le hq b n
                · exact hCd n
                · exact norm_qPoch_le hq (c / a) k
                · exact hCq k
        _ = (Real.exp (‖b‖ / (1 - ‖q‖)) * Cd * ‖q‖ ^ n) *
              (Real.exp (‖c / a‖ / (1 - ‖q‖)) * Cq * ‖a‖ ^ k) := by rw [mul_one]
    calc
      (∑' n : ℕ, qPoch a q n * qPoch b q n / (qPoch c q n * qPoch d q n) * q ^ n)
          = ∑' n : ℕ, (qPochInf a q / qPochInf c q) * ∑' k : ℕ, f1 n k :=
            tsum_congr hterm1
      _ = (qPochInf a q / qPochInf c q) * ∑' n : ℕ, ∑' k : ℕ, f1 n k := tsum_mul_left
      _ = (qPochInf a q / qPochInf c q) * ∑' k : ℕ, ∑' n : ℕ, f1 n k := by
            rw [← hsum1.tsum_comm]
      _ = (qPochInf a q / qPochInf c q) *
            ∑' k : ℕ, qPoch (c / a) q k / qPoch q q k * a ^ k * H b d q k := by
            congr 1; apply tsum_congr; intro k
            unfold H
            rw [← tsum_mul_left]
            apply tsum_congr; intro n
            simp only [f1, mul_pow]
            have hpow : (q ^ n) ^ k * q ^ n = (q ^ (k + 1)) ^ n := by
              rw [← pow_mul, mul_comm n k, pow_mul, pow_succ', mul_pow, mul_comm (q ^ n)]
            calc
              qPoch (c / a) q k / qPoch q q k * (a ^ k * (q ^ n) ^ k) *
                  (qPoch b q n / qPoch d q n * q ^ n)
                = qPoch (c / a) q k / qPoch q q k * a ^ k *
                    (qPoch b q n / qPoch d q n * ((q ^ n) ^ k * q ^ n)) := by ring
              _ = _ := by rw [hpow]
  -- Swap 2: express the R2 term as a k-sum matching the infinite-product term of H_k
  have hR2 :
      (q / d) *
        (qPochInf q q * qPochInf a q * qPochInf b q * qPochInf (q * c / d) q) /
        (qPochInf c q * qPochInf d q * qPochInf (q * a / d) q * qPochInf (q * b / d) q) *
        phi21 (q * a / d) (q * b / d) (q * c / d) q q =
      (qPochInf a q / qPochInf c q) *
        ∑' k : ℕ, qPoch (c / a) q k / qPoch q q k * a ^ k *
          ((qPochInf b q / qPochInf d q) *
            (qPoch q q k / qPoch (q * b / d) q (k + 1)) * (q / d) ^ (k + 1)) := by
    let K := (q / d) * (qPochInf q q * qPochInf a q * qPochInf b q) /
      (qPochInf c q * qPochInf d q * qPochInf (q * b / d) q)
    let f2 : ℕ → ℕ → ℂ := fun m k =>
      (qPoch (c / a) q k / qPoch q q k * ((q * a / d) * q ^ m) ^ k) *
        (qPoch (q * b / d) q m / qPoch q q m * q ^ m)
    have hpull :
        (q / d) *
          (qPochInf q q * qPochInf a q * qPochInf b q * qPochInf (q * c / d) q) /
          (qPochInf c q * qPochInf d q * qPochInf (q * a / d) q * qPochInf (q * b / d) q) *
          phi21 (q * a / d) (q * b / d) (q * c / d) q q =
        K * ∑' m : ℕ, ∑' k : ℕ, f2 m k := by
      unfold phi21
      rw [← tsum_mul_left, ← tsum_mul_left]
      apply tsum_congr
      intro m
      have hbin := qBinomial hq (norm_mul_pow_lt_one hqad1 hq m) (c / a)
      have hca : (c / a) * ((q * a / d) * q ^ m) = (q * c / d) * q ^ m := by
        field_simp [ha0, hd0]
      rw [hca] at hbin
      have hsplit : (qPochInf (q * c / d) q / qPochInf (q * a / d) q) *
          (qPoch (q * a / d) q m / qPoch (q * c / d) q m) =
          qPochInf ((q * c / d) * q ^ m) q / qPochInf ((q * a / d) * q ^ m) q := by
        have h1 := qPochInf_eq_mul_shift hq (q * c / d) m
        have h2 := qPochInf_eq_mul_shift hq (q * a / d) m
        have hcm : qPoch (q * c / d) q m ≠ 0 := qPoch_ne_zero_of_forall hqcd m
        have ham : qPoch (q * a / d) q m ≠ 0 := qPoch_ne_zero_of_forall hqad_ne m
        have hai : qPochInf ((q * a / d) * q ^ m) q ≠ 0 :=
          qPochInf_ne_zero hq (fun k => by rw [mul_assoc, ← pow_add]; exact hqad_ne _)
        rw [h1, h2]
        field_simp [hcm, ham, hai]
      dsimp only [f2]
      rw [tsum_mul_right, hbin, ← hsplit]
      simp only [K]
      ring
    have hsum2 : Summable (Function.uncurry f2) := by
      let u : ℕ → ℝ := fun m => (Real.exp (‖q * b / d‖ / (1 - ‖q‖)) * Cq) * ‖q‖ ^ m
      let v : ℕ → ℝ := fun k => (Real.exp (‖c / a‖ / (1 - ‖q‖)) * Cq) * ‖q * a / d‖ ^ k
      have hu : Summable u := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
      have hv : Summable v := (summable_geometric_of_lt_one (norm_nonneg _) hqad1).mul_left _
      have hprod := summable_prod_mul hu hv
        (fun m => by dsimp [u]; positivity) (fun k => by dsimp [v]; positivity)
      apply Summable.of_norm_bounded (g := fun p : ℕ × ℕ => u p.1 * v p.2) hprod
      rintro ⟨m, k⟩
      simp only [Function.uncurry, f2, u, v]
      have hqm_le : (‖q‖ ^ m) ^ k ≤ 1 :=
        pow_le_one₀ (pow_nonneg (norm_nonneg q) m) (pow_le_one₀ (norm_nonneg q) hq.le)
      have hnd : ∀ x y : ℂ, ‖x / y‖ = ‖x‖ * ‖y⁻¹‖ := fun x y => by rw [div_eq_mul_inv, norm_mul]
      calc
        ‖qPoch (c / a) q k / qPoch q q k * (q * a / d * q ^ m) ^ k *
            (qPoch (q * b / d) q m / qPoch q q m * q ^ m)‖
          = (‖qPoch (q * b / d) q m‖ * ‖(qPoch q q m)⁻¹‖ * ‖q‖ ^ m) *
              (‖qPoch (c / a) q k‖ * ‖(qPoch q q k)⁻¹‖ * ‖q * a / d‖ ^ k * (‖q‖ ^ m) ^ k) := by
                rw [norm_mul, norm_mul, norm_mul, hnd, hnd, norm_pow, norm_pow,
                  norm_mul, norm_pow, mul_pow]
                ring
        _ ≤ (Real.exp (‖q * b / d‖ / (1 - ‖q‖)) * Cq * ‖q‖ ^ m) *
              (Real.exp (‖c / a‖ / (1 - ‖q‖)) * Cq * ‖q * a / d‖ ^ k * 1) := by
                gcongr
                · exact norm_qPoch_le hq (q * b / d) m
                · exact hCq m
                · exact norm_qPoch_le hq (c / a) k
                · exact hCq k
        _ = (Real.exp (‖q * b / d‖ / (1 - ‖q‖)) * Cq * ‖q‖ ^ m) *
              (Real.exp (‖c / a‖ / (1 - ‖q‖)) * Cq * ‖q * a / d‖ ^ k) := by rw [mul_one]
    rw [hpull, ← hsum2.tsum_comm, ← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro k
    have hqk1 : ‖q ^ (k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
    have hinner : (∑' m : ℕ, f2 m k) =
        (qPoch (c / a) q k / qPoch q q k * (q * a / d) ^ k) *
          (qPochInf ((q * b / d) * q ^ (k + 1)) q / qPochInf (q ^ (k + 1)) q) := by
      rw [← qBinomial hq hqk1 (q * b / d), ← tsum_mul_left]
      apply tsum_congr; intro m
      simp only [f2, mul_pow]
      have hpow : (q ^ m) ^ k * q ^ m = (q ^ (k + 1)) ^ m := by
        rw [← pow_mul, mul_comm m k, pow_mul, pow_succ', mul_pow, mul_comm (q ^ m)]
      calc
        qPoch (c / a) q k / qPoch q q k * ((q * a / d) ^ k * (q ^ m) ^ k) *
            (qPoch (q * b / d) q m / qPoch q q m * q ^ m)
          = qPoch (c / a) q k / qPoch q q k * (q * a / d) ^ k *
              (qPoch (q * b / d) q m / qPoch q q m * ((q ^ m) ^ k * q ^ m)) := by ring
        _ = _ := by rw [hpow]
    rw [hinner]
    have hsh1 : qPochInf q q = qPoch q q k * qPochInf (q ^ (k + 1)) q := by
      have := qPochInf_eq_mul_shift hq q k
      rwa [show q * q ^ k = q ^ (k + 1) by ring] at this
    have hsh2 : qPochInf (q * b / d) q =
        qPoch (q * b / d) q (k + 1) * qPochInf ((q * b / d) * q ^ (k + 1)) q :=
      qPochInf_eq_mul_shift hq (q * b / d) (k + 1)
    have hqi : qPochInf (q ^ (k + 1)) q ≠ 0 :=
      qPochInf_ne_zero hq (fun r => by
        rw [show q ^ (k + 1) * q ^ r = q * q ^ (k + r) by ring]
        exact q_mul_pow_ne_one hq _)
    have hqbdi : qPochInf ((q * b / d) * q ^ (k + 1)) q ≠ 0 :=
      qPochInf_ne_zero hq (fun r => by rw [mul_assoc, ← pow_add]; exact hqbd _)
    have hqbdn : qPoch (q * b / d) q (k + 1) ≠ 0 := qPoch_ne_zero_of_forall hqbd (k + 1)
    have hci : qPochInf c q ≠ 0 := qPochInf_ne_zero hq hc
    have hdi : qPochInf d q ≠ 0 := qPochInf_ne_zero hq hd
    have hqn : qPoch q q k ≠ 0 := qPoch_q_ne_zero hq k
    simp only [K]
    rw [hsh1, hsh2]
    set X1 := qPochInf (q ^ (k + 1)) q
    set X2 := qPochInf (q * b / d * q ^ (k + 1)) q
    have hpow : (q * a / d) ^ k = a ^ k * (q / d) ^ k := by rw [← mul_pow]; congr 1; ring
    rw [hpow, pow_succ']
    field_simp [hqi, hqbdi, hqbdn, hci, hdi, hqn, hd0]
  -- Combine R1 - R2 using H_eq, then Swap 3 (re-index k = j + m)
  unfold U_expr
  rw [hR1, hR2, ← mul_sub]
  -- Summability of the k-sum in R2 and the P_k sum
  let F : ℕ → ℕ → ℂ := fun j m =>
    qPoch (c / a) q (j + m) / qPoch q q m *
      (qPoch b q j / qPoch (q * b / d) q (j + 1)) * (a * q / d) ^ j * a ^ m
  have hsumF : Summable (Function.uncurry F) := by
    let u : ℕ → ℝ := fun j =>
      (Real.exp (‖c / a‖ / (1 - ‖q‖)) * Real.exp (‖b‖ / (1 - ‖q‖)) * Cqbd) * ‖a * q / d‖ ^ j
    let v : ℕ → ℝ := fun m => Cq * ‖a‖ ^ m
    have haqd1 : ‖a * q / d‖ < 1 := by rwa [mul_comm a q]
    have hu : Summable u := (summable_geometric_of_lt_one (norm_nonneg _) haqd1).mul_left _
    have hv : Summable v := (summable_geometric_of_lt_one (norm_nonneg a) ha1).mul_left _
    have hprod := summable_prod_mul hu hv
      (fun j => by dsimp [u]; positivity) (fun m => by dsimp [v]; positivity)
    apply Summable.of_norm_bounded (g := fun p : ℕ × ℕ => u p.1 * v p.2) hprod
    rintro ⟨j, m⟩
    simp only [Function.uncurry, F, u, v]
    have hnd : ∀ x y : ℂ, ‖x / y‖ = ‖x‖ * ‖y⁻¹‖ := fun x y => by rw [div_eq_mul_inv, norm_mul]
    calc
      ‖qPoch (c / a) q (j + m) / qPoch q q m *
          (qPoch b q j / qPoch (q * b / d) q (j + 1)) * (a * q / d) ^ j * a ^ m‖
        = (‖qPoch (c / a) q (j + m)‖ * ‖qPoch b q j‖ * ‖(qPoch (q * b / d) q (j + 1))⁻¹‖ *
            ‖a * q / d‖ ^ j) * (‖(qPoch q q m)⁻¹‖ * ‖a‖ ^ m) := by
              rw [norm_mul, norm_mul, norm_mul, hnd, hnd, norm_pow, norm_pow]
              ring
      _ ≤ (Real.exp (‖c / a‖ / (1 - ‖q‖)) * Real.exp (‖b‖ / (1 - ‖q‖)) * Cqbd *
            ‖a * q / d‖ ^ j) * (Cq * ‖a‖ ^ m) := by
              gcongr
              · exact norm_qPoch_le hq (c / a) (j + m)
              · exact norm_qPoch_le hq b j
              · exact hCqbd (j + 1)
              · exact hCq m
  have hsum_P : Summable (fun k : ℕ =>
      (1 - q / d) * (qPoch (c / a) q k / qPoch q q k * a ^ k * P b d q k)) := by
    have hsig : Summable (fun p : Σ k : ℕ, Fin (k + 1) => F p.2.val (p.1 - p.2.val)) :=
      (triEquiv.summable_iff).mpr hsumF
    have h1 : Summable (fun k : ℕ => ∑ j : Fin (k + 1), F j.val (k - j.val)) :=
      (hsig.hasSum.sigma (fun k => hasSum_fintype _)).summable
    have h2 : (fun k : ℕ => (1 - q / d) * (qPoch (c / a) q k / qPoch q q k * a ^ k * P b d q k)) =
        fun k : ℕ => (1 - q / d) * ∑ j : Fin (k + 1), F j.val (k - j.val) := by
      ext k
      rw [Fin.sum_univ_eq_sum_range (fun j => F j (k - j))]
      congr 1
      unfold P
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hqk : qPoch q q k ≠ 0 := qPoch_q_ne_zero hq k
      simp only [F, Nat.add_sub_of_le hjk]
      have hpow : a ^ k * (q / d) ^ j = (a * q / d) ^ j * a ^ (k - j) := by
        rw [show a ^ k = a ^ j * a ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hjk]]
        rw [show (a * q / d) ^ j = a ^ j * (q / d) ^ j by rw [← mul_pow]; congr 1; ring]
        ring
      calc
        qPoch (c / a) q k / qPoch q q k * a ^ k *
            (qPoch q q k / qPoch q q (k - j) *
              (qPoch b q j / qPoch (q * b / d) q (j + 1)) * (q / d) ^ j)
          = (qPoch (c / a) q k / qPoch q q k * qPoch q q k) / qPoch q q (k - j) *
              (qPoch b q j / qPoch (q * b / d) q (j + 1)) * (a ^ k * (q / d) ^ j) := by ring
        _ = qPoch (c / a) q k / qPoch q q (k - j) *
              (qPoch b q j / qPoch (q * b / d) q (j + 1)) *
              ((a * q / d) ^ j * a ^ (k - j)) := by rw [div_mul_cancel₀ _ hqk, hpow]
        _ = qPoch (c / a) q k / qPoch q q (k - j) *
              (qPoch b q j / qPoch (q * b / d) q (j + 1)) * (a * q / d) ^ j * a ^ (k - j) := by ring
    rw [h2]
    exact h1.mul_left (1 - q / d)
  have hsum_R2 : Summable (fun k : ℕ =>
      qPoch (c / a) q k / qPoch q q k * a ^ k *
        ((qPochInf b q / qPochInf d q) *
          (qPoch q q k / qPoch (q * b / d) q (k + 1)) * (q / d) ^ (k + 1))) := by
    have haqd1 : ‖a * q / d‖ < 1 := by rwa [mul_comm a q]
    apply Summable.of_norm_bounded (g := fun k : ℕ =>
        (Real.exp (‖c / a‖ / (1 - ‖q‖)) * ‖qPochInf b q / qPochInf d q‖ * Cqbd * ‖q / d‖) *
          ‖a * q / d‖ ^ k)
    · exact (summable_geometric_of_lt_one (norm_nonneg _) haqd1).mul_left _
    · intro k
      have hqk : qPoch q q k ≠ 0 := qPoch_q_ne_zero hq k
      have hsim : qPoch (c / a) q k / qPoch q q k * a ^ k *
          (qPochInf b q / qPochInf d q * (qPoch q q k / qPoch (q * b / d) q (k + 1)) *
            (q / d) ^ (k + 1)) =
          qPoch (c / a) q k * (qPochInf b q / qPochInf d q) * (qPoch (q * b / d) q (k + 1))⁻¹ *
            (q / d) * (a * q / d) ^ k := by
        rw [pow_succ', show (a * q / d) ^ k = a ^ k * (q / d) ^ k by
          rw [← mul_pow]; congr 1; ring]
        calc
          qPoch (c / a) q k / qPoch q q k * a ^ k *
              (qPochInf b q / qPochInf d q * (qPoch q q k / qPoch (q * b / d) q (k + 1)) *
                (q / d * (q / d) ^ k))
            = (qPoch (c / a) q k / qPoch q q k * qPoch q q k) *
                (qPochInf b q / qPochInf d q) * (qPoch (q * b / d) q (k + 1))⁻¹ *
                (q / d) * (a ^ k * (q / d) ^ k) := by rw [div_eq_mul_inv (qPoch q q k)]; ring
          _ = _ := by rw [div_mul_cancel₀ _ hqk]
      rw [hsim]
      simp only [norm_mul, norm_pow]
      gcongr
      · exact norm_qPoch_le hq (c / a) k
      · exact hCqbd (k + 1)
  have hsum_R1 : Summable (fun k : ℕ =>
      qPoch (c / a) q k / qPoch q q k * a ^ k * H b d q k) := by
    have heq : (fun k : ℕ => qPoch (c / a) q k / qPoch q q k * a ^ k * H b d q k) =
        fun k : ℕ =>
          (1 - q / d) * (qPoch (c / a) q k / qPoch q q k * a ^ k * P b d q k) +
            qPoch (c / a) q k / qPoch q q k * a ^ k *
              ((qPochInf b q / qPochInf d q) *
                (qPoch q q k / qPoch (q * b / d) q (k + 1)) * (q / d) ^ (k + 1)) := by
      ext k; rw [H_eq hq0 hq hd0 hd hqbd k]; ring
    rw [heq]
    exact hsum_P.add hsum_R2
  rw [← hsum_R1.tsum_sub hsum_R2]
  have hsub_eq : (∑' k : ℕ,
      (qPoch (c / a) q k / qPoch q q k * a ^ k * H b d q k -
        qPoch (c / a) q k / qPoch q q k * a ^ k *
          ((qPochInf b q / qPochInf d q) *
            (qPoch q q k / qPoch (q * b / d) q (k + 1)) * (q / d) ^ (k + 1)))) =
      (1 - q / d) * ∑' k : ℕ, ∑ j ∈ Finset.range (k + 1), F j (k - j) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [H_eq hq0 hq hd0 hd hqbd k]
    have : qPoch (c / a) q k / qPoch q q k * a ^ k *
        ((1 - q / d) * P b d q k +
          qPochInf b q / qPochInf d q * (qPoch q q k / qPoch (q * b / d) q (k + 1)) *
            (q / d) ^ (k + 1)) -
        qPoch (c / a) q k / qPoch q q k * a ^ k *
          (qPochInf b q / qPochInf d q * (qPoch q q k / qPoch (q * b / d) q (k + 1)) *
            (q / d) ^ (k + 1)) =
        (1 - q / d) * (qPoch (c / a) q k / qPoch q q k * a ^ k * P b d q k) := by ring
    rw [this]
    congr 1
    unfold P
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hqk : qPoch q q k ≠ 0 := qPoch_q_ne_zero hq k
    simp only [F, Nat.add_sub_of_le hjk]
    have hpow : a ^ k * (q / d) ^ j = (a * q / d) ^ j * a ^ (k - j) := by
      rw [show a ^ k = a ^ j * a ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hjk]]
      rw [show (a * q / d) ^ j = a ^ j * (q / d) ^ j by rw [← mul_pow]; congr 1; ring]
      ring
    calc
      qPoch (c / a) q k / qPoch q q k * a ^ k *
          (qPoch q q k / qPoch q q (k - j) *
            (qPoch b q j / qPoch (q * b / d) q (j + 1)) * (q / d) ^ j)
        = (qPoch (c / a) q k / qPoch q q k * qPoch q q k) / qPoch q q (k - j) *
            (qPoch b q j / qPoch (q * b / d) q (j + 1)) * (a ^ k * (q / d) ^ j) := by ring
      _ = qPoch (c / a) q k / qPoch q q (k - j) *
            (qPoch b q j / qPoch (q * b / d) q (j + 1)) *
            ((a * q / d) ^ j * a ^ (k - j)) := by rw [div_mul_cancel₀ _ hqk, hpow]
      _ = qPoch (c / a) q k / qPoch q q (k - j) *
            (qPoch b q j / qPoch (q * b / d) q (j + 1)) * (a * q / d) ^ j * a ^ (k - j) := by ring
  rw [hsub_eq, tsum_sum_range_eq_tsum_tsum hsumF]
  unfold L_series
  rw [← mul_assoc, mul_comm (qPochInf a q / qPochInf c q) (1 - q / d), mul_assoc, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro j
  have hinner : (∑' m : ℕ, F j m) =
      (qPoch (c / a) q j * (qPoch b q j / qPoch (q * b / d) q (j + 1)) * (a * q / d) ^ j) *
        (qPochInf (c * q ^ j) q / qPochInf a q) := by
    have hbin := qBinomial hq ha1 ((c / a) * q ^ j)
    have hca : (c / a) * q ^ j * a = c * q ^ j := by field_simp [ha0]
    rw [hca] at hbin
    rw [← hbin, ← tsum_mul_left]
    apply tsum_congr; intro m
    simp only [F, qPoch_add]
    ring
  rw [hinner, qPochShift_eq ha0 j]
  have hsh := qPochInf_eq_mul_shift hq c j
  have hai : qPochInf a q ≠ 0 := qPochInf_ne_zero hq ha_ne
  have hcj : qPoch c q j ≠ 0 := qPoch_ne_zero_of_forall hc j
  have hci : qPochInf (c * q ^ j) q ≠ 0 :=
    qPochInf_ne_zero hq (fun r => by rw [mul_assoc, ← pow_add]; exact hc _)
  rw [hsh]
  set Xcj := qPochInf (c * q ^ j) q
  have hpow : (a * q / d) ^ j = a ^ j * (q / d) ^ j := by rw [← mul_pow]; congr 1; ring
  rw [hpow]
  field_simp [hai, hcj, hci]

/-! ## Section 5: Analytic continuation in `a` and `d`, and the main theorem -/

private lemma analyticOnNhd_tsum_of_dominated {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} (hf : ∀ n : ℕ, DifferentiableOn ℂ (f n) U)
    (hdom : ∀ z ∈ U, ∃ r > 0, Metric.ball z r ⊆ U ∧
      ∃ u : ℕ → ℝ, Summable u ∧ ∀ n w, w ∈ Metric.ball z r → ‖f n w‖ ≤ u n) :
    AnalyticOnNhd ℂ (fun z => ∑' n : ℕ, f n z) U := by
  refine DifferentiableOn.analyticOnNhd ?_ hU
  intro z hz
  obtain ⟨r, hr, hsub, u, hu, hbu⟩ := hdom z hz
  have htu := tendstoUniformlyOn_tsum_nat hu (fun n w hw => hbu n w hw)
  have hd : DifferentiableOn ℂ (fun w => ∑' n, f n w) (Metric.ball z r) := by
    apply htu.tendstoLocallyUniformlyOn.differentiableOn _ Metric.isOpen_ball
    refine Eventually.of_forall fun N => ?_
    exact DifferentiableOn.fun_sum (fun n _ => (hf n).mono hsub)
  exact (hd.differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

private lemma stepD_disk {a b c d q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hd0 : d ≠ 0) (hd1 : 1 < ‖d‖) (hqad1 : ‖q * a / d‖ < 1)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (hd : ∀ n : ℕ, d * q ^ n ≠ 1)
    (hqbd : ∀ n : ℕ, (q * b / d) * q ^ n ≠ 1) (hqcd : ∀ n : ℕ, (q * c / d) * q ^ n ≠ 1) :
    U_expr a b c d q = L_series a b c d q := by
  have hqn0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hdn0 : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  let R := ‖d‖ / ‖q‖
  have hR1 : 1 < R := by
    dsimp [R]; rw [one_lt_div hqn0]; exact hq.trans hd1
  let U := Metric.ball (0 : ℂ) R
  let fL : ℂ → ℂ := fun w => qPochInf (q * w / d) q * L_series w b c d q
  let fU : ℂ → ℂ := fun w =>
    qPochInf (q * w / d) q * phi32 w b q c d q q -
      (q / d) * (qPochInf q q * qPochInf w q * qPochInf b q * qPochInf (q * c / d) q) /
        (qPochInf c q * qPochInf d q * qPochInf (q * b / d) q) *
        phi21 (q * w / d) (q * b / d) (q * c / d) q q
  have hqPoch_scaled : AnalyticOnNhd ℂ (fun w : ℂ => qPochInf (q * w / d) q) U := by
    have hlin : AnalyticOnNhd ℂ (fun w : ℂ => q * w / d) U :=
      ((analyticOnNhd_const.mul analyticOnNhd_id).div analyticOnNhd_const (fun _ _ => hd0))
    exact (analyticOnNhd_qPochInf hq).comp hlin (fun _ _ => Set.mem_univ _)
  have hanL : AnalyticOnNhd ℂ fL U := by
    apply hqPoch_scaled.mul
    apply analyticOnNhd_const.mul
    obtain ⟨Cc, _, hCc⟩ := exists_bound_inv_qPoch hq hc
    obtain ⟨Cqbd, _, hCqbd⟩ := exists_bound_inv_qPoch hq hqbd
    refine analyticOnNhd_tsum_of_dominated Metric.isOpen_ball ?_ ?_
    · intro j
      have hpoly : Differentiable ℂ (fun w : ℂ => qPochShift w c q j) := by
        unfold qPochShift; fun_prop
      exact (hpoly.mul_const _ |>.div_const _ |>.mul_const _).differentiableOn
    · intro z hz
      have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
      let r := (R - ‖z‖) / 2
      have hr : 0 < r := by dsimp [r]; linarith
      let r1 := (‖z‖ + R) / 2
      have hr1_pos : 0 < r1 := by dsimp [r1]; linarith [norm_nonneg z]
      have hr1_lt : r1 < R := by dsimp [r1]; linarith
      have hratio : r1 * (‖q‖ / ‖d‖) < 1 := by
        have : r1 * (‖q‖ / ‖d‖) = r1 / R := by dsimp [R]; field_simp [hqn0.ne', hdn0.ne']
        rw [this, div_lt_one (by linarith)]
        exact hr1_lt
      refine ⟨r, hr, ?_, fun j =>
          (Real.exp (‖c‖ / (r1 * (1 - ‖q‖))) * Real.exp (‖b‖ / (1 - ‖q‖)) * Cc * Cqbd) *
            (r1 * (‖q‖ / ‖d‖)) ^ j, ?_, ?_⟩
      · intro w hw
        rw [mem_ball_zero_iff]
        have h1 : ‖w - z‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
        have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
          simpa using norm_add_le (w - z) z
        dsimp [r] at h1; linarith
      · exact (summable_geometric_of_lt_one (by positivity) hratio).mul_left _
      · intro j w hw
        have h1 : ‖w - z‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
        have hw_le : ‖w‖ ≤ r1 := by
          have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
          dsimp [r, r1] at h1 ⊢; linarith
        have hnd : ∀ x y : ℂ, ‖x / y‖ = ‖x‖ * ‖y⁻¹‖ := fun x y => by rw [div_eq_mul_inv, norm_mul]
        calc
          ‖qPochShift w c q j * qPoch b q j /
              (qPoch c q j * qPoch (q * b / d) q (j + 1)) * (q / d) ^ j‖
            = ‖qPochShift w c q j‖ * ‖qPoch b q j‖ * ‖(qPoch c q j)⁻¹‖ *
                ‖(qPoch (q * b / d) q (j + 1))⁻¹‖ * (‖q‖ / ‖d‖) ^ j := by
                  rw [norm_mul, hnd, norm_mul, norm_pow, norm_div, mul_inv, norm_mul]
                  ring
          _ ≤ (r1 ^ j * Real.exp (‖c‖ / (r1 * (1 - ‖q‖)))) *
                Real.exp (‖b‖ / (1 - ‖q‖)) * Cc * Cqbd * (‖q‖ / ‖d‖) ^ j := by
                  gcongr
                  · exact norm_qPochShift_le hq hr1_pos hw_le c j
                  · exact norm_qPoch_le hq b j
                  · exact hCc j
                  · exact hCqbd (j + 1)
          _ = (Real.exp (‖c‖ / (r1 * (1 - ‖q‖))) * Real.exp (‖b‖ / (1 - ‖q‖)) * Cc * Cqbd) *
                (r1 * (‖q‖ / ‖d‖)) ^ j := by rw [mul_pow]; ring
  have hanU : AnalyticOnNhd ℂ fU U := by
    have han_phi32 : AnalyticOnNhd ℂ (fun w : ℂ => phi32 w b q c d q q) U := by
      have heq : (fun w : ℂ => phi32 w b q c d q q) =
          fun w => ∑' n : ℕ, qPoch w q n * qPoch b q n / (qPoch c q n * qPoch d q n) * q ^ n := by
        ext w; exact phi32_q_eq hq
      rw [heq]
      obtain ⟨Cc, _, hCc⟩ := exists_bound_inv_qPoch hq hc
      obtain ⟨Cd, _, hCd⟩ := exists_bound_inv_qPoch hq hd
      refine analyticOnNhd_tsum_of_dominated Metric.isOpen_ball ?_ ?_
      · intro n
        have hpoly : Differentiable ℂ (fun w : ℂ => qPoch w q n) := by unfold qPoch; fun_prop
        exact (hpoly.mul_const _ |>.div_const _ |>.mul_const _).differentiableOn
      · intro z hz
        have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
        let r := (R - ‖z‖) / 2
        have hr : 0 < r := by dsimp [r]; linarith
        refine ⟨r, hr, ?_, fun n =>
            (Real.exp (R / (1 - ‖q‖)) * Real.exp (‖b‖ / (1 - ‖q‖)) * Cc * Cd) * ‖q‖ ^ n, ?_, ?_⟩
        · intro w hw
          rw [mem_ball_zero_iff]
          have h1 : ‖w - z‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
          have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
          dsimp [r] at h1; linarith
        · exact (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
        · intro n w hw
          have hwR : ‖w‖ ≤ R := by
            have h1 : ‖w - z‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
            have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
            dsimp [r] at h1; linarith
          have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
          have hnd : ∀ x y : ℂ, ‖x / y‖ = ‖x‖ * ‖y⁻¹‖ := fun x y => by rw [div_eq_mul_inv, norm_mul]
          calc
            ‖qPoch w q n * qPoch b q n / (qPoch c q n * qPoch d q n) * q ^ n‖
              = ‖qPoch w q n‖ * ‖qPoch b q n‖ * ‖(qPoch c q n)⁻¹‖ *
                  ‖(qPoch d q n)⁻¹‖ * ‖q‖ ^ n := by
                  rw [norm_mul, hnd, norm_mul, norm_pow, mul_inv, norm_mul]; ring
            _ ≤ Real.exp (R / (1 - ‖q‖)) * Real.exp (‖b‖ / (1 - ‖q‖)) * Cc * Cd * ‖q‖ ^ n := by
                  gcongr
                  · exact (norm_qPoch_le hq w n).trans (Real.exp_le_exp.mpr (by gcongr))
                  · exact norm_qPoch_le hq b n
                  · exact hCc n
                  · exact hCd n
    have han_phi21 : AnalyticOnNhd ℂ
        (fun w : ℂ => phi21 (q * w / d) (q * b / d) (q * c / d) q q) U := by
      unfold phi21
      obtain ⟨Cq, _, hCq⟩ := exists_bound_inv_qPoch hq (q_mul_pow_ne_one hq)
      obtain ⟨Cqcd, _, hCqcd⟩ := exists_bound_inv_qPoch hq hqcd
      refine analyticOnNhd_tsum_of_dominated Metric.isOpen_ball ?_ ?_
      · intro n
        have hpoly : Differentiable ℂ (fun w : ℂ => qPoch (q * w / d) q n) := by
          unfold qPoch; fun_prop
        exact (hpoly.mul_const _ |>.div_const _ |>.mul_const _).differentiableOn
      · intro z hz
        have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
        let r := (R - ‖z‖) / 2
        have hr : 0 < r := by dsimp [r]; linarith
        refine ⟨r, hr, ?_, fun n =>
            (Real.exp (1 / (1 - ‖q‖)) * Real.exp (‖q * b / d‖ / (1 - ‖q‖)) * Cq * Cqcd) *
              ‖q‖ ^ n, ?_, ?_⟩
        · intro w hw
          rw [mem_ball_zero_iff]
          have h1 : ‖w - z‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
          have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
          dsimp [r] at h1; linarith
        · exact (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
        · intro n w hw
          have hwR : ‖q * w / d‖ ≤ 1 := by
            have h1 : ‖w - z‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
            have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
            have hwle : ‖w‖ ≤ R := by dsimp [r] at h1; linarith
            rw [norm_div, norm_mul]
            have : ‖q‖ * R / ‖d‖ = 1 := by dsimp [R]; field_simp [hqn0.ne', hdn0.ne']
            calc ‖q‖ * ‖w‖ / ‖d‖ ≤ ‖q‖ * R / ‖d‖ := by gcongr
              _ = 1 := this
          have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
          have hnd : ∀ x y : ℂ, ‖x / y‖ = ‖x‖ * ‖y⁻¹‖ := fun x y => by rw [div_eq_mul_inv, norm_mul]
          calc
            ‖qPoch (q * w / d) q n * qPoch (q * b / d) q n /
                (qPoch q q n * qPoch (q * c / d) q n) * q ^ n‖
              = ‖qPoch (q * w / d) q n‖ * ‖qPoch (q * b / d) q n‖ *
                  ‖(qPoch q q n)⁻¹‖ * ‖(qPoch (q * c / d) q n)⁻¹‖ * ‖q‖ ^ n := by
                  rw [norm_mul, hnd, norm_mul, norm_pow, mul_inv, norm_mul]; ring
            _ ≤ Real.exp (1 / (1 - ‖q‖)) * Real.exp (‖q * b / d‖ / (1 - ‖q‖)) *
                  Cq * Cqcd * ‖q‖ ^ n := by
                  gcongr
                  · exact (norm_qPoch_le hq _ n).trans (Real.exp_le_exp.mpr (by gcongr))
                  · exact norm_qPoch_le hq _ n
                  · exact hCq n
                  · exact hCqcd n
    apply (hqPoch_scaled.mul han_phi32).sub
    refine ((((analyticOnNhd_const.mul
      (((analyticOnNhd_const.mul ((analyticOnNhd_qPochInf hq).mono (Set.subset_univ _))).mul
        analyticOnNhd_const).mul analyticOnNhd_const)).div
        analyticOnNhd_const (fun _ _ =>
          mul_ne_zero (mul_ne_zero (qPochInf_ne_zero hq hc) (qPochInf_ne_zero hq hd))
            (qPochInf_ne_zero hq hqbd))).mul han_phi21))
  have hz0 : ((1 / 2 : ℂ)) ∈ U := by
    rw [mem_ball_zero_iff]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have hev : fU =ᶠ[nhds (1 / 2 : ℂ)] fL := by
    have hmem := Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (x := (1 / 2 : ℂ)) (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hmem] with w hw
    have hdist : ‖w - (1 / 2 : ℂ)‖ < 1 / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hw
    have hw_norm_lt : ‖w‖ < 1 := by
      have h1 : ‖w‖ ≤ ‖w - (1 / 2 : ℂ)‖ + ‖(1 / 2 : ℂ)‖ := by
        simpa using norm_add_le (w - 1 / 2) (1 / 2)
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith
    have hw0 : w ≠ 0 := by
      intro hz; subst hz
      have : ‖(0 : ℂ) - (1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith
    have hqwd1 : ‖q * w / d‖ < 1 := by
      rw [norm_div, norm_mul, div_lt_one hdn0]
      calc ‖q‖ * ‖w‖ < 1 * 1 := by gcongr
        _ = 1 := one_mul 1
        _ < ‖d‖ := hd1
    have hsmall := stepD_small hq0 hq hw0 hd0 hw_norm_lt hqwd1 hc hd hqbd hqcd
    have hne_w : qPochInf (q * w / d) q ≠ 0 :=
      qPochInf_ne_zero hq (ne_one_of_norm_lt_one hqwd1 hq)
    have hm := congr_arg (fun x => qPochInf (q * w / d) q * x) hsmall
    dsimp only [fU, fL, U_expr] at hm ⊢
    rw [← hm, mul_sub]
    congr 1
    field_simp [hne_w]
  have haU : a ∈ U := by
    rw [mem_ball_zero_iff]
    dsimp [R]
    rw [lt_div_iff₀ hqn0, mul_comm]
    rw [norm_div, norm_mul, div_lt_one hdn0] at hqad1
    exact hqad1
  have heq_a := hanU.eqOn_of_preconnected_of_eventuallyEq hanL
    (convex_ball (0 : ℂ) R).isPreconnected hz0 hev haU
  have hne_a : qPochInf (q * a / d) q ≠ 0 :=
    qPochInf_ne_zero hq (ne_one_of_norm_lt_one hqad1 hq)
  apply mul_left_cancel₀ hne_a
  change qPochInf (q * a / d) q * U_expr a b c d q = fL a
  rw [← heq_a]
  dsimp only [fU, U_expr]
  rw [mul_sub]
  congr 1
  field_simp [hne_a]

private lemma U_expr_symm (a b c d q : ℂ) : U_expr a b c d q = U_expr b a c d q := by
  unfold U_expr
  congr 1
  · unfold phi32; apply tsum_congr; intro n; ring
  · congr 1
    · ring
    · unfold phi21; apply tsum_congr; intro n; ring

private lemma L_series_inv {a b c d q : ℂ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) :
    (1 - q * a * b / (c * d)) * L_series b a c d q =
      (1 - q / d) * L_series (c / a) (c / b) c (c * d / (a * b)) q := by
  unfold L_series
  have h1 : 1 - q / (c * d / (a * b)) = 1 - q * a * b / (c * d) := by
    field_simp [ha0, hb0, hc0, hd0]
  rw [h1, ← mul_assoc, ← mul_assoc, mul_comm (1 - q * a * b / (c * d)) (1 - q / d)]
  congr 1
  apply tsum_congr
  intro j
  have hca0 : c / a ≠ 0 := div_ne_zero hc0 ha0
  rw [qPochShift_eq hb0 j, qPochShift_eq hca0 j]
  have h_ca : c / (c / a) = a := by field_simp [ha0, hc0]
  have h_qbd : q * (c / b) / (c * d / (a * b)) = q * a / d := by
    field_simp [ha0, hb0, hc0, hd0]
  have h_pow : (c / a) ^ j * (q / (c * d / (a * b))) ^ j = b ^ j * (q / d) ^ j := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp [ha0, hb0, hc0, hd0]
  rw [h_ca, h_qbd]
  calc
    qPoch (c / b) q j * b ^ j * qPoch a q j / (qPoch c q j * qPoch (q * a / d) q (j + 1)) *
        (q / d) ^ j
      = qPoch a q j * qPoch (c / b) q j / (qPoch c q j * qPoch (q * a / d) q (j + 1)) *
          (b ^ j * (q / d) ^ j) := by ring
    _ = qPoch a q j * qPoch (c / b) q j / (qPoch c q j * qPoch (q * a / d) q (j + 1)) *
          ((c / a) ^ j * (q / (c * d / (a * b))) ^ j) := by rw [h_pow]
    _ = qPoch a q j * (c / a) ^ j * qPoch (c / b) q j /
          (qPoch c q j * qPoch (q * a / d) q (j + 1)) * (q / (c * d / (a * b))) ^ j := by ring

private lemma main_large_d {a b c d q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hd1 : 1 < ‖d‖) (hcdab1 : 1 < ‖c * d / (a * b)‖)
    (hqad1 : ‖q * a / d‖ < 1) (hqbd1 : ‖q * b / d‖ < 1)
    (hqcd1 : ‖q * c / d‖ < 1) (hqabd1 : ‖q * a * b / d‖ < 1)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (hd : ∀ n : ℕ, d * q ^ n ≠ 1)
    (hcdab : ∀ n : ℕ, (c * d / (a * b)) * q ^ n ≠ 1) :
    (1 - q * a * b / (c * d)) * phi32 a b q c d q q -
      (1 - q / d) * phi32 (c / a) (c / b) q c (c * d / (a * b)) q q =
    Pi1 a b c d q * phi21 (q * a / d) (q * b / d) (q * c / d) q q +
      Pi2 a b c d q * phi21 (q * a / d) (q * b / d) (q * a * b / d) q q := by
  have hqad_ne : ∀ n : ℕ, (q * a / d) * q ^ n ≠ 1 := ne_one_of_norm_lt_one hqad1 hq
  have hqbd_ne : ∀ n : ℕ, (q * b / d) * q ^ n ≠ 1 := ne_one_of_norm_lt_one hqbd1 hq
  have hqcd_ne : ∀ n : ℕ, (q * c / d) * q ^ n ≠ 1 := ne_one_of_norm_lt_one hqcd1 hq
  have hqabd_ne : ∀ n : ℕ, (q * a * b / d) * q ^ n ≠ 1 := ne_one_of_norm_lt_one hqabd1 hq
  have hD2 := stepD_disk hq0 hq hd0 hd1 hqbd1 hc hd hqad_ne hqcd_ne
  have hcdab0 : c * d / (a * b) ≠ 0 := div_ne_zero (mul_ne_zero hc0 hd0) (mul_ne_zero ha0 hb0)
  have h_inv1 : q * (c / a) / (c * d / (a * b)) = q * b / d := by field_simp [ha0, hb0, hc0, hd0]
  have h_inv2 : q * (c / b) / (c * d / (a * b)) = q * a / d := by field_simp [ha0, hb0, hc0, hd0]
  have h_inv3 : q * c / (c * d / (a * b)) = q * a * b / d := by field_simp [ha0, hb0, hc0, hd0]
  have h_inv4 : q / (c * d / (a * b)) = q * a * b / (c * d) := by field_simp [ha0, hb0, hc0, hd0]
  have hD3 := stepD_disk (b := c / b) hq0 hq hcdab0 hcdab1 (by rwa [h_inv1]) hc hcdab
    (by simpa [h_inv2] using hqad_ne) (by simpa [h_inv3] using hqabd_ne)
  have hU_eq : (1 - q * a * b / (c * d)) * U_expr a b c d q =
      (1 - q / d) * U_expr (c / a) (c / b) c (c * d / (a * b)) q := by
    rw [U_expr_symm a b c d q, hD2, hD3, L_series_inv ha0 hb0 hc0 hd0]
  dsimp only [U_expr] at hU_eq
  rw [h_inv1, h_inv2, h_inv3, h_inv4] at hU_eq
  have hphi21_symm : phi21 (q * b / d) (q * a / d) (q * a * b / d) q q =
      phi21 (q * a / d) (q * b / d) (q * a * b / d) q q := by
    unfold phi21; apply tsum_congr; intro n; ring
  rw [hphi21_symm] at hU_eq
  unfold Pi1 Pi2
  linear_combination hU_eq

private noncomputable def phi32Clear (a₁ a₂ b₁ b₂ q : ℂ) : ℂ :=
  ∑' n : ℕ, (qPoch a₁ q n * qPoch a₂ q n / qPoch b₁ q n) * qPochInf (b₂ * q ^ n) q * q ^ n

private noncomputable def phi21Clear (a₁ a₂ b₁ q : ℂ) : ℂ :=
  ∑' n : ℕ, (qPoch a₁ q n * qPoch a₂ q n / qPoch q q n) * qPochInf (b₁ * q ^ n) q * q ^ n

private lemma qPochInf_mul_phi32 {a₁ a₂ b₁ b₂ q : ℂ} (hq : ‖q‖ < 1)
    (hb₂ : ∀ n : ℕ, b₂ * q ^ n ≠ 1) :
    qPochInf b₂ q * phi32 a₁ a₂ q b₁ b₂ q q = phi32Clear a₁ a₂ b₁ b₂ q := by
  rw [phi32_q_eq hq]
  unfold phi32Clear
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsh := qPochInf_eq_mul_shift hq b₂ n
  have hbn : qPoch b₂ q n ≠ 0 := qPoch_ne_zero_of_forall hb₂ n
  rw [hsh]
  field_simp [hbn]

private lemma qPochInf_mul_phi21 {a₁ a₂ b₁ q : ℂ} (hq : ‖q‖ < 1)
    (hb₁ : ∀ n : ℕ, b₁ * q ^ n ≠ 1) :
    qPochInf b₁ q * phi21 a₁ a₂ b₁ q q = phi21Clear a₁ a₂ b₁ q := by
  unfold phi21 phi21Clear
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsh := qPochInf_eq_mul_shift hq b₁ n
  have hbn : qPoch b₁ q n ≠ 0 := qPoch_ne_zero_of_forall hb₁ n
  rw [hsh]
  field_simp [hbn]

private lemma analyticOnNhd_phi32Clear_d {a₁ a₂ b₁ k q : ℂ} (hq : ‖q‖ < 1)
    (hb₁ : ∀ n : ℕ, b₁ * q ^ n ≠ 1) :
    AnalyticOnNhd ℂ (fun d : ℂ => phi32Clear a₁ a₂ b₁ (k * d) q) ({(0 : ℂ)}ᶜ) := by
  unfold phi32Clear
  obtain ⟨Cb, _, hCb⟩ := exists_bound_inv_qPoch hq hb₁
  refine analyticOnNhd_tsum_of_dominated isOpen_compl_singleton ?_ ?_
  · intro n
    have hinf : Differentiable ℂ (fun d : ℂ => qPochInf (k * d * q ^ n) q) := by
      intro z
      have hlin : DifferentiableAt ℂ (fun d : ℂ => k * d * q ^ n) z :=
        ((differentiableAt_const k).mul differentiableAt_id).mul_const (q ^ n)
      exact ((analyticOnNhd_qPochInf hq (k * z * q ^ n) (Set.mem_univ _)).differentiableAt).comp z
        hlin
    exact ((differentiable_const _).mul hinf |>.mul_const _).differentiableOn
  · intro z hz
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hz)
    let r := ‖z‖ / 2
    have hr : 0 < r := by dsimp [r]; positivity
    let K := ‖k‖ * (3 * ‖z‖ / 2)
    refine ⟨r, hr, ?_, fun n =>
        (Real.exp (‖a₁‖ / (1 - ‖q‖)) * Real.exp (‖a₂‖ / (1 - ‖q‖)) * Cb *
          Real.exp (K / (1 - ‖q‖))) * ‖q‖ ^ n, ?_, ?_⟩
    · intro w hw
      rw [Set.mem_compl_singleton_iff]
      intro hw0; subst hw0
      have : ‖(0 : ℂ) - z‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
      simp only [zero_sub, norm_neg, r] at this; linarith
    · exact (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
    · intro n w hw
      have hw_le : ‖w‖ ≤ 3 * ‖z‖ / 2 := by
        have h1 : ‖w - z‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
        have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa using norm_add_le (w - z) z
        dsimp [r] at h1; linarith
      have harg : ‖k * w * q ^ n‖ ≤ K := by
        rw [norm_mul, norm_mul, norm_pow]
        calc ‖k‖ * ‖w‖ * ‖q‖ ^ n ≤ ‖k‖ * (3 * ‖z‖ / 2) * 1 := by
              gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
          _ = K := by simp [K]
      have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
      have hnd : ∀ x y : ℂ, ‖x / y‖ = ‖x‖ * ‖y⁻¹‖ := fun x y => by rw [div_eq_mul_inv, norm_mul]
      calc
        ‖qPoch a₁ q n * qPoch a₂ q n / qPoch b₁ q n * qPochInf (k * w * q ^ n) q * q ^ n‖
          = ‖qPoch a₁ q n‖ * ‖qPoch a₂ q n‖ * ‖(qPoch b₁ q n)⁻¹‖ *
              ‖qPochInf (k * w * q ^ n) q‖ * ‖q‖ ^ n := by
                rw [norm_mul, norm_mul, hnd, norm_mul, norm_pow]
        _ ≤ Real.exp (‖a₁‖ / (1 - ‖q‖)) * Real.exp (‖a₂‖ / (1 - ‖q‖)) * Cb *
              Real.exp (K / (1 - ‖q‖)) * ‖q‖ ^ n := by
                gcongr
                · exact norm_qPoch_le hq a₁ n
                · exact norm_qPoch_le hq a₂ n
                · exact hCb n
                · exact (norm_qPochInf_le hq _).trans (Real.exp_le_exp.mpr (by gcongr))

private lemma analyticOnNhd_phi21Clear_inv {k₁ k₂ k₃ q : ℂ} (hq : ‖q‖ < 1) :
    AnalyticOnNhd ℂ (fun d : ℂ => phi21Clear (k₁ / d) (k₂ / d) (k₃ / d) q) ({(0 : ℂ)}ᶜ) := by
  unfold phi21Clear
  obtain ⟨Cq, _, hCq⟩ := exists_bound_inv_qPoch hq (q_mul_pow_ne_one hq)
  refine analyticOnNhd_tsum_of_dominated isOpen_compl_singleton ?_ ?_
  · intro n z hz
    have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
    have hd1 : DifferentiableAt ℂ (fun d : ℂ => qPoch (k₁ / d) q n) z := by
      unfold qPoch
      have : DifferentiableAt ℂ (fun d : ℂ => k₁ / d) z :=
        differentiableAt_const k₁ |>.div differentiableAt_id hz0
      have hpoly : Differentiable ℂ (fun u : ℂ => ∏ r ∈ Finset.range n, (1 - u * q ^ r)) := by
        fun_prop
      exact (hpoly.differentiableAt).comp z this
    have hd2 : DifferentiableAt ℂ (fun d : ℂ => qPoch (k₂ / d) q n) z := by
      unfold qPoch
      have : DifferentiableAt ℂ (fun d : ℂ => k₂ / d) z :=
        differentiableAt_const k₂ |>.div differentiableAt_id hz0
      have hpoly : Differentiable ℂ (fun u : ℂ => ∏ r ∈ Finset.range n, (1 - u * q ^ r)) := by
        fun_prop
      exact (hpoly.differentiableAt).comp z this
    have hd3 : DifferentiableAt ℂ (fun d : ℂ => qPochInf (k₃ / d * q ^ n) q) z := by
      have : DifferentiableAt ℂ (fun d : ℂ => k₃ / d * q ^ n) z :=
        ((differentiableAt_const k₃).div differentiableAt_id hz0).mul_const _
      exact ((analyticOnNhd_qPochInf hq _ (Set.mem_univ _)).differentiableAt).comp z this
    exact (((hd1.mul hd2).div_const _).mul hd3 |>.mul_const _).differentiableWithinAt
  · intro z hz
    have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hz)
    let r := ‖z‖ / 2
    have hr : 0 < r := by dsimp [r]; positivity
    let K1 := 2 * ‖k₁‖ / ‖z‖
    let K2 := 2 * ‖k₂‖ / ‖z‖
    let K3 := 2 * ‖k₃‖ / ‖z‖
    refine ⟨r, hr, ?_, fun n =>
        (Real.exp (K1 / (1 - ‖q‖)) * Real.exp (K2 / (1 - ‖q‖)) * Cq *
          Real.exp (K3 / (1 - ‖q‖))) * ‖q‖ ^ n, ?_, ?_⟩
    · intro w hw
      rw [Set.mem_compl_singleton_iff]
      intro hw0; subst hw0
      have : ‖(0 : ℂ) - z‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
      simp only [zero_sub, norm_neg, r] at this; linarith
    · exact (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _
    · intro n w hw
      have hw_ge : ‖z‖ / 2 ≤ ‖w‖ := by
        have h1 : ‖w - z‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
        have h2 : ‖z‖ ≤ ‖w - z‖ + ‖w‖ := by
          have := norm_add_le (z - w) w
          simpa [norm_sub_rev] using this
        dsimp [r] at h1; linarith
      have hw_pos : 0 < ‖w‖ := by linarith
      have hdiv_le : ∀ k : ℂ, ‖k / w‖ ≤ 2 * ‖k‖ / ‖z‖ := by
        intro k
        rw [norm_div]
        have : ‖k‖ / (‖z‖ / 2) = 2 * ‖k‖ / ‖z‖ := by field_simp [hz0.ne']
        rw [← this]
        exact div_le_div_of_nonneg_left (norm_nonneg k) (by positivity) hw_ge
      have harg3 : ‖k₃ / w * q ^ n‖ ≤ K3 := by
        rw [norm_mul, norm_pow]
        calc ‖k₃ / w‖ * ‖q‖ ^ n ≤ K3 * 1 := by
              gcongr
              · exact hdiv_le k₃
              · exact pow_le_one₀ (norm_nonneg q) hq.le
          _ = K3 := mul_one _
      have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
      have hnd : ∀ x y : ℂ, ‖x / y‖ = ‖x‖ * ‖y⁻¹‖ := fun x y => by rw [div_eq_mul_inv, norm_mul]
      calc
        ‖qPoch (k₁ / w) q n * qPoch (k₂ / w) q n / qPoch q q n *
            qPochInf (k₃ / w * q ^ n) q * q ^ n‖
          = ‖qPoch (k₁ / w) q n‖ * ‖qPoch (k₂ / w) q n‖ * ‖(qPoch q q n)⁻¹‖ *
              ‖qPochInf (k₃ / w * q ^ n) q‖ * ‖q‖ ^ n := by
                rw [norm_mul, norm_mul, hnd, norm_mul, norm_pow]
        _ ≤ Real.exp (K1 / (1 - ‖q‖)) * Real.exp (K2 / (1 - ‖q‖)) * Cq *
              Real.exp (K3 / (1 - ‖q‖)) * ‖q‖ ^ n := by
                gcongr
                · exact (norm_qPoch_le hq _ n).trans
                    (Real.exp_le_exp.mpr (by gcongr; exact hdiv_le k₁))
                · exact (norm_qPoch_le hq _ n).trans
                    (Real.exp_le_exp.mpr (by gcongr; exact hdiv_le k₂))
                · exact hCq n
                · exact (norm_qPochInf_le hq _).trans (Real.exp_le_exp.mpr (by gcongr))

private lemma exists_large_nonpole_ball {a b c q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) :
    ∃ (d₀ : ℂ) (δ : ℝ), 0 < δ ∧ d₀ ≠ 0 ∧
      ∀ d ∈ Metric.ball d₀ δ,
        d ≠ 0 ∧ 1 < ‖d‖ ∧ 1 < ‖c * d / (a * b)‖ ∧
        ‖q * a / d‖ < 1 ∧ ‖q * b / d‖ < 1 ∧ ‖q * c / d‖ < 1 ∧ ‖q * a * b / d‖ < 1 ∧
        (∀ n : ℕ, d * q ^ n ≠ 1) ∧ (∀ n : ℕ, (c * d / (a * b)) * q ^ n ≠ 1) := by
  have hqn0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  let R : ℝ := max 2 (max (2 * ‖a * b / c‖)
    (max (2 * ‖q * a‖) (max (2 * ‖q * b‖) (max (2 * ‖q * c‖) (2 * ‖q * a * b‖)))))
  have hR2 : 2 ≤ R := le_max_left _ _
  let M : ℝ := max (R + 2) (‖c‖ * (R + 2) / (‖a‖ * ‖b‖))
  have hMpos : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlim : Tendsto (fun n : ℕ => ‖q‖ ^ n * M) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const M
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
  let bad : Finset ℝ :=
    (Finset.range N).image (fun n => ‖q‖⁻¹ ^ n) ∪
      (Finset.range N).image (fun n => (‖a‖ * ‖b‖ / ‖c‖) * ‖q‖⁻¹ ^ n)
  obtain ⟨r, hrIoo, hr_not⟩ :=
    (Set.Ioo_infinite (by linarith : R + 1 < R + 2)).exists_notMem_finset bad
  have hr_gt : R + 1 < r := hrIoo.1
  have hr_lt : r < R + 2 := hrIoo.2
  -- Distance from r to the finite set `bad`
  let S : Finset ℝ := insert (R + 1) (insert (R + 2) bad)
  have hS_ne : ∀ x ∈ S, 0 < |r - x| := by
    intro x hx
    rw [abs_pos, sub_ne_zero]
    simp only [S, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · linarith
    · linarith
    · intro h; exact hr_not (h ▸ hx)
  let δ : ℝ := S.inf' (Finset.insert_nonempty _ _) (fun x => |r - x|)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr hS_ne
  refine ⟨(r : ℂ), δ, hδ_pos, by exact_mod_cast (by linarith : r ≠ 0), ?_⟩
  intro d hd_ball
  have hdist : ‖d - (r : ℂ)‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hd_ball
  have hnorm_dist : |‖d‖ - r| < δ := by
    have hr_norm : ‖(r : ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc |‖d‖ - r| = |‖d‖ - ‖(r : ℂ)‖| := by rw [hr_norm]
      _ ≤ ‖d - (r : ℂ)‖ := abs_norm_sub_norm_le d (r : ℂ)
      _ < δ := hdist
  have hδ_R1 : δ ≤ r - (R + 1) := by
    have h1 : δ ≤ |r - (R + 1)| := Finset.inf'_le _ (Finset.mem_insert_self _ _)
    rwa [abs_of_pos (by linarith)] at h1
  have hδ_R2 : δ ≤ (R + 2) - r := by
    have h1 : δ ≤ |r - (R + 2)| :=
      Finset.inf'_le _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rwa [abs_of_neg (by linarith), neg_sub] at h1
  have hd_gt : R + 1 < ‖d‖ := by linarith [(abs_lt.mp hnorm_dist).1]
  have hd_lt : ‖d‖ < R + 2 := by linarith [(abs_lt.mp hnorm_dist).2]
  have hd_pos : 0 < ‖d‖ := by linarith
  have hd0 : d ≠ 0 := norm_pos_iff.mp hd_pos
  have hR_ab : 2 * ‖a * b / c‖ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR_qa : 2 * ‖q * a‖ ≤ R :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hR_qb : 2 * ‖q * b‖ ≤ R :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hR_qc : 2 * ‖q * c‖ ≤ R :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hR_qab : 2 * ‖q * a * b‖ ≤ R :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  refine ⟨hd0, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_div, norm_mul, norm_mul, one_lt_div (mul_pos ha_pos hb_pos)]
    have h1 : ‖a * b / c‖ = ‖a‖ * ‖b‖ / ‖c‖ := by rw [norm_div, norm_mul]
    rw [h1] at hR_ab
    have : ‖a‖ * ‖b‖ < ‖c‖ * ‖d‖ := by
      have h2 : ‖a‖ * ‖b‖ / ‖c‖ < ‖d‖ := by
        linarith [div_nonneg (mul_nonneg ha_pos.le hb_pos.le) hc_pos.le]
      rw [div_lt_iff₀ hc_pos] at h2
      linarith
    exact this
  · rw [norm_div, div_lt_one hd_pos]; linarith [norm_nonneg (q * a)]
  · rw [norm_div, div_lt_one hd_pos]; linarith [norm_nonneg (q * b)]
  · rw [norm_div, div_lt_one hd_pos]; linarith [norm_nonneg (q * c)]
  · rw [norm_div, div_lt_one hd_pos]; linarith [norm_nonneg (q * a * b)]
  · intro n hn
    have hnorm : ‖d‖ * ‖q‖ ^ n = 1 := by
      have := congr_arg norm hn; simpa [norm_mul, norm_pow] using this
    by_cases hlt : n < N
    · have hmem : ‖q‖⁻¹ ^ n ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt))))
      have hδ_le : δ ≤ |r - ‖q‖⁻¹ ^ n| := Finset.inf'_le _ hmem
      have hdeq : ‖d‖ = ‖q‖⁻¹ ^ n := by
        rw [inv_pow]
        exact eq_inv_of_mul_eq_one_left hnorm
      rw [hdeq, abs_sub_comm] at hnorm_dist
      linarith
    · have hbig := hN n (not_lt.mp hlt)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbig
      have h1 : ‖d‖ * ‖q‖ ^ n ≤ ‖q‖ ^ n * M := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_trans hd_lt.le (le_max_left _ _)) (by positivity)
      linarith
  · intro n hn
    have hnorm : ‖c‖ * ‖d‖ / (‖a‖ * ‖b‖) * ‖q‖ ^ n = 1 := by
      have := congr_arg norm hn; simpa [norm_mul, norm_div, norm_pow] using this
    by_cases hlt : n < N
    · have hmem : (‖a‖ * ‖b‖ / ‖c‖) * ‖q‖⁻¹ ^ n ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt))))
      have hδ_le : δ ≤ |r - (‖a‖ * ‖b‖ / ‖c‖) * ‖q‖⁻¹ ^ n| := Finset.inf'_le _ hmem
      have hdeq : ‖d‖ = (‖a‖ * ‖b‖ / ‖c‖) * ‖q‖⁻¹ ^ n := by
        rw [inv_pow]
        have hqnp : ‖q‖ ^ n ≠ 0 := pow_ne_zero n hqn0.ne'
        field_simp [ha_pos.ne', hb_pos.ne', hc_pos.ne', hqnp] at hnorm ⊢
        linarith
      rw [hdeq, abs_sub_comm] at hnorm_dist
      linarith
    · have hbig := hN n (not_lt.mp hlt)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbig
      have h1 : ‖c‖ * ‖d‖ / (‖a‖ * ‖b‖) * ‖q‖ ^ n ≤ ‖q‖ ^ n * M := by
        rw [mul_comm]
        have hle : ‖c‖ * ‖d‖ / (‖a‖ * ‖b‖) ≤ M :=
          le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd_lt.le hc_pos.le)
            (mul_nonneg ha_pos.le hb_pos.le)) (le_max_right _ _)
        exact mul_le_mul_of_nonneg_left hle (by positivity)
      linarith

private lemma main_nonzero_q {a b c d q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (hd : ∀ n : ℕ, d * q ^ n ≠ 1)
    (hcdab : ∀ n : ℕ, (c * d / (a * b)) * q ^ n ≠ 1)
    (hqad : ∀ n : ℕ, (q * a / d) * q ^ n ≠ 1) (hqbd : ∀ n : ℕ, (q * b / d) * q ^ n ≠ 1)
    (hqcd : ∀ n : ℕ, (q * c / d) * q ^ n ≠ 1) (hqabd : ∀ n : ℕ, (q * a * b / d) * q ^ n ≠ 1) :
    (1 - q * a * b / (c * d)) * phi32 a b q c d q q -
      (1 - q / d) * phi32 (c / a) (c / b) q c (c * d / (a * b)) q q =
    Pi1 a b c d q * phi21 (q * a / d) (q * b / d) (q * c / d) q q +
      Pi2 a b c d q * phi21 (q * a / d) (q * b / d) (q * a * b / d) q q := by
  let U : Set ℂ := {(0 : ℂ)}ᶜ
  let M : ℂ → ℂ := fun w =>
    qPochInf w q * qPochInf (c * w / (a * b)) q * qPochInf (q * a / w) q *
      qPochInf (q * b / w) q * qPochInf (q * c / w) q * qPochInf (q * a * b / w) q
  let LHS_c : ℂ → ℂ := fun w =>
    (1 - q * a * b / (c * w)) * phi32Clear a b c w q *
      qPochInf (c * w / (a * b)) q * qPochInf (q * a / w) q * qPochInf (q * b / w) q *
      qPochInf (q * c / w) q * qPochInf (q * a * b / w) q -
    (1 - q / w) * phi32Clear (c / a) (c / b) c (c * w / (a * b)) q *
      qPochInf w q * qPochInf (q * a / w) q * qPochInf (q * b / w) q *
      qPochInf (q * c / w) q * qPochInf (q * a * b / w) q
  let RHS_c : ℂ → ℂ := fun w =>
    (1 - q * a * b / (c * w)) * (q / w) *
      (qPochInf q q * qPochInf a q * qPochInf b q / qPochInf c q) *
      qPochInf (c * w / (a * b)) q * qPochInf (q * c / w) q * qPochInf (q * a * b / w) q *
      phi21Clear (q * a / w) (q * b / w) (q * c / w) q +
    (-(1 - q / w) * (q * a * b / (c * w)) *
      (qPochInf q q * qPochInf (c / a) q * qPochInf (c / b) q / qPochInf c q) *
      qPochInf w q * qPochInf (q * c / w) q * qPochInf (q * a * b / w) q *
      phi21Clear (q * a / w) (q * b / w) (q * a * b / w) q)
  have hclear_L : ∀ w : ℂ, (∀ n, w * q ^ n ≠ 1) → (∀ n, (c * w / (a * b)) * q ^ n ≠ 1) →
      M w * ((1 - q * a * b / (c * w)) * phi32 a b q c w q q -
        (1 - q / w) * phi32 (c / a) (c / b) q c (c * w / (a * b)) q q) = LHS_c w := by
    intro w hw hcw
    dsimp only [M, LHS_c]
    rw [mul_sub,
      show qPochInf w q * qPochInf (c * w / (a * b)) q * qPochInf (q * a / w) q *
          qPochInf (q * b / w) q * qPochInf (q * c / w) q * qPochInf (q * a * b / w) q *
          ((1 - q * a * b / (c * w)) * phi32 a b q c w q q) =
        (1 - q * a * b / (c * w)) * (qPochInf w q * phi32 a b q c w q q) *
          qPochInf (c * w / (a * b)) q * qPochInf (q * a / w) q * qPochInf (q * b / w) q *
          qPochInf (q * c / w) q * qPochInf (q * a * b / w) q by ring,
      show qPochInf w q * qPochInf (c * w / (a * b)) q * qPochInf (q * a / w) q *
          qPochInf (q * b / w) q * qPochInf (q * c / w) q * qPochInf (q * a * b / w) q *
          ((1 - q / w) * phi32 (c / a) (c / b) q c (c * w / (a * b)) q q) =
        (1 - q / w) * (qPochInf (c * w / (a * b)) q *
          phi32 (c / a) (c / b) q c (c * w / (a * b)) q q) *
          qPochInf w q * qPochInf (q * a / w) q * qPochInf (q * b / w) q *
          qPochInf (q * c / w) q * qPochInf (q * a * b / w) q by ring,
      qPochInf_mul_phi32 hq hw, qPochInf_mul_phi32 hq hcw]
  have hclear_R : ∀ w : ℂ, (∀ n, w * q ^ n ≠ 1) → (∀ n, (c * w / (a * b)) * q ^ n ≠ 1) →
      (∀ n, (q * a / w) * q ^ n ≠ 1) → (∀ n, (q * b / w) * q ^ n ≠ 1) →
      (∀ n, (q * c / w) * q ^ n ≠ 1) → (∀ n, (q * a * b / w) * q ^ n ≠ 1) →
      M w * (Pi1 a b c w q * phi21 (q * a / w) (q * b / w) (q * c / w) q q +
        Pi2 a b c w q * phi21 (q * a / w) (q * b / w) (q * a * b / w) q q) = RHS_c w := by
    intro w hw hcw hwa hwb hwc hwab
    have hci : qPochInf c q ≠ 0 := qPochInf_ne_zero hq hc
    have hwi : qPochInf w q ≠ 0 := qPochInf_ne_zero hq hw
    have hcwi : qPochInf (c * w / (a * b)) q ≠ 0 := qPochInf_ne_zero hq hcw
    have hwai : qPochInf (q * a / w) q ≠ 0 := qPochInf_ne_zero hq hwa
    have hwbi : qPochInf (q * b / w) q ≠ 0 := qPochInf_ne_zero hq hwb
    dsimp only [M, RHS_c, Pi1, Pi2]
    rw [mul_add, ← qPochInf_mul_phi21 hq hwc, ← qPochInf_mul_phi21 hq hwab]
    set Xw := qPochInf w q
    set Xcw := qPochInf (c * w / (a * b)) q
    set Xwa := qPochInf (q * a / w) q
    set Xwb := qPochInf (q * b / w) q
    set Xwc := qPochInf (q * c / w) q
    set Xwab := qPochInf (q * a * b / w) q
    set Xc := qPochInf c q
    set Xq := qPochInf q q
    set Xa := qPochInf a q
    set Xb := qPochInf b q
    set Xca := qPochInf (c / a) q
    set Xcb := qPochInf (c / b) q
    set P1 := phi21 (q * a / w) (q * b / w) (q * c / w) q q
    set P2 := phi21 (q * a / w) (q * b / w) (q * a * b / w) q q
    congr 1
    · field_simp [hci, hwi, hwai, hwbi]
    · field_simp [hci, hcwi, hwai, hwbi]
  have han_inv : ∀ k : ℂ, AnalyticOnNhd ℂ (fun w : ℂ => k / w) U := fun k =>
    analyticOnNhd_const.div analyticOnNhd_id (fun w hw => Set.mem_compl_singleton_iff.mp hw)
  have han_mul : ∀ k : ℂ, AnalyticOnNhd ℂ (fun w : ℂ => qPochInf (k * w) q) U := fun k =>
    (analyticOnNhd_qPochInf hq).comp (analyticOnNhd_const.mul analyticOnNhd_id)
      (fun _ _ => Set.mem_univ _)
  have han_div : ∀ k : ℂ, AnalyticOnNhd ℂ (fun w : ℂ => qPochInf (k / w) q) U := fun k =>
    (analyticOnNhd_qPochInf hq).comp (han_inv k) (fun _ _ => Set.mem_univ _)
  have han_cdiv : AnalyticOnNhd ℂ (fun w : ℂ => qPochInf (c * w / (a * b)) q) U := by
    have heq : (fun w : ℂ => qPochInf (c * w / (a * b)) q) =
        fun w => qPochInf ((c / (a * b)) * w) q := by ext w; congr 1; ring
    rw [heq]; exact han_mul (c / (a * b))
  have han_cw : AnalyticOnNhd ℂ (fun w : ℂ => 1 - q * a * b / (c * w)) U := by
    have heq : (fun w : ℂ => 1 - q * a * b / (c * w)) = fun w => 1 - (q * a * b / c) / w := by
      ext w; ring
    rw [heq]; exact analyticOnNhd_const.sub (han_inv _)
  have han_qw : AnalyticOnNhd ℂ (fun w : ℂ => 1 - q / w) U :=
    analyticOnNhd_const.sub (han_inv q)
  have han_p32_1 : AnalyticOnNhd ℂ (fun w : ℂ => phi32Clear a b c w q) U := by
    have heq : (fun w : ℂ => phi32Clear a b c w q) =
        fun w => phi32Clear a b c (1 * w) q := by ext w; simp
    rw [heq]; exact analyticOnNhd_phi32Clear_d hq hc
  have han_p32_2 : AnalyticOnNhd ℂ
      (fun w : ℂ => phi32Clear (c / a) (c / b) c (c * w / (a * b)) q) U := by
    have heq : (fun w : ℂ => phi32Clear (c / a) (c / b) c (c * w / (a * b)) q) =
        fun w => phi32Clear (c / a) (c / b) c ((c / (a * b)) * w) q := by
      ext w; congr 1; ring
    rw [heq]; exact analyticOnNhd_phi32Clear_d hq hc
  have hanL : AnalyticOnNhd ℂ LHS_c U := by
    apply ((((((han_cw.mul han_p32_1).mul han_cdiv).mul (han_div (q * a))).mul
      (han_div (q * b))).mul (han_div (q * c))).mul (han_div (q * a * b))).sub
    exact ((((((han_qw.mul han_p32_2).mul (by simpa using han_mul 1)).mul
      (han_div (q * a))).mul (han_div (q * b))).mul (han_div (q * c))).mul
      (han_div (q * a * b)))
  have hanR : AnalyticOnNhd ℂ RHS_c U := by
    have hqab_cw : AnalyticOnNhd ℂ (fun w : ℂ => q * a * b / (c * w)) U := by
      have heq : (fun w : ℂ => q * a * b / (c * w)) = fun w => (q * a * b / c) / w := by
        ext w; ring
      rw [heq]; exact han_inv _
    apply AnalyticOnNhd.add
    · exact ((((((han_cw.mul (han_inv q)).mul analyticOnNhd_const).mul han_cdiv).mul
        (han_div (q * c))).mul (han_div (q * a * b))).mul
        (analyticOnNhd_phi21Clear_inv (k₁ := q * a) (k₂ := q * b) (k₃ := q * c) hq))
    · exact (((((((han_qw.neg).mul hqab_cw).mul analyticOnNhd_const).mul
        (by simpa using han_mul 1)).mul (han_div (q * c))).mul (han_div (q * a * b))).mul
        (analyticOnNhd_phi21Clear_inv (k₁ := q * a) (k₂ := q * b) (k₃ := q * a * b) hq))
  obtain ⟨d₀, δ, hδ, hd₀0, hball⟩ := exists_large_nonpole_ball hq0 hq ha0 hb0 hc0
  have hd₀U : d₀ ∈ U := Set.mem_compl_singleton_iff.mpr hd₀0
  have hev : LHS_c =ᶠ[nhds d₀] RHS_c := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with w hw
    obtain ⟨hw0, hw1, hcw1, hwa1, hwb1, hwc1, hwab1, hw_ne, hcw_ne⟩ := hball w hw
    have hwa_ne := ne_one_of_norm_lt_one hwa1 hq
    have hwb_ne := ne_one_of_norm_lt_one hwb1 hq
    have hwc_ne := ne_one_of_norm_lt_one hwc1 hq
    have hwab_ne := ne_one_of_norm_lt_one hwab1 hq
    rw [← hclear_L w hw_ne hcw_ne, ← hclear_R w hw_ne hcw_ne hwa_ne hwb_ne hwc_ne hwab_ne,
      main_large_d hq0 hq ha0 hb0 hc0 hw0 hw1 hcw1 hwa1 hwb1 hwc1 hwab1 hc hw_ne hcw_ne]
  have hU_conn : IsPreconnected U :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)).isPreconnected
  have heq_d := hanL.eqOn_of_preconnected_of_eventuallyEq hanR hU_conn hd₀U hev
    (Set.mem_compl_singleton_iff.mpr hd0)
  rw [← hclear_L d hd hcdab, ← hclear_R d hd hcdab hqad hqbd hqcd hqabd] at heq_d
  have hM_ne : M d ≠ 0 := by
    dsimp only [M]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qPochInf_ne_zero hq hd) (qPochInf_ne_zero hq hcdab))
      (qPochInf_ne_zero hq hqad)) (qPochInf_ne_zero hq hqbd))
      (qPochInf_ne_zero hq hqcd)) (qPochInf_ne_zero hq hqabd)
  exact mul_left_cancel₀ hM_ne heq_d

theorem main_proof :
    ∀ (a b c d q : ℂ),
      ‖q‖ < 1 →
      a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      (∀ n : ℕ, c * q ^ n ≠ 1) →
      (∀ n : ℕ, d * q ^ n ≠ 1) →
      (∀ n : ℕ, (c * d / (a * b)) * q ^ n ≠ 1) →
      (∀ n : ℕ, (q * a / d) * q ^ n ≠ 1) →
      (∀ n : ℕ, (q * b / d) * q ^ n ≠ 1) →
      (∀ n : ℕ, (q * c / d) * q ^ n ≠ 1) →
      (∀ n : ℕ, (q * a * b / d) * q ^ n ≠ 1) →
      (1 - q * a * b / (c * d)) * phi32 a b q c d q q -
        (1 - q / d) * phi32 (c / a) (c / b) q c (c * d / (a * b)) q q =
      Pi1 a b c d q * phi21 (q * a / d) (q * b / d) (q * c / d) q q +
        Pi2 a b c d q * phi21 (q * a / d) (q * b / d) (q * a * b / d) q q := by
  intro a b c d q hq ha0 hb0 hc0 hd0 hc hd hcdab hqad hqbd hqcd hqabd
  by_cases hq0 : q = 0
  · subst hq0
    have hphi32_zero : ∀ x y u v : ℂ, phi32 x y 0 u v 0 0 = 1 := by
      intro x y u v
      unfold phi32
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [zero_pow hn]
    simp [Pi1, Pi2, hphi32_zero]
  · exact main_nonzero_q hq0 hq ha0 hb0 hc0 hd0 hc hd hcdab hqad hqbd hqcd hqabd

end OMAProof.S_mo_477799

theorem OMA.solution : type_of% @OMA.S_mo_477799.main :=
  OMAProof.S_mo_477799.main_proof
