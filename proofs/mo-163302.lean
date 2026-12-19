import OMAStatements.S_mo_163302

open Complex Real

/-- Gaussian binomial coefficients, by the q-Pascal recursion. -/
noncomputable def gb (q : ℂ) : ℕ → ℕ → ℂ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, k + 1 => gb q N k + q ^ (k + 1) * gb q N (k + 1)

lemma gb_zero_of_lt (q : ℂ) : ∀ N k : ℕ, N < k → gb q N k = 0 := by
  intro N
  induction N with
  | zero =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [gb]
  | succ N ih =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [gb]
    rw [ih k' (by omega), ih (k' + 1) (by omega)]
    simp

lemma gb_self (q : ℂ) : ∀ N : ℕ, gb q N N = 1 := by
  intro N
  induction N with
  | zero => simp [gb]
  | succ N ih =>
    simp only [gb]
    rw [ih, gb_zero_of_lt q N (N + 1) (by omega)]
    simp

lemma qbinomial (q : ℂ) (N : ℕ) : ∀ x : ℂ,
    ∏ i ∈ Finset.range N, (1 + x * q ^ i) =
      ∑ k ∈ Finset.range (N + 1), q ^ k.choose 2 * gb q N k * x ^ k := by
  induction N with
  | zero => intro x; simp [gb]
  | succ N ih =>
    intro x
    rw [Finset.prod_range_succ']
    have h1 : ∀ i : ℕ, 1 + x * q ^ (i + 1) = 1 + (x * q) * q ^ i := by
      intro i; ring
    simp_rw [h1]
    rw [ih (x * q)]
    have hA : ∑ k ∈ Finset.range (N + 1), q ^ k.choose 2 * gb q N k * (x * q) ^ k =
        (∑ k ∈ Finset.range N, q ^ (k + 1).choose 2 * q ^ (k + 1) * gb q N (k + 1) * x ^ (k + 1)) + 1 := by
      rw [Finset.sum_range_succ' (fun k => q ^ k.choose 2 * gb q N k * (x * q) ^ k) N]
      congr 1
      · apply Finset.sum_congr rfl
        intro k _
        ring
      · simp [gb]
    have hAx : (∑ k ∈ Finset.range (N + 1), q ^ k.choose 2 * gb q N k * (x * q) ^ k) * x =
        ∑ k ∈ Finset.range (N + 1), q ^ (k + 1).choose 2 * gb q N k * x ^ (k + 1) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    have hR : ∑ k ∈ Finset.range (N + 1 + 1), q ^ k.choose 2 * gb q (N + 1) k * x ^ k =
        (∑ k ∈ Finset.range (N + 1), q ^ (k + 1).choose 2 * gb q N k * x ^ (k + 1)) +
        (∑ k ∈ Finset.range N, q ^ (k + 1).choose 2 * q ^ (k + 1) * gb q N (k + 1) * x ^ (k + 1)) + 1 := by
      rw [Finset.sum_range_succ' (fun k => q ^ k.choose 2 * gb q (N + 1) k * x ^ k) (N + 1)]
      have h2 : ∀ k ∈ Finset.range (N + 1),
          q ^ (k + 1).choose 2 * gb q (N + 1) (k + 1) * x ^ (k + 1) =
            q ^ (k + 1).choose 2 * gb q N k * x ^ (k + 1) +
              q ^ (k + 1).choose 2 * q ^ (k + 1) * gb q N (k + 1) * x ^ (k + 1) := by
        intro k _
        simp only [gb]
        ring
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib,
        Finset.sum_range_succ (fun k => q ^ (k + 1).choose 2 * q ^ (k + 1) * gb q N (k + 1) * x ^ (k + 1)) N,
        gb_zero_of_lt q N (N + 1) (by omega)]
      simp [gb]
    rw [hR]
    have e0 : (1 + x * q ^ 0) = 1 + x := by simp
    rw [e0, mul_add, mul_one, hAx, hA]
    ring

/-- The q-Pochhammer partial product. -/
noncomputable def pp (q : ℂ) (m : ℕ) : ℂ := ∏ i ∈ Finset.range m, (1 - q ^ (i + 1))

lemma gb_mul_pp (q : ℂ) : ∀ N k : ℕ, k ≤ N → gb q N k * pp q k * pp q (N - k) = pp q N := by
  intro N
  induction N with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [gb, pp]
  | succ N ih =>
    intro k hk
    cases k with
    | zero => simp [gb, pp]
    | succ k =>
      by_cases hkN : k = N
      · subst hkN
        simp [gb_self, pp]
      · obtain ⟨r, rfl⟩ : ∃ r, N = k + 1 + r := ⟨N - (k + 1), by omega⟩
        have e1 := ih k (by omega)
        have e2 := ih (k + 1) (by omega)
        have hr1 : k + 1 + r - k = r + 1 := by omega
        have hr2 : k + 1 + r - (k + 1) = r := by omega
        have hr3 : k + 1 + r + 1 - (k + 1) = r + 1 := by omega
        rw [hr1] at e1
        rw [hr2] at e2
        rw [hr3]
        have p1 : pp q (k + 1) = pp q k * (1 - q ^ (k + 1)) := by
          simp [pp, Finset.prod_range_succ]
        have p2 : pp q (r + 1) = pp q r * (1 - q ^ (r + 1)) := by
          simp [pp, Finset.prod_range_succ]
        have p3 : pp q (k + 1 + r + 1) = pp q (k + 1 + r) * (1 - q ^ (k + 1 + r + 1)) := by
          simp [pp, Finset.prod_range_succ]
        simp only [gb]
        rw [p1, p3, p2]
        rw [p2] at e1
        rw [p1] at e2
        have : q ^ (k + 1 + r + 1) = q ^ (k + 1) * q ^ (r + 1) := by ring
        calc (gb q (k + 1 + r) k + q ^ (k + 1) * gb q (k + 1 + r) (k + 1)) *
              (pp q k * (1 - q ^ (k + 1))) * (pp q r * (1 - q ^ (r + 1)))
            = (gb q (k + 1 + r) k * pp q k * (pp q r * (1 - q ^ (r + 1)))) * (1 - q ^ (k + 1))
              + q ^ (k + 1) * (gb q (k + 1 + r) (k + 1) * (pp q k * (1 - q ^ (k + 1))) * pp q r)
                * (1 - q ^ (r + 1)) := by ring
          _ = pp q (k + 1 + r) * (1 - q ^ (k + 1)) + q ^ (k + 1) * pp q (k + 1 + r) * (1 - q ^ (r + 1)) := by
              rw [e1, e2]
          _ = pp q (k + 1 + r) * (1 - q ^ (k + 1 + r + 1)) := by rw [this]; ring


lemma prod_q_pow (q : ℂ) (n : ℕ) : ∏ j ∈ Finset.range n, q ^ (j + 1) = q ^ (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ← pow_add]
    congr 1
    have : (n + 1 + 1).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 := Nat.choose_succ_succ _ _
    rw [Nat.choose_one_right] at this
    omega

lemma shift_prod (q x : ℂ) (hq : q ≠ 0) (hx : x ≠ 0) (n : ℕ) :
    q ^ (n + 1).choose 2 * ∏ i ∈ Finset.range (2 * n), (1 + (x * (q ^ n)⁻¹) * q ^ i) =
      x ^ n * ∏ i ∈ Finset.range n, ((1 + x * q ^ i) * (1 + q ^ (i + 1) / x)) := by
  have h2 : 2 * n = n + n := by ring
  rw [h2, Finset.prod_range_add, Finset.prod_mul_distrib]
  have hA : ∏ i ∈ Finset.range n, (1 + (x * (q ^ n)⁻¹) * q ^ (n + i)) =
      ∏ i ∈ Finset.range n, (1 + x * q ^ i) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_add]
    field_simp
  have hB : ∏ i ∈ Finset.range n, (1 + (x * (q ^ n)⁻¹) * q ^ i) =
      ∏ j ∈ Finset.range n, (x * (q ^ (j + 1))⁻¹ * (1 + q ^ (j + 1) / x)) := by
    rw [← Finset.prod_range_reflect]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have : q ^ n = q ^ (n - 1 - j) * q ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    field_simp
    ring
  rw [hA, hB, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, Finset.prod_inv_distrib, prod_q_pow]
  have hc : q ^ (n + 1).choose 2 ≠ 0 := pow_ne_zero _ hq
  field_simp

lemma term_id (z w : ℂ) (n m : ℕ) :
    (cexp (2 * π * I * (w + z / 2)) ^ n)⁻¹ * cexp (2 * π * I * z) ^ (n + 1).choose 2 *
      (cexp (2 * π * I * z) ^ m.choose 2 *
        (cexp (2 * π * I * (w + z / 2)) * (cexp (2 * π * I * z) ^ n)⁻¹) ^ m) =
      jacobiTheta₂_term ((m : ℤ) - n) w z := by
  unfold jacobiTheta₂_term
  simp only [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast [Nat.cast_choose_two]
  ring

lemma finite_theta (z w : ℂ) (n : ℕ) :
    ∏ i ∈ Finset.range n, ((1 + cexp (2 * π * I * (w + z / 2)) * cexp (2 * π * I * z) ^ i) *
        (1 + cexp (2 * π * I * z) ^ (i + 1) / cexp (2 * π * I * (w + z / 2)))) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        gb (cexp (2 * π * I * z)) (2 * n) (n + k).toNat * jacobiTheta₂_term k w z := by
  set q := cexp (2 * π * I * z) with hq
  set x := cexp (2 * π * I * (w + z / 2)) with hx
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hx0 : x ≠ 0 := Complex.exp_ne_zero _
  have h := shift_prod q x hq0 hx0 n
  rw [qbinomial q (2 * n) (x * (q ^ n)⁻¹)] at h
  have h' : ∏ i ∈ Finset.range n, ((1 + x * q ^ i) * (1 + q ^ (i + 1) / x)) =
      (x ^ n)⁻¹ * (q ^ (n + 1).choose 2 *
        ∑ k ∈ Finset.range (2 * n + 1), q ^ k.choose 2 * gb q (2 * n) k * (x * (q ^ n)⁻¹) ^ k) := by
    rw [h]
    have : x ^ n ≠ 0 := pow_ne_zero _ hx0
    field_simp
  rw [h', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_nbij' (fun m : ℕ => (m : ℤ) - n) (fun k : ℤ => (n + k).toNat) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have := Finset.mem_range.mp hm
    simp only [Finset.mem_Icc]
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]
    omega
  · intro m hm
    have := Finset.mem_range.mp hm
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro m hm
    have := Finset.mem_range.mp hm
    have e : (n + ((m : ℤ) - n)).toNat = m := by omega
    rw [e, ← term_id z w n m]
    ring

lemma norm_q_lt_one (z : ℂ) (hz : 0 < z.im) : ‖cexp (2 * π * I * z)‖ < 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_lt_one_iff.mpr
  have : (2 * (π : ℂ) * I * z).re = -(2 * π * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this]
  have := Real.pi_pos
  nlinarith

lemma pp_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Filter.Tendsto (pp q) Filter.atTop (nhds (∏' i : ℕ, (1 - q ^ (i + 1)))) :=
  (ModularForm.multipliable_one_sub_pow hq).hasProd.tendsto_prod_nat

lemma pp_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) : pp q m ≠ 0 := by
  unfold pp
  rw [Finset.prod_ne_zero_iff]
  intro i _ h
  have h1 : q ^ (i + 1) = 1 := by linear_combination -h
  have h2 : ‖q ^ (i + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  rw [h1] at h2
  simp at h2

lemma tprod_pp_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : (∏' i : ℕ, (1 - q ^ (i + 1))) ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -q ^ (n + 1)) ?_ ?_
  · simpa [sub_eq_add_neg] using this
  · intro i h
    have h1 : q ^ (i + 1) = 1 := by linear_combination -h
    have h2 : ‖q ^ (i + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    rw [h1] at h2
    simp at h2
  · simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)

lemma pp_bounds (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C D : ℝ, (∀ m, ‖pp q m‖ ≤ C) ∧ (∀ m, ‖(pp q m)⁻¹‖ ≤ D) := by
  have h1 := pp_tendsto q hq
  have h2 : Filter.Tendsto (fun m => (pp q m)⁻¹) Filter.atTop
      (nhds ((∏' i : ℕ, (1 - q ^ (i + 1)))⁻¹)) := h1.inv₀ (tprod_pp_ne_zero q hq)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ h1)
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ h2)
  exact ⟨C, D, fun m => hC _ ⟨m, rfl⟩, fun m => hD _ ⟨m, rfl⟩⟩

lemma gb_eq (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (k : ℤ) (hk : -(n : ℤ) ≤ k ∧ k ≤ n) :
    gb q (2 * n) (n + k).toNat = pp q (2 * n) * (pp q (n + k).toNat)⁻¹ * (pp q (n - k).toNat)⁻¹ := by
  have h := gb_mul_pp q (2 * n) (n + k).toNat (by omega)
  have e : 2 * n - (n + k).toNat = (n - k).toNat := by omega
  rw [e] at h
  have h1 := pp_ne_zero q hq (n + k).toNat
  have h2 := pp_ne_zero q hq (n - k).toNat
  field_simp
  rw [← h]

lemma tendsto_toNat_add (k : ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    Filter.Tendsto (fun n : ℕ => ((n : ℤ) + s * k).toNat) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b + k.natAbs, fun a ha => ?_⟩
  rcases hs with rfl | rfl <;> omega

lemma key_limit (z w : ℂ) (hz : 0 < z.im) :
    Filter.Tendsto (fun n : ℕ => ∏ i ∈ Finset.range n,
      ((1 + cexp (2 * π * I * (w + z / 2)) * cexp (2 * π * I * z) ^ i) *
        (1 + cexp (2 * π * I * z) ^ (i + 1) / cexp (2 * π * I * (w + z / 2)))))
      Filter.atTop
      (nhds ((∏' i : ℕ, (1 - cexp (2 * π * I * z) ^ (i + 1)))⁻¹ * jacobiTheta₂ w z)) := by
  set q := cexp (2 * π * I * z) with hqdef
  have hq := norm_q_lt_one z hz
  rw [← hqdef] at hq
  set P := ∏' i : ℕ, (1 - q ^ (i + 1)) with hP
  have hP0 : P ≠ 0 := tprod_pp_ne_zero q hq
  obtain ⟨C, D, hC, hD⟩ := pp_bounds q hq
  have hsum : Summable (fun k : ℤ => ‖jacobiTheta₂_term k w z‖) :=
    summable_norm_iff.mpr (hasSum_jacobiTheta₂_term w hz).summable
  let F : ℕ → ℤ → ℂ := fun n k =>
    if -(n : ℤ) ≤ k ∧ k ≤ n then gb q (2 * n) (n + k).toNat * jacobiTheta₂_term k w z else 0
  have hF : ∀ n : ℕ, ∏ i ∈ Finset.range n,
      ((1 + cexp (2 * π * I * (w + z / 2)) * q ^ i) *
        (1 + q ^ (i + 1) / cexp (2 * π * I * (w + z / 2)))) = ∑' k : ℤ, F n k := by
    intro n
    rw [finite_theta z w n, tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) n)]
    · apply Finset.sum_congr rfl
      intro k hk
      have := Finset.mem_Icc.mp hk
      simp only [F, if_pos this]
      rfl
    · intro k hk
      have : ¬ (-(n : ℤ) ≤ k ∧ k ≤ n) := fun h => hk (Finset.mem_Icc.mpr h)
      simp only [F, if_neg this]
  simp_rw [hF]
  have hlim : Filter.Tendsto (fun n : ℕ => ∑' k : ℤ, F n k) Filter.atTop
      (nhds (∑' k : ℤ, P⁻¹ * jacobiTheta₂_term k w z)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => C * D * D * ‖jacobiTheta₂_term k w z‖)
      (hsum.mul_left _) ?_ ?_
    · intro k
      have e1 : Filter.Tendsto (fun n : ℕ => pp q (2 * n)) Filter.atTop (nhds P) :=
        (pp_tendsto q hq).comp (Filter.tendsto_id.const_mul_atTop' (by norm_num))
      have e2 : Filter.Tendsto (fun n : ℕ => pp q ((n : ℤ) + 1 * k).toNat) Filter.atTop (nhds P) :=
        (pp_tendsto q hq).comp (tendsto_toNat_add k 1 (Or.inl rfl))
      have e3 : Filter.Tendsto (fun n : ℕ => pp q ((n : ℤ) + (-1) * k).toNat) Filter.atTop (nhds P) :=
        (pp_tendsto q hq).comp (tendsto_toNat_add k (-1) (Or.inr rfl))
      have e4 := ((e1.mul (e2.inv₀ hP0)).mul (e3.inv₀ hP0)).mul_const (jacobiTheta₂_term k w z)
      have e5 : P * P⁻¹ * P⁻¹ = P⁻¹ := by field_simp
      rw [e5] at e4
      refine e4.congr' ?_
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨k.natAbs, fun n hn => ?_⟩
      have hk : -(n : ℤ) ≤ k ∧ k ≤ n := by omega
      simp only [F, if_pos hk, gb_eq q hq n k hk]
      have e6 : (n : ℤ) + 1 * k = n + k := by ring
      have e7 : (n : ℤ) + (-1) * k = n - k := by ring
      rw [e6, e7]
    · refine Filter.Eventually.of_forall (fun n k => ?_)
      by_cases hk : -(n : ℤ) ≤ k ∧ k ≤ n
      · simp only [F, if_pos hk, gb_eq q hq n k hk]
        rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv]
        have h1 := hC (2 * n)
        have h2 : ‖pp q (n + k).toNat‖⁻¹ ≤ D := by rw [← norm_inv]; exact hD _
        have h3 : ‖pp q (n - k).toNat‖⁻¹ ≤ D := by rw [← norm_inv]; exact hD _
        have hn := norm_nonneg (jacobiTheta₂_term k w z)
        have hC0 : 0 ≤ C := le_trans (norm_nonneg _) h1
        have hD0 : 0 ≤ D := le_trans (inv_nonneg.mpr (norm_nonneg _)) h2
        have h12 : ‖pp q (2 * n)‖ * ‖pp q (n + k).toNat‖⁻¹ ≤ C * D :=
          mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) hC0
        have h123 : ‖pp q (2 * n)‖ * ‖pp q (n + k).toNat‖⁻¹ * ‖pp q (n - k).toNat‖⁻¹ ≤ C * D * D :=
          mul_le_mul h12 h3 (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg hC0 hD0)
        exact mul_le_mul_of_nonneg_right h123 hn
      · simp only [F, if_neg hk, norm_zero]
        have h1 := hC 0
        have h2 := hD 0
        have hC0 : 0 ≤ C := le_trans (norm_nonneg _) h1
        have hD0 : 0 ≤ D := le_trans (norm_nonneg _) h2
        positivity
  rw [tsum_mul_left] at hlim
  exact hlim

lemma multipliable_shift (z w : ℂ) (hz : 0 < z.im) :
    Multipliable (fun i : ℕ => (1 + cexp (2 * π * I * (w + z / 2)) * cexp (2 * π * I * z) ^ i) *
        (1 + cexp (2 * π * I * z) ^ (i + 1) / cexp (2 * π * I * (w + z / 2)))) := by
  set q := cexp (2 * π * I * z) with hqdef
  have hq := norm_q_lt_one z hz
  rw [← hqdef] at hq
  set x := cexp (2 * π * I * (w + z / 2)) with hxdef
  have hg : Summable (fun i : ℕ => ‖q‖ ^ i) := summable_geometric_of_lt_one (norm_nonneg _) hq
  have m1 : Multipliable (fun i : ℕ => 1 + x * q ^ i) := by
    apply multipliable_one_add_of_summable
    simpa [norm_mul, norm_pow] using hg.mul_left ‖x‖
  have m2 : Multipliable (fun i : ℕ => 1 + q ^ (i + 1) / x) := by
    apply multipliable_one_add_of_summable
    have : Summable (fun i : ℕ => ‖q‖ ^ (i + 1) / ‖x‖) :=
      ((summable_nat_add_iff 1).mpr hg).div_const _
    simpa [norm_div, norm_pow] using this
  exact m1.mul m2

theorem key_theta (z w : ℂ) (hz : 0 < z.im) :
    (∏' i : ℕ, (1 - cexp (2 * π * I * z) ^ (i + 1))) *
      (∏' i : ℕ, ((1 + cexp (2 * π * I * (w + z / 2)) * cexp (2 * π * I * z) ^ i) *
        (1 + cexp (2 * π * I * z) ^ (i + 1) / cexp (2 * π * I * (w + z / 2))))) =
      jacobiTheta₂ w z := by
  have h1 := key_limit z w hz
  have h2 := (multipliable_shift z w hz).hasProd.tendsto_prod_nat
  have h3 := tendsto_nhds_unique h2 h1
  rw [h3]
  have hq := norm_q_lt_one z hz
  have := tprod_pp_ne_zero _ hq
  field_simp

lemma multipliable_pair (z w : ℂ) (hz : 0 < z.im) :
    Multipliable (fun i : ℕ => 1 + cexp (2 * π * I * (w + z / 2)) * cexp (2 * π * I * z) ^ i) ∧
    Multipliable (fun i : ℕ => 1 + cexp (2 * π * I * z) ^ (i + 1) / cexp (2 * π * I * (w + z / 2))) := by
  set q := cexp (2 * π * I * z) with hqdef
  have hq := norm_q_lt_one z hz
  rw [← hqdef] at hq
  set x := cexp (2 * π * I * (w + z / 2)) with hxdef
  have hg : Summable (fun i : ℕ => ‖q‖ ^ i) := summable_geometric_of_lt_one (norm_nonneg _) hq
  constructor
  · apply multipliable_one_add_of_summable
    simpa [norm_mul, norm_pow] using hg.mul_left ‖x‖
  · apply multipliable_one_add_of_summable
    have : Summable (fun i : ℕ => ‖q‖ ^ (i + 1) / ‖x‖) :=
      ((summable_nat_add_iff 1).mpr hg).div_const _
    simpa [norm_div, norm_pow] using this

lemma key_a (z u a : ℂ) (hz : 0 < z.im) (ha : a = cexp (2 * π * I * u)) :
    (∏' i : ℕ, (1 - cexp (2 * π * I * z) ^ (i + 1))) *
      ((∏' i : ℕ, (1 - a * cexp (2 * π * I * z) ^ i)) *
        ∏' i : ℕ, (1 - cexp (2 * π * I * z) ^ (i + 1) / a)) =
      jacobiTheta₂ (u + 1 / 2 - z / 2) z := by
  have hX : cexp (2 * π * I * ((u + 1 / 2 - z / 2) + z / 2)) = -a := by
    have : 2 * (π : ℂ) * I * ((u + 1 / 2 - z / 2) + z / 2) = 2 * π * I * u + π * I := by ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, ha]
    ring
  have h := key_theta z (u + 1 / 2 - z / 2) hz
  obtain ⟨m1, m2⟩ := multipliable_pair z (u + 1 / 2 - z / 2) hz
  rw [Multipliable.tprod_mul m1 m2] at h
  rw [hX] at h m1 m2
  have e1 : (fun i : ℕ => 1 + -a * cexp (2 * π * I * z) ^ i) =
      fun i : ℕ => 1 - a * cexp (2 * π * I * z) ^ i := by
    funext i; ring
  have e2 : (fun i : ℕ => 1 + cexp (2 * π * I * z) ^ (i + 1) / -a) =
      fun i : ℕ => 1 - cexp (2 * π * I * z) ^ (i + 1) / a := by
    funext i; rw [div_neg]; ring
  rw [e1, e2] at h
  exact h

lemma im_neg_inv (z : ℂ) (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  have : (-1 / z).im = z.im / Complex.normSq z := by
    simp [Complex.div_im]
    ring
  rw [this]
  exact div_pos hz (Complex.normSq_pos.mpr hz0)

theorem solution_aux : ∀ (z u q q' a a' : ℂ), 0 < z.im →
    q = cexp (2 * π * I * z) → q' = cexp (2 * π * I * (-1 / z)) →
    a = cexp (2 * π * I * u) → a' = cexp (2 * π * I * (u / z)) →
    (∏' k : ℕ, (1 - a' * q' ^ k)) * (∏' k : ℕ, (1 - q' ^ (k + 1) / a')) *
        (∏' k : ℕ, (1 - q' ^ (k + 1))) =
      (-I * z) ^ (1 / 2 : ℂ) * cexp (π * I * (u + (1 - z) / 2) ^ 2 / z) *
        ((∏' k : ℕ, (1 - a * q ^ k)) * (∏' k : ℕ, (1 - q ^ (k + 1) / a)) *
          (∏' k : ℕ, (1 - q ^ (k + 1)))) := by
  intro z u q q' a a' hz hq hq' ha ha'
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  have hz' := im_neg_inv z hz
  have T1 := key_a z u a hz ha
  have ha'' : a' = cexp (2 * π * I * (u / z - 1)) := by
    rw [ha']
    have : 2 * (π : ℂ) * I * (u / z - 1) = 2 * π * I * (u / z) - 2 * π * I := by ring
    rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I]
    simp
  have T2 := key_a (-1 / z) (u / z - 1) a' hz' ha''
  have hw : u / z - 1 + 1 / 2 - (-1 / z) / 2 = (u + 1 / 2 - z / 2) / z := by
    field_simp
    ring
  rw [hw] at T2
  have FE := jacobiTheta₂_functional_equation (u + 1 / 2 - z / 2) z
  have hc : (-I * z) ^ (1 / 2 : ℂ) ≠ 0 := by
    apply Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num) |>.mpr
    simpa using hz0
  have hw2 : u + (1 - z) / 2 = u + 1 / 2 - z / 2 := by ring
  rw [hw2]
  have e : cexp (-π * I * (u + 1 / 2 - z / 2) ^ 2 / z) =
      (cexp (π * I * (u + 1 / 2 - z / 2) ^ 2 / z))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  rw [e] at FE
  have key : jacobiTheta₂ ((u + 1 / 2 - z / 2) / z) (-1 / z) =
      (-I * z) ^ (1 / 2 : ℂ) * cexp (π * I * (u + 1 / 2 - z / 2) ^ 2 / z) *
        jacobiTheta₂ (u + 1 / 2 - z / 2) z := by
    rw [FE]
    have := Complex.exp_ne_zero (π * I * (u + 1 / 2 - z / 2) ^ 2 / z)
    field_simp
  have A : (∏' k : ℕ, (1 - a' * q' ^ k)) * (∏' k : ℕ, (1 - q' ^ (k + 1) / a')) *
        (∏' k : ℕ, (1 - q' ^ (k + 1))) =
      jacobiTheta₂ ((u + 1 / 2 - z / 2) / z) (-1 / z) := by
    rw [← T2, hq']
    ring
  have B : (∏' k : ℕ, (1 - a * q ^ k)) * (∏' k : ℕ, (1 - q ^ (k + 1) / a)) *
        (∏' k : ℕ, (1 - q ^ (k + 1))) = jacobiTheta₂ (u + 1 / 2 - z / 2) z := by
    rw [← T1, hq]
    ring
  rw [A, B, key]

theorem OMA.solution : type_of% @OMA.S_mo_163302.main := solution_aux
