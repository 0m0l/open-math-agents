import OMAReductions.R_Erdos686_erdos_686_variants_four_R2

/-!
Proof of H1 for Erdos686.erdos_686.variants.four.R2.
-/

private lemma block_choose (n k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, (n + i)) = k.factorial * (n + k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ]
    ring

private lemma one_add_pow_ge {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    1 + (k : ℝ) * x + ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk0 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * x ^ 3 := by
      cases k with
      | zero => simp
      | succ m =>
        have hcast : ((Nat.succ m : ℕ) : ℝ) * (((Nat.succ m : ℕ) : ℝ) - 1) =
            ((m : ℝ) + 1) * (m : ℝ) := by
          push_cast; ring
        rw [hcast]
        positivity
    have hmul : (1 + (k : ℝ) * x + ((k : ℝ) * ((k : ℝ) - 1) / 2) * x ^ 2) * (1 + x) ≤
        (1 + x) ^ (k + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    push_cast
    linarith

private lemma bernoulli_sub {t : ℝ} (ht1 : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  have h := one_add_mul_le_pow (a := -t) (by linarith) k
  simpa [sub_eq_add_neg, mul_neg] using h

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R2.H1 := by
  intro k d hk hd
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hkd : (k : ℝ) ≤ d := by exact_mod_cast hd
  have h4_pow : ((4 : ℝ) ^ (1 / (k : ℝ))) ^ k = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hk_ne, Real.rpow_one]
  set r : ℝ := (4 : ℝ) ^ (1 / (k : ℝ))
  set u : ℝ := r - 1
  have hr_gt_one : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have hu_pos : 0 < u := sub_pos.mpr hr_gt_one
  have hu_lt : u < 2 / (k : ℝ) := by
    have hpow_gt : (4 : ℝ) < (1 + 2 / (k : ℝ)) ^ k := by
      have h1 := one_add_pow_ge (x := 2 / (k : ℝ)) (by positivity) k
      have h2 : 1 + (k : ℝ) * (2 / (k : ℝ)) +
          ((k : ℝ) * ((k : ℝ) - 1) / 2) * (2 / (k : ℝ)) ^ 2 = 5 - 2 / (k : ℝ) := by
        field_simp
        ring
      have h3 : (4 : ℝ) < 5 - 2 / (k : ℝ) := by
        have : 2 / (k : ℝ) ≤ 2 / 5 := by
          gcongr
        linarith
      linarith
    have hr_lt : r < 1 + 2 / (k : ℝ) := by
      by_contra hle
      push Not at hle
      have hpow_le : (1 + 2 / (k : ℝ)) ^ k ≤ r ^ k :=
        pow_le_pow_left₀ (by positivity) hle k
      linarith [h4_pow]
    linarith
  have hu_lt_25 : u < 2 / 5 := by
    have : 2 / (k : ℝ) ≤ 2 / 5 := by gcongr
    linarith
  have hd_pos : (0 : ℝ) < d := by linarith
  set x : ℝ := (d : ℝ) / u - ((k : ℝ) + 1) / 2
  have hc_lower_k : (k : ℝ) ^ 2 / 2 < (d : ℝ) / u := by
    have h1 : (k : ℝ) / (2 / (k : ℝ)) < (d : ℝ) / u := by
      calc (k : ℝ) / (2 / (k : ℝ)) ≤ (d : ℝ) / (2 / (k : ℝ)) := by gcongr
        _ < (d : ℝ) / u := by gcongr
    have h2 : (k : ℝ) / (2 / (k : ℝ)) = (k : ℝ) ^ 2 / 2 := by
      field_simp
    linarith
  have hx_pos : 0 < x := by
    have : ((k : ℝ) + 1) / 2 < (k : ℝ) ^ 2 / 2 := by nlinarith only [hk5]
    dsimp [x]
    linarith
  set n : ℕ := ⌈x⌉₊
  have hn_ge : x ≤ n := Nat.le_ceil x
  have hn_lt : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  set c : ℝ := (n : ℝ) + ((k : ℝ) + 1) / 2
  have hc_ge : (d : ℝ) / u ≤ c := by dsimp [c, x] at *; linarith
  have hc_lt : c < (d : ℝ) / u + 1 := by dsimp [c, x] at *; linarith
  have hc_gt_k2 : (k : ℝ) ^ 2 / 2 < c := lt_of_lt_of_le hc_lower_k hc_ge
  have hc_pos : 0 < c := by positivity
  set R : ℝ := ∏ i ∈ Finset.Icc 1 k, (((n : ℝ) + (d : ℝ) + (i : ℝ)) / ((n : ℝ) + (i : ℝ)))
  have hR_eq : R = ((n + d + k).choose k : ℝ) / ((n + k).choose k : ℝ) := by
    have hA : (0 : ℝ) < k.factorial * ((n + k).choose k : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos (by omega))
    have h1 : (∏ i ∈ Finset.Icc 1 k, ((n : ℝ) + (i : ℝ))) =
        (k.factorial : ℝ) * ((n + k).choose k : ℝ) := by
      exact_mod_cast block_choose n k
    have h2 : (∏ i ∈ Finset.Icc 1 k, ((n : ℝ) + (d : ℝ) + (i : ℝ))) =
        (k.factorial : ℝ) * ((n + d + k).choose k : ℝ) := by
      have := block_choose (n + d) k
      push_cast [add_assoc] at this ⊢
      exact_mod_cast this
    dsimp [R]
    rw [Finset.prod_div_distrib, h1, h2]
    have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    field_simp [hkf]
  have hR_pos : 0 < R := by
    rw [hR_eq]
    have h1 : (0 : ℝ) < (n + d + k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
    have h2 : (0 : ℝ) < (n + k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
    positivity
  have hR_sq : R * R = ∏ i ∈ Finset.Icc 1 k,
      (((c + (d : ℝ)) ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2) /
       (c ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2)) := by
    have hR2 : R = ∏ i ∈ Finset.Icc 1 k,
        (((n : ℝ) + (d : ℝ) + ((k + 1 - i : ℕ) : ℝ)) /
         ((n : ℝ) + ((k + 1 - i : ℕ) : ℝ))) := by
      dsimp [R]
      refine Finset.prod_bij (fun i _ => k + 1 - i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Icc] at hi ⊢
        omega
      · intro i hi j hj hij
        rw [Finset.mem_Icc] at hi hj
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨k + 1 - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_Icc] at hi
        simp [show k + 1 - (k + 1 - i) = i by omega]
    conv_lhs => rhs; rw [hR2]
    dsimp [R]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hik : i ≤ k + 1 := by omega
    rw [Nat.cast_sub hik]
    push_cast
    have hc_def : c = (n : ℝ) + ((k : ℝ) + 1) / 2 := rfl
    have hni_pos : (n : ℝ) + (i : ℝ) ≠ 0 := by positivity
    have hnk_pos : (n : ℝ) + ((k : ℝ) + 1 - (i : ℝ)) ≠ 0 := by
      have : (0 : ℝ) ≤ (k : ℝ) + 1 - (i : ℝ) := by
        have : (i : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hik
        linarith
      positivity
    have hcd_ne : c ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 ≠ 0 := by
      have h1 : c - ((i : ℝ) - ((k : ℝ) + 1) / 2) = (n : ℝ) + ((k : ℝ) + 1 - (i : ℝ)) := by
        rw [hc_def]; ring
      have h2 : c + ((i : ℝ) - ((k : ℝ) + 1) / 2) = (n : ℝ) + (i : ℝ) := by
        rw [hc_def]; ring
      have h3 : c ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 =
          (c + ((i : ℝ) - ((k : ℝ) + 1) / 2)) * (c - ((i : ℝ) - ((k : ℝ) + 1) / 2)) := by ring
      rw [h3, h1, h2]
      exact mul_ne_zero hni_pos hnk_pos
    have hnum_eq : (c + (d : ℝ)) ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 =
        ((n : ℝ) + (d : ℝ) + (i : ℝ)) * ((n : ℝ) + (d : ℝ) + ((k : ℝ) + 1 - (i : ℝ))) := by
      rw [hc_def]; ring
    have hden_eq : c ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 =
        ((n : ℝ) + (i : ℝ)) * ((n : ℝ) + ((k : ℝ) + 1 - (i : ℝ))) := by
      rw [hc_def]; ring
    rw [hnum_eq, hden_eq]
    field_simp [hni_pos, hnk_pos]
  have hdelta_bound : ∀ i ∈ Finset.Icc 1 k,
      ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 ≤ (((k : ℝ) - 1) / 2) ^ 2 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    have hik : (i : ℝ) ≤ k := by exact_mod_cast hi.2
    have h1 : -(((k : ℝ) - 1) / 2) ≤ (i : ℝ) - ((k : ℝ) + 1) / 2 := by linarith
    have h2 : (i : ℝ) - ((k : ℝ) + 1) / 2 ≤ ((k : ℝ) - 1) / 2 := by linarith
    exact sq_le_sq' h1 h2
  have hm_lt_c : (((k : ℝ) - 1) / 2) ^ 2 < c ^ 2 := by
    have hm_nonneg : 0 ≤ ((k : ℝ) - 1) / 2 := by linarith
    have hm_lt : ((k : ℝ) - 1) / 2 < c := by nlinarith only [hk5, hc_gt_k2]
    exact sq_lt_sq' (by linarith) hm_lt
  have hcard : (Finset.Icc 1 k).card = k := by simp
  have hlower : 3 < R := by
    have hR_sq_ge : ((1 + (d : ℝ) / c) ^ 2) ^ k ≤ R * R := by
      rw [hR_sq]
      conv_lhs => rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod ?_ ?_
      · intro i _
        positivity
      · intro i hi
        have hdi : ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 < c ^ 2 :=
          lt_of_le_of_lt (hdelta_bound i hi) hm_lt_c
        have hden : 0 < c ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 := sub_pos.mpr hdi
        have h1 : (1 + (d : ℝ) / c) ^ 2 = (c + (d : ℝ)) ^ 2 / c ^ 2 := by
          field_simp
        rw [h1, div_le_div_iff₀ (by positivity) hden]
        have hsq : c ^ 2 ≤ (c + (d : ℝ)) ^ 2 := by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          nlinarith only [hc_pos, this]
        nlinarith only [hsq, sq_nonneg ((i : ℝ) - ((k : ℝ) + 1) / 2)]
    have hR_ge : (1 + (d : ℝ) / c) ^ k ≤ R := by
      rw [← pow_mul, mul_comm, pow_mul] at hR_sq_ge
      have h1 : 0 ≤ (1 + (d : ℝ) / c) ^ k := by positivity
      have h2 : ((1 + (d : ℝ) / c) ^ k) ^ 2 ≤ R ^ 2 := by
        simpa [sq] using hR_sq_ge
      exact le_of_sq_le_sq h2 hR_pos.le
    have hdc_gt : u / (1 + u / (k : ℝ)) < (d : ℝ) / c := by
      have h1 : (d : ℝ) / ((d : ℝ) / u + 1) < (d : ℝ) / c := by
        gcongr
      have h2 : u / (1 + u / (k : ℝ)) ≤ (d : ℝ) / ((d : ℝ) / u + 1) := by
        have h_eq : (d : ℝ) / ((d : ℝ) / u + 1) = u / (1 + u / (d : ℝ)) := by
          field_simp
        rw [h_eq]
        gcongr
      exact lt_of_le_of_lt h2 h1
    have hbase_gt : r * (1 - u ^ 2 / (k : ℝ)) < 1 + (d : ℝ) / c := by
      have h1 : r * (1 - u ^ 2 / (k : ℝ)) ≤ 1 + u / (1 + u / (k : ℝ)) := by
        have hden : 0 < 1 + u / (k : ℝ) := by positivity
        have hr_den : 0 < r * (1 + u / (k : ℝ)) := by positivity
        have h_eq1 : 1 + u / (1 + u / (k : ℝ)) =
            r * (1 - (u ^ 2 / (k : ℝ)) / (r * (1 + u / (k : ℝ)))) := by
          have : r = 1 + u := by dsimp [u]; ring
          field_simp [hden.ne', hr_gt_one.ne']
          rw [this]
          ring
        have hr_ge_one : 1 ≤ r * (1 + u / (k : ℝ)) := by
          have h1u : 1 ≤ 1 + u / (k : ℝ) := by linarith [show 0 ≤ u / (k : ℝ) by positivity]
          nlinarith only [hr_gt_one, h1u]
        have h_le : (u ^ 2 / (k : ℝ)) / (r * (1 + u / (k : ℝ))) ≤ u ^ 2 / (k : ℝ) :=
          div_le_self (by positivity) hr_ge_one
        nlinarith only [hr_gt_one, h_eq1, h_le]
      linarith
    have hu2_lt : u ^ 2 < 1 / 4 := by nlinarith only [hu_pos, hu_lt_25]
    have hpow_gt : (r * (1 - u ^ 2 / (k : ℝ))) ^ k < (1 + (d : ℝ) / c) ^ k := by
      have hnonneg : 0 ≤ 1 - u ^ 2 / (k : ℝ) := by
        have : u ^ 2 / (k : ℝ) ≤ 1 := by
          rw [div_le_one hk_pos]
          linarith
        linarith
      exact pow_lt_pow_left₀ hbase_gt (by positivity) (by omega)
    have hbern : 1 - u ^ 2 ≤ (1 - u ^ 2 / (k : ℝ)) ^ k := by
      have h1 : u ^ 2 / (k : ℝ) ≤ 1 := by
        rw [div_le_one hk_pos]
        linarith
      have h2 := bernoulli_sub (t := u ^ 2 / (k : ℝ)) h1 k
      have h3 : (k : ℝ) * (u ^ 2 / (k : ℝ)) = u ^ 2 := by field_simp
      linarith
    have h_final : 3 < 4 * (1 - u ^ 2) := by linarith
    have hpow_mul : (r * (1 - u ^ 2 / (k : ℝ))) ^ k = 4 * (1 - u ^ 2 / (k : ℝ)) ^ k := by
      rw [mul_pow, h4_pow]
    linarith [mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℝ) ≤ 4)]
  have hupper : R < 5 := by
    have hR_sq_le : R * R ≤ (((c + (d : ℝ)) ^ 2) / (c ^ 2 - (((k : ℝ) - 1) / 2) ^ 2)) ^ k := by
      rw [hR_sq]
      calc ∏ i ∈ Finset.Icc 1 k,
              (((c + (d : ℝ)) ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2) /
               (c ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2))
          ≤ ∏ _i ∈ Finset.Icc 1 k,
              (((c + (d : ℝ)) ^ 2) / (c ^ 2 - (((k : ℝ) - 1) / 2) ^ 2)) := by
            refine Finset.prod_le_prod ?_ ?_
            · intro i hi
              have hdi : ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 < c ^ 2 :=
                lt_of_le_of_lt (hdelta_bound i hi) hm_lt_c
              have hden : 0 < c ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 := sub_pos.mpr hdi
              have hnum : 0 ≤ (c + (d : ℝ)) ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 := by
                have : ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 ≤ (c + (d : ℝ)) ^ 2 := by
                  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                  nlinarith only [hdi, hc_pos, this]
                linarith
              exact div_nonneg hnum hden.le
            · intro i hi
              have hdi : ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 ≤ (((k : ℝ) - 1) / 2) ^ 2 :=
                hdelta_bound i hi
              have hden1 : 0 < c ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 :=
                sub_pos.mpr (lt_of_le_of_lt hdi hm_lt_c)
              have hden2 : 0 < c ^ 2 - (((k : ℝ) - 1) / 2) ^ 2 := sub_pos.mpr hm_lt_c
              rw [div_le_div_iff₀ hden1 hden2]
              have h1 : (c + (d : ℝ)) ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 ≤ (c + (d : ℝ)) ^ 2 := by
                linarith [sq_nonneg ((i : ℝ) - ((k : ℝ) + 1) / 2)]
              have h2 : c ^ 2 - (((k : ℝ) - 1) / 2) ^ 2 ≤ c ^ 2 - ((i : ℝ) - ((k : ℝ) + 1) / 2) ^ 2 := by
                linarith
              exact mul_le_mul h1 h2 hden2.le (sq_nonneg _)
        _ = (((c + (d : ℝ)) ^ 2) / (c ^ 2 - (((k : ℝ) - 1) / 2) ^ 2)) ^ k := by
            rw [Finset.prod_const, hcard]
    have hdc_le : (d : ℝ) / c ≤ u := by
      rw [div_le_iff₀ hc_pos]
      rw [div_le_iff₀ hu_pos] at hc_ge
      linarith
    have hcd_pow : ((1 + (d : ℝ) / c) ^ 2) ^ k ≤ 16 := by
      have h1 : 1 + (d : ℝ) / c ≤ r := by dsimp [u] at *; linarith
      have h2 : (1 + (d : ℝ) / c) ^ k ≤ r ^ k := pow_le_pow_left₀ (by positivity) h1 k
      rw [← pow_mul, mul_comm, pow_mul]
      have h3 : (1 + (d : ℝ) / c) ^ k ≤ 4 := by linarith [h2, h4_pow]
      nlinarith only [h3, show (0 : ℝ) ≤ (1 + (d : ℝ) / c) ^ k by positivity]
    set m : ℝ := ((k : ℝ) - 1) / 2
    have hratio_eq : ((c + (d : ℝ)) ^ 2) / (c ^ 2 - m ^ 2) =
        (1 + (d : ℝ) / c) ^ 2 * (1 / (1 - m ^ 2 / c ^ 2)) := by
      have hm_ne : c ^ 2 - m ^ 2 ≠ 0 := (sub_pos.mpr hm_lt_c).ne'
      have hc2_ne : c ^ 2 ≠ 0 := (sq_pos_of_pos hc_pos).ne'
      have h1m_pos : 0 < 1 - m ^ 2 / c ^ 2 :=
        sub_pos.mpr ((div_lt_one (sq_pos_of_pos hc_pos)).mpr hm_lt_c)
      have h1m_ne : 1 - m ^ 2 / c ^ 2 ≠ 0 := h1m_pos.ne'
      field_simp [hm_ne, hc2_ne, h1m_ne]
    have hmc_lt : m ^ 2 / c ^ 2 < 1 / (k : ℝ) ^ 2 := by
      have hm_lt_k2 : m < (k : ℝ) / 2 := by dsimp [m]; linarith
      have hm2_lt : m ^ 2 < ((k : ℝ) / 2) ^ 2 := by
        have : 0 ≤ m := by dsimp [m]; linarith
        exact sq_lt_sq' (by linarith) hm_lt_k2
      have hc2_gt : ((k : ℝ) ^ 2 / 2) ^ 2 < c ^ 2 :=
        sq_lt_sq' (by nlinarith only [hk_pos, hc_gt_k2]) hc_gt_k2
      have h1 : m ^ 2 / c ^ 2 < ((k : ℝ) / 2) ^ 2 / ((k : ℝ) ^ 2 / 2) ^ 2 := by
        calc m ^ 2 / c ^ 2 < ((k : ℝ) / 2) ^ 2 / c ^ 2 := by gcongr
          _ ≤ ((k : ℝ) / 2) ^ 2 / ((k : ℝ) ^ 2 / 2) ^ 2 := by gcongr
      have h2 : ((k : ℝ) / 2) ^ 2 / ((k : ℝ) ^ 2 / 2) ^ 2 = 1 / (k : ℝ) ^ 2 := by
        field_simp
      linarith
    have h1m_pow_gt : (4 : ℝ) / 5 ≤ (1 - m ^ 2 / c ^ 2) ^ k := by
      have h1 : 1 - 1 / (k : ℝ) ^ 2 < 1 - m ^ 2 / c ^ 2 := by linarith
      have hnn : 0 ≤ 1 - 1 / (k : ℝ) ^ 2 := by
        have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk5]
        have : 1 / (k : ℝ) ^ 2 ≤ 1 := by rwa [div_le_one (sq_pos_of_pos hk_pos)]
        linarith
      have h2 : (1 - 1 / (k : ℝ) ^ 2) ^ k < (1 - m ^ 2 / c ^ 2) ^ k :=
        pow_lt_pow_left₀ h1 hnn (by omega)
      have h1k2 : 1 / (k : ℝ) ^ 2 ≤ 1 := by linarith
      have hbern := bernoulli_sub (t := 1 / (k : ℝ) ^ 2) h1k2 k
      have h3 : (k : ℝ) * (1 / (k : ℝ) ^ 2) = 1 / (k : ℝ) := by field_simp
      have h4 : 1 / (k : ℝ) ≤ 1 / 5 := by gcongr
      linarith
    have hinv_pow_lt : (1 / (1 - m ^ 2 / c ^ 2)) ^ k < 25 / 16 := by
      rw [one_div, inv_pow]
      have hpos : 0 < (1 - m ^ 2 / c ^ 2) ^ k := by linarith
      rw [inv_lt_comm₀ hpos (by norm_num)]
      linarith
    have hprod_lt : (((c + (d : ℝ)) ^ 2) / (c ^ 2 - m ^ 2)) ^ k < 25 := by
      rw [hratio_eq, mul_pow]
      have h_nonneg1 : 0 ≤ ((1 + (d : ℝ) / c) ^ 2) ^ k := by positivity
      have h1m_pos : 0 < 1 - m ^ 2 / c ^ 2 :=
        sub_pos.mpr ((div_lt_one (sq_pos_of_pos hc_pos)).mpr hm_lt_c)
      have h_nonneg2 : 0 ≤ (1 / (1 - m ^ 2 / c ^ 2)) ^ k := by positivity
      have h1 : ((1 + (d : ℝ) / c) ^ 2) ^ k * (1 / (1 - m ^ 2 / c ^ 2)) ^ k < 16 * (25 / 16) := by
        by_cases h0 : ((1 + (d : ℝ) / c) ^ 2) ^ k = 0
        · rw [h0, zero_mul]; norm_num
        · have hpos1 : 0 < ((1 + (d : ℝ) / c) ^ 2) ^ k := lt_of_le_of_ne h_nonneg1 (Ne.symm h0)
          calc ((1 + (d : ℝ) / c) ^ 2) ^ k * (1 / (1 - m ^ 2 / c ^ 2)) ^ k
              < ((1 + (d : ℝ) / c) ^ 2) ^ k * (25 / 16) := mul_lt_mul_of_pos_left hinv_pow_lt hpos1
            _ ≤ 16 * (25 / 16) := mul_le_mul_of_nonneg_right hcd_pow (by norm_num)
      linarith
    have hR2_lt : R ^ 2 < 25 := by
      rw [sq]
      exact lt_of_le_of_lt hR_sq_le hprod_lt
    nlinarith only [hR_pos, hR2_lt]
  have hA_pos : (0 : ℝ) < (n + k).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  rw [hR_eq] at hlower hupper
  constructor
  · have : 3 * ((n + k).choose k : ℝ) < ((n + d + k).choose k : ℝ) := by
      rwa [lt_div_iff₀ hA_pos] at hlower
    exact_mod_cast this
  · have : ((n + d + k).choose k : ℝ) < 5 * ((n + k).choose k : ℝ) := by
      rwa [div_lt_iff₀ hA_pos] at hupper
    exact_mod_cast this
