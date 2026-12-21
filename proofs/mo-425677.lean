import OMAStatements.S_mo_425677

open OMA.S_mo_425677

private lemma qPoch_zero {K : Type*} [CommRing K] (x q : K) : qPoch x q 0 = 1 := by
  simp [qPoch]

private lemma qPoch_succ {K : Type*} [CommRing K] (x q : K) (n : ℕ) :
    qPoch x q (n + 1) = qPoch x q n * (1 - x * q ^ n) := by
  simp [qPoch, Finset.prod_range_succ]

private lemma qPoch_add {K : Type*} [CommRing K] (x q : K) (m k : ℕ) :
    qPoch x q (m + k) = qPoch x q m * qPoch (x * q ^ m) q k := by
  induction k with
  | zero => simp [qPoch_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, qPoch_succ, ih, qPoch_succ, mul_assoc]
    congr 1
    ring

private lemma qPoch_q_ne_zero {K : Type*} [Field K] {q : K}
    (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0) (n : ℕ) : qPoch q q n ≠ 0 := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [qPoch_succ]
    refine mul_ne_zero ih ?_
    have h := hq n
    simpa [pow_succ'] using h

private lemma qPoch_aq_ne_zero {K : Type*} [Field K] {a q : K}
    (haq : ∀ k : ℕ, 1 - a * q ^ (k + 1) ≠ 0) (n : ℕ) : qPoch (a * q) q n ≠ 0 := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [qPoch_succ]
    refine mul_ne_zero ih ?_
    have h := haq n
    have heq : 1 - a * q * q ^ n = 1 - a * q ^ (n + 1) := by ring
    rw [heq]
    exact h

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma qBinom_theorem {K : Type*} [Field K] {q : K}
    (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0) (x : K) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : K) ^ (m - k) * q ^ ((m - k).choose 2) * x ^ k /
        (qPoch q q (m - k) * qPoch q q k) =
      (∏ i ∈ Finset.range m, (x - q ^ i)) / qPoch q q m := by
  induction m with
  | zero => simp [qPoch_zero]
  | succ m ih =>
    have hqm1 : 1 - q ^ (m + 1) ≠ 0 := hq m
    have hpm : qPoch q q m ≠ 0 := qPoch_q_ne_zero hq m
    have hpm1 : qPoch q q (m + 1) = qPoch q q m * (1 - q ^ (m + 1)) := by
      rw [qPoch_succ]; ring
    rw [Finset.prod_range_succ, hpm1, ← div_mul_div_comm, ← ih]
    rw [Finset.sum_mul]
    have hsplit :
        ∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ (m - k) * q ^ ((m - k).choose 2) * x ^ k /
            (qPoch q q (m - k) * qPoch q q k) * ((x - q ^ m) / (1 - q ^ (m + 1))) =
        (∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ (m - k) * q ^ ((m - k).choose 2) * x ^ (k + 1) /
            (qPoch q q (m - k) * qPoch q q k * (1 - q ^ (m + 1)))) +
        (∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ (m + 1 - k) * q ^ ((m + 1 - k).choose 2) * q ^ k * x ^ k /
            (qPoch q q (m - k) * qPoch q q k * (1 - q ^ (m + 1)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [hsub, pow_succ, choose_two_succ, pow_add]
      have hpow : q ^ (m - k) * q ^ k = q ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hkm]
      have h1 : qPoch q q (m - k) ≠ 0 := qPoch_q_ne_zero hq (m - k)
      have h2 : qPoch q q k ≠ 0 := qPoch_q_ne_zero hq k
      rw [← hpow]
      field_simp [h1, h2, hqm1]
      ring
    rw [hsplit]
    have hsum1 :
        ∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ (m - k) * q ^ ((m - k).choose 2) * x ^ (k + 1) /
            (qPoch q q (m - k) * qPoch q q k * (1 - q ^ (m + 1))) =
        ∑ k ∈ Finset.range (m + 2),
          (-1 : K) ^ (m + 1 - k) * q ^ ((m + 1 - k).choose 2) * x ^ k * (1 - q ^ k) /
            (qPoch q q (m + 1 - k) * qPoch q q k * (1 - q ^ (m + 1))) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [pow_zero, sub_self, mul_zero, zero_div, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h1 : qPoch q q (m - k) ≠ 0 := qPoch_q_ne_zero hq (m - k)
      have h2 : qPoch q q k ≠ 0 := qPoch_q_ne_zero hq k
      have h3 : 1 - q ^ (k + 1) ≠ 0 := hq k
      have hpk : qPoch q q (k + 1) = qPoch q q k * (1 - q ^ (k + 1)) := by
        rw [qPoch_succ]; ring
      simp only [Nat.succ_sub_succ_eq_sub, hpk]
      field_simp [h1, h2, h3, hqm1]
    have hsum2 :
        ∑ k ∈ Finset.range (m + 1),
          (-1 : K) ^ (m + 1 - k) * q ^ ((m + 1 - k).choose 2) * q ^ k * x ^ k /
            (qPoch q q (m - k) * qPoch q q k * (1 - q ^ (m + 1))) =
        ∑ k ∈ Finset.range (m + 2),
          (-1 : K) ^ (m + 1 - k) * q ^ ((m + 1 - k).choose 2) * x ^ k *
            (q ^ k * (1 - q ^ (m + 1 - k))) /
            (qPoch q q (m + 1 - k) * qPoch q q k * (1 - q ^ (m + 1))) := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_div, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      have h1 : qPoch q q (m - k) ≠ 0 := qPoch_q_ne_zero hq (m - k)
      have h2 : qPoch q q k ≠ 0 := qPoch_q_ne_zero hq k
      have h3 : 1 - q ^ (m - k + 1) ≠ 0 := hq (m - k)
      rw [hsub]
      have hpmk : qPoch q q (m - k + 1) = qPoch q q (m - k) * (1 - q ^ (m - k + 1)) := by
        rw [qPoch_succ]; ring
      rw [hpmk]
      field_simp [h1, h2, h3, hqm1]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : qPoch q q (m + 1 - k) ≠ 0 := qPoch_q_ne_zero hq (m + 1 - k)
    have h2 : qPoch q q k ≠ 0 := qPoch_q_ne_zero hq k
    have hpow : q ^ k * q ^ (m + 1 - k) = q ^ (m + 1) := by
      rw [← pow_add, Nat.add_sub_cancel' hkm]
    have hqm1' : 1 - q ^ k * q ^ (m + 1 - k) ≠ 0 := by rwa [hpow]
    rw [← hpow]
    field_simp [h1, h2, hqm1']
    ring

private lemma qBinom_vanish_pow {K : Type*} [Field K] {q : K}
    (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0) {m d : ℕ} (hd : d < m) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : K) ^ (m - k) * q ^ ((m - k).choose 2) * (q ^ k) ^ d /
        (qPoch q q (m - k) * qPoch q q k) = 0 := by
  have h1 : ∀ k : ℕ, (q ^ k) ^ d = (q ^ d) ^ k := fun k => by
    rw [← pow_mul, ← pow_mul, mul_comm]
  simp_rw [h1]
  rw [qBinom_theorem hq (q ^ d) m]
  have hprod : ∏ i ∈ Finset.range m, (q ^ d - q ^ i) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hd) ?_
    simp
  rw [hprod, zero_div]

private lemma qBinom_vanish_poly {K : Type*} [Field K] {q : K}
    (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0) {m : ℕ} (P : Polynomial K)
    (hdeg : ∀ d : ℕ, m ≤ d → P.coeff d = 0) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : K) ^ (m - k) * q ^ ((m - k).choose 2) * P.eval (q ^ k) /
        (qPoch q q (m - k) * qPoch q q k) = 0 := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have heval : ∀ x : K, P.eval x = ∑ d ∈ Finset.range m, P.coeff d * x ^ d := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (n := m)]
    by_contra hlt
    exact Polynomial.leadingCoeff_ne_zero.mpr hP (hdeg P.natDegree (Nat.le_of_not_lt hlt))
  simp_rw [heval, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdm : d < m := Finset.mem_range.mp hd
  have hfac :
      ∑ k ∈ Finset.range (m + 1),
        (-1 : K) ^ (m - k) * q ^ ((m - k).choose 2) * (P.coeff d * (q ^ k) ^ d) /
          (qPoch q q (m - k) * qPoch q q k) =
      P.coeff d * ∑ k ∈ Finset.range (m + 1),
        (-1 : K) ^ (m - k) * q ^ ((m - k).choose 2) * (q ^ k) ^ d /
          (qPoch q q (m - k) * qPoch q q k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hfac, qBinom_vanish_pow hq hdm, mul_zero]

private lemma bailey_forward {K : Type*} [Field K] (a q : K) (α β : ℕ → K)
    (hq : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0)
    (haq : ∀ k : ℕ, 1 - a * q ^ (k + 1) ≠ 0)
    (hβ : ∀ n : ℕ, β n = ∑ r ∈ Finset.range (n + 1),
      α r / (qPoch q q (n - r) * qPoch (a * q) q (n + r))) :
    α 0 = β 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        α n = (1 - a * q ^ (2 * n)) *
          ∑ j ∈ Finset.range (n + 1),
            qPoch (a * q) q (n + j - 1) * (-1 : K) ^ (n - j) *
              q ^ ((n - j).choose 2) * β j / qPoch q q (n - j) := by
  refine ⟨?_, fun n hn => ?_⟩
  · simp [hβ 0, qPoch_zero]
  · simp_rw [hβ]
    have hdist : ∀ j : ℕ,
        qPoch (a * q) q (n + j - 1) * (-1 : K) ^ (n - j) * q ^ ((n - j).choose 2) *
          (∑ r ∈ Finset.range (j + 1),
            α r / (qPoch q q (j - r) * qPoch (a * q) q (j + r))) / qPoch q q (n - j) =
        ∑ r ∈ Finset.range (j + 1),
          qPoch (a * q) q (n + j - 1) * (-1 : K) ^ (n - j) * q ^ ((n - j).choose 2) *
            (α r / (qPoch q q (j - r) * qPoch (a * q) q (j + r))) / qPoch q q (n - j) := by
      intro j
      rw [Finset.mul_sum, Finset.sum_div]
    simp_rw [hdist]
    -- Swap sums over j ≤ n and r ≤ j
    have hswap :
        ∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (j + 1),
          qPoch (a * q) q (n + j - 1) * (-1 : K) ^ (n - j) * q ^ ((n - j).choose 2) *
            (α r / (qPoch q q (j - r) * qPoch (a * q) q (j + r))) / qPoch q q (n - j) =
        ∑ r ∈ Finset.range (n + 1), α r *
          ∑ k ∈ Finset.range (n - r + 1),
            qPoch (a * q) q (n + (r + k) - 1) * (-1 : K) ^ (n - r - k) *
              q ^ ((n - r - k).choose 2) /
              (qPoch q q (n - r - k) * qPoch q q k * qPoch (a * q) q (2 * r + k)) := by
      have h1 :
          ∑ j ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (j + 1),
            qPoch (a * q) q (n + j - 1) * (-1 : K) ^ (n - j) * q ^ ((n - j).choose 2) *
              (α r / (qPoch q q (j - r) * qPoch (a * q) q (j + r))) / qPoch q q (n - j) =
          ∑ r ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ico r (n + 1),
            qPoch (a * q) q (n + j - 1) * (-1 : K) ^ (n - j) * q ^ ((n - j).choose 2) *
              (α r / (qPoch q q (j - r) * qPoch (a * q) q (j + r))) / qPoch q q (n - j) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx ⊢
          omega
        · intro x₁ _ x₂ _ h
          cases x₁; cases x₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Sigma.ext h.2 (heq_of_eq h.1)
        · intro y hy
          refine ⟨⟨y.2, y.1⟩, ?_, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hy ⊢
          omega
        · intro x _
          rfl
      rw [h1]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - r) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_Ico] at hj₁ hj₂
        omega
      · intro k hk
        refine ⟨r + k, ?_, by omega⟩
        simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢
        omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        have hsub1 : n - j = n - r - (j - r) := by omega
        have hadd1 : r + (j - r) = j := by omega
        have hadd2 : 2 * r + (j - r) = j + r := by omega
        rw [hadd1, hadd2, hsub1]
        ring
    rw [hswap, Finset.sum_range_succ]
    -- Show all terms with r < n vanish
    have hzero :
        ∑ r ∈ Finset.range n, α r *
          ∑ k ∈ Finset.range (n - r + 1),
            qPoch (a * q) q (n + (r + k) - 1) * (-1 : K) ^ (n - r - k) *
              q ^ ((n - r - k).choose 2) /
              (qPoch q q (n - r - k) * qPoch q q k * qPoch (a * q) q (2 * r + k)) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrn : r < n := Finset.mem_range.mp hr
      set m := n - r with hm_def
      have hm1 : 1 ≤ m := by omega
      let P : Polynomial K :=
        ∏ i ∈ Finset.range (m - 1),
          (Polynomial.C 1 - Polynomial.C (a * q ^ (2 * r + i + 1)) * Polynomial.X)
      have hdeg : ∀ d : ℕ, m ≤ d → P.coeff d = 0 := by
        intro d hd
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have h1 : P.natDegree ≤ ∑ i ∈ Finset.range (m - 1),
            (Polynomial.C 1 - Polynomial.C (a * q ^ (2 * r + i + 1)) * Polynomial.X).natDegree :=
          Polynomial.natDegree_prod_le _ _
        have h2 : ∀ i ∈ Finset.range (m - 1),
            (Polynomial.C 1 - Polynomial.C (a * q ^ (2 * r + i + 1)) * Polynomial.X).natDegree ≤ 1 := by
          intro i _
          exact le_trans (Polynomial.natDegree_sub_le _ _)
            (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
        have h3 : ∑ i ∈ Finset.range (m - 1),
            (Polynomial.C 1 - Polynomial.C (a * q ^ (2 * r + i + 1)) * Polynomial.X).natDegree ≤
            ∑ _i ∈ Finset.range (m - 1), 1 := Finset.sum_le_sum h2
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h3
        omega
      have hinner :
          ∑ k ∈ Finset.range (m + 1),
            qPoch (a * q) q (n + (r + k) - 1) * (-1 : K) ^ (m - k) *
              q ^ ((m - k).choose 2) /
              (qPoch q q (m - k) * qPoch q q k * qPoch (a * q) q (2 * r + k)) = 0 := by
        have hterm : ∀ k ∈ Finset.range (m + 1),
            qPoch (a * q) q (n + (r + k) - 1) * (-1 : K) ^ (m - k) *
              q ^ ((m - k).choose 2) /
              (qPoch q q (m - k) * qPoch q q k * qPoch (a * q) q (2 * r + k)) =
            (-1 : K) ^ (m - k) * q ^ ((m - k).choose 2) * P.eval (q ^ k) /
              (qPoch q q (m - k) * qPoch q q k) := by
          intro k _
          have hidx : n + (r + k) - 1 = (2 * r + k) + (m - 1) := by omega
          rw [hidx, qPoch_add]
          have hP : P.eval (q ^ k) = qPoch (a * q * q ^ (2 * r + k)) q (m - 1) := by
            simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C,
              Polynomial.eval_mul, Polynomial.eval_X, qPoch]
            refine Finset.prod_congr rfl fun i _ => ?_
            ring
          rw [hP]
          have haq_ne : qPoch (a * q) q (2 * r + k) ≠ 0 := qPoch_aq_ne_zero haq (2 * r + k)
          have hq1 : qPoch q q (m - k) ≠ 0 := qPoch_q_ne_zero hq (m - k)
          have hq2 : qPoch q q k ≠ 0 := qPoch_q_ne_zero hq k
          field_simp [haq_ne, hq1, hq2]
        rw [Finset.sum_congr rfl hterm]
        exact qBinom_vanish_poly hq P hdeg
      rw [hinner, mul_zero]
    rw [hzero, zero_add]
    -- Evaluate the r = n term
    simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_succ, qPoch_zero, mul_one, one_mul, add_zero]
    have h2n : 2 * n = (n + n - 1) + 1 := by omega
    have hpoch : qPoch (a * q) q (2 * n) = qPoch (a * q) q (n + n - 1) * (1 - a * q ^ (2 * n)) := by
      conv_lhs => rw [h2n, qPoch_succ]
      congr 1
      have hpow : q * q ^ (n + n - 1) = q ^ (2 * n) := by
        rw [← pow_succ', ← h2n]
      linear_combination -a * hpow
    rw [hpoch]
    have h1 : qPoch (a * q) q (n + n - 1) ≠ 0 := qPoch_aq_ne_zero haq (n + n - 1)
    have h2 : 1 - a * q ^ (2 * n) ≠ 0 := by
      have h := haq (2 * n - 1)
      have hsub : 2 * n - 1 + 1 = 2 * n := by omega
      rwa [hsub] at h
    field_simp [h1, h2]

theorem OMA.solution : type_of% @OMA.S_mo_425677.main := by
  intro K _ a q α β hq haq
  refine ⟨bailey_forward a q α β hq haq, ?_⟩
  rintro ⟨h0, hα⟩
  let β' : ℕ → K := fun n =>
    ∑ r ∈ Finset.range (n + 1),
      α r / (qPoch q q (n - r) * qPoch (a * q) q (n + r))
  have hfwd := bailey_forward a q α β' hq haq (fun _ => rfl)
  have heq : ∀ n : ℕ, β n = β' n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · exact h0.symm.trans hfwd.1
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have heq_α := (hα n hn1).symm.trans (hfwd.2 n hn1)
        have h1 : 1 - a * q ^ (2 * n) ≠ 0 := by
          have h := haq (2 * n - 1)
          have hsub : 2 * n - 1 + 1 = 2 * n := by omega
          rwa [hsub] at h
        have hsum_eq := mul_left_cancel₀ h1 heq_α
        rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsum_eq
        have hlt_eq :
            ∑ j ∈ Finset.range n,
              qPoch (a * q) q (n + j - 1) * (-1 : K) ^ (n - j) *
                q ^ ((n - j).choose 2) * β j / qPoch q q (n - j) =
            ∑ j ∈ Finset.range n,
              qPoch (a * q) q (n + j - 1) * (-1 : K) ^ (n - j) *
                q ^ ((n - j).choose 2) * β' j / qPoch q q (n - j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [ih j (Finset.mem_range.mp hj)]
        rw [hlt_eq] at hsum_eq
        have hlast := add_left_cancel hsum_eq
        simp only [Nat.sub_self, pow_zero, Nat.choose_zero_succ, qPoch_zero, mul_one,
          div_one] at hlast
        have h2 : qPoch (a * q) q (n + n - 1) ≠ 0 := qPoch_aq_ne_zero haq (n + n - 1)
        exact mul_left_cancel₀ h2 hlast
  exact heq
