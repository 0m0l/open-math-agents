import OMAStatements.S_mo_223060

namespace OMA.S_mo_223060.Proof

open Filter Topology Set MeasureTheory ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius
open OMA.S_mo_223060

private noncomputable def g (x : ℝ) : ℝ := 1 - x * (1 - Real.log x)

private lemma g_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 ≤ g x ∧ g x ≤ 1 := by
  constructor
  · unfold g
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx0)
    rw [one_div, Real.log_inv, ← one_div] at hlog
    have h1 : 1 - Real.log x ≤ 1 / x := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hx0.le
    rw [mul_one_div_cancel hx0.ne'] at h2
    linarith
  · unfold g
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
    have h1 : 0 ≤ x * (1 - Real.log x) := mul_nonneg hx0.le (by linarith)
    linarith

private lemma abs_moebius_le_one (k : ℕ) : |(μ k : ℝ)| ≤ 1 := by
  have h : |μ k| ≤ 1 := by
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases hsf : Squarefree k
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
        simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
        simp
  exact_mod_cast h

private lemma summable_inv_sq : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
  hasSum_zeta_two.summable

private lemma summable_moebius_div_sq : Summable (fun k : ℕ => (μ k : ℝ) / (k : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded summable_inv_sq fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
  exact div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _)

private lemma tsum_moebius_div_sq :
    (∑' k : ℕ, (μ k : ℝ) / (k : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  have ha : Summable (fun k : ℕ => ‖(μ k : ℝ) / (k : ℝ) ^ 2‖) :=
    summable_moebius_div_sq.norm
  have hb : Summable (fun m : ℕ => ‖(1 : ℝ) / (m : ℝ) ^ 2‖) :=
    summable_inv_sq.norm
  have hprod : (∑' k : ℕ, (μ k : ℝ) / (k : ℝ) ^ 2) * (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2) =
      ∑' p : ℕ × ℕ, ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) :=
    tsum_mul_tsum_of_summable_norm ha hb
  have hsumm_prod : Summable (fun p : ℕ × ℕ => ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) :=
    (Summable.mul_of_nonneg ha hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded fun p => by
      rw [norm_mul]
  let efib := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 * p.2)
  have hsumm_sigma : Summable (fun q : Σ n : ℕ, {p : ℕ × ℕ // p.1 * p.2 = n} =>
      ((μ (efib q).1 : ℝ) / ((efib q).1 : ℝ) ^ 2) * ((1 : ℝ) / ((efib q).2 : ℝ) ^ 2)) :=
    hsumm_prod.comp_injective efib.injective
  have hfib : (∑' p : ℕ × ℕ, ((μ p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) =
      ∑' n : ℕ, ∑' p : {p : ℕ × ℕ // p.1 * p.2 = n},
        ((μ p.1.1 : ℝ) / (p.1.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.1.2 : ℝ) ^ 2) := by
    rw [← efib.tsum_eq]
    exact hsumm_sigma.tsum_sigma' fun n => hsumm_sigma.comp_injective sigma_mk_injective
  have hfiber_val : ∀ n : ℕ,
      (∑' p : {p : ℕ × ℕ // p.1 * p.2 = n},
        ((μ p.1.1 : ℝ) / (p.1.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.1.2 : ℝ) ^ 2)) =
      if n = 1 then 1 else 0 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.zero_ne_one, ↓reduceIte]
      have h0 : ∀ p : {p : ℕ × ℕ // p.1 * p.2 = 0},
          ((μ p.1.1 : ℝ) / (p.1.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.1.2 : ℝ) ^ 2) = 0 := by
        rintro ⟨⟨a, b⟩, hab⟩
        rcases mul_eq_zero.mp hab with h1 | h2
        · dsimp at h1; simp [h1]
        · dsimp at h2; simp [h2]
      simp_rw [h0]
      exact tsum_zero
    · let e : {d : ℕ // d ∈ n.divisors} ≃ {p : ℕ × ℕ // p.1 * p.2 = n} :=
        { toFun := fun d => ⟨(d.1, n / d.1), Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2)⟩
          invFun := fun p => ⟨p.1.1, Nat.mem_divisors.mpr ⟨⟨p.1.2, p.2.symm⟩, hn0⟩⟩
          left_inv := fun d => by ext; rfl
          right_inv := by
            rintro ⟨⟨a, b⟩, hab⟩
            ext
            · rfl
            · dsimp
              have ha0 : a ≠ 0 := fun h0 => hn0 (by rw [← hab, h0, zero_mul])
              rw [← hab, Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero ha0)] }
      rw [← e.tsum_eq, tsum_fintype, Finset.univ_eq_attach]
      have hterm : ∀ d : {d : ℕ // d ∈ n.divisors},
          ((μ (e d).1.1 : ℝ) / ((e d).1.1 : ℝ) ^ 2) * ((1 : ℝ) / ((e d).1.2 : ℝ) ^ 2) =
            (μ d.1 : ℝ) / (n : ℝ) ^ 2 := by
        intro d
        have hmul : (d.1 : ℝ) * ((n / d.1 : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors d.2)
        dsimp [e]
        rw [mul_one_div, div_div, ← mul_pow, hmul]
      simp_rw [hterm]
      rw [Finset.sum_attach n.divisors (fun d => (μ d : ℝ) / (n : ℝ) ^ 2), ← Finset.sum_div]
      have hmob : (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then 1 else 0 := by
        have h1 : ((μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n : ℤ) = (1 : ArithmeticFunction ℤ) n := by
          rw [ArithmeticFunction.moebius_mul_coe_zeta]
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
        have h2 : ∑ x ∈ Nat.divisorsAntidiagonal n, μ x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
            ∑ d ∈ n.divisors, μ d := by
          rw [Nat.sum_divisorsAntidiagonal (fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hne : n / d ≠ 0 := by
            intro h0
            have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
            rw [h0, mul_zero] at hmul
            exact hn0 hmul.symm
          simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hne]
        rw [h2] at h1
        have h3 := congrArg (Int.cast (R := ℝ)) h1
        push_cast at h3
        split_ifs at h3 ⊢ <;> simpa using h3
      rw [hmob]
      split_ifs with h1
      · subst h1; norm_num
      · simp
  rw [hfib] at hprod
  simp_rw [hfiber_val] at hprod
  rw [tsum_ite_eq, hasSum_zeta_two.tsum_eq] at hprod
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hpi] at hprod ⊢
  linarith

private lemma tail_inv_sq_le (K : ℕ) (hK : 1 ≤ K) :
    (∑' k : ℕ, if K < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) ≤ 1 / (K : ℝ) := by
  have hs : Summable (fun k : ℕ => if K < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) :=
    summable_inv_sq.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_rfl; positivity])
  refine le_of_tendsto (hs.hasSum.tendsto_sum_nat) ?_
  filter_upwards [Filter.eventually_ge_atTop (K + 1)] with N hN
  have hsum_eq : ∑ k ∈ Finset.range N, (if K < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) =
      ∑ k ∈ Finset.Ico (K + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 := by
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hsum_eq]
  have hle_tel : ∑ k ∈ Finset.Ico (K + 1) N, (1 : ℝ) / (k : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Ico (K + 1) N, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hk1 : 1 ≤ k := by omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkm1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [hcast, div_sub_div _ _ (by linarith) hkpos.ne']
    rw [one_mul, mul_one, show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  have htel : ∑ k ∈ Finset.Ico (K + 1) N, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) =
      (1 : ℝ) / (K : ℝ) - (1 : ℝ) / ((N - 1 : ℕ) : ℝ) := by
    clear hsum_eq hle_tel
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htel] at hle_tel
  have hnonneg : (0 : ℝ) ≤ 1 / ((N - 1 : ℕ) : ℝ) := by positivity
  linarith

private lemma moebius_partial_sum_err (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    |(∑ k ∈ Finset.Icc 1 (n / d), (μ k : ℝ) / (k : ℝ) ^ 2) - 6 / Real.pi ^ 2| ≤
      2 * (d : ℝ) / (n : ℝ) := by
  rw [← tsum_moebius_div_sq]
  have hsplit : (∑' k : ℕ, (μ k : ℝ) / (k : ℝ) ^ 2) =
      (∑ k ∈ Finset.range (n / d + 1), (μ k : ℝ) / (k : ℝ) ^ 2) +
      ∑' k : ℕ, if n / d < k then (μ k : ℝ) / (k : ℝ) ^ 2 else 0 := by
    rw [← summable_moebius_div_sq.sum_add_tsum_compl (s := Finset.range (n / d + 1))]
    congr 1
    rw [tsum_subtype ((Finset.range (n / d + 1) : Set ℕ)ᶜ) (fun k : ℕ => (μ k : ℝ) / (k : ℝ) ^ 2)]
    congr 1
    ext k
    simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt]
    split_ifs with h1 h2 <;> first | rfl | omega
  have hrange_eq : ∑ k ∈ Finset.range (n / d + 1), (μ k : ℝ) / (k : ℝ) ^ 2 =
      ∑ k ∈ Finset.Icc 1 (n / d), (μ k : ℝ) / (k : ℝ) ^ 2 := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
    have h0 : (μ 0 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
    rw [h0, zero_add]
    rfl
  rw [hsplit, hrange_eq, sub_add_cancel_left, abs_neg]
  have hs_tail : Summable (fun k : ℕ => if n / d < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) :=
    summable_inv_sq.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_rfl; positivity])
  have hle_tail : |∑' k : ℕ, if n / d < k then (μ k : ℝ) / (k : ℝ) ^ 2 else 0| ≤
      ∑' k : ℕ, if n / d < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0 := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum ?_ ?_ hs_tail)
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs_tail
      split_ifs
      · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
        exact div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _)
      · simp
    · intro k
      split_ifs
      · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
        exact div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _)
      · simp
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs_tail
      split_ifs
      · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
        exact div_le_div_of_nonneg_right (abs_moebius_le_one k) (sq_nonneg _)
      · simp
  refine hle_tail.trans ?_
  by_cases hK : n / d = 0
  · have hdn : n < d := Nat.div_eq_zero_iff.mp hK |>.resolve_left (by omega)
    have hle1 : (∑' k : ℕ, if 0 < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) ≤ 2 := by
      have heq : (∑' k : ℕ, if 0 < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) =
          ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2 := by
        congr 1; ext k; split_ifs with hk
        · rfl
        · have : k = 0 := by omega
          simp [this]
      rw [heq, hasSum_zeta_two.tsum_eq]
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    rw [hK]
    have hnd : (1 : ℝ) ≤ (d : ℝ) / (n : ℝ) := by
      rw [one_le_div (by exact_mod_cast hn)]
      exact_mod_cast hdn.le
    calc (∑' k : ℕ, if 0 < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0)
        ≤ 2 := hle1
      _ ≤ 2 * ((d : ℝ) / (n : ℝ)) := by linarith
      _ = 2 * (d : ℝ) / (n : ℝ) := by ring
  · have hK1 : 1 ≤ n / d := Nat.one_le_iff_ne_zero.mpr hK
    refine (tail_inv_sq_le (n / d) hK1).trans ?_
    have hdiv : (n : ℝ) ≤ 2 * (d : ℝ) * ((n / d : ℕ) : ℝ) := by
      have h1 : n < d * (n / d + 1) := Nat.lt_mul_div_succ n (by omega)
      have h2 : n / d + 1 ≤ 2 * (n / d) := by omega
      have h3 : n ≤ d * (2 * (n / d)) := le_trans h1.le (Nat.mul_le_mul_left d h2)
      have h4 : (n : ℝ) ≤ (d : ℝ) * (2 * ((n / d : ℕ) : ℝ)) := by exact_mod_cast h3
      linarith
    have hKpos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := by exact_mod_cast hK1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ hKpos hnpos]
    linarith

private lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      rw [← Real.log_div (by positivity) hmpos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hmpos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)))
      rw [Real.log_div hmpos.ne' (by positivity)] at h1
      rw [Real.log_div (by positivity) hmpos.ne']
      have h2 : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
        ring
      linarith
    linarith

private noncomputable def hyperbolaCount (M : ℕ) (Y : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun pq => Y < (pq.1 : ℝ) * (pq.2 : ℝ)).card

private lemma hyperbolaCount_eq_sum (M : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    (hyperbolaCount M Y : ℝ) =
      ∑ p ∈ Finset.Icc 1 M, ((M - min M ⌊Y / (p : ℝ)⌋₊ : ℕ) : ℝ) := by
  classical
  unfold hyperbolaCount
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_Icc] at hp
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1
  have hcard : (∑ q ∈ Finset.Icc 1 M, if Y < (p : ℝ) * (q : ℝ) then (1 : ℝ) else 0) =
      (((Finset.Icc 1 M).filter fun q : ℕ => Y < (p : ℝ) * (q : ℝ)).card : ℝ) := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [hcard]
  congr 1
  have hfilt : (Finset.Icc 1 M).filter (fun q : ℕ => Y < (p : ℝ) * (q : ℝ)) =
      Finset.Ioc (min M ⌊Y / (p : ℝ)⌋₊) M := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hq1, hqM⟩, hlt⟩
      refine ⟨?_, hqM⟩
      have hdiv : Y / (p : ℝ) < (q : ℝ) := (div_lt_iff₀' hppos).mpr hlt
      have hfl : ⌊Y / (p : ℝ)⌋₊ < q := (Nat.floor_lt (div_nonneg hY hppos.le)).mpr hdiv
      exact lt_of_le_of_lt (min_le_right _ _) hfl
    · rintro ⟨hgt, hqM⟩
      have hfl : ⌊Y / (p : ℝ)⌋₊ < q := by
        rcases le_or_gt M ⌊Y / (p : ℝ)⌋₊ with h | h
        · rw [min_eq_left h] at hgt; omega
        · rw [min_eq_right h.le] at hgt; exact hgt
      have hq1 : 1 ≤ q := by omega
      refine ⟨⟨hq1, hqM⟩, ?_⟩
      have hdiv : Y / (p : ℝ) < (q : ℝ) := (Nat.floor_lt (div_nonneg hY hppos.le)).mp hfl
      exact (div_lt_iff₀' hppos).mp hdiv
  rw [hfilt, Nat.card_Ioc]

private lemma hyperbolaCount_approx {R α : ℝ} (hR : 0 ≤ R) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    |(hyperbolaCount ⌊R⌋₊ (α * R ^ 2) : ℝ) - R ^ 2 * g α| ≤ 3 * R := by
  by_cases hR1 : R < 1
  · have hfl : ⌊R⌋₊ = 0 := Nat.floor_eq_zero.mpr hR1
    rw [hfl]
    have hc0 : hyperbolaCount 0 (α * R ^ 2) = 0 := by
      unfold hyperbolaCount; simp
    rw [hc0, Nat.cast_zero, zero_sub, abs_neg]
    have hg := g_bounds hα0 hα1
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg R) hg.1)]
    nlinarith [sq_nonneg R]
  · push Not at hR1
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    set M : ℕ := ⌊R⌋₊
    have hM1 : 1 ≤ M := Nat.le_floor (by simpa using hR1)
    have hM_le : (M : ℝ) ≤ R := Nat.floor_le hR
    have hR_lt : R < (M : ℝ) + 1 := Nat.lt_floor_add_one R
    let h : ℝ → ℝ := fun x => if x ≤ 0 then 0 else R - min R (α * R ^ 2 / x)
    have hh_nonneg : ∀ x, 0 ≤ h x := by
      intro x; dsimp only [h]; split_ifs
      · exact le_rfl
      · linarith [min_le_left R (α * R ^ 2 / x)]
    have hh_le_R : ∀ x, h x ≤ R := by
      intro x; dsimp only [h]; split_ifs with hx
      · exact hR
      · push Not at hx
        have hmin : 0 ≤ min R (α * R ^ 2 / x) := le_min hR (by positivity)
        linarith
    have hh_mono : MonotoneOn h (Set.Icc 0 R) := by
      intro x hx y hy hxy
      dsimp only [h]
      by_cases hx0 : x ≤ 0
      · rw [if_pos hx0]
        by_cases hy0 : y ≤ 0
        · rw [if_pos hy0]
        · rw [if_neg hy0]
          linarith [min_le_left R (α * R ^ 2 / y)]
      · have hy0 : ¬ y ≤ 0 := fun h => hx0 (hxy.trans h)
        rw [if_neg hx0, if_neg hy0]
        push Not at hx0
        have hdiv : α * R ^ 2 / y ≤ α * R ^ 2 / x :=
          div_le_div_of_nonneg_left (by positivity) hx0 hxy
        linarith [min_le_min_left R hdiv]
    have hpt_err : ∀ p ∈ Finset.Icc 1 M,
        |((M - min M ⌊α * R ^ 2 / (p : ℝ)⌋₊ : ℕ) : ℝ) - h (p : ℝ)| ≤ 2 := by
      intro p hp
      rw [Finset.mem_Icc] at hp
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1
      have hh_p : h (p : ℝ) = R - min R (α * R ^ 2 / (p : ℝ)) := by
        dsimp only [h]; rw [if_neg (not_le.mpr hppos)]
      rw [hh_p, Nat.cast_sub (min_le_left _ _), Nat.cast_min]
      have h1 : |(M : ℝ) - R| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have h2 : |(⌊α * R ^ 2 / (p : ℝ)⌋₊ : ℝ) - α * R ^ 2 / (p : ℝ)| ≤ 1 := by
        have hfl_le : (⌊α * R ^ 2 / (p : ℝ)⌋₊ : ℝ) ≤ α * R ^ 2 / (p : ℝ) :=
          Nat.floor_le (by positivity)
        have hfl_lt : α * R ^ 2 / (p : ℝ) < (⌊α * R ^ 2 / (p : ℝ)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [abs_le]; constructor <;> linarith
      have hmin_err : |min (M : ℝ) (⌊α * R ^ 2 / (p : ℝ)⌋₊ : ℝ) - min R (α * R ^ 2 / (p : ℝ))| ≤ 1 := by
        rw [abs_le]
        rw [abs_le] at h1 h2
        constructor
        · have : min R (α * R ^ 2 / (p : ℝ)) - 1 = min (R - 1) (α * R ^ 2 / (p : ℝ) - 1) := by
            rw [min_sub_sub_right]
          linarith [min_le_min (by linarith : R - 1 ≤ (M : ℝ)) (by linarith : α * R ^ 2 / (p : ℝ) - 1 ≤ (⌊α * R ^ 2 / (p : ℝ)⌋₊ : ℝ))]
        · have : min R (α * R ^ 2 / (p : ℝ)) + 1 = min (R + 1) (α * R ^ 2 / (p : ℝ) + 1) := by
            rw [min_add_add_right]
          linarith [min_le_min (by linarith : (M : ℝ) ≤ R + 1) (by linarith : (⌊α * R ^ 2 / (p : ℝ)⌋₊ : ℝ) ≤ α * R ^ 2 / (p : ℝ) + 1)]
      have htri : ((M : ℝ) - min (M : ℝ) (⌊α * R ^ 2 / (p : ℝ)⌋₊ : ℝ)) -
          (R - min R (α * R ^ 2 / (p : ℝ))) =
          ((M : ℝ) - R) - (min (M : ℝ) (⌊α * R ^ 2 / (p : ℝ)⌋₊ : ℝ) - min R (α * R ^ 2 / (p : ℝ))) := by ring
      rw [htri]
      exact (abs_sub _ _).trans (by linarith)
    have hstep1 : |(hyperbolaCount M (α * R ^ 2) : ℝ) - ∑ p ∈ Finset.Icc 1 M, h (p : ℝ)| ≤ 2 * R := by
      rw [hyperbolaCount_eq_sum M (α * R ^ 2) (by positivity), ← Finset.sum_sub_distrib]
      calc |∑ p ∈ Finset.Icc 1 M, (((M - min M ⌊α * R ^ 2 / (p : ℝ)⌋₊ : ℕ) : ℝ) - h (p : ℝ))|
          ≤ ∑ p ∈ Finset.Icc 1 M, |((M - min M ⌊α * R ^ 2 / (p : ℝ)⌋₊ : ℕ) : ℝ) - h (p : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ Finset.Icc 1 M, (2 : ℝ) := Finset.sum_le_sum hpt_err
        _ = (M : ℝ) * 2 := by simp
        _ ≤ 2 * R := by linarith
    have hint_h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ R → IntervalIntegrable h volume a b := by
      intro a b ha hab hb
      exact (hh_mono.mono (fun x hx => by
        rw [Set.uIcc_of_le hab] at hx
        exact ⟨le_trans ha hx.1, le_trans hx.2 hb⟩)).intervalIntegrable
    have hsum_ge_int : (∫ x in (0 : ℝ)..R, h x) - R ≤ ∑ p ∈ Finset.Icc 1 M, h (p : ℝ) := by
      have hsplit : ∫ x in (0 : ℝ)..R, h x = (∫ x in (0 : ℝ)..(M : ℝ), h x) + ∫ x in (M : ℝ)..R, h x :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hint_h 0 (M : ℝ) le_rfl (by positivity) hM_le)
          (hint_h (M : ℝ) R (by positivity) hM_le le_rfl)).symm
      have htail : ∫ x in (M : ℝ)..R, h x ≤ R := by
        have h1 : ∫ x in (M : ℝ)..R, h x ≤ ∫ _x in (M : ℝ)..R, R :=
          intervalIntegral.integral_mono_on hM_le (hint_h M R (by positivity) hM_le le_rfl)
            intervalIntegrable_const (fun x _ => hh_le_R x)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        nlinarith
      have hmain : ∫ x in (0 : ℝ)..(M : ℝ), h x ≤ ∑ p ∈ Finset.Icc 1 M, h (p : ℝ) := by
        have hsum_int : ∀ k : ℕ, k ≤ M →
            ∫ x in (0 : ℝ)..(k : ℝ), h x ≤ ∑ p ∈ Finset.Icc 1 k, h (p : ℝ) := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
            have hkM : (k : ℝ) ≤ R := le_trans (by exact_mod_cast Nat.le_of_succ_le hk) hM_le
            have hk1M : ((k + 1 : ℕ) : ℝ) ≤ R := le_trans (by exact_mod_cast hk) hM_le
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint_h 0 k le_rfl (by positivity) hkM)
              (hint_h k (k + 1 : ℕ) (by positivity) (by push_cast; linarith) hk1M)]
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
            have hstep : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), h x ≤ h ((k + 1 : ℕ) : ℝ) := by
              have h1 : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), h x ≤
                  ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), h ((k + 1 : ℕ) : ℝ) :=
                intervalIntegral.integral_mono_on (by push_cast; linarith)
                  (hint_h k (k + 1 : ℕ) (by positivity) (by push_cast; linarith) hk1M)
                  intervalIntegrable_const fun x hx =>
                    hh_mono ⟨le_trans (by positivity) hx.1, le_trans hx.2 hk1M⟩
                      ⟨by positivity, hk1M⟩ hx.2
              rw [intervalIntegral.integral_const, smul_eq_mul] at h1
              push_cast at h1 ⊢
              linarith
            linarith [ih (Nat.le_of_succ_le hk)]
        exact hsum_int M le_rfl
      linarith
    have hsum_le_int : ∑ p ∈ Finset.Icc 1 M, h (p : ℝ) ≤ (∫ x in (0 : ℝ)..R, h x) + R := by
      have hM_eq : M = (M - 1) + 1 := (Nat.sub_add_cancel hM1).symm
      rw [hM_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ M - 1 + 1), ← hM_eq]
      have hlast : h (M : ℝ) ≤ R := hh_le_R (M : ℝ)
      have hprev : ∑ p ∈ Finset.Icc 1 (M - 1), h (p : ℝ) ≤ ∫ x in (1 : ℝ)..(M : ℝ), h x := by
        have hsum_int : ∀ k : ℕ, 1 ≤ k → k ≤ M →
            ∑ p ∈ Finset.Icc 1 (k - 1), h (p : ℝ) ≤ ∫ x in (1 : ℝ)..(k : ℝ), h x := by
          intro k hk1 hkM
          induction k, hk1 using Nat.le_induction with
          | base => simp
          | succ k hk1 ih =>
            have hk_le : (k : ℝ) ≤ R := le_trans (by exact_mod_cast Nat.le_of_succ_le hkM) hM_le
            have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ R := le_trans (by exact_mod_cast hkM) hM_le
            rw [← intervalIntegral.integral_add_adjacent_intervals
              (hint_h 1 k zero_le_one (by exact_mod_cast hk1) hk_le)
              (hint_h k (k + 1 : ℕ) (by positivity) (by push_cast; linarith) hk1_le)]
            simp only [Nat.add_sub_cancel]
            have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
            rw [hk_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ k - 1 + 1), ← hk_eq]
            have hstep : h (k : ℝ) ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), h x := by
              have h1 : ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), h (k : ℝ) ≤
                  ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), h x :=
                intervalIntegral.integral_mono_on (by push_cast; linarith)
                  intervalIntegrable_const
                  (hint_h k (k + 1 : ℕ) (by positivity) (by push_cast; linarith) hk1_le)
                  fun x hx => hh_mono ⟨by positivity, hk_le⟩
                    ⟨le_trans (by positivity) hx.1, le_trans hx.2 hk1_le⟩ hx.1
              rw [intervalIntegral.integral_const, smul_eq_mul] at h1
              push_cast at h1 ⊢
              linarith
            have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
            have ih' := ih (Nat.le_of_succ_le hkM)
            linarith
        exact hsum_int M hM1 le_rfl
      have hmono_int : ∫ x in (1 : ℝ)..(M : ℝ), h x ≤ ∫ x in (0 : ℝ)..R, h x := by
        have h1 : ∫ x in (0 : ℝ)..R, h x =
            (∫ x in (0 : ℝ)..1, h x) + (∫ x in (1 : ℝ)..(M : ℝ), h x) + ∫ x in (M : ℝ)..R, h x := by
          rw [intervalIntegral.integral_add_adjacent_intervals
            (hint_h 0 1 le_rfl zero_le_one hR1)
            (hint_h 1 M zero_le_one (by exact_mod_cast hM1) hM_le),
            intervalIntegral.integral_add_adjacent_intervals
            (hint_h 0 M le_rfl (by positivity) hM_le)
            (hint_h M R (by positivity) hM_le le_rfl)]
        have hp1 : 0 ≤ ∫ x in (0 : ℝ)..1, h x :=
          intervalIntegral.integral_nonneg zero_le_one (fun x _ => hh_nonneg x)
        have hp2 : 0 ≤ ∫ x in (M : ℝ)..R, h x :=
          intervalIntegral.integral_nonneg hM_le (fun x _ => hh_nonneg x)
        linarith
      linarith
    have hint_val : ∫ x in (0 : ℝ)..R, h x = R ^ 2 * g α := by
      have hαR_pos : 0 < α * R := mul_pos hα0 hRpos
      have hαR_le : α * R ≤ R := by nlinarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_h 0 (α * R) le_rfl hαR_pos.le hαR_le)
        (hint_h (α * R) R hαR_pos.le hαR_le le_rfl)]
      have hleft : ∫ x in (0 : ℝ)..(α * R), h x = 0 := by
        have hzero : ∫ x in (0 : ℝ)..(α * R), h x = ∫ _x in (0 : ℝ)..(α * R), (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le hαR_pos.le] at hx
          dsimp only [h]
          split_ifs with hx0
          · rfl
          · push Not at hx0
            have hge : R ≤ α * R ^ 2 / x := by
              rw [le_div_iff₀ hx0]
              nlinarith [hx.2]
            rw [min_eq_left hge, sub_self]
        rw [hzero, intervalIntegral.integral_zero]
      have hright : ∫ x in (α * R)..R, h x = R ^ 2 * g α := by
        have hcongr : ∫ x in (α * R)..R, h x = ∫ x in (α * R)..R, (R - α * R ^ 2 * x⁻¹) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le hαR_le] at hx
          have hxpos : 0 < x := lt_of_lt_of_le hαR_pos hx.1
          dsimp only [h]
          rw [if_neg (not_le.mpr hxpos)]
          have hle : α * R ^ 2 / x ≤ R := by
            rw [div_le_iff₀ hxpos]
            nlinarith [hx.1]
          rw [min_eq_right hle, div_eq_mul_inv]
        rw [hcongr]
        have hint_inv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (α * R) R :=
          intervalIntegral.intervalIntegrable_inv (fun x hx => by
            rw [Set.uIcc_of_le hαR_le] at hx
            exact (lt_of_lt_of_le hαR_pos hx.1).ne') continuousOn_id
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_inv.const_mul (α * R ^ 2)),
          intervalIntegral.integral_const, smul_eq_mul,
          intervalIntegral.integral_const_mul,
          integral_inv_of_pos hαR_pos hRpos]
        rw [Real.log_div hRpos.ne' hαR_pos.ne', Real.log_mul hα0.ne' hRpos.ne']
        unfold g
        ring
      rw [hleft, zero_add, hright]
    have hstep2 : |(∑ p ∈ Finset.Icc 1 M, h (p : ℝ)) - R ^ 2 * g α| ≤ R := by
      rw [← hint_val, abs_le]
      constructor <;> linarith
    have htri : (hyperbolaCount M (α * R ^ 2) : ℝ) - R ^ 2 * g α =
        ((hyperbolaCount M (α * R ^ 2) : ℝ) - ∑ p ∈ Finset.Icc 1 M, h (p : ℝ)) +
        ((∑ p ∈ Finset.Icc 1 M, h (p : ℝ)) - R ^ 2 * g α) := by ring
    rw [htri]
    exact (abs_add_le _ _).trans (by linarith)

private lemma one_sub_lcmCDF_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht0 : 0 < t) :
    1 - lcmCDF n t =
      (1 / (n : ℝ) ^ 2) * ∑ d ∈ Finset.Icc 1 ⌊1 / t⌋₊,
        ∑ k ∈ Finset.Icc 1 (n / d), (μ k : ℝ) * (hyperbolaCount (n / (d * k)) (t * (n : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ) ^ 2)) : ℝ) := by
  classical
  let pairs := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  let Sle := pairs.filter fun ab => (Nat.lcm ab.1 ab.2 : ℝ) ≤ t * (n : ℝ) ^ 2
  let Sgt := pairs.filter fun ab => t * (n : ℝ) ^ 2 < (Nat.lcm ab.1 ab.2 : ℝ)
  have hcard_pairs : pairs.card = n ^ 2 := by
    simp [pairs, sq]
  have hcard_split : Sle.card + Sgt.card = n ^ 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := pairs)
      (p := fun ab => (Nat.lcm ab.1 ab.2 : ℝ) ≤ t * (n : ℝ) ^ 2)
    simp only [not_le] at h
    rw [hcard_pairs] at h
    exact h
  have hlhs : 1 - lcmCDF n t = (Sgt.card : ℝ) / (n : ℝ) ^ 2 := by
    unfold lcmCDF
    simp only [Finset.product_eq_sprod]
    have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
    have hcast : (Sle.card : ℝ) + (Sgt.card : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast hcard_split
    field_simp [hn2]
    linarith
  rw [hlhs, one_div, inv_mul_eq_div]
  congr 1
  -- Group Sgt by d = Nat.gcd ab.1 ab.2
  have hgcd_mem : ∀ ab ∈ Sgt, Nat.gcd ab.1 ab.2 ∈ Finset.Icc 1 ⌊1 / t⌋₊ := by
    intro ab hab
    simp only [Sgt, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
    rcases hab with ⟨⟨⟨ha1, han⟩, ⟨hb1, hbn⟩⟩, hlt⟩
    rw [Finset.mem_Icc]
    have hd1 : 1 ≤ Nat.gcd ab.1 ab.2 := Nat.gcd_pos_of_pos_left ab.2 ha1
    refine ⟨hd1, Nat.le_floor ?_⟩
    have hlcm : (Nat.gcd ab.1 ab.2 : ℝ) * (Nat.lcm ab.1 ab.2 : ℝ) = (ab.1 : ℝ) * (ab.2 : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm ab.1 ab.2
    have hab_le : (ab.1 : ℝ) * (ab.2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have ha' : (ab.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
      have hb' : (ab.2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
      nlinarith
    have hd_pos : (0 : ℝ) < (Nat.gcd ab.1 ab.2 : ℝ) := by exact_mod_cast hd1
    have h1 : (Nat.gcd ab.1 ab.2 : ℝ) * (t * (n : ℝ) ^ 2) < (n : ℝ) ^ 2 := by
      have := mul_lt_mul_of_pos_left hlt hd_pos
      linarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have h2 : (Nat.gcd ab.1 ab.2 : ℝ) * t < 1 := by nlinarith
    exact (le_div_iff₀ ht0).mpr h2.le
  have hgroup : (Sgt.card : ℝ) = ∑ d ∈ Finset.Icc 1 ⌊1 / t⌋₊,
      ((Sgt.filter fun ab => Nat.gcd ab.1 ab.2 = d).card : ℝ) := by
    have hcard : Sgt.card = ∑ d ∈ Finset.Icc 1 ⌊1 / t⌋₊,
        (Sgt.filter fun ab => Nat.gcd ab.1 ab.2 = d).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ab
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun h => ⟨Nat.gcd ab.1 ab.2, hgcd_mem ab h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ab h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    exact_mod_cast hcard
  rw [hgroup]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  have hd_pos : 0 < d := hd.1
  let copSet := (Finset.Icc 1 (n / d) ×ˢ Finset.Icc 1 (n / d)).filter
    fun uv => Nat.Coprime uv.1 uv.2 ∧ t * (n : ℝ) ^ 2 < (d : ℝ) * (uv.1 : ℝ) * (uv.2 : ℝ)
  have hbij_card : (Sgt.filter fun ab => Nat.gcd ab.1 ab.2 = d).card = copSet.card := by
    refine Finset.card_bij (fun ab _ => (ab.1 / d, ab.2 / d)) ?_ ?_ ?_
    · intro ab hab
      simp only [Sgt, pairs, copSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab ⊢
      rcases hab with ⟨⟨⟨⟨ha1, han⟩, ⟨hb1, hbn⟩⟩, hlt⟩, hgcd⟩
      have hd_a : d ∣ ab.1 := hgcd ▸ Nat.gcd_dvd_left ab.1 ab.2
      have hd_b : d ∣ ab.2 := hgcd ▸ Nat.gcd_dvd_right ab.1 ab.2
      have ha_eq : d * (ab.1 / d) = ab.1 := Nat.mul_div_cancel' hd_a
      have hb_eq : d * (ab.2 / d) = ab.2 := Nat.mul_div_cancel' hd_b
      refine ⟨⟨⟨?_, Nat.div_le_div_right han⟩, ⟨?_, Nat.div_le_div_right hbn⟩⟩, ?_, ?_⟩
      · exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at ha_eq; omega
      · exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hb_eq; omega
      · exact Nat.coprime_div_gcd_div_gcd (by omega : 0 < Nat.gcd ab.1 ab.2) |> fun h => by
          simpa [hgcd] using h
      · have hlcm : Nat.lcm ab.1 ab.2 = d * (ab.1 / d) * (ab.2 / d) := by
          have h1 := Nat.gcd_mul_lcm ab.1 ab.2
          rw [hgcd] at h1
          have h2 : d * Nat.lcm ab.1 ab.2 = d * (d * (ab.1 / d) * (ab.2 / d)) := by
            calc d * Nat.lcm ab.1 ab.2 = ab.1 * ab.2 := h1
              _ = (d * (ab.1 / d)) * (d * (ab.2 / d)) := by rw [ha_eq, hb_eq]
              _ = d * (d * (ab.1 / d) * (ab.2 / d)) := by ring
          exact Nat.eq_of_mul_eq_mul_left hd_pos h2
        rw [hlcm] at hlt
        push_cast at hlt
        exact hlt
    · intro ab₁ h1 ab₂ h2 heq
      simp only [Finset.mem_filter] at h1 h2
      have h1a : d * (ab₁.1 / d) = ab₁.1 := Nat.mul_div_cancel' (h1.2 ▸ Nat.gcd_dvd_left _ _)
      have h1b : d * (ab₁.2 / d) = ab₁.2 := Nat.mul_div_cancel' (h1.2 ▸ Nat.gcd_dvd_right _ _)
      have h2a : d * (ab₂.1 / d) = ab₂.1 := Nat.mul_div_cancel' (h2.2 ▸ Nat.gcd_dvd_left _ _)
      have h2b : d * (ab₂.2 / d) = ab₂.2 := Nat.mul_div_cancel' (h2.2 ▸ Nat.gcd_dvd_right _ _)
      have heq1 : ab₁.1 / d = ab₂.1 / d := congrArg Prod.fst heq
      have heq2 : ab₁.2 / d = ab₂.2 / d := congrArg Prod.snd heq
      ext
      · rw [← h1a, ← h2a, heq1]
      · rw [← h1b, ← h2b, heq2]
    · intro uv huv
      simp only [copSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv
      rcases huv with ⟨⟨⟨hu1, hun⟩, ⟨hv1, hvn⟩⟩, hcop, hlt⟩
      refine ⟨(d * uv.1, d * uv.2), ?_, by simp [Nat.mul_div_cancel_left _ hd_pos]⟩
      simp only [Sgt, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hgcd : Nat.gcd (d * uv.1) (d * uv.2) = d := by
        rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
      have hlcm : Nat.lcm (d * uv.1) (d * uv.2) = d * uv.1 * uv.2 := by
        have h1 := Nat.gcd_mul_lcm (d * uv.1) (d * uv.2)
        rw [hgcd] at h1
        exact Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)
      refine ⟨⟨⟨⟨Nat.mul_pos hd_pos hu1, (Nat.mul_le_mul_left d hun).trans (Nat.mul_div_le n d)⟩,
        ⟨Nat.mul_pos hd_pos hv1, (Nat.mul_le_mul_left d hvn).trans (Nat.mul_div_le n d)⟩⟩, ?_⟩, hgcd⟩
      rw [hlcm]
      push_cast
      exact hlt
  rw [hbij_card]
  -- Now apply Möbius inversion to copSet.card
  let gtSet := (Finset.Icc 1 (n / d) ×ˢ Finset.Icc 1 (n / d)).filter
    fun uv => t * (n : ℝ) ^ 2 < (d : ℝ) * (uv.1 : ℝ) * (uv.2 : ℝ)
  have hmob_cop : (copSet.card : ℝ) = ∑ uv ∈ gtSet, ∑ k ∈ (Nat.gcd uv.1 uv.2).divisors, (μ k : ℝ) := by
    have hcop_eq : copSet = gtSet.filter fun uv => Nat.Coprime uv.1 uv.2 := by
      ext uv; simp only [copSet, gtSet, Finset.mem_filter]; tauto
    rw [hcop_eq, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun uv huv => ?_
    simp only [gtSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv
    have hgpos : 0 < Nat.gcd uv.1 uv.2 := Nat.gcd_pos_of_pos_left uv.2 huv.1.1.1
    have h1 : ((μ * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (Nat.gcd uv.1 uv.2) : ℤ) =
        (1 : ArithmeticFunction ℤ) (Nat.gcd uv.1 uv.2) := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
    have h2 : ∑ x ∈ Nat.divisorsAntidiagonal (Nat.gcd uv.1 uv.2),
        μ x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 = ∑ k ∈ (Nat.gcd uv.1 uv.2).divisors, μ k := by
      rw [Nat.sum_divisorsAntidiagonal (fun a b => μ a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : Nat.gcd uv.1 uv.2 / k ≠ 0 := by
        intro h0
        have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
        rw [h0, mul_zero] at hmul
        omega
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hne]
    rw [h2] at h1
    have h3 := congrArg (Int.cast (R := ℝ)) h1
    push_cast at h3
    rw [h3]
  rw [hmob_cop]
  -- Swap sums over uv ∈ gtSet and k ∈ Icc 1 (n / d)
  have hswap : (∑ uv ∈ gtSet, ∑ k ∈ (Nat.gcd uv.1 uv.2).divisors, (μ k : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (n / d), (μ k : ℝ) * ((gtSet.filter fun uv => k ∣ uv.1 ∧ k ∣ uv.2).card : ℝ) := by
    have h1 : ∀ uv ∈ gtSet, ∑ k ∈ (Nat.gcd uv.1 uv.2).divisors, (μ k : ℝ) =
        ∑ k ∈ Finset.Icc 1 (n / d), if k ∣ uv.1 ∧ k ∣ uv.2 then (μ k : ℝ) else 0 := by
      intro uv huv
      simp only [gtSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
      have hgpos : 0 < Nat.gcd uv.1 uv.2 := Nat.gcd_pos_of_pos_left uv.2 huv.1.1.1
      constructor
      · rintro ⟨⟨hk1, hk2⟩, _⟩
        refine ⟨⟨Nat.pos_of_dvd_of_pos hk1 huv.1.1.1,
          (Nat.le_of_dvd huv.1.1.1 hk1).trans huv.1.1.2⟩, hk1, hk2⟩
      · rintro ⟨_, hk1, hk2⟩
        exact ⟨⟨hk1, hk2⟩, hgpos.ne'⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun uv _ => by split_ifs <;> ring
  rw [hswap]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hk_pos : 0 < k := hk.1
  congr 2
  -- Bijection between gtSet.filter (k ∣ u ∧ k ∣ v) and hyperbolaCount (n / (d * k)) ...
  unfold hyperbolaCount
  refine Finset.card_bij (fun uv _ => (uv.1 / k, uv.2 / k)) ?_ ?_ ?_
  · intro uv huv
    simp only [gtSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv ⊢
    rcases huv with ⟨⟨⟨⟨hu1, hun⟩, ⟨hv1, hvn⟩⟩, hlt⟩, hk1, hk2⟩
    have hu_eq : k * (uv.1 / k) = uv.1 := Nat.mul_div_cancel' hk1
    have hv_eq : k * (uv.2 / k) = uv.2 := Nat.mul_div_cancel' hk2
    refine ⟨⟨⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hu_eq; omega,
        by rw [← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right hun⟩,
      ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hv_eq; omega,
        by rw [← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right hvn⟩⟩, ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) * (k : ℝ) ^ 2)]
    have hcast_u : (k : ℝ) * ((uv.1 / k : ℕ) : ℝ) = (uv.1 : ℝ) := by exact_mod_cast hu_eq
    have hcast_v : (k : ℝ) * ((uv.2 / k : ℕ) : ℝ) = (uv.2 : ℝ) := by exact_mod_cast hv_eq
    have hmul : ((uv.1 / k : ℕ) : ℝ) * ((uv.2 / k : ℕ) : ℝ) * ((d : ℝ) * (k : ℝ) ^ 2) =
        (d : ℝ) * (uv.1 : ℝ) * (uv.2 : ℝ) := by
      calc ((uv.1 / k : ℕ) : ℝ) * ((uv.2 / k : ℕ) : ℝ) * ((d : ℝ) * (k : ℝ) ^ 2)
          = (d : ℝ) * ((k : ℝ) * ((uv.1 / k : ℕ) : ℝ)) * ((k : ℝ) * ((uv.2 / k : ℕ) : ℝ)) := by ring
        _ = (d : ℝ) * (uv.1 : ℝ) * (uv.2 : ℝ) := by rw [hcast_u, hcast_v]
    linarith
  · intro uv₁ h1 uv₂ h2 heq
    simp only [Finset.mem_filter] at h1 h2
    have h1u : k * (uv₁.1 / k) = uv₁.1 := Nat.mul_div_cancel' h1.2.1
    have h1v : k * (uv₁.2 / k) = uv₁.2 := Nat.mul_div_cancel' h1.2.2
    have h2u : k * (uv₂.1 / k) = uv₂.1 := Nat.mul_div_cancel' h2.2.1
    have h2v : k * (uv₂.2 / k) = uv₂.2 := Nat.mul_div_cancel' h2.2.2
    have heq1 : uv₁.1 / k = uv₂.1 / k := congrArg Prod.fst heq
    have heq2 : uv₁.2 / k = uv₂.2 / k := congrArg Prod.snd heq
    ext
    · rw [← h1u, ← h2u, heq1]
    · rw [← h1v, ← h2v, heq2]
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpq
    rcases hpq with ⟨⟨⟨hp1, hpn⟩, ⟨hq1, hqn⟩⟩, hlt⟩
    refine ⟨(k * pq.1, k * pq.2), ?_, by simp [Nat.mul_div_cancel_left _ hk_pos]⟩
    simp only [gtSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hpn' : k * pq.1 ≤ n / d := by
      rw [← Nat.div_div_eq_div_mul] at hpn
      exact (Nat.mul_le_mul_left k hpn).trans (Nat.mul_div_le (n / d) k)
    have hqn' : k * pq.2 ≤ n / d := by
      rw [← Nat.div_div_eq_div_mul] at hqn
      exact (Nat.mul_le_mul_left k hqn).trans (Nat.mul_div_le (n / d) k)
    refine ⟨⟨⟨⟨Nat.mul_pos hk_pos hp1, hpn'⟩, ⟨Nat.mul_pos hk_pos hq1, hqn'⟩⟩, ?_⟩,
      dvd_mul_right k _, dvd_mul_right k _⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) * (k : ℝ) ^ 2)] at hlt
    push_cast
    linarith

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

end OMA.S_mo_223060.Proof

theorem OMA.solution : type_of% @OMA.S_mo_223060.main := by
  intro t ht0 ht1 n hn2
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hdiff : OMA.S_mo_223060.lcmCDF n t - OMA.S_mo_223060.limitCDF t =
      (1 - OMA.S_mo_223060.limitCDF t) - (1 - OMA.S_mo_223060.lcmCDF n t) := by ring
  rw [hdiff, abs_sub_comm]
  rw [OMA.S_mo_223060.Proof.one_sub_lcmCDF_eq n hn1 t ht0]
  have hlim : 1 - OMA.S_mo_223060.limitCDF t =
      ∑ d ∈ Finset.Icc 1 ⌊1 / t⌋₊,
        (6 / Real.pi ^ 2) * (OMA.S_mo_223060.Proof.g ((d : ℝ) * t) / (d : ℝ) ^ 2) := by
    unfold OMA.S_mo_223060.limitCDF OMA.S_mo_223060.Proof.g
    rw [sub_sub_cancel, Finset.mul_sum]
  rw [hlim, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm_err : ∀ d ∈ Finset.Icc 1 ⌊1 / t⌋₊,
      |(1 / (n : ℝ) ^ 2) * (∑ k ∈ Finset.Icc 1 (n / d), (ArithmeticFunction.moebius k : ℝ) *
          (OMA.S_mo_223060.Proof.hyperbolaCount (n / (d * k))
            (t * (n : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ) ^ 2)) : ℝ)) -
        (6 / Real.pi ^ 2) * (OMA.S_mo_223060.Proof.g ((d : ℝ) * t) / (d : ℝ) ^ 2)| ≤
      (5 + 3 * Real.log (n : ℝ)) / ((n : ℝ) * (d : ℝ)) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hd1 : 1 ≤ d := hd.1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hdt0 : 0 < (d : ℝ) * t := mul_pos hd_pos ht0
    have hdt1 : (d : ℝ) * t ≤ 1 := by
      have h1 : (d : ℝ) ≤ 1 / t := (Nat.le_floor_iff (by positivity)).mp hd.2
      exact (le_div_iff₀ ht0).mp h1
    have hg := OMA.S_mo_223060.Proof.g_bounds hdt0 hdt1
    let mainPart : ℝ := (OMA.S_mo_223060.Proof.g ((d : ℝ) * t) / (d : ℝ) ^ 2) *
      ∑ k ∈ Finset.Icc 1 (n / d), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2
    have hsplit : (1 / (n : ℝ) ^ 2) * (∑ k ∈ Finset.Icc 1 (n / d), (ArithmeticFunction.moebius k : ℝ) *
          (OMA.S_mo_223060.Proof.hyperbolaCount (n / (d * k))
            (t * (n : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ) ^ 2)) : ℝ)) -
        (6 / Real.pi ^ 2) * (OMA.S_mo_223060.Proof.g ((d : ℝ) * t) / (d : ℝ) ^ 2) =
        ((1 / (n : ℝ) ^ 2) * (∑ k ∈ Finset.Icc 1 (n / d), (ArithmeticFunction.moebius k : ℝ) *
          ((OMA.S_mo_223060.Proof.hyperbolaCount (n / (d * k))
            (t * (n : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ) ^ 2)) : ℝ) -
            ((n : ℝ) / ((d : ℝ) * (k : ℝ))) ^ 2 * OMA.S_mo_223060.Proof.g ((d : ℝ) * t)))) +
        (OMA.S_mo_223060.Proof.g ((d : ℝ) * t) / (d : ℝ) ^ 2) *
          ((∑ k ∈ Finset.Icc 1 (n / d), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) -
            6 / Real.pi ^ 2) := by
      have hinner : (1 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 (n / d),
          (ArithmeticFunction.moebius k : ℝ) * (((n : ℝ) / ((d : ℝ) * (k : ℝ))) ^ 2 *
            OMA.S_mo_223060.Proof.g ((d : ℝ) * t)) = mainPart := by
        dsimp only [mainPart]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
        field_simp [hn_pos.ne', hd_pos.ne', hkpos.ne']
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]
      rw [hinner]
      dsimp only [mainPart]
      ring
    rw [hsplit]
    have herr1 : |(1 / (n : ℝ) ^ 2) * (∑ k ∈ Finset.Icc 1 (n / d), (ArithmeticFunction.moebius k : ℝ) *
          ((OMA.S_mo_223060.Proof.hyperbolaCount (n / (d * k))
            (t * (n : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ) ^ 2)) : ℝ) -
            ((n : ℝ) / ((d : ℝ) * (k : ℝ))) ^ 2 * OMA.S_mo_223060.Proof.g ((d : ℝ) * t)))| ≤
        3 * (1 + Real.log (n : ℝ)) / ((n : ℝ) * (d : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum_le : |∑ k ∈ Finset.Icc 1 (n / d), (ArithmeticFunction.moebius k : ℝ) *
            ((OMA.S_mo_223060.Proof.hyperbolaCount (n / (d * k))
              (t * (n : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ) ^ 2)) : ℝ) -
              ((n : ℝ) / ((d : ℝ) * (k : ℝ))) ^ 2 * OMA.S_mo_223060.Proof.g ((d : ℝ) * t))| ≤
          ∑ k ∈ Finset.Icc 1 (n / d), 3 * ((n : ℝ) / ((d : ℝ) * (k : ℝ))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [Finset.mem_Icc] at hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
        rw [abs_mul]
        have hfl_eq : ⌊(n : ℝ) / ((d : ℝ) * (k : ℝ))⌋₊ = n / (d * k) := by
          rw [← Nat.cast_mul, Nat.floor_div_eq_div]
        have hY_eq : ((d : ℝ) * t) * ((n : ℝ) / ((d : ℝ) * (k : ℝ))) ^ 2 =
            t * (n : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ) ^ 2) := by
          field_simp [hd_pos.ne', hkpos.ne']
        have happ := OMA.S_mo_223060.Proof.hyperbolaCount_approx
          (R := (n : ℝ) / ((d : ℝ) * (k : ℝ))) (α := (d : ℝ) * t) (by positivity) hdt0 hdt1
        rw [hfl_eq, hY_eq] at happ
        calc |(ArithmeticFunction.moebius k : ℝ)| *
              |(OMA.S_mo_223060.Proof.hyperbolaCount (n / (d * k))
                (t * (n : ℝ) ^ 2 / ((d : ℝ) * (k : ℝ) ^ 2)) : ℝ) -
                ((n : ℝ) / ((d : ℝ) * (k : ℝ))) ^ 2 * OMA.S_mo_223060.Proof.g ((d : ℝ) * t)|
            ≤ 1 * (3 * ((n : ℝ) / ((d : ℝ) * (k : ℝ)))) :=
              mul_le_mul (OMA.S_mo_223060.Proof.abs_moebius_le_one k) happ (abs_nonneg _) zero_le_one
          _ = 3 * ((n : ℝ) / ((d : ℝ) * (k : ℝ))) := one_mul _
      have hharm : ∑ k ∈ Finset.Icc 1 (n / d), 3 * ((n : ℝ) / ((d : ℝ) * (k : ℝ))) ≤
          (3 * (n : ℝ) / (d : ℝ)) * (1 + Real.log (n : ℝ)) := by
        have h1 : ∑ k ∈ Finset.Icc 1 (n / d), 3 * ((n : ℝ) / ((d : ℝ) * (k : ℝ))) =
            (3 * (n : ℝ) / (d : ℝ)) * ∑ k ∈ Finset.Icc 1 (n / d), (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1]
        have hsub : ∑ k ∈ Finset.Icc 1 (n / d), (1 : ℝ) / (k : ℝ) ≤
            ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self n d))
            (fun _ _ _ => by positivity)
        exact mul_le_mul_of_nonneg_left (hsub.trans (OMA.S_mo_223060.Proof.harmonic_le_one_add_log n hn1))
          (by positivity)
      calc (1 / (n : ℝ) ^ 2) * |∑ k ∈ Finset.Icc 1 (n / d), _|
          ≤ (1 / (n : ℝ) ^ 2) * ((3 * (n : ℝ) / (d : ℝ)) * (1 + Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans hharm) (by positivity)
        _ = 3 * (1 + Real.log (n : ℝ)) / ((n : ℝ) * (d : ℝ)) := by
            field_simp [hn_pos.ne', hd_pos.ne']
    have herr2 : |(OMA.S_mo_223060.Proof.g ((d : ℝ) * t) / (d : ℝ) ^ 2) *
          ((∑ k ∈ Finset.Icc 1 (n / d), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) -
            6 / Real.pi ^ 2)| ≤
        2 / ((n : ℝ) * (d : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hg.1 (sq_nonneg _))]
      have h1 : OMA.S_mo_223060.Proof.g ((d : ℝ) * t) / (d : ℝ) ^ 2 ≤ 1 / (d : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hg.2 (sq_nonneg _)
      have h2 := OMA.S_mo_223060.Proof.moebius_partial_sum_err n d hn1 hd1
      calc (OMA.S_mo_223060.Proof.g ((d : ℝ) * t) / (d : ℝ) ^ 2) *
            |(∑ k ∈ Finset.Icc 1 (n / d), (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) -
              6 / Real.pi ^ 2|
          ≤ (1 / (d : ℝ) ^ 2) * (2 * (d : ℝ) / (n : ℝ)) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 2 / ((n : ℝ) * (d : ℝ)) := by field_simp [hn_pos.ne', hd_pos.ne']
    refine (abs_add_le _ _).trans ?_
    have hadd : 3 * (1 + Real.log (n : ℝ)) / ((n : ℝ) * (d : ℝ)) + 2 / ((n : ℝ) * (d : ℝ)) =
        (5 + 3 * Real.log (n : ℝ)) / ((n : ℝ) * (d : ℝ)) := by ring
    linarith
  calc |∑ d ∈ Finset.Icc 1 ⌊1 / t⌋₊, _|
      ≤ ∑ d ∈ Finset.Icc 1 ⌊1 / t⌋₊, (5 + 3 * Real.log (n : ℝ)) / ((n : ℝ) * (d : ℝ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_err)
    _ ≤ ∑ _d ∈ Finset.Icc 1 ⌊1 / t⌋₊, (5 + 3 * Real.log (n : ℝ)) / (n : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [Finset.mem_Icc] at hd
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.1
        have hnum : 0 ≤ 5 + 3 * Real.log (n : ℝ) := by
          have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
          linarith
        exact div_le_div_of_nonneg_left hnum hn_pos (by nlinarith)
    _ = (⌊1 / t⌋₊ : ℝ) * ((5 + 3 * Real.log (n : ℝ)) / (n : ℝ)) := by simp
    _ ≤ (1 / t) * ((5 + 3 * Real.log (n : ℝ)) / (n : ℝ)) := by
        have hnum : 0 ≤ (5 + 3 * Real.log (n : ℝ)) / (n : ℝ) := by
          have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
          positivity
        exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hnum
    _ ≤ (20 / t) * (Real.log (n : ℝ) / (n : ℝ)) := by
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
          OMA.S_mo_223060.Proof.half_le_log_two.trans
            (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
        have h20 : 5 + 3 * Real.log (n : ℝ) ≤ 20 * Real.log (n : ℝ) := by linarith
        have hdiv : (5 + 3 * Real.log (n : ℝ)) / (n : ℝ) ≤ 20 * Real.log (n : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right h20 hn_pos.le
        have hmul := mul_le_mul_of_nonneg_left hdiv (one_div_pos.mpr ht0).le
        calc (1 / t) * ((5 + 3 * Real.log (n : ℝ)) / (n : ℝ))
            ≤ (1 / t) * (20 * Real.log (n : ℝ) / (n : ℝ)) := hmul
          _ = (20 / t) * (Real.log (n : ℝ) / (n : ℝ)) := by ring
