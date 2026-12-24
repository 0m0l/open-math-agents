import OMAStatements.S_arxiv_2012_00062
import Mathlib

open OMA.S_arxiv_2012_00062
open Filter Topology

namespace OMA.S_arxiv_2012_00062_Aux

lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 - q ^ k ≠ 0 := by
  intro h
  have h1 : q ^ k = 1 := (sub_eq_zero.1 h).symm
  have hn : ‖q‖ ^ k < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [← norm_pow, h1, norm_one] at hn
  exact lt_irrefl 1 hn

lemma prod_one_sub_ge (s : Finset ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have h1 : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    nlinarith

lemma qPoch_lb {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ ‖qPochhammer q n‖ := by
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  have h1r : 0 < 1 - r := sub_pos.2 hq
  have htend : Tendsto (fun M : ℕ => r ^ (M + 1) / (1 - r)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun M : ℕ => r ^ (M + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hq).comp (tendsto_add_atTop_nat 1)
    simpa using h0.div_const (1 - r)
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  let c0 : ℝ := ∏ j ∈ Finset.range M, (1 - r ^ (j + 1))
  have hc0 : 0 < c0 := Finset.prod_pos fun j _ =>
    sub_pos.2 (pow_lt_one₀ hr0 hq (Nat.succ_ne_zero j))
  refine ⟨c0 * (1 / 2), by positivity, fun n => ?_⟩
  have hnorm_prod : ∏ j ∈ Finset.range n, (1 - r ^ (j + 1)) ≤ ‖qPochhammer q n‖ := by
    unfold qPochhammer
    rw [norm_prod]
    apply Finset.prod_le_prod
    · intro j _; exact sub_nonneg.2 (pow_le_one₀ hr0 hq.le)
    · intro j _
      have := norm_sub_norm_le (1 : ℂ) (q ^ (j + 1))
      simpa [norm_pow, r] using this
  refine le_trans ?_ hnorm_prod
  by_cases hn : n ≤ M
  · have hsub : ∏ j ∈ Finset.range M, (1 - r ^ (j + 1)) ≤
        ∏ j ∈ Finset.range n, (1 - r ^ (j + 1)) := by
      have : Finset.range M = Finset.range n ∪ (Finset.range M \ Finset.range n) :=
        (Finset.union_sdiff_of_subset (Finset.range_mono hn)).symm
      rw [this, Finset.prod_union Finset.disjoint_sdiff]
      have hle1 : ∏ j ∈ Finset.range M \ Finset.range n, (1 - r ^ (j + 1)) ≤ 1 :=
        Finset.prod_le_one (fun j _ => sub_nonneg.2 (pow_le_one₀ hr0 hq.le))
          (fun j _ => by linarith [pow_nonneg hr0 (j + 1)])
      have hnn : 0 ≤ ∏ j ∈ Finset.range n, (1 - r ^ (j + 1)) :=
        Finset.prod_nonneg fun j _ => sub_nonneg.2 (pow_le_one₀ hr0 hq.le)
      nlinarith
    linarith
  · push Not at hn
    set S := Finset.range n \ Finset.range M
    have hunion : Finset.range n = Finset.range M ∪ S :=
      (Finset.union_sdiff_of_subset (Finset.range_mono hn.le)).symm
    rw [hunion, Finset.prod_union Finset.disjoint_sdiff]
    apply mul_le_mul_of_nonneg_left _ hc0.le
    have htail := prod_one_sub_ge S (fun j => r ^ (j + 1))
      (fun j _ => pow_nonneg hr0 _) (fun j _ => pow_le_one₀ hr0 hq.le)
    have hsum_le : ∑ j ∈ S, r ^ (j + 1) ≤ r ^ (M + 1) / (1 - r) := by
      have hS_eq : S = (Finset.range (n - M)).image (fun k => M + k) := by
        ext j
        simp only [S, Finset.mem_sdiff, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hjn, hjM⟩; exact ⟨j - M, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hS_eq, Finset.sum_image (fun a _ b _ h => by omega)]
      have hgeom : ∑ k ∈ Finset.range (n - M), r ^ (M + k + 1) =
          r ^ (M + 1) * ∑ k ∈ Finset.range (n - M), r ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _; rw [← pow_add]; congr 1; omega
      rw [hgeom]
      have hsum_geom : ∑ k ∈ Finset.range (n - M), r ^ k ≤ (1 - r)⁻¹ := by
        have hsumm : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hq
        calc ∑ k ∈ Finset.range (n - M), r ^ k
            ≤ ∑' k : ℕ, r ^ k := hsumm.sum_le_tsum _ (fun k _ => pow_nonneg hr0 k)
          _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hq
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsum_geom (pow_nonneg hr0 _)
    linarith

lemma qPoch_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : qPochhammer q n ≠ 0 := by
  obtain ⟨c, hc, hlb⟩ := qPoch_lb hq
  intro h
  have := hlb n
  rw [h, norm_zero] at this
  linarith

lemma qPoch_succ (q : ℂ) (n : ℕ) :
    qPochhammer q (n + 1) = qPochhammer q n * (1 - q ^ (n + 1)) := by
  unfold qPochhammer
  exact Finset.prod_range_succ _ n

lemma tri_add (m n : ℕ) :
    m * (m - 1) / 2 + n * (n + 1) / 2 + (n + 1) * m = (n + m) * (n + m + 1) / 2 := by
  have hm : 2 ∣ m * (m - 1) := by
    rcases m with _ | m
    · simp
    · simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
  have hn : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  have hnm : 2 ∣ (n + m) * (n + m + 1) := (Nat.even_mul_succ_self (n + m)).two_dvd
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  have h1 := Nat.mul_div_cancel' hm
  have h2 := Nat.mul_div_cancel' hn
  have h3 := Nat.mul_div_cancel' hnm
  calc 2 * (m * (m - 1) / 2 + n * (n + 1) / 2 + (n + 1) * m)
      = m * (m - 1) + n * (n + 1) + 2 * (n + 1) * m := by linarith
    _ = (n + m) * (n + m + 1) := by
        cases m with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; ring
    _ = 2 * ((n + m) * (n + m + 1) / 2) := h3.symm

lemma tri_succ (m : ℕ) : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  cases m with
  | zero => simp
  | succ k =>
    have h1 : 2 ∣ (k + 1) * k := by simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
    have h2 : 2 ∣ (k + 2) * (k + 1) := by
      simpa [mul_comm] using (Nat.even_mul_succ_self (k + 1)).two_dvd
    simp only [Nat.add_sub_cancel]
    rw [show k + 1 + 1 = k + 2 by omega]
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
    have ha := Nat.mul_div_cancel' h1
    have hb := Nat.mul_div_cancel' h2
    linarith

lemma le_tri (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  have h : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
  have ha := Nat.mul_div_cancel' h
  have h2 : 2 * k ≤ k * (k + 1) := by
    calc 2 * k = k * 2 := mul_comm _ _
      _ ≤ k * (k + 1) := by
          cases k with
          | zero => simp
          | succ t => exact Nat.mul_le_mul_left (t + 1) (by omega)
  omega

lemma summable_pow_tri {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (R : ℝ) (hR : 0 ≤ R) (k : ℕ) :
    Summable (fun m : ℕ => (m : ℝ) ^ k * r ^ (m * (m - 1) / 2) * R ^ m) := by
  have htend : Tendsto (fun M : ℕ => r ^ M * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const R
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hM' : r ^ M * R ≤ 1 / 2 := hM.le
  rw [← summable_nat_add_iff (2 * M + 1)]
  have hdom : Summable (fun j : ℕ => ((j + (2 * M + 1) : ℕ) : ℝ) ^ k * (1 / 2 : ℝ) ^ (j + (2 * M + 1))) :=
    (summable_nat_add_iff (2 * M + 1) (f := fun m : ℕ => (m : ℝ) ^ k * (1 / 2 : ℝ) ^ m)).2
      (summable_pow_mul_geometric_of_norm_lt_one k (by norm_num))
  refine .of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hdom
  set m := j + (2 * M + 1)
  have hm_ge : m * M ≤ m * (m - 1) / 2 := by
    have h2 : 2 * (m * M) ≤ m * (m - 1) := by
      have : 2 * M ≤ m - 1 := by omega
      nlinarith
    have hd : 2 ∣ m * (m - 1) := by
      cases m with
      | zero => simp
      | succ t => simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
    omega
  have hrpow : r ^ (m * (m - 1) / 2) ≤ (r ^ M) ^ m := by
    rw [← pow_mul, mul_comm M m]
    exact pow_le_pow_of_le_one hr0 hr1.le hm_ge
  have hprod : r ^ (m * (m - 1) / 2) * R ^ m ≤ (1 / 2 : ℝ) ^ m := by
    calc r ^ (m * (m - 1) / 2) * R ^ m
        ≤ (r ^ M) ^ m * R ^ m := mul_le_mul_of_nonneg_right hrpow (pow_nonneg hR m)
      _ = (r ^ M * R) ^ m := (mul_pow _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hM' m
  calc (m : ℝ) ^ k * r ^ (m * (m - 1) / 2) * R ^ m
      = (m : ℝ) ^ k * (r ^ (m * (m - 1) / 2) * R ^ m) := by ring
    _ ≤ (m : ℝ) ^ k * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hprod (by positivity)

noncomputable def aCoef (q : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) / qPochhammer q m

noncomputable def gFun (q z : ℂ) : ℂ :=
  ∑' m : ℕ, aCoef q m * z ^ m

lemma aCoef_norm_le {q : ℂ} {c : ℝ} (hc : 0 < c) (hlb : ∀ n, c ≤ ‖qPochhammer q n‖) (m : ℕ) :
    ‖aCoef q m‖ ≤ c⁻¹ * ‖q‖ ^ (m * (m - 1) / 2) := by
  unfold aCoef
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hlb m)) (by positivity)

lemma summable_aCoef_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable (fun m : ℕ => aCoef q m * z ^ m) := by
  obtain ⟨c, hc, hlb⟩ := qPoch_lb hq
  have hbase : Summable (fun m : ℕ => c⁻¹ * (‖q‖ ^ (m * (m - 1) / 2) * ‖z‖ ^ m)) := by
    have h0 := summable_pow_tri (norm_nonneg q) hq ‖z‖ (norm_nonneg z) 0
    simp only [pow_zero, one_mul] at h0
    exact h0.mul_left c⁻¹
  refine .of_norm_bounded hbase fun m => ?_
  rw [norm_mul, norm_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (aCoef_norm_le hc hlb m) (by positivity)

lemma summable_nat_aCoef_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable (fun m : ℕ => (m : ℂ) * aCoef q m * z ^ m) := by
  obtain ⟨c, hc, hlb⟩ := qPoch_lb hq
  refine .of_norm_bounded (g := fun m : ℕ => c⁻¹ * ((m : ℝ) ^ 1 * ‖q‖ ^ (m * (m - 1) / 2) * ‖z‖ ^ m))
    ((summable_pow_tri (norm_nonneg q) hq ‖z‖ (norm_nonneg z) 1).mul_left c⁻¹) fun m => ?_
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, pow_one]
  have ha := aCoef_norm_le hc hlb m
  have h1 : (m : ℝ) * ‖aCoef q m‖ * ‖z‖ ^ m ≤
      (m : ℝ) * (c⁻¹ * ‖q‖ ^ (m * (m - 1) / 2)) * ‖z‖ ^ m := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  linarith

lemma aCoef_recur {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    aCoef q (m + 1) * (1 - q ^ (m + 1)) = -(aCoef q m) * q ^ m := by
  unfold aCoef
  rw [qPoch_succ, show m + 1 - 1 = m by omega, tri_succ m]
  have hP : qPochhammer q m ≠ 0 := qPoch_ne_zero hq m
  have h1 : 1 - q ^ (m + 1) ≠ 0 := one_sub_pow_ne_zero hq (Nat.succ_pos m)
  field_simp [hP, h1]
  rw [pow_succ, pow_add]
  ring

lemma gFun_zero (q : ℂ) : gFun q 0 = 1 := by
  unfold gFun
  rw [tsum_eq_single 0]
  · simp [aCoef, qPochhammer]
  · intro m hm
    simp [zero_pow hm]

lemma gFun_recur {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    gFun q z = (1 - z) * gFun q (q * z) := by
  have hs1 : Summable (fun m : ℕ => aCoef q m * (q * z) ^ m) := summable_aCoef_mul_pow hq (q * z)
  have hs2 : Summable (fun m : ℕ => z * (aCoef q m * (q * z) ^ m)) := hs1.mul_left z
  have hs_z : Summable (fun m : ℕ => aCoef q m * z ^ m) := summable_aCoef_mul_pow hq z
  unfold gFun
  rw [sub_mul, one_mul, ← tsum_mul_left]
  rw [hs_z.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  have h0 : aCoef q 0 * z ^ 0 = aCoef q 0 * (q * z) ^ 0 := by simp
  rw [h0, add_sub_assoc]
  congr 1
  have hs1' : Summable (fun m : ℕ => aCoef q (m + 1) * (q * z) ^ (m + 1)) :=
    (summable_nat_add_iff 1).2 hs1
  rw [← hs1'.tsum_sub hs2]
  apply tsum_congr
  intro m
  have hr := aCoef_recur hq m
  rw [mul_pow, mul_pow, pow_succ z m, pow_succ q m]
  linear_combination hr * (z * z ^ m)

lemma gFun_iter {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) (N : ℕ) :
    gFun q z = (∏ j ∈ Finset.range N, (1 - z * q ^ j)) * gFun q (q ^ N * z) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.prod_range_succ, gFun_recur hq (q ^ N * z)]
    have h1 : q ^ N * z = z * q ^ N := mul_comm _ _
    have h2 : q * (z * q ^ N) = q ^ (N + 1) * z := by rw [pow_succ]; ring
    rw [h1, h2]; ring

lemma gFun_qpow_eq {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    gFun q q = qPochhammer q n * gFun q (q ^ (n + 1)) := by
  have h := gFun_iter hq q n
  have hprod : ∏ j ∈ Finset.range n, (1 - q * q ^ j) = qPochhammer q n := by
    unfold qPochhammer
    apply Finset.prod_congr rfl
    intro j _; rw [pow_succ']
  have hpow : q ^ n * q = q ^ (n + 1) := (pow_succ q n).symm
  rwa [hprod, hpow] at h

lemma hasDerivAt_gFun {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    HasDerivAt (gFun q) (∑' m : ℕ, (m : ℂ) * aCoef q m * z ^ (m - 1)) z := by
  obtain ⟨c, hc, hlb⟩ := qPoch_lb hq
  set R : ℝ := ‖z‖ + 1
  have hR : 0 ≤ R := by positivity
  let u : ℕ → ℝ := fun m =>
    if m = 0 then 0 else c⁻¹ * ((m : ℝ) ^ 1 * ‖q‖ ^ (m * (m - 1) / 2) * R ^ (m - 1))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hbase := (summable_pow_tri (norm_nonneg q) hq R hR 1).mul_left c⁻¹
    have hRpos : 0 < R := by linarith [norm_nonneg z]
    have hu_nn : ∀ m : ℕ, 0 ≤ u (m + 1) := fun m => by
      simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_one]
      positivity
    refine .of_nonneg_of_le hu_nn (fun m => ?_)
      (((summable_nat_add_iff 1).2 hbase).mul_left R⁻¹)
    simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show c⁻¹ * (↑(m + 1) ^ 1 * ‖q‖ ^ ((m + 1) * m / 2) * R ^ m) =
      R⁻¹ * (c⁻¹ * (↑(m + 1) ^ 1 * ‖q‖ ^ ((m + 1) * m / 2) * R ^ (m + 1))) by
        rw [pow_succ R m]; field_simp [hRpos.ne']]
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball 0 R)
    (g := fun m w => aCoef q m * w ^ m)
    (g' := fun m w => (m : ℂ) * aCoef q m * w ^ (m - 1))
    (y₀ := 0) hu Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected ?_ ?_ ?_ ?_ ?_
  · intro m y _
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (hasDerivAt_pow m y).const_mul (aCoef q m)
  · intro m y hy
    have hyn : ‖y‖ ≤ R := (mem_ball_zero_iff.1 hy).le
    cases m with
    | zero => simp [u]
    | succ k =>
      simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_one]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      have ha := aCoef_norm_le hc hlb (k + 1)
      have hpow : ‖y‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg y) hyn k
      calc ((k + 1 : ℕ) : ℝ) * ‖aCoef q (k + 1)‖ * ‖y‖ ^ k
          ≤ ((k + 1 : ℕ) : ℝ) * (c⁻¹ * ‖q‖ ^ ((k + 1) * k / 2)) * R ^ k := by
            apply mul_le_mul _ hpow (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left ha (by positivity)
        _ = c⁻¹ * (((k + 1 : ℕ) : ℝ) * ‖q‖ ^ ((k + 1) * k / 2) * R ^ k) := by ring
  · exact mem_ball_zero_iff.2 (by rw [norm_zero]; positivity)
  · exact summable_aCoef_mul_pow hq 0
  · exact mem_ball_zero_iff.2 (by linarith)

lemma gFun_continuous {q : ℂ} (hq : ‖q‖ < 1) : Continuous (gFun q) :=
  (fun z => (hasDerivAt_gFun hq z).differentiableAt) |> Differentiable.continuous

lemma gFun_deriv_continuous {q : ℂ} (hq : ‖q‖ < 1) : Continuous (deriv (gFun q)) := by
  have hdiff : Differentiable ℂ (gFun q) := fun z => (hasDerivAt_gFun hq z).differentiableAt
  exact (hdiff.analyticAt |> fun h => fun z => (h z).deriv.continuousAt) |> continuous_iff_continuousAt.2

lemma gFun_q_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : gFun q q ≠ 0 := by
  obtain ⟨c, hc, hlb⟩ := qPoch_lb hq
  have hlim : Tendsto (fun N : ℕ => ‖gFun q (q ^ (N + 1))‖) atTop (𝓝 1) := by
    have hq0 : Tendsto (fun N : ℕ => q ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
    have h := ((gFun_continuous hq).continuousAt.tendsto.comp hq0).norm
    simpa [gFun_zero] using h
  have hge : ∀ N : ℕ, c * ‖gFun q (q ^ (N + 1))‖ ≤ ‖gFun q q‖ := by
    intro N
    rw [gFun_qpow_eq hq N, norm_mul]
    exact mul_le_mul_of_nonneg_right (hlb N) (norm_nonneg _)
  have hpos : c ≤ ‖gFun q q‖ := le_of_tendsto (by simpa using hlim.const_mul c)
    (Eventually.of_forall hge)
  intro h0
  rw [h0, norm_zero] at hpos
  linarith

lemma gFun_qpow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : gFun q (q ^ (n + 1)) ≠ 0 := by
  intro h
  have := gFun_qpow_eq hq n
  rw [h, mul_zero] at this
  exact gFun_q_ne_zero hq this

lemma mul_deriv_gFun {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    z * deriv (gFun q) z = ∑' m : ℕ, (m : ℂ) * aCoef q m * z ^ m := by
  rw [(hasDerivAt_gFun hq z).deriv, ← tsum_mul_left]
  apply tsum_congr
  intro m
  cases m with
  | zero => simp
  | succ k => simp [pow_succ]; ring

lemma deriv_gFun_recur {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    deriv (gFun q) z = -gFun q (q * z) + (1 - z) * (q * deriv (gFun q) (q * z)) := by
  have hd1 : HasDerivAt (gFun q) (deriv (gFun q) z) z :=
    (hasDerivAt_gFun hq z).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
    have h := (hasDerivAt_id z).const_sub (1 : ℂ)
    exact h
  have hd3 : HasDerivAt (fun w : ℂ => gFun q (q * w)) (deriv (gFun q) (q * z) * q) z :=
    ((hasDerivAt_gFun hq (q * z)).differentiableAt.hasDerivAt).comp z
      (by simpa using (hasDerivAt_id z).const_mul q)
  have hprod : HasDerivAt (fun w : ℂ => (1 - w) * gFun q (q * w))
      ((-1) * gFun q (q * z) + (1 - z) * (deriv (gFun q) (q * z) * q)) z :=
    hd2.mul hd3
  have hd1' : HasDerivAt (fun w : ℂ => (1 - w) * gFun q (q * w)) (deriv (gFun q) z) z :=
    hd1.congr_of_eventuallyEq (Eventually.of_forall fun w => (gFun_recur hq w).symm)
  have hu := hd1'.unique hprod
  linear_combination hu

noncomputable def E1n (q : ℂ) (n : ℕ) : ℂ :=
  ∑' s : ℕ, q ^ ((s + 1) * (n + 1)) / (1 - q ^ (s + 1))

lemma summable_qpow_div {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) (hk : 1 ≤ k) :
    Summable (fun s : ℕ => q ^ ((s + 1) * k) / (1 - q ^ (s + 1))) := by
  set r := ‖q‖
  have h1r : 0 < 1 - r := sub_pos.2 hq
  refine .of_norm_bounded (g := fun s : ℕ => (1 - r)⁻¹ * r ^ (s + 1))
    (((summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective Nat.succ_injective).mul_left _)
    fun s => ?_
  rw [norm_div, norm_pow]
  have hden : 1 - r ≤ ‖1 - q ^ (s + 1)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (q ^ (s + 1))
    have h2 : r ^ (s + 1) ≤ r := pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero s)
    simp only [norm_one, norm_pow] at h1
    linarith
  have hnum : r ^ ((s + 1) * k) ≤ r ^ (s + 1) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right (s + 1) hk)
  rw [div_eq_mul_inv, mul_comm (1 - r)⁻¹]
  exact mul_le_mul hnum (inv_anti₀ h1r hden) (by positivity) (by positivity)

lemma summable_qpow_tail {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    Summable (fun j : ℕ => q ^ (n + 1 + j) / (1 - q ^ (n + 1 + j))) := by
  set r := ‖q‖
  have h1r : 0 < 1 - r := sub_pos.2 hq
  refine .of_norm_bounded (g := fun j : ℕ => (1 - r)⁻¹ * r ^ (n + 1 + j))
    (((summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective
      (fun a b h => by omega)).mul_left _) fun j => ?_
  rw [norm_div, norm_pow]
  have hden : 1 - r ≤ ‖1 - q ^ (n + 1 + j)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1 + j))
    have h2 : r ^ (n + 1 + j) ≤ r := pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
    simp only [norm_one, norm_pow] at h1
    linarith
  rw [div_eq_mul_inv, mul_comm (1 - r)⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ h1r hden) (by positivity)

lemma E1n_eq_tail {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    E1n q n = ∑' j : ℕ, q ^ (n + 1 + j) / (1 - q ^ (n + 1 + j)) := by
  let H : ℕ × ℕ → ℂ := fun p => q ^ ((p.1 + 1) * (n + 1 + p.2))
  have hH_summ : Summable H := by
    have hs1 : Summable (fun s : ℕ => ‖q‖ ^ (s + 1)) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective Nat.succ_injective
    have hs2 : Summable (fun j : ℕ => ‖q‖ ^ j) :=
      summable_geometric_of_lt_one (norm_nonneg q) hq
    have hprod : Summable (fun p : ℕ × ℕ => ‖q‖ ^ (p.1 + 1) * ‖q‖ ^ p.2) :=
      hs1.mul_of_nonneg hs2 (fun _ => by positivity) (fun _ => by positivity)
    refine .of_norm_bounded hprod fun ⟨s, j⟩ => ?_
    simp only [H, norm_pow, ← pow_add]
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    nlinarith
  have hlhs : ∑' p : ℕ × ℕ, H p = E1n q n := by
    rw [hH_summ.tsum_prod]
    unfold E1n
    apply tsum_congr
    intro s
    have hnorm : ‖q ^ (s + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero s)
    have heq : (fun j : ℕ => H (s, j)) =
        fun j : ℕ => q ^ ((s + 1) * (n + 1)) * (q ^ (s + 1)) ^ j := by
      funext j; simp only [H, ← pow_mul, ← pow_add]; congr 1; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm, div_eq_mul_inv]
  have hrhs : ∑' p : ℕ × ℕ, H p = ∑' j : ℕ, q ^ (n + 1 + j) / (1 - q ^ (n + 1 + j)) := by
    have hH_swap : Summable (fun p : ℕ × ℕ => H (Equiv.prodComm ℕ ℕ p)) :=
      hH_summ.comp_injective (Equiv.prodComm ℕ ℕ).injective
    rw [← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) H, hH_swap.tsum_prod]
    apply tsum_congr
    intro j
    have hnorm : ‖q ^ (n + 1 + j)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have heq : (fun s : ℕ => H (Equiv.prodComm ℕ ℕ (j, s))) =
        fun s : ℕ => q ^ (n + 1 + j) * (q ^ (n + 1 + j)) ^ s := by
      funext s; simp only [H, Equiv.prodComm_apply, Prod.swap_prod_mk, ← pow_mul, ← pow_add]
      congr 1; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm, div_eq_mul_inv]
  exact hlhs.symm.trans hrhs

lemma mul_deriv_gFun_qpow {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    q ^ (n + 1) * deriv (gFun q) (q ^ (n + 1)) = -gFun q (q ^ (n + 1)) * E1n q n := by
  let h : ℕ → ℂ := fun k => q ^ (n + 1 + k) * deriv (gFun q) (q ^ (n + 1 + k)) /
    gFun q (q ^ (n + 1 + k))
  have hstep : ∀ k : ℕ, h k = -(q ^ (n + 1 + k) / (1 - q ^ (n + 1 + k))) + h (k + 1) := by
    intro k
    have hg : gFun q (q ^ (n + 1 + k)) ≠ 0 := by
      rw [show n + 1 + k = n + k + 1 by omega]; exact gFun_qpow_ne_zero hq (n + k)
    have hg' : gFun q (q ^ (n + 1 + (k + 1))) ≠ 0 := by
      rw [show n + 1 + (k + 1) = n + k + 1 + 1 by omega]; exact gFun_qpow_ne_zero hq (n + k + 1)
    have h1 : 1 - q ^ (n + 1 + k) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
    have hrec := gFun_recur hq (q ^ (n + 1 + k))
    have hdrec := deriv_gFun_recur hq (q ^ (n + 1 + k))
    have hmulq : q * q ^ (n + 1 + k) = q ^ (n + 1 + (k + 1)) := by
      rw [← pow_succ']; congr 1
    rw [hmulq] at hrec hdrec
    simp only [h]
    rw [hrec, hdrec]
    field_simp [h1, hg']
    ring
  have hiter : ∀ N : ℕ,
      h 0 = h N - ∑ j ∈ Finset.range N, q ^ (n + 1 + j) / (1 - q ^ (n + 1 + j)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, hstep N, Finset.sum_range_succ]
      ring
  have hlim_h : Tendsto h atTop (𝓝 0) := by
    have hq0 : Tendsto (fun N : ℕ => q ^ (n + 1 + N)) atTop (𝓝 0) := by
      have hcomp := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat (n + 1))
      exact hcomp.congr fun N => by dsimp only [Function.comp_apply]; rw [add_comm]
    have hd0 : Tendsto (fun N : ℕ => deriv (gFun q) (q ^ (n + 1 + N))) atTop
        (𝓝 (deriv (gFun q) 0)) :=
      ((gFun_deriv_continuous hq).continuousAt.tendsto).comp hq0
    have hnum : Tendsto (fun N : ℕ => q ^ (n + 1 + N) * deriv (gFun q) (q ^ (n + 1 + N)))
        atTop (𝓝 0) := by
      have hm := hq0.mul hd0
      rw [zero_mul] at hm; exact hm
    have hden : Tendsto (fun N : ℕ => gFun q (q ^ (n + 1 + N))) atTop (𝓝 1) := by
      have hg := ((gFun_continuous hq).continuousAt.tendsto).comp hq0
      rw [gFun_zero] at hg; exact hg
    have hd := hnum.div hden one_ne_zero
    rw [zero_div] at hd; exact hd
  have hlim_s : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, q ^ (n + 1 + j) / (1 - q ^ (n + 1 + j)))
      atTop (𝓝 (E1n q n)) := by
    rw [E1n_eq_tail hq n]
    exact (summable_qpow_tail hq n).hasSum.tendsto_sum_nat
  have hh0 : h 0 = -E1n q n := by
    have hlim : Tendsto (fun N : ℕ =>
        h N - ∑ j ∈ Finset.range N, q ^ (n + 1 + j) / (1 - q ^ (n + 1 + j)))
        atTop (𝓝 (-E1n q n)) := by simpa using hlim_h.sub hlim_s
    have hconst : Tendsto (fun _ : ℕ => h 0) atTop (𝓝 (-E1n q n)) :=
      hlim.congr (fun N => (hiter N).symm)
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  have hg0 : gFun q (q ^ (n + 1)) ≠ 0 := gFun_qpow_ne_zero hq n
  simp only [h, add_zero] at hh0
  field_simp [hg0] at hh0
  linear_combination hh0

lemma key_identity {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' n : ℕ,
      (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 *
        ((n : ℂ) + E1n q n) = 0 := by
  obtain ⟨c, hc, hlb⟩ := qPoch_lb hq
  let F : ℕ × ℕ → ℂ := fun p =>
    ((p.1 : ℂ) - (p.2 : ℂ)) * (-1 : ℂ) ^ (p.1 + p.2) *
      q ^ ((p.1 + p.2) * (p.1 + p.2 + 1) / 2) /
      (qPochhammer q p.1 * qPochhammer q p.2)
  have hF_summ : Summable F := by
    have hr0 : 0 ≤ ‖q‖ := norm_nonneg q
    have hs1 : Summable (fun n : ℕ => (n : ℝ) * ‖q‖ ^ n) :=
      by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hq)
    have hs0 : Summable (fun n : ℕ => ‖q‖ ^ n) := summable_geometric_of_lt_one hr0 hq
    have hdom1 : Summable (fun p : ℕ × ℕ => (p.1 : ℝ) * ‖q‖ ^ p.1 * ‖q‖ ^ p.2) :=
      hs1.mul_of_nonneg hs0 (fun _ => by positivity) (fun _ => by positivity)
    have hdom2 : Summable (fun p : ℕ × ℕ => ‖q‖ ^ p.1 * ((p.2 : ℝ) * ‖q‖ ^ p.2)) :=
      hs0.mul_of_nonneg hs1 (fun _ => by positivity) (fun _ => by positivity)
    refine .of_norm_bounded ((hdom1.add hdom2).mul_left (c⁻¹ * c⁻¹)) fun ⟨n, m⟩ => ?_
    simp only [F, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      div_eq_mul_inv, mul_inv, norm_inv]
    have hdiff : ‖(n : ℂ) - (m : ℂ)‖ ≤ (n : ℝ) + (m : ℝ) := by
      simpa using norm_sub_le (n : ℂ) (m : ℂ)
    have hpow : ‖q‖ ^ ((n + m) * (n + m + 1) / 2) ≤ ‖q‖ ^ (n + m) :=
      pow_le_pow_of_le_one hr0 hq.le (le_tri (n + m))
    have hinv1 : ‖qPochhammer q n‖⁻¹ ≤ c⁻¹ := inv_anti₀ hc (hlb n)
    have hinv2 : ‖qPochhammer q m‖⁻¹ ≤ c⁻¹ := inv_anti₀ hc (hlb m)
    have h1 : ‖(n : ℂ) - (m : ℂ)‖ * ‖q‖ ^ ((n + m) * (n + m + 1) / 2) ≤
        ((n : ℝ) + (m : ℝ)) * ‖q‖ ^ (n + m) :=
      mul_le_mul hdiff hpow (by positivity) (by positivity)
    have h2 : ‖qPochhammer q n‖⁻¹ * ‖qPochhammer q m‖⁻¹ ≤ c⁻¹ * c⁻¹ :=
      mul_le_mul hinv1 hinv2 (by positivity) (by positivity)
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [pow_add] at h3
    linarith
  have hS_zero : ∑' p : ℕ × ℕ, F p = 0 := by
    have hswap : ∑' p : ℕ × ℕ, F p = ∑' p : ℕ × ℕ, F (Equiv.prodComm ℕ ℕ p) :=
      (Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) F).symm
    have hneg : ∀ p : ℕ × ℕ, F (Equiv.prodComm ℕ ℕ p) = -F p := by
      intro ⟨n, m⟩
      simp only [F, Equiv.prodComm_apply, Prod.swap_prod_mk, add_comm m n,
        mul_comm (qPochhammer q m) (qPochhammer q n)]
      ring
    simp_rw [hneg] at hswap
    rw [tsum_neg] at hswap
    have h2 : (2 : ℂ) * ∑' p : ℕ × ℕ, F p = 0 := by linear_combination hswap
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [hF_summ.tsum_prod] at hS_zero
  have hinner : ∀ n : ℕ, ∑' m : ℕ, F (n, m) =
      gFun q q * ((-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 *
        ((n : ℂ) + E1n q n)) := by
    intro n
    have hterm : ∀ m : ℕ, F (n, m) =
        ((-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / qPochhammer q n) *
          ((n : ℂ) * (aCoef q m * (q ^ (n + 1)) ^ m) -
           (m : ℂ) * aCoef q m * (q ^ (n + 1)) ^ m) := by
      intro m
      simp only [F, aCoef]
      rw [← tri_add m n, pow_add, pow_add, pow_add, ← pow_mul]
      have hPn : qPochhammer q n ≠ 0 := qPoch_ne_zero hq n
      have hPm : qPochhammer q m ≠ 0 := qPoch_ne_zero hq m
      field_simp [hPn, hPm]
    simp_rw [hterm]
    rw [tsum_mul_left]
    have hs1 := (summable_aCoef_mul_pow hq (q ^ (n + 1))).mul_left (n : ℂ)
    have hs2 := summable_nat_aCoef_mul_pow hq (q ^ (n + 1))
    rw [hs1.tsum_sub hs2, tsum_mul_left, ← mul_deriv_gFun hq (q ^ (n + 1)),
      mul_deriv_gFun_qpow hq n]
    change _ * ((n : ℂ) * gFun q (q ^ (n + 1)) - -gFun q (q ^ (n + 1)) * E1n q n) = _
    have hg := gFun_qpow_eq hq n
    have hPn : qPochhammer q n ≠ 0 := qPoch_ne_zero hq n
    have hgval : gFun q (q ^ (n + 1)) = gFun q q / qPochhammer q n := by
      field_simp [hPn]; linear_combination -hg
    rw [hgval]
    field_simp [hPn]
    ring
  simp_rw [hinner] at hS_zero
  rw [tsum_mul_left] at hS_zero
  exact (mul_eq_zero.1 hS_zero).resolve_left (gFun_q_ne_zero hq)

lemma E1n_succ {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    E1n q (n + 1) = E1n q n - q ^ (n + 1) / (1 - q ^ (n + 1)) := by
  have hs1 := summable_qpow_div hq (n + 1) (Nat.succ_pos n)
  have hs2 := summable_qpow_div hq (n + 2) (Nat.succ_pos (n + 1))
  have hdiff : E1n q n - E1n q (n + 1) = q ^ (n + 1) / (1 - q ^ (n + 1)) := by
    unfold E1n
    rw [← hs1.tsum_sub hs2]
    have hterm : ∀ s : ℕ,
        q ^ ((s + 1) * (n + 1)) / (1 - q ^ (s + 1)) -
          q ^ ((s + 1) * (n + 2)) / (1 - q ^ (s + 1)) =
          q ^ (n + 1) * (q ^ (n + 1)) ^ s := by
      intro s
      have h1 : 1 - q ^ (s + 1) ≠ 0 := one_sub_pow_ne_zero hq (Nat.succ_pos s)
      have he1 : q ^ ((s + 1) * (n + 2)) = q ^ ((s + 1) * (n + 1)) * q ^ (s + 1) := by
        rw [← pow_add]; congr 1
      have he2 : q ^ (n + 1) * (q ^ (n + 1)) ^ s = q ^ ((s + 1) * (n + 1)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [he1, he2]
      field_simp [h1]
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)), div_eq_mul_inv]
  linear_combination -hdiff

lemma E1n_formula {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    eisensteinE1 q + 2 * ∑ j ∈ Finset.range n, (1 + q ^ (j + 1)) / (1 - q ^ (j + 1)) =
      (6 * (n : ℂ) + 1) - 4 * ((n : ℂ) + E1n q n) := by
  induction n with
  | zero =>
    simp [eisensteinE1, E1n]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, E1n_succ hq n]
    have h1 : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_ne_zero hq (Nat.succ_pos n)
    push_cast
    field_simp [h1]
    ring

lemma summable_main_coeff {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 * ((n : ℂ) ^ k)) := by
  obtain ⟨c, hc, hlb⟩ := qPoch_lb hq
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ k * ‖q‖ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq)
  refine .of_norm_bounded (hs.mul_left (c⁻¹ * c⁻¹)) fun n => ?_
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_pow, Complex.norm_natCast, div_eq_mul_inv]
  have hinv : (‖qPochhammer q n‖ ^ 2)⁻¹ ≤ c⁻¹ * c⁻¹ := by
    rw [sq, mul_inv]
    exact mul_le_mul (inv_anti₀ hc (hlb n)) (inv_anti₀ hc (hlb n)) (by positivity) (by positivity)
  have hpow : ‖q‖ ^ (n * (n + 1) / 2) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_tri n)
  calc ‖q‖ ^ (n * (n + 1) / 2) * (‖qPochhammer q n‖ ^ 2)⁻¹ * (n : ℝ) ^ k
      = (‖qPochhammer q n‖ ^ 2)⁻¹ * ((n : ℝ) ^ k * ‖q‖ ^ (n * (n + 1) / 2)) := by ring
    _ ≤ (c⁻¹ * c⁻¹) * ((n : ℝ) ^ k * ‖q‖ ^ n) :=
        mul_le_mul hinv (mul_le_mul_of_nonneg_left hpow (by positivity))
          (by positivity) (by positivity)

lemma E1n_bdd {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖E1n q n‖ ≤ B := by
  have h1r : 0 < 1 - ‖q‖ := sub_pos.2 hq
  refine ⟨(1 - ‖q‖)⁻¹ * ((1 - ‖q‖)⁻¹), by positivity, fun n => ?_⟩
  unfold E1n
  have hs := summable_qpow_div hq (n + 1) (Nat.succ_pos n)
  have hgeom : Summable (fun s : ℕ => ‖q‖ ^ (s + 1)) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective Nat.succ_injective
  calc ‖∑' s : ℕ, q ^ ((s + 1) * (n + 1)) / (1 - q ^ (s + 1))‖
      ≤ ∑' s : ℕ, ‖q ^ ((s + 1) * (n + 1)) / (1 - q ^ (s + 1))‖ :=
        norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' s : ℕ, (1 - ‖q‖)⁻¹ * ‖q‖ ^ (s + 1) := by
        apply hs.norm.tsum_le_tsum _ (hgeom.mul_left _)
        intro s
        rw [norm_div, norm_pow, div_eq_mul_inv, mul_comm (1 - ‖q‖)⁻¹]
        have hden : 1 - ‖q‖ ≤ ‖1 - q ^ (s + 1)‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) (q ^ (s + 1))
          have h2 : ‖q‖ ^ (s + 1) ≤ ‖q‖ :=
            pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero s)
          simp only [norm_one, norm_pow] at h1
          linarith
        have hnum : ‖q‖ ^ ((s + 1) * (n + 1)) ≤ ‖q‖ ^ (s + 1) :=
          pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_mul_of_pos_right (s + 1) (Nat.succ_pos n))
        exact mul_le_mul hnum (inv_anti₀ h1r hden) (by positivity) (by positivity)
    _ = (1 - ‖q‖)⁻¹ * ∑' s : ℕ, ‖q‖ ^ (s + 1) := tsum_mul_left
    _ ≤ (1 - ‖q‖)⁻¹ * ∑' s : ℕ, ‖q‖ ^ s := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hgeom.tsum_le_tsum (fun s =>
          pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.le_succ s))
          (summable_geometric_of_lt_one (norm_nonneg q) hq)
    _ = (1 - ‖q‖)⁻¹ * (1 - ‖q‖)⁻¹ := by
        rw [tsum_geometric_of_lt_one (norm_nonneg q) hq]

end OMA.S_arxiv_2012_00062_Aux

open OMA.S_arxiv_2012_00062_Aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_00062.main := by
  intro q hq
  unfold G1
  simp_rw [E1n_formula hq]
  have hs0 : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2) := by
    simpa using summable_main_coeff hq 0
  have hs1 : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 * (n : ℂ)) := by
    simpa using summable_main_coeff hq 1
  have hsR : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 * (6 * (n : ℂ) + 1)) := by
    have : (fun n : ℕ =>
        (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 * (6 * (n : ℂ) + 1)) =
      fun n => 6 * ((-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 * (n : ℂ)) +
        (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 := by
      funext n; ring
    rw [this]; exact (hs1.mul_left 6).add hs0
  have hsE : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 * E1n q n) := by
    obtain ⟨B, hB, hlb⟩ := E1n_bdd hq
    refine .of_norm_bounded (hs0.norm.mul_left B) fun n => ?_
    rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hlb n) (norm_nonneg _)
  have hsK : Summable (fun n : ℕ =>
      (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 * ((n : ℂ) + E1n q n)) := by
    have : (fun n : ℕ =>
        (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 * ((n : ℂ) + E1n q n)) =
      fun n => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 * (n : ℂ) +
        (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 * E1n q n := by
      funext n; ring
    rw [this]; exact hs1.add hsE
  have hsplit : (fun n : ℕ =>
      (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 *
        (6 * (n : ℂ) + 1 - 4 * ((n : ℂ) + E1n q n))) =
    fun n => (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 * (6 * (n : ℂ) + 1) -
      4 * ((-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (qPochhammer q n) ^ 2 * ((n : ℂ) + E1n q n)) := by
    funext n; ring
  rw [hsplit, hsR.tsum_sub (hsK.mul_left 4), tsum_mul_left, key_identity hq, mul_zero, sub_zero]
