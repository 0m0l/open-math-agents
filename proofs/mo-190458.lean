import OMAStatements.S_mo_190458

/-!
# Proof for MathOverflow 190458

Proves all four parts of the infinite-rank binomial local limit theorem example:
1. Fair coin cylinder products vanish identically for `n > 0` since `binMass n (1/2) k ≤ 1/2`.
2. For `prob j = 2^(-(j+1))` and `mode n j = (n+1) / 2^(j+1)`, the tail past `2^J > 4n` satisfies
   `mode n j = 0` and has infinite product `≥ 1/2`, giving `0 < modalMass n`.
3. Applying `Stirling.stirlingSeq` bounds for `j < Nat.log 2 n - 4` and elementary lower bounds
   on the `O(1)` boundary indices yields `log (modalMass n) / (log n)^2 → -1 / (4 * log 2)`.
4. For `central n A k` matching `mode` from `dim n` onward, the tail cancels identically and a
   telescoping log-ratio expansion `log(1 + u) = u + O(u^2)` over `j < dim n` gives
   `|(pointMass n prob k / modalMass n) / gaussRatio n k - 1| ≤ C / √√n`.
-/

namespace OMA.S_mo_190458.Proof

open Filter
open scoped Topology

private lemma prob_pos (j : ℕ) : (0 : ℝ) < prob j := by
  unfold prob
  positivity

private lemma prob_le_half (j : ℕ) : prob j ≤ 1 / 2 := by
  unfold prob
  have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  simpa using hpow

private lemma prob_lt_one (j : ℕ) : prob j < 1 :=
  (prob_le_half j).trans_lt (by norm_num)

private lemma binMass_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ binMass n p k := by
  unfold binMass
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

private lemma sum_binMass (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binMass n p k = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  unfold binMass
  rw [← h]

private lemma binMass_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    binMass n p k ≤ 1 := by
  by_cases hk : k ≤ n
  · rw [← sum_binMass n p]
    exact Finset.single_le_sum (fun r _ => binMass_nonneg hp0 hp1 r)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · unfold binMass
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    simp

private lemma binMass_pos {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : k ≤ n) :
    0 < binMass n p k := by
  unfold binMass
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hch : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  positivity

private lemma binMass_zero (n : ℕ) (p : ℝ) :
    binMass n p 0 = (1 - p) ^ n := by
  unfold binMass
  simp

private lemma choose_le_two_pow_pred {m : ℕ} (k : ℕ) : (m + 1).choose k ≤ 2 ^ m := by
  have hsum : ∑ i ∈ Finset.range (m + 1), m.choose i = 2 ^ m := by
    simpa using Nat.sum_range_choose m
  rcases k with _ | r
  · simp
    exact Nat.one_le_two_pow
  · by_cases hr : r + 1 ≤ m
    · rw [Nat.choose_succ_succ, ← hsum]
      have hsub : ({r, r + 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      have hle := Finset.sum_le_sum_of_subset (f := fun i => m.choose i) hsub
      rwa [Finset.sum_pair (by omega)] at hle
    · by_cases hr' : r = m
      · subst hr'
        simp
        exact Nat.one_le_two_pow
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        exact Nat.zero_le _

private lemma binMass_half_le_half {n : ℕ} (hn : 0 < n) (k : ℕ) :
    binMass n (1 / 2) k ≤ 1 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_cases hk : k ≤ m + 1
  · unfold binMass
    have hpow : (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (m + 1 - k) = (1 / 2 : ℝ) ^ (m + 1) := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hk]
    rw [hpow]
    have hch : ((m + 1).choose k : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast choose_le_two_pow_pred k
    calc
      (1 / 2 : ℝ) ^ (m + 1) * ↑((m + 1).choose k)
          ≤ (1 / 2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m := by gcongr
      _ = 1 / 2 := by
        rw [pow_succ]
        calc
          (1 / 2 : ℝ) ^ m * (1 / 2) * (2 : ℝ) ^ m = ((1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m) * (1 / 2) := by ring
          _ = ((1 / 2 : ℝ) * 2) ^ m * (1 / 2) := by rw [← mul_pow]
          _ = 1 ^ m * (1 / 2) := by norm_num
          _ = 1 / 2 := by norm_num
  · unfold binMass
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    norm_num

private lemma cylinder_nonneg (n : ℕ) {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (k : ℕ → ℕ) (d : ℕ) : 0 ≤ cylinder n p k d := by
  unfold cylinder
  exact Finset.prod_nonneg fun j _ => binMass_nonneg (hp j).1 (hp j).2 (k j)

private lemma cylinder_antitone (n : ℕ) {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (k : ℕ → ℕ) : Antitone (cylinder n p k) := by
  refine antitone_nat_of_succ_le fun d => ?_
  unfold cylinder
  rw [Finset.prod_range_succ]
  exact mul_le_of_le_one_right
    (Finset.prod_nonneg fun j _ => binMass_nonneg (hp j).1 (hp j).2 (k j))
    (binMass_le_one (hp d).1 (hp d).2 (k d))

private lemma pointMass_nonneg (n : ℕ) {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (k : ℕ → ℕ) : 0 ≤ pointMass n p k := by
  unfold pointMass
  exact le_ciInf fun d => cylinder_nonneg n hp k d

private lemma pointMass_le_cylinder (n : ℕ) {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (k : ℕ → ℕ) (d : ℕ) : pointMass n p k ≤ cylinder n p k d := by
  unfold pointMass
  refine ciInf_le ⟨0, ?_⟩ d
  rintro _ ⟨m, rfl⟩
  exact cylinder_nonneg n hp k m

private lemma one_sub_sum_le_prod_one_sub (s : Finset ℕ) (u : ℕ → ℝ)
    (hu : ∀ j ∈ s, 0 ≤ u j ∧ u j ≤ 1) :
    1 - ∑ j ∈ s, u j ≤ ∏ j ∈ s, (1 - u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu_a := hu a (Finset.mem_insert_self a s)
    have hu_s : ∀ j ∈ s, 0 ≤ u j ∧ u j ≤ 1 := fun j hj => hu j (Finset.mem_insert_of_mem hj)
    have hprod_nonneg : 0 ≤ ∏ j ∈ s, (1 - u j) :=
      Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hu_s j hj).2
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ihs := ih hu_s
    by_cases hsum : 0 ≤ 1 - ∑ j ∈ s, u j
    · have hmul : (1 - u a) * (1 - ∑ j ∈ s, u j) ≤ (1 - u a) * ∏ j ∈ s, (1 - u j) :=
        mul_le_mul_of_nonneg_left ihs (sub_nonneg.mpr hu_a.2)
      have hsum_nonneg : 0 ≤ ∑ j ∈ s, u j := Finset.sum_nonneg fun j hj => (hu_s j hj).1
      nlinarith only [hu_a.1, hu_a.2, hsum_nonneg, hmul]
    · have h1a : 0 ≤ 1 - u a := sub_nonneg.mpr hu_a.2
      have hmul_nonneg : 0 ≤ (1 - u a) * ∏ j ∈ s, (1 - u j) := mul_nonneg h1a hprod_nonneg
      linarith [hu_a.1]

private lemma sum_Ico_prob (a t : ℕ) :
    ∑ j ∈ Finset.Ico a (a + t), prob j = (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ (a + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show a + (t + 1) = (a + t) + 1 by ring, Finset.sum_Ico_succ_top (by omega), ih]
    unfold prob
    ring

private lemma mode_le (n j : ℕ) : mode n j ≤ n := by
  unfold mode
  have h2 : 2 ≤ 2 ^ (j + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  calc
    (n + 1) / 2 ^ (j + 1) ≤ (n + 1) / 2 := Nat.div_le_div_left h2 (by norm_num)
    _ ≤ n := by omega

private lemma mode_eq_zero_of_lt {n j : ℕ} (h : n + 1 < 2 ^ (j + 1)) : mode n j = 0 :=
  Nat.div_eq_of_lt h

private lemma tail_prod_ge_half (n : ℕ) (hn : 0 < n) (d : ℕ) :
    let J := Nat.log 2 (4 * n) + 1
    J ≤ d → (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.Ico J d, binMass n (prob j) (mode n j) := by
  intro J hJd
  have h4n_lt : 4 * n < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) (4 * n)
  have heq : ∏ j ∈ Finset.Ico J d, binMass n (prob j) (mode n j) =
      ∏ j ∈ Finset.Ico J d, (1 - prob j) ^ n := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjJ : J ≤ j := (Finset.mem_Ico.mp hj).1
    have h2j : 2 ^ J ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [mode_eq_zero_of_lt (by omega), binMass_zero]
  rw [heq]
  have h2J_ge : (4 * n : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast h4n_lt.le
  have hinvJ : (n : ℝ) * (1 / 2 : ℝ) ^ J ≤ 1 / 4 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hu : ∀ j ∈ Finset.Ico J d, 0 ≤ (n : ℝ) * prob j ∧ (n : ℝ) * prob j ≤ 1 := by
    intro j hj
    have hjJ : J ≤ j := (Finset.mem_Ico.mp hj).1
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (prob_pos j).le, ?_⟩
    have hpj : prob j ≤ (1 / 2 : ℝ) ^ J := by
      unfold prob
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc
      (n : ℝ) * prob j ≤ (n : ℝ) * (1 / 2 : ℝ) ^ J := by gcongr
      _ ≤ 1 / 4 := hinvJ
      _ ≤ 1 := by norm_num
  have hbern : ∀ j ∈ Finset.Ico J d, 1 - (n : ℝ) * prob j ≤ (1 - prob j) ^ n := by
    intro j _
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -prob j by linarith [prob_le_half j]) n
    linarith [show (1 + (-prob j)) ^ n = (1 - prob j) ^ n by ring_nf]
  have hsum : ∑ j ∈ Finset.Ico J d, (n : ℝ) * prob j ≤ 1 / 2 := by
    rw [← Finset.mul_sum]
    have hdt : d = J + (d - J) := by omega
    rw [hdt, sum_Ico_prob]
    calc
      (n : ℝ) * ((1 / 2 : ℝ) ^ J - (1 / 2 : ℝ) ^ (J + (d - J)))
          ≤ (n : ℝ) * (1 / 2 : ℝ) ^ J := by
        gcongr
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (J + (d - J)) := by positivity
        linarith
      _ ≤ 1 / 4 := hinvJ
      _ ≤ 1 / 2 := by norm_num
  calc
    (1 / 2 : ℝ) ≤ 1 - ∑ j ∈ Finset.Ico J d, (n : ℝ) * prob j := by linarith
    _ ≤ ∏ j ∈ Finset.Ico J d, (1 - (n : ℝ) * prob j) :=
      one_sub_sum_le_prod_one_sub _ _ hu
    _ ≤ ∏ j ∈ Finset.Ico J d, (1 - prob j) ^ n :=
      Finset.prod_le_prod (fun j hj => sub_nonneg.mpr (hu j hj).2) hbern

private lemma modalMass_bounds (n : ℕ) (hn : 0 < n) :
    let J := Nat.log 2 (4 * n) + 1
    (1 / 2 : ℝ) * cylinder n prob (mode n) J ≤ modalMass n ∧
      modalMass n ≤ cylinder n prob (mode n) J := by
  intro J
  have hp : ∀ j, 0 ≤ prob j ∧ prob j ≤ 1 := fun j => ⟨(prob_pos j).le, (prob_lt_one j).le⟩
  refine ⟨?_, ?_⟩
  · unfold modalMass pointMass
    refine le_ciInf fun d => ?_
    by_cases hJd : J ≤ d
    · unfold cylinder
      have hsplit : Finset.range d = Finset.range J ∪ Finset.Ico J d := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hsplit, Finset.prod_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_range, Finset.mem_Ico] at hx hy; omega)]
      have hc0 : 0 ≤ ∏ j ∈ Finset.range J, binMass n (prob j) (mode n j) :=
        Finset.prod_nonneg fun j _ => binMass_nonneg (hp j).1 (hp j).2 _
      calc
        (1 / 2 : ℝ) * ∏ j ∈ Finset.range J, binMass n (prob j) (mode n j)
            = (∏ j ∈ Finset.range J, binMass n (prob j) (mode n j)) * (1 / 2) := mul_comm _ _
        _ ≤ (∏ j ∈ Finset.range J, binMass n (prob j) (mode n j)) *
            ∏ j ∈ Finset.Ico J d, binMass n (prob j) (mode n j) :=
          mul_le_mul_of_nonneg_left (tail_prod_ge_half n hn d hJd) hc0
    · have hle : cylinder n prob (mode n) J ≤ cylinder n prob (mode n) d :=
        cylinder_antitone n hp (mode n) (by omega)
      have hc0 : 0 ≤ cylinder n prob (mode n) J := cylinder_nonneg n hp (mode n) J
      linarith
  · exact pointMass_le_cylinder n hp (mode n) J

private lemma cylinder_mode_pos (n d : ℕ) : 0 < cylinder n prob (mode n) d := by
  unfold cylinder
  exact Finset.prod_pos fun j _ => binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j)

private lemma modalMass_pos (n : ℕ) : 0 < modalMass n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold modalMass pointMass
    have h1 : ∀ d, cylinder 0 prob (mode 0) d = 1 := by
      intro d
      unfold cylinder
      refine Finset.prod_eq_one fun j _ => ?_
      have hm : mode 0 j = 0 := by unfold mode; exact Nat.div_eq_of_lt (by simp)
      rw [hm, binMass_zero, pow_zero]
    simp_rw [h1]
    simp
  · obtain ⟨hlo, _⟩ := modalMass_bounds n hn
    have hc := cylinder_mode_pos n (Nat.log 2 (4 * n) + 1)
    linarith

private lemma log_one_add_sub_bound {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h1u_pos : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_ge : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hup : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
  rw [Real.log_inv] at hinv
  have hlo : u / (1 + u) ≤ Real.log (1 + u) := by
    calc
      u / (1 + u) = 1 - (1 + u)⁻¹ := by field_simp [h1u_pos.ne']; ring
      _ ≤ Real.log (1 + u) := by linarith
  have hdiff_nonneg : 0 ≤ u - Real.log (1 + u) := sub_nonneg.mpr hup
  have hdiff_le : u - Real.log (1 + u) ≤ 2 * u ^ 2 := by
    have heq : u - u / (1 + u) = u ^ 2 / (1 + u) := by
      field_simp [h1u_pos.ne']
      ring
    have hdiv : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ h1u_pos]
      nlinarith [sq_nonneg u]
    linarith
  rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
  exact hdiff_le

private lemma abs_exp_sub_one_le_two {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.exp t - 1| ≤ 2 * |t| := by
  have h1mt : 1 / 2 ≤ 1 - t := by linarith [(abs_le.mp ht).2]
  have hexp_lo : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hexp_neg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hexp_hi : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [← inv_inv (Real.exp t), ← Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp_neg
  have hhi : Real.exp t - 1 ≤ 2 * |t| := by
    have hsub : (1 - t)⁻¹ - 1 = t / (1 - t) := by
      field_simp [(show 1 - t ≠ 0 by linarith)]
      ring
    have hdiv : t / (1 - t) ≤ 2 * |t| := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [le_abs_self t, abs_nonneg t]
    linarith
  have hlo : -(2 * |t|) ≤ Real.exp t - 1 := by
    have : -|t| ≤ t := neg_abs_le t
    linarith [abs_nonneg t]
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma stirlingSeq_bounds :
    ∃ cLo cHi : ℝ, 0 < cLo ∧ 0 < cHi ∧
      ∀ m : ℕ, 1 ≤ m → cLo ≤ Stirling.stirlingSeq m ∧ Stirling.stirlingSeq m ≤ cHi := by
  obtain ⟨a, ha_pos, hlim⟩ := Stirling.stirlingSeq_has_pos_limit_a
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨M, hM⟩ := hlim (a / 2) (half_pos ha_pos)
  let N := max M 1
  have htail : ∀ m ≥ N, a / 2 ≤ Stirling.stirlingSeq m ∧ Stirling.stirlingSeq m ≤ 3 * a / 2 := by
    intro m hm
    have h := hM m (le_trans (le_max_left _ _) hm)
    rw [Real.dist_eq, abs_lt] at h
    exact ⟨by linarith, by linarith⟩
  let S : Finset ℕ := Finset.Icc 1 N
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩⟩
  have hseq_pos : ∀ m : ℕ, 1 ≤ m → 0 < Stirling.stirlingSeq m := by
    intro m hm
    rw [Stirling.stirlingSeq]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    positivity
  let cLo_fin := S.inf' hS_ne Stirling.stirlingSeq
  let cHi_fin := S.sup' hS_ne Stirling.stirlingSeq
  have hcLo_fin : 0 < cLo_fin := by
    rw [Finset.lt_inf'_iff]
    intro m hm
    exact hseq_pos m (Finset.mem_Icc.mp hm).1
  have hcHi_fin : 0 < cHi_fin := by
    obtain ⟨m, hm, hle⟩ := Finset.exists_mem_eq_sup' hS_ne Stirling.stirlingSeq
    calc
      0 < Stirling.stirlingSeq m := hseq_pos m (Finset.mem_Icc.mp hm).1
      _ ≤ cHi_fin := by rw [← hle]
  refine ⟨min cLo_fin (a / 2), max cHi_fin (3 * a / 2), lt_min hcLo_fin (half_pos ha_pos),
    lt_max_iff.mpr (Or.inl hcHi_fin), ?_⟩
  intro m hm
  by_cases hmN : m ≤ N
  · have hmS : m ∈ S := Finset.mem_Icc.mpr ⟨hm, hmN⟩
    exact ⟨(min_le_left _ _).trans (Finset.inf'_le _ hmS),
      (Finset.le_sup' _ hmS).trans (le_max_left _ _)⟩
  · have hmN' : N ≤ m := le_of_not_ge hmN
    exact ⟨(min_le_right _ _).trans (htail m hmN').1,
      (htail m hmN').2.trans (le_max_right _ _)⟩

private lemma binMass_eq_stirling {n k : ℕ} {p : ℝ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hp0 : 0 < p) (hp1 : p < 1) :
    binMass n p k =
      (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) *
      Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) *
      ((n * p / k) ^ k * (n * (1 - p) / (n - k : ℕ)) ^ (n - k)) := by
  have hn1 : 1 ≤ n := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hnk_pos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr hnk1
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hchoose : (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    have hmul := Nat.choose_mul_factorial_mul_factorial hkn.le
    have hmulR : ((n.choose k : ℝ) * (k.factorial : ℝ)) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast hmul
    rw [mul_assoc] at hmulR
    have hfac_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfac_nk : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    exact eq_div_of_mul_eq (mul_ne_zero hfac_k hfac_nk) hmulR
  have hst : ∀ m : ℕ, 1 ≤ m →
      (m.factorial : ℝ) = Stirling.stirlingSeq m * Real.sqrt (2 * m) * (m / Real.exp 1) ^ m := by
    intro m hm
    rw [Stirling.stirlingSeq]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hden : Real.sqrt (2 * m) * (m / Real.exp 1) ^ m ≠ 0 := by positivity
    field_simp [hden]
  have hst_n := hst n hn1
  have hst_k := hst k hk1
  have hst_nk := hst (n - k) hnk1
  have he_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hexp_pow : (n / Real.exp 1 : ℝ) ^ n / ((k / Real.exp 1 : ℝ) ^ k * ((n - k : ℕ) / Real.exp 1 : ℝ) ^ (n - k)) =
      (n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) := by
    rw [div_pow, div_pow, div_pow]
    have hadd : Real.exp 1 ^ k * Real.exp 1 ^ (n - k) = Real.exp 1 ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hkn.le]
    field_simp [he_ne, hadd]
    rw [hadd]
  have hsqrt_eq : Real.sqrt (2 * n) / (Real.sqrt (2 * k) * Real.sqrt (2 * (n - k : ℕ))) =
      Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hn_pos.ne', hk_pos.ne', hnk_pos.ne']
  have hpow_eq : p ^ k * (1 - p) ^ (n - k) * ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) =
      (n * p / k) ^ k * (n * (1 - p) / (n - k : ℕ)) ^ (n - k) := by
    have hn_split : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
      rw [← pow_add, show k + (n - k) = n by omega]
    rw [hn_split, div_pow, div_pow, mul_pow, mul_pow]
    field_simp [hk_pos.ne', hnk_pos.ne']
  unfold binMass
  rw [hchoose, hst_n, hst_k, hst_nk]
  have hsk : Stirling.stirlingSeq k ≠ 0 := by
    rw [Stirling.stirlingSeq]
    have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    positivity
  have hsnk : Stirling.stirlingSeq (n - k) ≠ 0 := by
    rw [Stirling.stirlingSeq]
    have : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    positivity
  calc
    p ^ k * (1 - p) ^ (n - k) *
        ((Stirling.stirlingSeq n * Real.sqrt (2 * n) * (n / Real.exp 1) ^ n) /
          ((Stirling.stirlingSeq k * Real.sqrt (2 * k) * (k / Real.exp 1) ^ k) *
            (Stirling.stirlingSeq (n - k) * Real.sqrt (2 * (n - k : ℕ)) *
              ((n - k : ℕ) / Real.exp 1) ^ (n - k))))
        = (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) *
          (Real.sqrt (2 * n) / (Real.sqrt (2 * k) * Real.sqrt (2 * (n - k : ℕ)))) *
          (p ^ k * (1 - p) ^ (n - k) *
            ((n / Real.exp 1) ^ n /
              ((k / Real.exp 1) ^ k * ((n - k : ℕ) / Real.exp 1) ^ (n - k)))) := by ring
    _ = (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) *
          Real.sqrt ((n : ℝ) / (2 * (k : ℝ) * ((n - k : ℕ) : ℝ))) *
          ((n * p / k) ^ k * (n * (1 - p) / (n - k : ℕ)) ^ (n - k)) := by
      rw [hsqrt_eq, hexp_pow, hpow_eq]

private lemma mode_near_mean (n j : ℕ) :
    |(mode n j : ℝ) - n * prob j| ≤ 1 := by
  unfold mode prob
  have h2_pos : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  have hmod : (n + 1 : ℕ) = (2 ^ (j + 1)) * ((n + 1) / 2 ^ (j + 1)) + (n + 1) % 2 ^ (j + 1) :=
    (Nat.div_add_mod (n + 1) (2 ^ (j + 1))).symm
  have hrem_lt : (n + 1) % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ (by positivity)
  have hmodR : (n + 1 : ℝ) = (2 : ℝ) ^ (j + 1) * ((n + 1) / 2 ^ (j + 1) : ℕ) +
      ((n + 1) % 2 ^ (j + 1) : ℕ) := by exact_mod_cast hmod
  have hremR_nonneg : (0 : ℝ) ≤ ((n + 1) % 2 ^ (j + 1) : ℕ) := Nat.cast_nonneg _
  have hremR_le : ((n + 1) % 2 ^ (j + 1) : ℕ) ≤ (2 : ℝ) ^ (j + 1) - 1 := by
    have hlt1 : (n + 1) % 2 ^ (j + 1) + 1 ≤ 2 ^ (j + 1) := hrem_lt
    have hcast : (((n + 1) % 2 ^ (j + 1) : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hlt1
    linarith
  have heq : ((n + 1) / 2 ^ (j + 1) : ℕ) - (n : ℝ) * (1 / 2 : ℝ) ^ (j + 1) =
      (1 - ((n + 1) % 2 ^ (j + 1) : ℕ)) / (2 : ℝ) ^ (j + 1) := by
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    field_simp [h2_pos.ne']
    linarith
  rw [heq, abs_div, abs_of_pos h2_pos, div_le_one h2_pos]
  rw [abs_le]
  constructor
  · linarith
  · linarith

private lemma mode_log_approx :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 64 ≤ n → ∀ j : ℕ, j < Nat.log 2 n - 4 →
      |Real.log (binMass n (prob j) (mode n j)) + (1 / 2 : ℝ) * Real.log (n * prob j)| ≤ K := by
  obtain ⟨cLo, cHi, hcLo, hcHi, hS⟩ := stirlingSeq_bounds
  let K : ℝ := |Real.log (cLo / cHi ^ 2)| + |Real.log (cHi / cLo ^ 2)| + 10
  refine ⟨K, by positivity, ?_⟩
  intro n hn j hj
  have hn_pos : 0 < n := by omega
  have h2pow_j : 16 * 2 ^ (j + 1) ≤ n := by
    have hj_le : j + 1 + 4 ≤ Nat.log 2 n := by omega
    calc
      16 * 2 ^ (j + 1) = 2 ^ (j + 1 + 4) := by ring
      _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hj_le
      _ ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  have hnp_ge : (16 : ℝ) ≤ n * prob j := by
    unfold prob
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ h2j_pos]
    exact_mod_cast h2pow_j
  have hpj_pos : 0 < prob j := prob_pos j
  have hpj_le_half : prob j ≤ 1 / 2 := prob_le_half j
  have hpj_lt_one : prob j < 1 := prob_lt_one j
  have h1p_ge_half : (1 / 2 : ℝ) ≤ 1 - prob j := by linarith
  have hm_near := mode_near_mean n j
  have hm_lo : n * prob j - 1 ≤ (mode n j : ℝ) := (abs_le.mp hm_near).1 |> fun h => by linarith
  have hm_hi : (mode n j : ℝ) ≤ n * prob j + 1 := (abs_le.mp hm_near).2 |> fun h => by linarith
  have hm_half_lo : (1 / 2 : ℝ) * (n * prob j) ≤ (mode n j : ℝ) := by linarith
  have hm_half_hi : (mode n j : ℝ) ≤ 2 * (n * prob j) := by linarith
  have hm_ge15 : (15 : ℝ) ≤ (mode n j : ℝ) := by linarith
  have hm_ge1 : 1 ≤ mode n j := by
    have : (1 : ℝ) ≤ (mode n j : ℝ) := by linarith
    exact_mod_cast this
  have hnp_le_half : n * prob j ≤ (n : ℝ) / 2 := by
    calc
      (n : ℝ) * prob j ≤ (n : ℝ) * (1 / 2) := by gcongr
      _ = (n : ℝ) / 2 := by ring
  have hm_lt_n : mode n j < n := by
    have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
    have : (mode n j : ℝ) < n := by linarith
    exact_mod_cast this
  have hnk_ge : (n : ℝ) / 3 ≤ ((n - mode n j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm_lt_n.le]
    have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnk_le : ((n - mode n j : ℕ) : ℝ) ≤ n := by
    rw [Nat.cast_sub hm_lt_n.le]
    linarith [show (0 : ℝ) ≤ mode n j by positivity]
  have hbm := binMass_eq_stirling hm_ge1 hm_lt_n hpj_pos hpj_lt_one
  set m := mode n j
  set p := prob j
  set A1 := Stirling.stirlingSeq n / (Stirling.stirlingSeq m * Stirling.stirlingSeq (n - m))
  set A2 := Real.sqrt ((n : ℝ) / (2 * (m : ℝ) * ((n - m : ℕ) : ℝ)))
  set A3 := (n * p / m) ^ m * (n * (1 - p) / (n - m : ℕ)) ^ (n - m)
  have hSn := hS n (by omega)
  have hSm := hS m hm_ge1
  have hSnm := hS (n - m) (by omega)
  have hn_st : 0 < Stirling.stirlingSeq n := lt_of_lt_of_le hcLo hSn.1
  have hm_st : 0 < Stirling.stirlingSeq m := lt_of_lt_of_le hcLo hSm.1
  have hnm_st : 0 < Stirling.stirlingSeq (n - m) := lt_of_lt_of_le hcLo hSnm.1
  have hA1_pos : 0 < A1 := by
    dsimp [A1]
    positivity
  have hA1_lo : cLo / cHi ^ 2 ≤ A1 := by
    dsimp [A1]
    rw [div_le_div_iff₀ (by positivity) (mul_pos hm_st hnm_st)]
    have hden_le : Stirling.stirlingSeq m * Stirling.stirlingSeq (n - m) ≤ cHi * cHi :=
      mul_le_mul hSm.2 hSnm.2 hnm_st.le hcHi.le
    calc
      cLo * (Stirling.stirlingSeq m * Stirling.stirlingSeq (n - m))
          ≤ Stirling.stirlingSeq n * (cHi * cHi) :=
        mul_le_mul hSn.1 hden_le (mul_pos hm_st hnm_st).le hn_st.le
      _ = Stirling.stirlingSeq n * cHi ^ 2 := by ring
  have hA1_hi : A1 ≤ cHi / cLo ^ 2 := by
    dsimp [A1]
    rw [div_le_div_iff₀ (mul_pos hm_st hnm_st) (by positivity)]
    have hden_ge : cLo * cLo ≤ Stirling.stirlingSeq m * Stirling.stirlingSeq (n - m) :=
      mul_le_mul hSm.1 hSnm.1 hcLo.le hm_st.le
    calc
      Stirling.stirlingSeq n * cLo ^ 2
          = Stirling.stirlingSeq n * (cLo * cLo) := by ring
      _ ≤ cHi * (Stirling.stirlingSeq m * Stirling.stirlingSeq (n - m)) :=
        mul_le_mul hSn.2 hden_ge (by positivity) hcHi.le
  have hm_pos : (0 : ℝ) < m := by linarith
  have hnm_pos : (0 : ℝ) < (n - m : ℕ) := by linarith [show (64 : ℝ) ≤ n by exact_mod_cast hn]
  have hA2_pos : 0 < A2 := by dsimp [A2]; positivity
  have hA2_lo : (1 / 2 : ℝ) / Real.sqrt (n * p) ≤ A2 := by
    dsimp [A2]
    rw [show (1 / 2 : ℝ) / Real.sqrt (n * p) = Real.sqrt ((1 / 4 : ℝ) / (n * p)) by
      rw [Real.sqrt_div (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : 2 * (m : ℝ) * ((n - m : ℕ) : ℝ) ≤ 4 * (n * p) * n := by
      nlinarith
    nlinarith
  have hA2_hi : A2 ≤ (2 : ℝ) / Real.sqrt (n * p) := by
    dsimp [A2]
    rw [show (2 : ℝ) / Real.sqrt (n * p) = Real.sqrt ((4 : ℝ) / (n * p)) by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (1 / 3 : ℝ) * (n * p) * n ≤ 2 * (m : ℝ) * ((n - m : ℕ) : ℝ) := by
      nlinarith
    nlinarith
  have hA3_pos : 0 < A3 := by dsimp [A3]; positivity
  have hlogA3 : Real.log A3 =
      -(m : ℝ) * Real.log (m / (n * p)) - ((n - m : ℕ) : ℝ) * Real.log ((n - m : ℕ) / (n * (1 - p))) := by
    dsimp [A3]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      ← inv_div (m : ℝ) (n * p), ← inv_div ((n - m : ℕ) : ℝ) (n * (1 - p)),
      Real.log_inv, Real.log_inv]
    ring
  have hlogA3_hi : Real.log A3 ≤ 0 := by
    have hlogA3_pos :
        Real.log A3 = (m : ℝ) * Real.log (n * p / m) +
          ((n - m : ℕ) : ℝ) * Real.log (n * (1 - p) / (n - m : ℕ)) := by
      dsimp [A3]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [hlogA3_pos]
    have h1 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (by positivity) hm_pos : 0 < n * p / m)) hm_pos.le
    have h2 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (by positivity) hnm_pos : 0 < n * (1 - p) / (n - m : ℕ)))
      hnm_pos.le
    have hm1 : (m : ℝ) * (n * p / m - 1) = n * p - m := by field_simp [hm_pos.ne']
    have hnm1 : ((n - m : ℕ) : ℝ) * (n * (1 - p) / (n - m : ℕ) - 1) = n * (1 - p) - (n - m : ℕ) := by
      field_simp [hnm_pos.ne']
    have hsum_id : (m : ℝ) + (n - m : ℕ) = n := by
      rw [Nat.cast_sub hm_lt_n.le]; ring
    linarith only [h1, h2, hm1, hnm1, hsum_id]
  have hlogA3_lo : -2 ≤ Real.log A3 := by
    rw [hlogA3]
    have h1 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hm_pos (by positivity) : 0 < (m : ℝ) / (n * p))) hm_pos.le
    have h2 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos
        (div_pos hnm_pos (by positivity) : 0 < ((n - m : ℕ) : ℝ) / (n * (1 - p)))) hnm_pos.le
    have ht1 : (m : ℝ) * ((m : ℝ) / (n * p) - 1) = ((m : ℝ) - n * p) + ((m : ℝ) - n * p) ^ 2 / (n * p) := by
      field_simp [(by positivity : n * p ≠ 0)]; ring
    have ht2 : ((n - m : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) / (n * (1 - p)) - 1) =
        -(m - n * p) + ((m : ℝ) - n * p) ^ 2 / (n * (1 - p)) := by
      rw [Nat.cast_sub hm_lt_n.le]
      field_simp [(by positivity : n * (1 - p) ≠ 0)]; ring
    have hsq : ((m : ℝ) - n * p) ^ 2 ≤ 1 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [(abs_le.mp hm_near).1]) (abs_le.mp hm_near).2
    have hbd1 : ((m : ℝ) - n * p) ^ 2 / (n * p) ≤ 1 := by
      exact div_le_one_of_le₀ (by linarith only [hsq, hnp_ge]) (by linarith only [hnp_ge])
    have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
    have hn1p_ge : 1 ≤ n * (1 - p) := by nlinarith only [hnR, h1p_ge_half]
    have hbd2 : ((m : ℝ) - n * p) ^ 2 / (n * (1 - p)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith only [hsq, hn1p_ge]) (by linarith only [hn1p_ge])
    linarith only [h1, h2, ht1, ht2, hbd1, hbd2]
  have hlog_bm : Real.log (binMass n p m) = Real.log A1 + Real.log A2 + Real.log A3 := by
    rw [hbm, Real.log_mul (mul_pos hA1_pos hA2_pos).ne' hA3_pos.ne',
      Real.log_mul hA1_pos.ne' hA2_pos.ne']
  have hlogA1_abs : |Real.log A1| ≤ |Real.log (cLo / cHi ^ 2)| + |Real.log (cHi / cLo ^ 2)| := by
    have hlo : Real.log (cLo / cHi ^ 2) ≤ Real.log A1 := Real.log_le_log (by positivity) hA1_lo
    have hhi : Real.log A1 ≤ Real.log (cHi / cLo ^ 2) := Real.log_le_log hA1_pos hA1_hi
    rw [abs_le]
    exact ⟨by linarith only [hlo, neg_abs_le (Real.log (cLo / cHi ^ 2)), abs_nonneg (Real.log (cHi / cLo ^ 2))],
      by linarith only [hhi, le_abs_self (Real.log (cHi / cLo ^ 2)), abs_nonneg (Real.log (cLo / cHi ^ 2))]⟩
  have hlogA2_abs : |Real.log A2 + (1 / 2 : ℝ) * Real.log (n * p)| ≤ 2 := by
    have hlog_sq : (1 / 2 : ℝ) * Real.log (n * p) = Real.log (Real.sqrt (n * p)) := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
    rw [hlog_sq, ← Real.log_mul hA2_pos.ne' (by positivity)]
    have hmul_lo : 1 / 2 ≤ A2 * Real.sqrt (n * p) := by
      calc
        1 / 2 = ((1 / 2 : ℝ) / Real.sqrt (n * p)) * Real.sqrt (n * p) := by
          field_simp [(by positivity : Real.sqrt (n * p) ≠ 0)]
        _ ≤ A2 * Real.sqrt (n * p) := by gcongr
    have hmul_hi : A2 * Real.sqrt (n * p) ≤ 2 := by
      calc
        A2 * Real.sqrt (n * p) ≤ (2 / Real.sqrt (n * p)) * Real.sqrt (n * p) := by gcongr
        _ = 2 := by field_simp [(by positivity : Real.sqrt (n * p) ≠ 0)]
    have h1 : Real.log (1 / 2) ≤ Real.log (A2 * Real.sqrt (n * p)) :=
      Real.log_le_log (by norm_num) hmul_lo
    have h2 : Real.log (A2 * Real.sqrt (n * p)) ≤ Real.log 2 :=
      Real.log_le_log (mul_pos hA2_pos (by positivity)) hmul_hi
    have hlog2 : Real.log 2 ≤ 1 := by
      have hsub := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [hsub]
    rw [one_div, Real.log_inv] at h1
    rw [abs_le]
    exact ⟨by linarith only [h1, hlog2], by linarith only [h2, hlog2]⟩
  have hlogA3_abs : |Real.log A3| ≤ 2 := abs_le.mpr ⟨hlogA3_lo, by linarith only [hlogA3_hi]⟩
  calc
    |Real.log (binMass n p m) + (1 / 2 : ℝ) * Real.log (n * p)|
        = |Real.log A1 + (Real.log A2 + (1 / 2 : ℝ) * Real.log (n * p)) + Real.log A3| := by
      rw [hlog_bm]; ring_nf
    _ ≤ |Real.log A1| + |Real.log A2 + (1 / 2 : ℝ) * Real.log (n * p)| + |Real.log A3| := by
      exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ |Real.log (cLo / cHi ^ 2)| + |Real.log (cHi / cLo ^ 2)| + 2 + 2 := by
      linarith only [hlogA1_abs, hlogA2_abs, hlogA3_abs]
    _ ≤ K := by dsimp [K]; linarith only

private lemma sum_range_nat_add_one (L : ℕ) :
    ∑ j ∈ Finset.range L, ((j : ℝ) + 1) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma modalMass_log_tendsto :
    Tendsto (fun n : ℕ => Real.log (modalMass n) / (Real.log n) ^ 2) atTop
      (𝓝 (-(1 / (4 * Real.log 2)))) := by
  obtain ⟨K, hK0, hK⟩ := mode_log_approx
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL_ratio : Tendsto (fun n : ℕ => ((Nat.log 2 n - 4 : ℕ) : ℝ) / Real.log n) atTop
      (𝓝 (1 / Real.log 2)) := by
    have hbd : ∀ᶠ n : ℕ in atTop,
        (Real.log n / Real.log 2 - 5) / Real.log n ≤
          ((Nat.log 2 n - 4 : ℕ) : ℝ) / Real.log n ∧
        ((Nat.log 2 n - 4 : ℕ) : ℝ) / Real.log n ≤
          (Real.log n / Real.log 2) / Real.log n := by
      filter_upwards [eventually_ge_atTop 64] with n hn
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hn_pos : 0 < n := by omega
      have hlo_pow : (2 ^ Nat.log 2 n : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne'
      have hhi_pow : (n : ℝ) < (2 ^ (Nat.log 2 n + 1) : ℝ) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
      have hlo_log : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hlo_pow
      have hhi_log : Real.log n < ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
        have := Real.log_lt_log (by positivity) hhi_pow
        simpa [Real.log_pow] using this
      have hcast_sub : ((Nat.log 2 n - 4 : ℕ) : ℝ) = (Nat.log 2 n : ℝ) - 4 := by
        have h4 : 4 ≤ Nat.log 2 n := by
          have : 2 ^ 4 ≤ n := by omega
          exact Nat.le_log_of_pow_le (by norm_num) this
        exact Nat.cast_sub h4
      rw [hcast_sub]
      refine ⟨div_le_div_of_nonneg_right ?_ hlogn_pos.le, div_le_div_of_nonneg_right ?_ hlogn_pos.le⟩
      · have h1 : Real.log (n : ℝ) / Real.log 2 < (Nat.log 2 n : ℝ) + 1 :=
          (div_lt_iff₀ hlog2_pos).mpr hhi_log
        linarith
      · linarith [(le_div_iff₀ hlog2_pos).mpr hlo_log]
    have hlo_t : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / Real.log 2 - 5) / Real.log n) atTop
        (𝓝 (1 / Real.log 2)) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          1 / Real.log 2 - 5 / Real.log n =
          (Real.log (n : ℝ) / Real.log 2 - 5) / Real.log n := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
        have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
        field_simp [hln, hlog2_pos.ne']
      refine Tendsto.congr' heq ?_
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_nat)
    have hhi_t : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / Real.log 2) / Real.log n) atTop
        (𝓝 (1 / Real.log 2)) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          1 / Real.log 2 = (Real.log (n : ℝ) / Real.log 2) / Real.log n := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
        have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
        field_simp [hln, hlog2_pos.ne']
      exact Tendsto.congr' heq tendsto_const_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t
      (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2)
  have hmain_lim : Tendsto (fun n : ℕ =>
      (-(1 / 2 : ℝ) * ((Nat.log 2 n - 4 : ℕ) : ℝ) * Real.log n +
        (1 / 4 : ℝ) * Real.log 2 * ((Nat.log 2 n - 4 : ℕ) : ℝ) * (((Nat.log 2 n - 4 : ℕ) : ℝ) + 1)) /
      (Real.log n) ^ 2) atTop (𝓝 (-(1 / (4 * Real.log 2)))) := by
    have hrew : ∀ᶠ n : ℕ in atTop,
        -(1 / 2 : ℝ) * (((Nat.log 2 n - 4 : ℕ) : ℝ) / Real.log n) +
        (1 / 4 : ℝ) * Real.log 2 * (((Nat.log 2 n - 4 : ℕ) : ℝ) / Real.log n) *
          (((Nat.log 2 n - 4 : ℕ) : ℝ) / Real.log n + 1 / Real.log n) =
        (-(1 / 2 : ℝ) * ((Nat.log 2 n - 4 : ℕ) : ℝ) * Real.log n +
          (1 / 4 : ℝ) * Real.log 2 * ((Nat.log 2 n - 4 : ℕ) : ℝ) * (((Nat.log 2 n - 4 : ℕ) : ℝ) + 1)) /
        (Real.log n) ^ 2 := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
      field_simp [hln]
    refine Tendsto.congr' hrew ?_
    have ht1 := hL_ratio.const_mul (-(1 / 2 : ℝ))
    have ht2 := (hL_ratio.const_mul ((1 / 4 : ℝ) * Real.log 2)).mul
      (hL_ratio.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog_nat))
    convert ht1.add ht2 using 1
    field_simp [hlog2_pos.ne']
    ring
  have herr_bd : ∀ᶠ n : ℕ in atTop,
      |Real.log (modalMass n) / (Real.log n) ^ 2 -
        (-(1 / 2 : ℝ) * ((Nat.log 2 n - 4 : ℕ) : ℝ) * Real.log n +
          (1 / 4 : ℝ) * Real.log 2 * ((Nat.log 2 n - 4 : ℕ) : ℝ) * (((Nat.log 2 n - 4 : ℕ) : ℝ) + 1)) /
        (Real.log n) ^ 2| ≤
      (7 * (16 * Real.log (8 * n) + 32) + ((Nat.log 2 n - 4 : ℕ) : ℝ) * K + |Real.log (1 / 2)|) /
        (Real.log n) ^ 2 := by
    filter_upwards [eventually_ge_atTop 64] with n hn
    have hn_pos : 0 < n := by omega
    let L0 := Nat.log 2 n - 4
    let J := Nat.log 2 (4 * n) + 1
    have hL0_le : L0 ≤ Nat.log 2 n := Nat.sub_le _ _
    have hJ_ge : Nat.log 2 n < J := by
      have hle : Nat.log 2 n ≤ Nat.log 2 (4 * n) := Nat.log_mono_right (by omega)
      omega
    have hJ_le : J ≤ Nat.log 2 n + 3 := by
      have hlt : 4 * n < 2 ^ (Nat.log 2 n + 3) := by
        have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
        calc
          4 * n < 4 * 2 ^ (Nat.log 2 n + 1) := by omega
          _ = 2 ^ (Nat.log 2 n + 3) := by ring
      have h2pow : 2 ^ Nat.log 2 (4 * n) < 2 ^ (Nat.log 2 n + 3) :=
        (Nat.pow_log_le_self 2 (show 4 * n ≠ 0 by omega)).trans_lt hlt
      have hlog : Nat.log 2 (4 * n) < Nat.log 2 n + 3 :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2pow
      omega
    have hcard : (Finset.Ico L0 J).card ≤ 7 := by
      rw [Nat.card_Ico]
      have h4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
      omega
    obtain ⟨hlo_m, hhi_m⟩ := modalMass_bounds n hn_pos
    have hc_pos : 0 < cylinder n prob (mode n) J := cylinder_mode_pos n J
    have hm_pos : 0 < modalMass n := modalMass_pos n
    have hlog_cyl : Real.log (cylinder n prob (mode n) J) =
        ∑ j ∈ Finset.range J, Real.log (binMass n (prob j) (mode n j)) := by
      unfold cylinder
      rw [Real.log_prod]
      intro j _
      exact (binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j)).ne'
    have hlog_m_abs : |Real.log (modalMass n) -
        ∑ j ∈ Finset.range J, Real.log (binMass n (prob j) (mode n j))| ≤ |Real.log (1 / 2)| := by
      rw [← hlog_cyl]
      have h1 : Real.log (1 / 2) + Real.log (cylinder n prob (mode n) J) ≤ Real.log (modalMass n) := by
        rw [← Real.log_mul (by norm_num) hc_pos.ne']
        exact Real.log_le_log (by positivity) hlo_m
      have h2 : Real.log (modalMass n) ≤ Real.log (cylinder n prob (mode n) J) :=
        Real.log_le_log hm_pos hhi_m
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log (1 / 2))], by linarith [abs_nonneg (Real.log (1 / 2))]⟩
    have hsplit : ∑ j ∈ Finset.range J, Real.log (binMass n (prob j) (mode n j)) =
        (∑ j ∈ Finset.range L0, Real.log (binMass n (prob j) (mode n j))) +
        (∑ j ∈ Finset.Ico L0 J, Real.log (binMass n (prob j) (mode n j))) := by
      rw [← Finset.sum_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_range, Finset.mem_Ico] at hx hy; omega)]
      congr 1
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hmain_sum_eq :
        ∑ j ∈ Finset.range L0, (-(1 / 2 : ℝ) * Real.log (n * prob j)) =
          -(1 / 2 : ℝ) * (L0 : ℝ) * Real.log n +
          (1 / 4 : ℝ) * Real.log 2 * (L0 : ℝ) * ((L0 : ℝ) + 1) := by
      have hterm : ∀ j : ℕ, -(1 / 2 : ℝ) * Real.log ((n : ℝ) * prob j) =
          -(1 / 2 : ℝ) * Real.log n + (1 / 2 : ℝ) * Real.log 2 * ((j : ℝ) + 1) := by
        intro j
        unfold prob
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, one_div, Real.log_inv]
        push_cast
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum, sum_range_nat_add_one]
      ring
    have hmain_abs :
        |(∑ j ∈ Finset.range L0, Real.log (binMass n (prob j) (mode n j))) -
          (-(1 / 2 : ℝ) * (L0 : ℝ) * Real.log n +
            (1 / 4 : ℝ) * Real.log 2 * (L0 : ℝ) * ((L0 : ℝ) + 1))| ≤ (L0 : ℝ) * K := by
      rw [← hmain_sum_eq, ← Finset.sum_sub_distrib]
      calc
        |∑ j ∈ Finset.range L0, (Real.log (binMass n (prob j) (mode n j)) -
            (-(1 / 2 : ℝ) * Real.log (n * prob j)))|
            ≤ ∑ j ∈ Finset.range L0, |Real.log (binMass n (prob j) (mode n j)) +
                (1 / 2 : ℝ) * Real.log (n * prob j)| := by
          simpa [sub_neg_eq_add] using Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range L0, K :=
          Finset.sum_le_sum fun j hj => hK n hn j (Finset.mem_range.mp hj)
        _ = (L0 : ℝ) * K := by simp
    have hico_abs :
        |∑ j ∈ Finset.Ico L0 J, Real.log (binMass n (prob j) (mode n j))| ≤
          7 * (16 * Real.log (8 * n) + 32) := by
      have hterm_bd : ∀ j ∈ Finset.Ico L0 J,
          -(16 * Real.log (8 * n) + 32) ≤ Real.log (binMass n (prob j) (mode n j)) ∧
          Real.log (binMass n (prob j) (mode n j)) ≤ 0 := by
        intro j hj
        obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Ico.mp hj
        have hbm_le1 : binMass n (prob j) (mode n j) ≤ 1 :=
          binMass_le_one (prob_pos j).le (prob_lt_one j).le _
        have hbm_pos : 0 < binMass n (prob j) (mode n j) :=
          binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j)
        refine ⟨?_, Real.log_nonpos hbm_pos.le hbm_le1⟩
        have h4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
        have hn_lt_16 : n + 1 ≤ 16 * 2 ^ (L0 + 1) := by
          have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
          have h2 : 2 ^ (Nat.log 2 n + 1) = 16 * 2 ^ (L0 + 1) := by
            have : Nat.log 2 n + 1 = (L0 + 1) + 4 := by dsimp [L0]; omega
            rw [this, pow_add]; ring
          omega
        have hm_le16 : mode n j ≤ 16 := by
          unfold mode
          have hpow : 2 ^ (L0 + 1) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hdiv : n + 1 ≤ 16 * 2 ^ (j + 1) := le_trans hn_lt_16 (Nat.mul_le_mul_left 16 hpow)
          exact Nat.div_le_of_le_mul (by omega)
        have h2j_le_8n : 2 ^ (j + 1) ≤ 8 * n := by
          have h2j_le_2J : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h2J_le_8n : 2 ^ J ≤ 8 * n := by
            dsimp [J]
            rw [pow_succ']
            have := Nat.pow_log_le_self 2 (show 4 * n ≠ 0 by omega)
            omega
          omega
        have hp_ge : (1 / (8 * (n : ℝ))) ≤ prob j := by
          unfold prob
          rw [one_div, one_div, inv_pow]
          exact inv_anti₀ (by positivity) (by exact_mod_cast h2j_le_8n)
        have h16_le_np : (n : ℝ) ≤ 16 * (2 : ℝ) ^ (j + 1) := by
          have h1 : (n : ℝ) ≤ 16 * (2 : ℝ) ^ (L0 + 1) := by exact_mod_cast hn_lt_16 |>.trans' (by linarith)
          have h2 : (2 : ℝ) ^ (L0 + 1) ≤ (2 : ℝ) ^ (j + 1) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
          linarith
        have hp_le : prob j ≤ 16 / (n : ℝ) := by
          unfold prob
          rw [one_div, inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hp_le_half' : prob j ≤ 1 / 2 := prob_le_half j
        have h1p_ge : Real.exp (-2 * prob j) ≤ 1 - prob j := by
          have hpos : 0 < 1 - prob j := sub_pos.mpr (prob_lt_one j)
          have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
          rw [Real.log_inv] at hinv
          have hdiv : prob j / (1 - prob j) ≤ 2 * prob j := by
            rw [div_le_iff₀ hpos]
            nlinarith [prob_pos j]
          have hlog : -2 * prob j ≤ Real.log (1 - prob j) := by
            have heq : (1 - prob j)⁻¹ - 1 = prob j / (1 - prob j) := by field_simp [hpos.ne']; ring
            linarith
          exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hpos)
        have hbm_lo : (1 / (8 * (n : ℝ))) ^ 16 * Real.exp (-32) ≤ binMass n (prob j) (mode n j) := by
          unfold binMass
          have hp_pow : (1 / (8 * (n : ℝ))) ^ 16 ≤ prob j ^ mode n j := by
            have h1 : (1 / (8 * (n : ℝ))) ^ 16 ≤ (1 / (8 * (n : ℝ))) ^ mode n j :=
              pow_le_pow_of_le_one (by positivity) (by
                rw [one_div, inv_le_one_iff₀]; right; exact_mod_cast (by omega : 1 ≤ 8 * n)) hm_le16
            have h2 : (1 / (8 * (n : ℝ))) ^ mode n j ≤ prob j ^ mode n j :=
              pow_le_pow_left₀ (by positivity) hp_ge _
            exact h1.trans h2
          have h1p_pow : Real.exp (-32) ≤ (1 - prob j) ^ (n - mode n j) := by
            have h1 : Real.exp (-2 * (n : ℝ) * prob j) ≤ (1 - prob j) ^ n := by
              have hle := pow_le_pow_left₀ (by positivity) h1p_ge n
              have heq_e : (n : ℝ) * (-2 * prob j) = -2 * (n : ℝ) * prob j := by ring
              rwa [← Real.exp_nat_mul, heq_e] at hle
            have h2 : Real.exp (-32) ≤ Real.exp (-2 * (n : ℝ) * prob j) := by
              apply Real.exp_le_exp.mpr
              have : (n : ℝ) * prob j ≤ 16 := (le_div_iff₀' (by positivity : (0 : ℝ) < n)).mp
                (by simpa [mul_comm] using hp_le)
              linarith
            have h3 : (1 - prob j) ^ n ≤ (1 - prob j) ^ (n - mode n j) :=
              pow_le_pow_of_le_one (sub_nonneg.mpr (prob_lt_one j).le) (by linarith [prob_pos j])
                (Nat.sub_le _ _)
            exact h2.trans (h1.trans h3)
          have hch_ge : (1 : ℝ) ≤ n.choose (mode n j) := by
            exact_mod_cast Nat.choose_pos (mode_le n j)
          calc
            (1 / (8 * (n : ℝ))) ^ 16 * Real.exp (-32)
                = (1 / (8 * (n : ℝ))) ^ 16 * Real.exp (-32) * 1 := by ring
            _ ≤ prob j ^ mode n j * (1 - prob j) ^ (n - mode n j) * n.choose (mode n j) :=
              mul_le_mul
                (mul_le_mul hp_pow h1p_pow (Real.exp_pos (-32)).le (pow_nonneg (prob_pos j).le _))
                hch_ge (by norm_num)
                (mul_nonneg (pow_nonneg (prob_pos j).le _)
                  (pow_nonneg (sub_nonneg.mpr (prob_lt_one j).le) _))
        have hlog_lo := Real.log_le_log (by positivity) hbm_lo
        have h8n : (1 / (8 * (n : ℝ))) ^ 16 ≠ 0 :=
          pow_ne_zero 16 (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn_pos.ne')))
        rw [Real.log_mul h8n (Real.exp_ne_zero _),
          Real.log_pow, one_div, Real.log_inv, Real.log_exp] at hlog_lo
        push_cast at hlog_lo
        linarith only [hlog_lo]
      have hsum_nonpos : ∑ j ∈ Finset.Ico L0 J, Real.log (binMass n (prob j) (mode n j)) ≤ 0 :=
        Finset.sum_nonpos fun j hj => (hterm_bd j hj).2
      have hsum_ge : -(7 * (16 * Real.log (8 * n) + 32)) ≤
          ∑ j ∈ Finset.Ico L0 J, Real.log (binMass n (prob j) (mode n j)) := by
        have h1 : ∑ j ∈ Finset.Ico L0 J, (-(16 * Real.log (8 * n) + 32)) ≤
            ∑ j ∈ Finset.Ico L0 J, Real.log (binMass n (prob j) (mode n j)) :=
          Finset.sum_le_sum fun j hj => (hterm_bd j hj).1
        have h2 : ∑ _ ∈ Finset.Ico L0 J, (-(16 * Real.log (8 * n) + 32)) =
            -((Finset.Ico L0 J).card : ℝ) * (16 * Real.log (8 * n) + 32) := by
          simp; ring
        have hnonneg : 0 ≤ 16 * Real.log (8 * n) + 32 := by
          have : 0 ≤ Real.log (8 * (n : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 8 * n))
          linarith
        have hcardR : ((Finset.Ico L0 J).card : ℝ) ≤ 7 := by exact_mod_cast hcard
        nlinarith
      rw [abs_of_nonpos hsum_nonpos]
      linarith
    have hnum_abs :
        |Real.log (modalMass n) -
          (-(1 / 2 : ℝ) * (L0 : ℝ) * Real.log n +
            (1 / 4 : ℝ) * Real.log 2 * (L0 : ℝ) * ((L0 : ℝ) + 1))| ≤
          7 * (16 * Real.log (8 * n) + 32) + (L0 : ℝ) * K + |Real.log (1 / 2)| := by
      calc
        |Real.log (modalMass n) -
            (-(1 / 2 : ℝ) * (L0 : ℝ) * Real.log n +
              (1 / 4 : ℝ) * Real.log 2 * (L0 : ℝ) * ((L0 : ℝ) + 1))|
            = |(Real.log (modalMass n) - ∑ j ∈ Finset.range J, Real.log (binMass n (prob j) (mode n j))) +
                ((∑ j ∈ Finset.range L0, Real.log (binMass n (prob j) (mode n j))) -
                  (-(1 / 2 : ℝ) * (L0 : ℝ) * Real.log n +
                    (1 / 4 : ℝ) * Real.log 2 * (L0 : ℝ) * ((L0 : ℝ) + 1))) +
                ∑ j ∈ Finset.Ico L0 J, Real.log (binMass n (prob j) (mode n j))| := by
          rw [hsplit]; ring_nf
        _ ≤ |Real.log (modalMass n) - ∑ j ∈ Finset.range J, Real.log (binMass n (prob j) (mode n j))| +
              |(∑ j ∈ Finset.range L0, Real.log (binMass n (prob j) (mode n j))) -
                (-(1 / 2 : ℝ) * (L0 : ℝ) * Real.log n +
                  (1 / 4 : ℝ) * Real.log 2 * (L0 : ℝ) * ((L0 : ℝ) + 1))| +
              |∑ j ∈ Finset.Ico L0 J, Real.log (binMass n (prob j) (mode n j))| := by
          exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        _ ≤ |Real.log (1 / 2)| + (L0 : ℝ) * K + 7 * (16 * Real.log (8 * n) + 32) := by gcongr
        _ = 7 * (16 * Real.log (8 * n) + 32) + (L0 : ℝ) * K + |Real.log (1 / 2)| := by ring
    rw [← sub_div, abs_div, abs_of_nonneg (sq_nonneg (Real.log (n : ℝ)))]
    exact div_le_div_of_nonneg_right hnum_abs (sq_nonneg _)
  have herr_zero : Tendsto (fun n : ℕ =>
      (7 * (16 * Real.log (8 * n) + 32) + ((Nat.log 2 n - 4 : ℕ) : ℝ) * K + |Real.log (1 / 2)|) /
        (Real.log n) ^ 2) atTop (𝓝 0) := by
    have ht_log8n : Tendsto (fun n : ℕ => (7 * (16 * Real.log (8 * (n : ℝ)) + 32)) / (Real.log n) ^ 2)
        atTop (𝓝 0) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          112 / Real.log n + (112 * Real.log 8 + 224) / (Real.log n) ^ 2 =
          (7 * (16 * Real.log (8 * (n : ℝ)) + 32)) / (Real.log n) ^ 2 := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
        rw [Real.log_mul (by norm_num) hn_pos.ne']
        field_simp [hln]
        ring
      refine Tendsto.congr' heq ?_
      simpa using (tendsto_const_nhds.div_atTop hlog_nat).add
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num) |>.comp hlog_nat))
    have ht_LK : Tendsto (fun n : ℕ => ((Nat.log 2 n - 4 : ℕ) : ℝ) * K / (Real.log n) ^ 2)
        atTop (𝓝 0) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          (((Nat.log 2 n - 4 : ℕ) : ℝ) / Real.log n) * (K / Real.log n) =
          ((Nat.log 2 n - 4 : ℕ) : ℝ) * K / (Real.log n) ^ 2 := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hln : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
        field_simp [hln]
      refine Tendsto.congr' heq ?_
      simpa using hL_ratio.mul (tendsto_const_nhds.div_atTop hlog_nat)
    have ht_c : Tendsto (fun n : ℕ => |Real.log (1 / 2)| / (Real.log n) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num) |>.comp hlog_nat)
    have heq : ∀ n : ℕ,
        (7 * (16 * Real.log (8 * n) + 32) + ((Nat.log 2 n - 4 : ℕ) : ℝ) * K + |Real.log (1 / 2)|) /
          (Real.log n) ^ 2 =
        (7 * (16 * Real.log (8 * (n : ℝ)) + 32)) / (Real.log n) ^ 2 +
        ((Nat.log 2 n - 4 : ℕ) : ℝ) * K / (Real.log n) ^ 2 +
        |Real.log (1 / 2)| / (Real.log n) ^ 2 := fun _ => by ring
    simp_rw [heq]
    simpa using (ht_log8n.add ht_LK).add ht_c
  rw [Metric.tendsto_atTop] at hmain_lim herr_zero ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := hmain_lim (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := herr_zero (ε / 2) (half_pos hε)
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp herr_bd
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have h1 := hN1 n ((le_max_left _ _).trans hn)
  have h2 := hN2 n ((le_max_right _ _ |>.trans' (le_max_left _ _) |>.trans hn))
  have h3 := hN3 n ((le_max_right _ _ |>.trans' (le_max_right _ _) |>.trans hn))
  rw [Real.dist_eq] at h1 h2 ⊢
  have h2' : (7 * (16 * Real.log (8 * n) + 32) + ((Nat.log 2 n - 4 : ℕ) : ℝ) * K + |Real.log (1 / 2)|) /
      (Real.log n) ^ 2 < ε / 2 := by
    have := abs_lt.mp h2
    linarith
  calc
    |Real.log (modalMass n) / (Real.log n) ^ 2 - (-(1 / (4 * Real.log 2)))|
        ≤ |Real.log (modalMass n) / (Real.log n) ^ 2 -
            (-(1 / 2 : ℝ) * ((Nat.log 2 n - 4 : ℕ) : ℝ) * Real.log n +
              (1 / 4 : ℝ) * Real.log 2 * ((Nat.log 2 n - 4 : ℕ) : ℝ) *
                (((Nat.log 2 n - 4 : ℕ) : ℝ) + 1)) / (Real.log n) ^ 2| +
          |(-(1 / 2 : ℝ) * ((Nat.log 2 n - 4 : ℕ) : ℝ) * Real.log n +
              (1 / 4 : ℝ) * Real.log 2 * ((Nat.log 2 n - 4 : ℕ) : ℝ) *
                (((Nat.log 2 n - 4 : ℕ) : ℝ) + 1)) / (Real.log n) ^ 2 -
            (-(1 / (4 * Real.log 2)))| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h3.trans_lt h2') h1
    _ = ε := add_halves ε

private lemma pointMass_ratio_eq_prod (n : ℕ) (k : ℕ → ℕ)
    (hk : ∀ j, dim n ≤ j → k j = mode n j) :
    pointMass n prob k / modalMass n =
      ∏ j ∈ Finset.range (dim n), (binMass n (prob j) (k j) / binMass n (prob j) (mode n j)) := by
  have hp : ∀ j, 0 ≤ prob j ∧ prob j ≤ 1 := fun j => ⟨(prob_pos j).le, (prob_lt_one j).le⟩
  let P_k : ℝ := ∏ j ∈ Finset.range (dim n), binMass n (prob j) (k j)
  let P_m : ℝ := ∏ j ∈ Finset.range (dim n), binMass n (prob j) (mode n j)
  let T : ℕ → ℝ := fun t => ∏ j ∈ Finset.Ico (dim n) (dim n + t), binMass n (prob j) (mode n j)
  let tail : ℝ := ⨅ t : ℕ, T t
  have hT_nonneg : ∀ t, 0 ≤ T t := fun t =>
    Finset.prod_nonneg fun j _ => binMass_nonneg (hp j).1 (hp j).2 _
  have hT_bdd : BddBelow (Set.range T) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hT_nonneg t⟩
  have hPk_nonneg : 0 ≤ P_k := Finset.prod_nonneg fun j _ => binMass_nonneg (hp j).1 (hp j).2 _
  have hPm_pos : 0 < P_m := cylinder_mode_pos n (dim n)
  have hcyl_k : ∀ t : ℕ, cylinder n prob k (dim n + t) = P_k * T t := by
    intro t
    unfold cylinder
    have hsplit : Finset.range (dim n + t) = Finset.range (dim n) ∪ Finset.Ico (dim n) (dim n + t) := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, Finset.prod_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_range, Finset.mem_Ico] at hx hy; omega)]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hk j (Finset.mem_Ico.mp hj).1]
  have hcyl_m : ∀ t : ℕ, cylinder n prob (mode n) (dim n + t) = P_m * T t := by
    intro t
    unfold cylinder
    have hsplit : Finset.range (dim n + t) = Finset.range (dim n) ∪ Finset.Ico (dim n) (dim n + t) := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, Finset.prod_union (by rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_range, Finset.mem_Ico] at hx hy; omega)]
  have hiInf_shift : ∀ (f : ℕ → ℝ), Antitone f → (∀ d, 0 ≤ f d) →
      ⨅ d : ℕ, f d = ⨅ t : ℕ, f (dim n + t) := by
    intro f hf h0
    refine le_antisymm ?_ ?_
    · exact le_ciInf fun t => ciInf_le ⟨0, by rintro _ ⟨d, rfl⟩; exact h0 d⟩ (dim n + t)
    · exact le_ciInf fun d => (ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact h0 _⟩ d).trans
        (hf (by omega : d ≤ dim n + d))
  have h_mul_iInf : ∀ c : ℝ, 0 ≤ c → (⨅ t : ℕ, c * T t) = c * tail := by
    intro c hc
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp
    · refine le_antisymm ?_ (le_ciInf fun t => mul_le_mul_of_nonneg_left (ciInf_le hT_bdd t) hc)
      rw [mul_comm c tail]
      exact (div_le_iff₀ hc_pos).mp (le_ciInf fun t => (div_le_iff₀ hc_pos).mpr
        (by rw [mul_comm]; exact ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact mul_nonneg hc (hT_nonneg s)⟩ t))
  have hcyl_k_ant : Antitone (cylinder n prob k) := cylinder_antitone n hp k
  have hcyl_m_ant : Antitone (cylinder n prob (mode n)) := cylinder_antitone n hp (mode n)
  have hcyl_k_nonneg : ∀ d, 0 ≤ cylinder n prob k d := fun d => cylinder_nonneg n hp k d
  have hcyl_m_nonneg : ∀ d, 0 ≤ cylinder n prob (mode n) d := fun d => cylinder_nonneg n hp (mode n) d
  have hpk : pointMass n prob k = P_k * tail := by
    unfold pointMass
    rw [hiInf_shift _ hcyl_k_ant hcyl_k_nonneg]
    simp_rw [hcyl_k]
    exact h_mul_iInf P_k hPk_nonneg
  have hpm : modalMass n = P_m * tail := by
    unfold modalMass pointMass
    rw [hiInf_shift _ hcyl_m_ant hcyl_m_nonneg]
    simp_rw [hcyl_m]
    exact h_mul_iInf P_m hPm_pos.le
  have hmodal_pos : 0 < modalMass n := modalMass_pos n
  have htail_ne : tail ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpm
    linarith
  rw [hpk, hpm, mul_div_mul_right _ _ htail_ne, Finset.prod_div_distrib]

private lemma binMass_ratio_succ {n r : ℕ} {p : ℝ} (hr : r < n) (hp0 : 0 < p) (hp1 : p < 1) :
    binMass n p (r + 1) / binMass n p r =
      (1 - ((r : ℝ) - n * p) / (n * (1 - p))) / (1 + (((r : ℝ) - n * p) + 1) / (n * p)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hchoose : (n.choose (r + 1) : ℝ) * ((r : ℝ) + 1) = (n.choose r : ℝ) * ((n : ℝ) - r) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt hr)
    have h2 := Nat.choose_mul_factorial_mul_factorial hr.le
    have hf1 : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
    have hf2 : (n - r).factorial = (n - r) * (n - (r + 1)).factorial := by
      have hsub : n - r = (n - (r + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    rw [hf1] at h1
    rw [hf2] at h2
    have h1R : (n.choose (r + 1) : ℝ) * (((r : ℝ) + 1) * r.factorial) * (n - (r + 1)).factorial =
        n.factorial := by exact_mod_cast h1
    have h2R : (n.choose r : ℝ) * r.factorial * (((n : ℝ) - r) * (n - (r + 1)).factorial) =
        n.factorial := by
      have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - r := Nat.cast_sub hr.le
      have h2' : (n.choose r : ℝ) * r.factorial * (((n - r : ℕ) : ℝ) * (n - (r + 1)).factorial) =
          n.factorial := by exact_mod_cast h2
      rwa [hsub] at h2'
    have hfr : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hfnr : ((n - (r + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - (r + 1)))
    have hprod : ((n.choose (r + 1) : ℝ) * ((r : ℝ) + 1)) * (r.factorial * (n - (r + 1)).factorial) =
        ((n.choose r : ℝ) * ((n : ℝ) - r)) * (r.factorial * (n - (r + 1)).factorial) := by
      linarith [h1R, h2R]
    exact mul_right_cancel₀ (mul_ne_zero hfr hfnr) hprod
  have hbm_pos : 0 < binMass n p r := binMass_pos hp0 hp1 hr.le
  have hch_r : (n.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hr.le).ne'
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  have hch_eq : (n.choose (r + 1) : ℝ) = (n.choose r : ℝ) * ((n : ℝ) - r) / ((r : ℝ) + 1) :=
    eq_div_of_mul_eq hr1_ne hchoose
  have hLHS : binMass n p (r + 1) / binMass n p r = ((n : ℝ) - r) / ((r : ℝ) + 1) * (p / (1 - p)) := by
    unfold binMass
    have h1m : n - r = (n - (r + 1)) + 1 := by omega
    rw [pow_succ, h1m, pow_succ, hch_eq]
    have hden_bm : p ^ r * ((1 - p) ^ (n - (r + 1)) * (1 - p)) * (n.choose r : ℝ) ≠ 0 := by
      positivity
    rw [div_eq_iff hden_bm]
    field_simp [hr1_ne, h1p_pos.ne']
  have hden1 : n * (1 - p) ≠ 0 := by positivity
  have hden2 : n * p ≠ 0 := by positivity
  have hnum : 1 - ((r : ℝ) - n * p) / (n * (1 - p)) = ((n : ℝ) - r) / (n * (1 - p)) := by
    field_simp [hden1]; ring
  have hden : 1 + (((r : ℝ) - n * p) + 1) / (n * p) = ((r : ℝ) + 1) / (n * p) := by
    field_simp [hden2]; ring
  rw [hLHS, hnum, hden]
  field_simp [hden1, hden2, hr1_ne, h1p_pos.ne']

private lemma log_binMass_div_step {n r : ℕ} {p : ℝ} (hn : 1 ≤ n) (hr : r < n)
    (hp0 : 0 < p) (hp1 : p < 1)
    (h1 : |((r : ℝ) - n * p) / (n * (1 - p))| ≤ 1 / 2)
    (h2 : |(((r : ℝ) - n * p) + 1) / (n * p)| ≤ 1 / 2) :
    |Real.log (binMass n p (r + 1) / binMass n p r) -
      (-(((r : ℝ) - n * p) / (n * p * (1 - p))) - 1 / (n * p))| ≤
      2 * (((r : ℝ) - n * p) / (n * (1 - p))) ^ 2 + 2 * ((((r : ℝ) - n * p) + 1) / (n * p)) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  let u1 : ℝ := -(((r : ℝ) - n * p) / (n * (1 - p)))
  let u2 : ℝ := (((r : ℝ) - n * p) + 1) / (n * p)
  have hu1_bd : |u1| ≤ 1 / 2 := by simpa [u1] using h1
  have hu2_bd : |u2| ≤ 1 / 2 := h2
  have h1u1_pos : 0 < 1 + u1 := by linarith [(abs_le.mp hu1_bd).1]
  have h1u2_pos : 0 < 1 + u2 := by linarith [(abs_le.mp hu2_bd).1]
  rw [binMass_ratio_succ hr hp0 hp1]
  have heq_ratio : (1 - ((r : ℝ) - n * p) / (n * (1 - p))) / (1 + (((r : ℝ) - n * p) + 1) / (n * p)) =
      (1 + u1) / (1 + u2) := by
    dsimp [u1, u2]; ring
  rw [heq_ratio, Real.log_div h1u1_pos.ne' h1u2_pos.ne']
  have heq_lin : u1 - u2 = -(((r : ℝ) - n * p) / (n * p * (1 - p))) - 1 / (n * p) := by
    dsimp [u1, u2]
    field_simp [hn_pos.ne', hp0.ne', h1p_pos.ne']
    ring
  rw [← heq_lin]
  have hb1 := log_one_add_sub_bound hu1_bd
  have hb2 := log_one_add_sub_bound hu2_bd
  have hsq1 : u1 ^ 2 = (((r : ℝ) - n * p) / (n * (1 - p))) ^ 2 := by dsimp [u1]; ring
  rw [← hsq1]
  calc
    |Real.log (1 + u1) - Real.log (1 + u2) - (u1 - u2)|
        = |(Real.log (1 + u1) - u1) - (Real.log (1 + u2) - u2)| := by ring_nf
    _ ≤ |Real.log (1 + u1) - u1| + |Real.log (1 + u2) - u2| := abs_sub _ _
    _ ≤ 2 * u1 ^ 2 + 2 * u2 ^ 2 := add_le_add hb1 hb2

private lemma sum_Ico_lin_id (a t : ℕ) (x : ℝ) :
    ∑ r ∈ Finset.Ico a (a + t), ((r : ℝ) - x) =
      (1 / 2 : ℝ) * ((((a + t : ℕ) : ℝ) - x) ^ 2 - ((a : ℝ) - x) ^ 2) - (1 / 2 : ℝ) * (t : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show a + (t + 1) = (a + t) + 1 by ring, Finset.sum_Ico_succ_top (by omega), ih]
    push_cast
    ring

private lemma log_div_eq_sum_Ico (f : ℕ → ℝ) (a t : ℕ) (hf : ∀ r ≤ a + t, 0 < f r) :
    Real.log (f (a + t) / f a) = ∑ r ∈ Finset.Ico a (a + t), Real.log (f (r + 1) / f r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show a + (t + 1) = (a + t) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    rw [← ih (fun r hr => hf r (by omega))]
    have ha := hf a (by omega)
    have hat := hf (a + t) (by omega)
    have hat1 := hf (a + t + 1) (by omega)
    rw [← Real.log_mul (div_pos hat ha).ne' (div_pos hat1 hat).ne']
    congr 1
    field_simp [ha.ne', hat.ne']

private lemma geom_sqrt_two_sum (d : ℕ) :
    ∑ j ∈ Finset.range d, (Real.sqrt 2) ^ (j + 1) ≤ 5 * (Real.sqrt 2) ^ d := by
  have hs2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum : (Real.sqrt 2 - 1) * ∑ j ∈ Finset.range d, (Real.sqrt 2) ^ (j + 1) =
      Real.sqrt 2 * ((Real.sqrt 2) ^ d - 1) := by
    have hmul : ∑ j ∈ Finset.range d, (Real.sqrt 2) ^ (j + 1) =
        Real.sqrt 2 * ∑ j ∈ Finset.range d, (Real.sqrt 2) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    rw [hmul, show (Real.sqrt 2 - 1) * (Real.sqrt 2 * ∑ j ∈ Finset.range d, Real.sqrt 2 ^ j) =
        Real.sqrt 2 * ((∑ j ∈ Finset.range d, Real.sqrt 2 ^ j) * (Real.sqrt 2 - 1)) by ring]
    rw [geom_sum_mul]
  have hbound : Real.sqrt 2 * ((Real.sqrt 2) ^ d - 1) ≤ 2 * (Real.sqrt 2) ^ d := by
    have hs2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hs2_le2 : Real.sqrt 2 ≤ 2 := by nlinarith [hs2_sq]
    have hpow_nonneg : 0 ≤ Real.sqrt 2 ^ d := pow_nonneg hs2_nonneg d
    nlinarith
  have hden : 2 ≤ 5 * (Real.sqrt 2 - 1) := by
    nlinarith [hs2_sq, (by positivity : 0 ≤ Real.sqrt 2)]
  have hs_nonneg : 0 ≤ ∑ j ∈ Finset.range d, (Real.sqrt 2) ^ (j + 1) :=
    Finset.sum_nonneg fun j _ => pow_nonneg (Real.sqrt_nonneg 2) _
  have hpos : 0 < Real.sqrt 2 - 1 := sub_pos.mpr hs2
  nlinarith

private lemma local_clt_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ → ℕ, central n A k → (∀ j, dim n ≤ j → k j = mode n j) →
        |(pointMass n prob k / modalMass n) / gaussRatio n k - 1| ≤
          C / Real.sqrt (Real.sqrt n) := by
  let K_A : ℝ := (A + 1) * (4 * (A + 2) ^ 2 + 2)
  let M0 : ℕ := Nat.ceil (10 * K_A + 4 * (A + 2)) + 16
  let N0 : ℕ := M0 ^ 4
  refine ⟨10 * K_A + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N0] with n hn
  intro k hk_cent hk_tail
  have hR_ge : (M0 : ℝ) ≤ Real.sqrt (Real.sqrt n) := by
    have hnR : ((M0 : ℝ) ^ 2) ^ 2 ≤ n := by
      have hm4 : M0 ^ 4 ≤ n := hn
      have hm_eq : ((M0 ^ 2) ^ 2 : ℕ) ≤ n := by linarith [show (M0 ^ 2) ^ 2 = M0 ^ 4 by ring]
      exact_mod_cast hm_eq
    have hsqrt_le : (M0 : ℝ) ^ 2 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hnR
    exact Real.le_sqrt_of_sq_le hsqrt_le
  have hR_pos : 0 < Real.sqrt (Real.sqrt n) := by
    have : (16 : ℝ) ≤ M0 := by exact_mod_cast (by omega : 16 ≤ M0)
    linarith
  have hKA_nonneg : 0 ≤ K_A := by dsimp [K_A]; positivity
  have hM0_ge1 : (10 * K_A + 4 * (A + 2) : ℝ) ≤ M0 := by
    have hceil := Nat.le_ceil (10 * K_A + 4 * (A + 2))
    have hadd : Nat.ceil (10 * K_A + 4 * (A + 2)) ≤ M0 := by dsimp [M0]; omega
    exact hceil.trans (by exact_mod_cast hadd)
  have h4A_le_R : 4 * (A + 2) ≤ Real.sqrt (Real.sqrt n) := by linarith only [hR_ge, hM0_ge1, hKA_nonneg]
  have hKA_le_R : 10 * K_A ≤ Real.sqrt (Real.sqrt n) := by linarith only [hR_ge, hM0_ge1, hA]
  have hn_ge_16_4 : 16 ^ 4 ≤ n := le_trans (Nat.pow_le_pow_left (by omega : 16 ≤ M0) 4) hn
  have hn_pos : 0 < n := by omega
  have h2dim_le_sqrt : (2 : ℝ) ^ dim n ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    have hpow : 2 ^ (2 * dim n) ≤ n := by
      have h2d : 2 * dim n ≤ Nat.log 2 n := by unfold dim; omega
      exact (Nat.pow_le_pow_right (by norm_num) h2d).trans (Nat.pow_log_le_self 2 hn_pos.ne')
    have heq : ((2 : ℝ) ^ dim n) ^ 2 = ((2 ^ (2 * dim n) : ℕ) : ℝ) := by
      push_cast; rw [← pow_mul, Nat.mul_comm]
    rw [heq]
    exact_mod_cast hpow
  have hratio_eq := pointMass_ratio_eq_prod n k hk_tail
  have hterm_log_bd : ∀ j ∈ Finset.range (dim n),
      0 < binMass n (prob j) (k j) ∧
      |Real.log (binMass n (prob j) (k j) / binMass n (prob j) (mode n j)) -
        (-(1 / 2 : ℝ) * (((k j : ℝ) - n * prob j) ^ 2 - ((mode n j : ℝ) - n * prob j) ^ 2) /
          variance n j)| ≤ K_A / Real.sqrt (n * prob j) := by
    intro j hj
    have hj_lt : j < dim n := Finset.mem_range.mp hj
    have hpj_pos : 0 < prob j := prob_pos j
    have hpj_le_half : prob j ≤ 1 / 2 := prob_le_half j
    have hpj_lt_one : prob j < 1 := prob_lt_one j
    have h1p_ge_half : (1 / 2 : ℝ) ≤ 1 - prob j := by linarith
    have h2j_le_sqrt : (2 : ℝ) ^ (j + 1) ≤ Real.sqrt n := by
      have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ dim n := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : j + 1 ≤ dim n)
      exact this.trans h2dim_le_sqrt
    have hnp_ge_sq : Real.sqrt n ≤ n * prob j := by
      unfold prob
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
      calc
        Real.sqrt n * (2 : ℝ) ^ (j + 1) ≤ Real.sqrt n * Real.sqrt n := by gcongr
        _ = n := hsq
    have hsqrt_np_ge_R : Real.sqrt (Real.sqrt n) ≤ Real.sqrt (n * prob j) :=
      Real.sqrt_le_sqrt hnp_ge_sq
    have hnp_pos : 0 < n * prob j := lt_of_lt_of_le (Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)) hnp_ge_sq
    have hvar_pos : 0 < variance n j := by
      unfold variance
      exact mul_pos hnp_pos (by linarith only [hpj_lt_one])
    have hvar_ge : (1 / 2 : ℝ) * (n * prob j) ≤ variance n j := by
      unfold variance
      nlinarith only [hnp_pos, h1p_ge_half]
    have hvar_le : variance n j ≤ n * prob j := by
      unfold variance
      exact mul_le_of_le_one_right hnp_pos.le (by linarith only [hpj_pos])
    have hkj_cent := hk_cent j hj_lt
    have hkj_bd : |(k j : ℝ) - n * prob j| ≤ A * Real.sqrt (n * prob j) :=
      hkj_cent.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar_le) hA.le)
    have hmj_bd : |(mode n j : ℝ) - n * prob j| ≤ 1 := mode_near_mean n j
    have hA2_le_quarter : (A + 2) * Real.sqrt (n * prob j) ≤ (1 / 4 : ℝ) * (n * prob j) := by
      have h1 : 4 * (A + 2) ≤ Real.sqrt (n * prob j) := h4A_le_R.trans hsqrt_np_ge_R
      have hsq : Real.sqrt (n * prob j) * Real.sqrt (n * prob j) = n * prob j :=
        Real.mul_self_sqrt hnp_pos.le
      nlinarith [Real.sqrt_nonneg (n * prob j)]
    have hmin_max_range : ∀ r : ℕ, min (k j) (mode n j) ≤ r → r ≤ max (k j) (mode n j) →
        |(r : ℝ) - n * prob j| ≤ (A + 1) * Real.sqrt (n * prob j) ∧
        1 ≤ r ∧ r < n ∧
        |((r : ℝ) - n * prob j) / (n * (1 - prob j))| ≤ 1 / 2 ∧
        |(((r : ℝ) - n * prob j) + 1) / (n * prob j)| ≤ 1 / 2 ∧
        2 * (((r : ℝ) - n * prob j) / (n * (1 - prob j))) ^ 2 +
          2 * ((((r : ℝ) - n * prob j) + 1) / (n * prob j)) ^ 2 ≤
          4 * (A + 2) ^ 2 / (n * prob j) := by
      intro r hr_lo hr_hi
      have hmin_bd : -((A + 1) * Real.sqrt (n * prob j)) ≤ ((min (k j) (mode n j) : ℕ) : ℝ) - n * prob j := by
        have hA_mul : 0 ≤ A * Real.sqrt (n * prob j) := mul_nonneg hA.le (Real.sqrt_nonneg _)
        rcases le_total (k j) (mode n j) with hkm | hmk
        · rw [min_eq_left hkm]
          linarith only [(abs_le.mp hkj_bd).1, Real.sqrt_nonneg (n * prob j)]
        · rw [min_eq_right hmk]
          have h1 : (1 : ℝ) ≤ Real.sqrt (n * prob j) := by linarith only [hR_ge, hsqrt_np_ge_R, show (16 : ℝ) ≤ M0 by exact_mod_cast (by omega : 16 ≤ M0)]
          linarith only [(abs_le.mp hmj_bd).1, h1, hA_mul]
      have hmax_bd : ((max (k j) (mode n j) : ℕ) : ℝ) - n * prob j ≤ (A + 1) * Real.sqrt (n * prob j) := by
        have hA_mul : 0 ≤ A * Real.sqrt (n * prob j) := mul_nonneg hA.le (Real.sqrt_nonneg _)
        rcases le_total (k j) (mode n j) with hkm | hmk
        · rw [max_eq_right hkm]
          have h1 : (1 : ℝ) ≤ Real.sqrt (n * prob j) := by linarith only [hR_ge, hsqrt_np_ge_R, show (16 : ℝ) ≤ M0 by exact_mod_cast (by omega : 16 ≤ M0)]
          linarith only [(abs_le.mp hmj_bd).2, h1, hA_mul]
        · rw [max_eq_left hmk]
          linarith only [(abs_le.mp hkj_bd).2, Real.sqrt_nonneg (n * prob j)]
      have hr_loR : ((min (k j) (mode n j) : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_lo
      have hr_hiR : (r : ℝ) ≤ ((max (k j) (mode n j) : ℕ) : ℝ) := by exact_mod_cast hr_hi
      have hr_abs : |(r : ℝ) - n * prob j| ≤ (A + 1) * Real.sqrt (n * prob j) := by
        rw [abs_le]; constructor <;> linarith only [hmin_bd, hmax_bd, hr_loR, hr_hiR]
      have hr_quarter : |(r : ℝ) - n * prob j| ≤ (1 / 4 : ℝ) * (n * prob j) := by
        have hsq_nonneg : (0 : ℝ) ≤ Real.sqrt (n * prob j) := Real.sqrt_nonneg _
        linarith only [hr_abs, hA2_le_quarter, hsq_nonneg]
      have hr_ge1 : 1 ≤ r := by
        have h16 : (16 : ℝ) ≤ Real.sqrt (Real.sqrt n) :=
          le_trans (by exact_mod_cast (by omega : 16 ≤ M0)) hR_ge
        have hsq_r : Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n) = Real.sqrt n :=
          Real.mul_self_sqrt (Real.sqrt_nonneg n)
        have hnp_ge8 : (8 : ℝ) ≤ n * prob j := by nlinarith only [hnp_ge_sq, h16, hsq_r]
        have : (1 : ℝ) ≤ (r : ℝ) := by linarith only [hnp_ge8, (abs_le.mp hr_quarter).1]
        exact_mod_cast this
      have hr_lt_n : r < n := by
        have hnp_le : n * prob j ≤ (n : ℝ) / 2 := by
          calc
            (n : ℝ) * prob j ≤ (n : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hpj_le_half (Nat.cast_nonneg n)
            _ = (n : ℝ) / 2 := by ring
        have hnR : (16 : ℝ) ≤ n := by exact_mod_cast (by omega : 16 ≤ n)
        have : (r : ℝ) < n := by linarith only [hnp_le, hnR, (abs_le.mp hr_quarter).2]
        exact_mod_cast this
      have h1p_ge_p : prob j ≤ 1 - prob j := by linarith only [hpj_le_half, h1p_ge_half]
      have hnp_le_n1p : n * prob j ≤ n * (1 - prob j) := mul_le_mul_of_nonneg_left h1p_ge_p (Nat.cast_nonneg n)
      have hn1p_pos : 0 < n * (1 - prob j) := lt_of_lt_of_le hnp_pos hnp_le_n1p
      have hu1_bd : |((r : ℝ) - n * prob j) / (n * (1 - prob j))| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hn1p_pos, div_le_iff₀ hn1p_pos]
        linarith only [hr_quarter, hnp_le_n1p]
      have hr1_abs : |((r : ℝ) - n * prob j) + 1| ≤ (A + 2) * Real.sqrt (n * prob j) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (n * prob j) := by
          linarith only [hR_ge, hsqrt_np_ge_R, show (16 : ℝ) ≤ M0 by exact_mod_cast (by omega : 16 ≤ M0)]
        calc
          |((r : ℝ) - n * prob j) + 1| ≤ |(r : ℝ) - n * prob j| + |1| := abs_add_le ((r : ℝ) - n * prob j) 1
          _ ≤ (A + 1) * Real.sqrt (n * prob j) + Real.sqrt (n * prob j) := by
            rw [abs_one]; exact add_le_add hr_abs h1
          _ = (A + 2) * Real.sqrt (n * prob j) := by ring
      have hu2_bd : |(((r : ℝ) - n * prob j) + 1) / (n * prob j)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hnp_pos, div_le_iff₀ hnp_pos]
        linarith only [hr1_abs, hA2_le_quarter, hnp_pos]
      have hsq1 : (((r : ℝ) - n * prob j) / (n * (1 - prob j))) ^ 2 ≤ (A + 2) ^ 2 / (n * prob j) := by
        have hnum : ((r : ℝ) - n * prob j) ^ 2 ≤ ((A + 2) * Real.sqrt (n * prob j)) ^ 2 := by
          have hsn : (0 : ℝ) ≤ Real.sqrt (n * prob j) := Real.sqrt_nonneg _
          apply sq_le_sq'
          · linarith only [(abs_le.mp hr_abs).1, hsn]
          · linarith only [(abs_le.mp hr_abs).2, hsn]
        rw [mul_pow, Real.sq_sqrt hnp_pos.le] at hnum
        rw [div_pow, div_le_div_iff₀ (pow_pos hn1p_pos 2) hnp_pos]
        have hden : (n * prob j) ^ 2 ≤ (n * (1 - prob j)) ^ 2 := sq_le_sq' (by linarith only [hnp_pos, hn1p_pos]) hnp_le_n1p
        have hA2_sq : 0 ≤ (A + 2) ^ 2 := sq_nonneg _
        calc
          ((r : ℝ) - n * prob j) ^ 2 * (n * prob j)
              ≤ ((A + 2) ^ 2 * (n * prob j)) * (n * prob j) := mul_le_mul_of_nonneg_right hnum hnp_pos.le
          _ = (A + 2) ^ 2 * (n * prob j) ^ 2 := by ring
          _ ≤ (A + 2) ^ 2 * (n * (1 - prob j)) ^ 2 := mul_le_mul_of_nonneg_left hden hA2_sq
      have hsq2 : ((((r : ℝ) - n * prob j) + 1) / (n * prob j)) ^ 2 ≤ (A + 2) ^ 2 / (n * prob j) := by
        have hnum : (((r : ℝ) - n * prob j) + 1) ^ 2 ≤ ((A + 2) * Real.sqrt (n * prob j)) ^ 2 := by
          simpa [sq_abs] using sq_le_sq' (by linarith only [(abs_le.mp hr1_abs).1]) (abs_le.mp hr1_abs).2
        rw [mul_pow, Real.sq_sqrt hnp_pos.le] at hnum
        rw [div_pow, div_le_div_iff₀ (pow_pos hnp_pos 2) hnp_pos]
        have hsq_np : 0 ≤ (n * prob j) ^ 2 := sq_nonneg _
        calc
          (((r : ℝ) - n * prob j) + 1) ^ 2 * (n * prob j)
              ≤ ((A + 2) ^ 2 * (n * prob j)) * (n * prob j) := mul_le_mul_of_nonneg_right hnum hnp_pos.le
          _ = (A + 2) ^ 2 * (n * prob j) ^ 2 := by ring
      refine ⟨hr_abs, hr_ge1, hr_lt_n, hu1_bd, hu2_bd, ?_⟩
      exact (add_le_add (mul_le_mul_of_nonneg_left hsq1 (by norm_num))
        (mul_le_mul_of_nonneg_left hsq2 (by norm_num))).trans_eq (by ring)
    have hkj_lt_n : k j ≤ n :=
      (hmin_max_range (k j) (min_le_left _ _) (le_max_left _ _)).2.2.1.le
    have hkj_pos : 0 < binMass n (prob j) (k j) := binMass_pos hpj_pos hpj_lt_one hkj_lt_n
    have hmj_pos : 0 < binMass n (prob j) (mode n j) := binMass_pos hpj_pos hpj_lt_one (mode_le n j)
    refine ⟨hkj_pos, ?_⟩
    have hIco_step : ∀ a t : ℕ, min (k j) (mode n j) ≤ a → a + t ≤ max (k j) (mode n j) →
        |Real.log (binMass n (prob j) (a + t) / binMass n (prob j) a) -
          (-(1 / 2 : ℝ) * ((((a + t : ℕ) : ℝ) - n * prob j) ^ 2 - ((a : ℝ) - n * prob j) ^ 2) /
            variance n j -
          ((t : ℝ)) * (1 / (n * prob j) - 1 / (2 * variance n j)))| ≤
          (t : ℝ) * (4 * (A + 2) ^ 2 / (n * prob j)) := by
      intro a t ha_lo hat_hi
      have hf_pos : ∀ r ≤ a + t, 0 < binMass n (prob j) r := by
        intro r hr_le
        by_cases hr_lt : r < a
        · have hm_le_n : a ≤ n := by
            have hmax := (hmin_max_range (max (k j) (mode n j))
              (le_trans (min_le_left _ _) (le_max_left _ _)) le_rfl).2.2.1
            omega
          exact binMass_pos hpj_pos hpj_lt_one (by omega)
        · have hr_max := (hmin_max_range r (by omega) (by omega)).2.2.1
          exact binMass_pos hpj_pos hpj_lt_one hr_max.le
      rw [log_div_eq_sum_Ico (binMass n (prob j)) a t hf_pos]
      have hlin_sum := sum_Ico_lin_id a t (n * prob j)
      have hsub_sum :
          ∑ r ∈ Finset.Ico a (a + t), (-(((r : ℝ) - n * prob j) / variance n j) - 1 / (n * prob j)) =
            -(∑ r ∈ Finset.Ico a (a + t), ((r : ℝ) - n * prob j)) / variance n j - (t : ℝ) / (n * prob j) := by
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
          Finset.sum_const, Nat.card_Ico, show a + t - a = t by omega, nsmul_eq_mul, mul_one_div,
          neg_div]
      have hmain_eq : -(1 / 2 : ℝ) * ((((a + t : ℕ) : ℝ) - n * prob j) ^ 2 - ((a : ℝ) - n * prob j) ^ 2) /
            variance n j - (t : ℝ) * (1 / (n * prob j) - 1 / (2 * variance n j)) =
          ∑ r ∈ Finset.Ico a (a + t), (-(((r : ℝ) - n * prob j) / variance n j) - 1 / (n * prob j)) := by
        rw [hsub_sum, hlin_sum]
        field_simp [hvar_pos.ne', hnp_pos.ne']
        ring
      rw [hmain_eq, ← Finset.sum_sub_distrib]
      calc
        |∑ r ∈ Finset.Ico a (a + t), (Real.log (binMass n (prob j) (r + 1) / binMass n (prob j) r) -
            (-(((r : ℝ) - n * prob j) / variance n j) - 1 / (n * prob j)))|
            ≤ ∑ r ∈ Finset.Ico a (a + t), |Real.log (binMass n (prob j) (r + 1) / binMass n (prob j) r) -
                (-(((r : ℝ) - n * prob j) / variance n j) - 1 / (n * prob j))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.Ico a (a + t), (4 * (A + 2) ^ 2 / (n * prob j)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr_mem := Finset.mem_Ico.mp hr
          obtain ⟨_, _, hr_lt_n, hu1, hu2, hsq⟩ :=
            hmin_max_range r (by omega) (by omega)
          have hstep := log_binMass_div_step hn_pos hr_lt_n hpj_pos hpj_lt_one hu1 hu2
          simpa [variance] using hstep.trans hsq
        _ = (t : ℝ) * (4 * (A + 2) ^ 2 / (n * prob j)) := by
          simp [Nat.card_Ico]
    have hdiff_bd : |(k j : ℝ) - (mode n j : ℝ)| ≤ (A + 1) * Real.sqrt (n * prob j) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (n * prob j) := by
        have : (16 : ℝ) ≤ M0 := by exact_mod_cast (by omega : 16 ≤ M0)
        linarith
      calc
        |(k j : ℝ) - (mode n j : ℝ)|
            = |((k j : ℝ) - n * prob j) - ((mode n j : ℝ) - n * prob j)| := by ring_nf
        _ ≤ |(k j : ℝ) - n * prob j| + |(mode n j : ℝ) - n * prob j| := abs_sub _ _
        _ ≤ A * Real.sqrt (n * prob j) + 1 := add_le_add hkj_bd hmj_bd
        _ ≤ (A + 1) * Real.sqrt (n * prob j) := by linarith
    have hlin_err : |1 / (n * prob j) - 1 / (2 * variance n j)| ≤ 2 / (n * prob j) := by
      have h1 : 0 ≤ 1 / (n * prob j) := by positivity
      have h2 : 0 ≤ 1 / (2 * variance n j) := by positivity
      have h3 : 1 / (2 * variance n j) ≤ 1 / (n * prob j) := by
        rw [div_le_div_iff₀ (by positivity) hnp_pos]; linarith only [hvar_ge]
      have h2x : (2 : ℝ) / (n * prob j) = 2 * (1 / (n * prob j)) := by ring
      rw [h2x, abs_le]
      exact ⟨by linarith only [h1, h2, h3], by linarith only [h1, h2, h3]⟩
    rcases le_total (mode n j) (k j) with hmk | hkm
    · have ht := hIco_step (mode n j) (k j - mode n j) (by simp [min_eq_right hmk])
        (by rw [Nat.add_sub_of_le hmk]; exact le_max_left _ _)
      rw [Nat.add_sub_of_le hmk] at ht
      have ht_cast : ((k j - mode n j : ℕ) : ℝ) = (k j : ℝ) - (mode n j : ℝ) :=
        Nat.cast_sub hmk
      rw [ht_cast] at ht
      have herr_mul : |((k j : ℝ) - (mode n j : ℝ)) * (1 / (n * prob j) - 1 / (2 * variance n j))| ≤
          ((k j : ℝ) - (mode n j : ℝ)) * (2 / (n * prob j)) := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmk))]
        exact mul_le_mul_of_nonneg_left hlin_err (sub_nonneg.mpr (by exact_mod_cast hmk))
      calc
        |Real.log (binMass n (prob j) (k j) / binMass n (prob j) (mode n j)) -
            (-(1 / 2 : ℝ) * (((k j : ℝ) - n * prob j) ^ 2 - ((mode n j : ℝ) - n * prob j) ^ 2) /
              variance n j)|
            ≤ |Real.log (binMass n (prob j) (k j) / binMass n (prob j) (mode n j)) -
                (-(1 / 2 : ℝ) * (((k j : ℝ) - n * prob j) ^ 2 - ((mode n j : ℝ) - n * prob j) ^ 2) /
                  variance n j -
                ((k j : ℝ) - (mode n j : ℝ)) * (1 / (n * prob j) - 1 / (2 * variance n j)))| +
              |((k j : ℝ) - (mode n j : ℝ)) * (1 / (n * prob j) - 1 / (2 * variance n j))| := by
          have hsub := abs_add_le
            (Real.log (binMass n (prob j) (k j) / binMass n (prob j) (mode n j)) -
              (-(1 / 2 : ℝ) * (((k j : ℝ) - n * prob j) ^ 2 - ((mode n j : ℝ) - n * prob j) ^ 2) /
                variance n j -
              ((k j : ℝ) - (mode n j : ℝ)) * (1 / (n * prob j) - 1 / (2 * variance n j))))
            (-(((k j : ℝ) - (mode n j : ℝ)) * (1 / (n * prob j) - 1 / (2 * variance n j))))
          rw [abs_neg] at hsub
          refine hsub.trans' (le_of_eq (congrArg abs (by ring)))
        _ ≤ ((k j : ℝ) - (mode n j : ℝ)) * (4 * (A + 2) ^ 2 / (n * prob j)) +
              ((k j : ℝ) - (mode n j : ℝ)) * (2 / (n * prob j)) := add_le_add ht herr_mul
        _ = ((k j : ℝ) - (mode n j : ℝ)) * ((4 * (A + 2) ^ 2 + 2) / (n * prob j)) := by ring
        _ ≤ |(k j : ℝ) - (mode n j : ℝ)| * ((4 * (A + 2) ^ 2 + 2) / (n * prob j)) := by
          gcongr; exact le_abs_self _
        _ ≤ ((A + 1) * Real.sqrt (n * prob j)) * ((4 * (A + 2) ^ 2 + 2) / (n * prob j)) := by gcongr
        _ = K_A / Real.sqrt (n * prob j) := by
          dsimp [K_A]
          have hsq : Real.sqrt (n * prob j) * Real.sqrt (n * prob j) = n * prob j :=
            Real.mul_self_sqrt hnp_pos.le
          have hs_ne : Real.sqrt (n * prob j) ≠ 0 := (Real.sqrt_pos.mpr hnp_pos).ne'
          calc
            (A + 1) * Real.sqrt (n * prob j) * ((4 * (A + 2) ^ 2 + 2) / (n * prob j))
                = ((A + 1) * (4 * (A + 2) ^ 2 + 2) * Real.sqrt (n * prob j)) /
                    (Real.sqrt (n * prob j) * Real.sqrt (n * prob j)) := by rw [hsq]; ring
            _ = ((A + 1) * (4 * (A + 2) ^ 2 + 2)) / Real.sqrt (n * prob j) := by
                rw [mul_div_mul_right _ _ hs_ne]
    · have ht := hIco_step (k j) (mode n j - k j) (by simp [min_eq_left hkm])
        (by rw [Nat.add_sub_of_le hkm]; exact le_max_right _ _)
      rw [Nat.add_sub_of_le hkm] at ht
      have ht_cast : ((mode n j - k j : ℕ) : ℝ) = (mode n j : ℝ) - (k j : ℝ) :=
        Nat.cast_sub hkm
      rw [ht_cast] at ht
      have hrev_log : Real.log (binMass n (prob j) (k j) / binMass n (prob j) (mode n j)) =
          -Real.log (binMass n (prob j) (mode n j) / binMass n (prob j) (k j)) := by
        rw [← Real.log_inv, inv_div]
      rw [hrev_log]
      have herr_mul : |((mode n j : ℝ) - (k j : ℝ)) * (1 / (n * prob j) - 1 / (2 * variance n j))| ≤
          ((mode n j : ℝ) - (k j : ℝ)) * (2 / (n * prob j)) := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hkm))]
        exact mul_le_mul_of_nonneg_left hlin_err (sub_nonneg.mpr (by exact_mod_cast hkm))
      calc
        |-Real.log (binMass n (prob j) (mode n j) / binMass n (prob j) (k j)) -
            (-(1 / 2 : ℝ) * (((k j : ℝ) - n * prob j) ^ 2 - ((mode n j : ℝ) - n * prob j) ^ 2) /
              variance n j)|
            = |Real.log (binMass n (prob j) (mode n j) / binMass n (prob j) (k j)) -
                (-(1 / 2 : ℝ) * (((mode n j : ℝ) - n * prob j) ^ 2 - ((k j : ℝ) - n * prob j) ^ 2) /
                  variance n j)| := by
          rw [← abs_neg]; congr 1; ring
        _ ≤ |Real.log (binMass n (prob j) (mode n j) / binMass n (prob j) (k j)) -
                (-(1 / 2 : ℝ) * (((mode n j : ℝ) - n * prob j) ^ 2 - ((k j : ℝ) - n * prob j) ^ 2) /
                  variance n j -
                ((mode n j : ℝ) - (k j : ℝ)) * (1 / (n * prob j) - 1 / (2 * variance n j)))| +
              |((mode n j : ℝ) - (k j : ℝ)) * (1 / (n * prob j) - 1 / (2 * variance n j))| := by
          have hsub := abs_add_le
            (Real.log (binMass n (prob j) (mode n j) / binMass n (prob j) (k j)) -
              (-(1 / 2 : ℝ) * (((mode n j : ℝ) - n * prob j) ^ 2 - ((k j : ℝ) - n * prob j) ^ 2) /
                variance n j -
              ((mode n j : ℝ) - (k j : ℝ)) * (1 / (n * prob j) - 1 / (2 * variance n j))))
            (-(((mode n j : ℝ) - (k j : ℝ)) * (1 / (n * prob j) - 1 / (2 * variance n j))))
          rw [abs_neg] at hsub
          refine hsub.trans' (le_of_eq (congrArg abs (by ring)))
        _ ≤ ((mode n j : ℝ) - (k j : ℝ)) * (4 * (A + 2) ^ 2 / (n * prob j)) +
              ((mode n j : ℝ) - (k j : ℝ)) * (2 / (n * prob j)) := add_le_add ht herr_mul
        _ = ((mode n j : ℝ) - (k j : ℝ)) * ((4 * (A + 2) ^ 2 + 2) / (n * prob j)) := by ring
        _ ≤ |(k j : ℝ) - (mode n j : ℝ)| * ((4 * (A + 2) ^ 2 + 2) / (n * prob j)) := by
          gcongr; rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ ((A + 1) * Real.sqrt (n * prob j)) * ((4 * (A + 2) ^ 2 + 2) / (n * prob j)) := by gcongr
        _ = K_A / Real.sqrt (n * prob j) := by
          dsimp [K_A]
          have hsq : Real.sqrt (n * prob j) * Real.sqrt (n * prob j) = n * prob j :=
            Real.mul_self_sqrt hnp_pos.le
          have hs_ne : Real.sqrt (n * prob j) ≠ 0 := (Real.sqrt_pos.mpr hnp_pos).ne'
          calc
            (A + 1) * Real.sqrt (n * prob j) * ((4 * (A + 2) ^ 2 + 2) / (n * prob j))
                = ((A + 1) * (4 * (A + 2) ^ 2 + 2) * Real.sqrt (n * prob j)) /
                    (Real.sqrt (n * prob j) * Real.sqrt (n * prob j)) := by rw [hsq]; ring
            _ = ((A + 1) * (4 * (A + 2) ^ 2 + 2)) / Real.sqrt (n * prob j) := by
                rw [mul_div_mul_right _ _ hs_ne]
  have hprod_pos : 0 < pointMass n prob k / modalMass n := by
    rw [hratio_eq]
    refine Finset.prod_pos fun j hj => div_pos (hterm_log_bd j hj).1
      (binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j))
  have hgauss_pos : 0 < gaussRatio n k := by unfold gaussRatio; positivity
  let t : ℝ := Real.log ((pointMass n prob k / modalMass n) / gaussRatio n k)
  have hexp_t : (pointMass n prob k / modalMass n) / gaussRatio n k = Real.exp t :=
    (Real.exp_log (div_pos hprod_pos hgauss_pos)).symm
  have ht_eq : t = ∑ j ∈ Finset.range (dim n),
      (Real.log (binMass n (prob j) (k j) / binMass n (prob j) (mode n j)) -
        (-(1 / 2 : ℝ) * (((k j : ℝ) - n * prob j) ^ 2 - ((mode n j : ℝ) - n * prob j) ^ 2) /
          variance n j)) := by
    dsimp [t]
    rw [Real.log_div hprod_pos.ne' hgauss_pos.ne', hratio_eq, Real.log_prod]
    · unfold gaussRatio
      rw [Real.log_exp, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    · intro j hj
      exact (div_pos (hterm_log_bd j hj).1
        (binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j))).ne'
  have hsum_inv_sqrt :
      ∑ j ∈ Finset.range (dim n), 1 / Real.sqrt (n * prob j) ≤ 5 / Real.sqrt (Real.sqrt n) := by
    have hsqrt_pow2 : ∀ m : ℕ, Real.sqrt ((2 : ℝ) ^ m) = (Real.sqrt 2) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
    have hterm_eq : ∀ j : ℕ, 1 / Real.sqrt (n * prob j) = (Real.sqrt 2) ^ (j + 1) / Real.sqrt n := by
      intro j
      unfold prob
      rw [show (n : ℝ) * (1 / 2 : ℝ) ^ (j + 1) = (n : ℝ) / (2 : ℝ) ^ (j + 1) by
        rw [one_div, inv_pow, div_eq_mul_inv]]
      rw [Real.sqrt_div (Nat.cast_nonneg n), hsqrt_pow2, one_div, inv_div]
    simp_rw [hterm_eq, ← Finset.sum_div]
    have hgeom := geom_sqrt_two_sum (dim n)
    have hs2_dim : (Real.sqrt 2) ^ dim n ≤ Real.sqrt (Real.sqrt n) := by
      apply Real.le_sqrt_of_sq_le
      rw [← hsqrt_pow2, Real.sq_sqrt (by positivity)]
      exact h2dim_le_sqrt
    have hsq_n : Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n) = Real.sqrt n :=
      Real.mul_self_sqrt (Real.sqrt_nonneg n)
    calc
      (∑ j ∈ Finset.range (dim n), Real.sqrt 2 ^ (j + 1)) / Real.sqrt n
          ≤ (5 * Real.sqrt (Real.sqrt n)) / Real.sqrt n := by
        gcongr
        linarith only [hgeom, hs2_dim]
      _ = 5 / Real.sqrt (Real.sqrt n) := by
        calc
          (5 * Real.sqrt (Real.sqrt n)) / Real.sqrt n
              = (5 * Real.sqrt (Real.sqrt n)) / (Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n)) := by
            rw [hsq_n]
          _ = 5 / Real.sqrt (Real.sqrt n) := mul_div_mul_right 5 (Real.sqrt (Real.sqrt n)) hR_pos.ne'
  have ht_bd : |t| ≤ (5 * K_A) / Real.sqrt (Real.sqrt n) := by
    rw [ht_eq]
    calc
      |∑ j ∈ Finset.range (dim n), _|
          ≤ ∑ j ∈ Finset.range (dim n), |Real.log (binMass n (prob j) (k j) / binMass n (prob j) (mode n j)) -
              (-(1 / 2 : ℝ) * (((k j : ℝ) - n * prob j) ^ 2 - ((mode n j : ℝ) - n * prob j) ^ 2) /
                variance n j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (dim n), K_A / Real.sqrt (n * prob j) :=
        Finset.sum_le_sum fun j hj => (hterm_log_bd j hj).2
      _ = K_A * ∑ j ∈ Finset.range (dim n), 1 / Real.sqrt (n * prob j) := by
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum, one_mul]
      _ ≤ K_A * (5 / Real.sqrt (Real.sqrt n)) := by gcongr
      _ = (5 * K_A) / Real.sqrt (Real.sqrt n) := by ring
  have ht_half : |t| ≤ 1 / 2 := by
    have hdiv_le : (5 * K_A) / Real.sqrt (Real.sqrt n) ≤ 1 / 2 := by
      rw [div_le_iff₀ hR_pos]
      linarith
    exact ht_bd.trans hdiv_le
  rw [hexp_t]
  calc
    |Real.exp t - 1| ≤ 2 * |t| := abs_exp_sub_one_le_two ht_half
    _ ≤ 2 * ((5 * K_A) / Real.sqrt (Real.sqrt n)) := by gcongr
    _ = (10 * K_A) / Real.sqrt (Real.sqrt n) := by ring
    _ ≤ (10 * K_A + 1) / Real.sqrt (Real.sqrt n) := by gcongr; linarith

end OMA.S_mo_190458.Proof

/-- Pointwise local limit example on the infinite-rank lattice: fair coin vanishes identically,
geometric probabilities give strictly positive modal mass with quadratic log-asymptotics, and
central coordinates agree with the truncated Gaussian ratio up to `O(n^(-1/4))`. -/
theorem OMA.solution : type_of% @OMA.S_mo_190458.main := by
  refine ⟨?_, OMA.S_mo_190458.Proof.modalMass_pos, OMA.S_mo_190458.Proof.modalMass_log_tendsto,
    OMA.S_mo_190458.Proof.local_clt_bound⟩
  intro n hn k
  have hp : ∀ j : ℕ, (0 : ℝ) ≤ (fun _ => 1 / 2 : ℕ → ℝ) j ∧ (fun _ => 1 / 2 : ℕ → ℝ) j ≤ 1 :=
    fun _ => ⟨by norm_num, by norm_num⟩
  refine le_antisymm ?_ (OMA.S_mo_190458.Proof.pointMass_nonneg n hp k)
  have htend : Filter.Tendsto (fun d : ℕ => (1 / 2 : ℝ) ^ d) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun d => ?_
  have hle : OMA.S_mo_190458.pointMass n (fun _ => 1 / 2) k ≤
      OMA.S_mo_190458.cylinder n (fun _ => 1 / 2) k d :=
    OMA.S_mo_190458.Proof.pointMass_le_cylinder n hp k d
  have hcyl : OMA.S_mo_190458.cylinder n (fun _ => 1 / 2) k d ≤ (1 / 2 : ℝ) ^ d := by
    unfold OMA.S_mo_190458.cylinder
    calc
      ∏ j ∈ Finset.range d, OMA.S_mo_190458.binMass n (1 / 2) (k j)
          ≤ ∏ _ ∈ Finset.range d, (1 / 2 : ℝ) :=
        Finset.prod_le_prod
          (fun j _ => OMA.S_mo_190458.Proof.binMass_nonneg (by norm_num) (by norm_num) _)
          (fun j _ => OMA.S_mo_190458.Proof.binMass_half_le_half hn (k j))
      _ = (1 / 2 : ℝ) ^ d := by simp
  exact hle.trans hcyl
