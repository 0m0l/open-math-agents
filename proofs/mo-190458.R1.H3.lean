import OMAReductions.R_mo_190458_R1

open OMA.S_mo_190458 Filter Finset
open scoped Topology Nat

private lemma prob_eq_inv_pow (j : ℕ) : prob j = ((2 : ℝ) ^ (j + 1))⁻¹ := by
  unfold prob
  rw [one_div, inv_pow]

private lemma prob_pos (j : ℕ) : 0 < prob j := by
  unfold prob
  positivity

private lemma prob_le_half (j : ℕ) : prob j ≤ 1 / 2 := by
  unfold prob
  rw [pow_succ]
  exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma half_le_one_sub_prob (j : ℕ) : 1 / 2 ≤ 1 - prob j := by
  linarith [prob_le_half j]

private lemma mode_le_n (n j : ℕ) : mode n j ≤ n := by
  unfold mode
  have h2 : 2 ≤ 2 ^ (j + 1) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using h1
  have hdiv : (n + 1) / 2 ^ (j + 1) ≤ (n + 1) / 2 := Nat.div_le_div_left h2 (by decide)
  omega

private lemma binMass_pos_of_le {n k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hkn : k ≤ n) :
    0 < binMass n p k := by
  unfold binMass
  have h1mp : 0 < 1 - p := by linarith
  have hch : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  positivity

private lemma binMass_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    binMass n p k ≤ 1 := by
  by_cases hkn : k ≤ n
  · have h1mp : 0 ≤ 1 - p := by linarith
    have hsum : ∑ m ∈ range (n + 1), binMass n p m = 1 := by
      have hpow := add_pow p (1 - p) n
      rw [add_sub_cancel, one_pow] at hpow
      simpa [binMass] using hpow.symm
    rw [← hsum]
    exact single_le_sum (fun m _ => by unfold binMass; positivity) (mem_range.mpr (by omega))
  · unfold binMass
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma cylinder_pos (n d : ℕ) : 0 < cylinder n prob (mode n) d := by
  unfold cylinder
  refine prod_pos fun j _ => binMass_pos_of_le (prob_pos j) ?_ (mode_le_n n j)
  linarith [prob_le_half j]

private lemma cylinder_antitone (n : ℕ) : Antitone (cylinder n prob (mode n)) := by
  refine antitone_nat_of_succ_le fun d => ?_
  unfold cylinder
  rw [prod_range_succ]
  exact mul_le_of_le_one_right (le_of_lt (cylinder_pos n d))
    (binMass_le_one (le_of_lt (prob_pos d)) (by linarith [prob_le_half d]) _)

private lemma exp_neg_two_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1mx : 0 ≤ 1 - x := by linarith
  have hprod : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hmul : 1 ≤ Real.exp (2 * x) * (1 - x) :=
    le_trans hprod (mul_le_mul_of_nonneg_right hexp h1mx)
  have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (-2 * x))
  rw [mul_one, ← mul_assoc, ← Real.exp_add, show -2 * x + 2 * x = 0 by ring, Real.exp_zero,
    one_mul] at hmul2
  exact hmul2

private lemma sum_Ico_prob_le (M d : ℕ) (hMd : M ≤ d) :
    ∑ j ∈ Ico M d, prob j ≤ (1 / 2 : ℝ) ^ M := by
  induction d, hMd using Nat.le_induction with
  | base =>
    simp only [Ico_self, sum_empty]
    positivity
  | succ d hMd ih =>
    have hstep : ∑ j ∈ Ico M d, prob j = (1 / 2 : ℝ) ^ M - (1 / 2 : ℝ) ^ d := by
      clear ih
      induction d, hMd using Nat.le_induction with
      | base => simp
      | succ k hMk ihk =>
        rw [Finset.sum_Ico_succ_top hMk, ihk]
        unfold prob
        ring
    rw [Finset.sum_Ico_succ_top hMd, hstep]
    unfold prob
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d + 1) := by positivity
    linarith [show (1 / 2 : ℝ) ^ d - (1 / 2 : ℝ) ^ (d + 1) = (1 / 2 : ℝ) ^ (d + 1) by ring]

private lemma cylinder_tail_ge (n M d : ℕ) (hM : n + 1 < 2 ^ (M + 1)) :
    cylinder n prob (mode n) M * Real.exp (-2 * (n : ℝ) * (1 / 2 : ℝ) ^ M) ≤
      cylinder n prob (mode n) d := by
  by_cases hMd : M ≤ d
  · have hsplit : cylinder n prob (mode n) d =
        cylinder n prob (mode n) M * ∏ j ∈ Ico M d, binMass n (prob j) (mode n j) := by
      unfold cylinder
      rw [← prod_range_mul_prod_Ico _ hMd]
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (cylinder_pos n M))
    have hterm : ∀ j ∈ Ico M d,
        Real.exp (-2 * (n : ℝ) * prob j) ≤ binMass n (prob j) (mode n j) := by
      intro j hj
      have hjM : M ≤ j := (mem_Ico.mp hj).1
      have hpow : 2 ^ (M + 1) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmode0 : mode n j = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (lt_of_lt_of_le hM hpow))
      rw [hmode0]
      unfold binMass
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have h1 := pow_le_pow_left₀ (Real.exp_nonneg _)
        (exp_neg_two_mul_le (le_of_lt (prob_pos j)) (prob_le_half j)) n
      rw [← Real.exp_nat_mul] at h1
      simpa [mul_assoc, mul_left_comm, mul_comm] using h1
    have hprod := prod_le_prod (fun j _ => Real.exp_nonneg _) hterm
    rw [← Real.exp_sum] at hprod
    refine le_trans ?_ hprod
    rw [Real.exp_le_exp]
    have hsum_eq : (∑ j ∈ Ico M d, -2 * (n : ℝ) * prob j) =
        -2 * (n : ℝ) * ∑ j ∈ Ico M d, prob j := by
      rw [mul_sum]
    rw [hsum_eq]
    have hle := sum_Ico_prob_le M d hMd
    have hn0 : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    nlinarith
  · have hdM : cylinder n prob (mode n) M ≤ cylinder n prob (mode n) d :=
      cylinder_antitone n (by omega)
    have hexp1 : Real.exp (-2 * (n : ℝ) * (1 / 2 : ℝ) ^ M) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0 : ℝ) ≤ 2 * (n : ℝ) * (1 / 2 : ℝ) ^ M := by positivity
      linarith
    exact le_trans (mul_le_of_le_one_right (le_of_lt (cylinder_pos n M)) hexp1) hdM

private lemma modalMass_pos_all (n : ℕ) : 0 < modalMass n := by
  have hpow : n + 1 < 2 ^ (n + 1) := by
    induction n with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      omega
  have hlb : cylinder n prob (mode n) n * Real.exp (-2 * (n : ℝ) * (1 / 2 : ℝ) ^ n) ≤
      modalMass n :=
    le_ciInf fun d => cylinder_tail_ge n n d hpow
  exact lt_of_lt_of_le (mul_pos (cylinder_pos n n) (Real.exp_pos _)) hlb

private lemma modalMass_le_cylinder (n d : ℕ) :
    modalMass n ≤ cylinder n prob (mode n) d :=
  ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact le_of_lt (cylinder_pos n m)⟩ d

private lemma factorial_ge {m : ℕ} (_hm : 1 ≤ m) :
    Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m ≤ (m ! : ℝ) := by
  have hst := Stirling.le_factorial_stirling m
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hsq : Real.sqrt m ≤ Real.sqrt (2 * Real.pi * m) :=
    Real.sqrt_le_sqrt (by nlinarith [ (Nat.cast_nonneg m : (0 : ℝ) ≤ m) ])
  exact le_trans (mul_le_mul_of_nonneg_right hsq (by positivity)) hst

private lemma factorial_le {m : ℕ} (hm : 1 ≤ m) :
    (m ! : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have hanti : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
    rw [hm_eq]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
  rw [Stirling.stirlingSeq_one] at hanti
  unfold Stirling.stirlingSeq at hanti
  have hden : 0 < Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity
  have hmul := (div_le_iff₀ hden).mp hanti
  have hsq2 : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt m :=
    Real.sqrt_mul (by norm_num) (m : ℝ)
  have h2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [hsq2] at hmul
  refine le_trans hmul (le_of_eq ?_)
  field_simp [h2ne]

private noncomputable def gibbs (n k : ℕ) (p : ℝ) : ℝ :=
  ((n : ℝ) * p / k) ^ k * ((n : ℝ) * (1 - p) / (n - k : ℕ)) ^ (n - k)

private lemma binMass_stirling_bounds {n k : ℕ} {p : ℝ}
    (hk1 : 1 ≤ k) (hnk1 : 1 ≤ n - k) (hp0 : 0 < p) (hp1 : p < 1) :
    (Real.exp 1) ^ (-2 : ℤ) * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) *
        gibbs n k p ≤ binMass n p k ∧
    binMass n p k ≤
      Real.exp 1 * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) * gibbs n k p := by
  have hkn : k ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have h1mp : 0 < 1 - p := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have hch_eq : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k) ! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hfn_lo := factorial_ge hn1
  have hfn_hi := factorial_le hn1
  have hfk_lo := factorial_ge hk1
  have hfk_hi := factorial_le hk1
  have hfnk_lo := factorial_ge hnk1
  have hfnk_hi := factorial_le hnk1
  have hexp_split : Real.exp 1 ^ k * Real.exp 1 ^ (n - k) = Real.exp 1 ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  have hpow_id : p ^ k * (1 - p) ^ (n - k) * ((n : ℝ) / Real.exp 1) ^ n =
      gibbs n k p * (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) := by
    unfold gibbs
    rw [div_pow, div_pow, div_pow, div_pow, div_pow]
    have hk_ne : (k : ℝ) ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt hk_pos)
    have hnk_ne : ((n - k : ℕ) : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (ne_of_gt hnk_pos)
    have he_n : Real.exp 1 ^ n ≠ 0 := pow_ne_zero _ (ne_of_gt (Real.exp_pos 1))
    have he_k : Real.exp 1 ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt (Real.exp_pos 1))
    have he_nk : Real.exp 1 ^ (n - k) ≠ 0 := pow_ne_zero _ (ne_of_gt (Real.exp_pos 1))
    have hn_split : (n : ℝ) ^ k * (n : ℝ) ^ (n - k) = (n : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    field_simp [hk_ne, hnk_ne, he_n, he_k, he_nk]
    rw [mul_pow, mul_pow, mul_assoc _ (Real.exp 1 ^ k), hexp_split, ← hn_split]
    ring
  have hfk_pos : (0 : ℝ) < (k ! : ℝ) * ((n - k) ! : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (Nat.cast_pos.mpr (Nat.factorial_pos (n - k)))
  have hbm_id : binMass n p k * ((k ! : ℝ) * ((n - k) ! : ℝ)) =
      p ^ k * (1 - p) ^ (n - k) * (n ! : ℝ) := by
    unfold binMass
    linear_combination p ^ k * (1 - p) ^ (n - k) * hch_eq
  let Q : ℝ := ((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  constructor
  · suffices hmul : (Real.exp 1) ^ (-2 : ℤ) * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) *
        gibbs n k p * ((k ! : ℝ) * ((n - k) ! : ℝ)) ≤
        binMass n p k * ((k ! : ℝ) * ((n - k) ! : ℝ)) by
      exact le_of_mul_le_mul_right hmul hfk_pos
    rw [hbm_id]
    have hprod_hi : (k ! : ℝ) * ((n - k) ! : ℝ) ≤
        Real.exp 1 ^ 2 * (Real.sqrt k * Real.sqrt (n - k : ℕ)) * Q := by
      have hm := mul_le_mul hfk_hi hfnk_hi (by positivity) (by positivity)
      dsimp only [Q]
      linarith [show (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) *
          (Real.exp 1 * Real.sqrt (n - k : ℕ) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) =
          Real.exp 1 ^ 2 * (Real.sqrt k * Real.sqrt (n - k : ℕ)) *
            (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) by ring]
    have hstep1 := mul_le_mul_of_nonneg_left hprod_hi
      (show 0 ≤ (Real.exp 1) ^ (-2 : ℤ) * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) *
        gibbs n k p by unfold gibbs; positivity)
    have hsimp : (Real.exp 1) ^ (-2 : ℤ) * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) *
        gibbs n k p * (Real.exp 1 ^ 2 * (Real.sqrt k * Real.sqrt (n - k : ℕ)) * Q) =
        Real.sqrt n * (gibbs n k p * Q) := by
      have hsqk_ne : Real.sqrt k * Real.sqrt (n - k : ℕ) ≠ 0 :=
        ne_of_gt (mul_pos (Real.sqrt_pos.mpr hk_pos) (Real.sqrt_pos.mpr hnk_pos))
      have he_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      rw [zpow_neg, zpow_two]
      field_simp [hsqk_ne, he_ne]
    rw [hsimp, ← hpow_id] at hstep1
    have hstep2 := mul_le_mul_of_nonneg_left hfn_lo (show 0 ≤ p ^ k * (1 - p) ^ (n - k) by positivity)
    linarith [show Real.sqrt n * (p ^ k * (1 - p) ^ (n - k) * ((n : ℝ) / Real.exp 1) ^ n) =
      p ^ k * (1 - p) ^ (n - k) * (Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) by ring]
  · suffices hmul : binMass n p k * ((k ! : ℝ) * ((n - k) ! : ℝ)) ≤
        Real.exp 1 * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) *
          gibbs n k p * ((k ! : ℝ) * ((n - k) ! : ℝ)) by
      exact le_of_mul_le_mul_right hmul hfk_pos
    rw [hbm_id]
    have hprod_lo : (Real.sqrt k * Real.sqrt (n - k : ℕ)) * Q ≤ (k ! : ℝ) * ((n - k) ! : ℝ) := by
      have hm := mul_le_mul hfk_lo hfnk_lo (by positivity) (by positivity)
      dsimp only [Q]
      linarith [show (Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) *
          (Real.sqrt (n - k : ℕ) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) =
          (Real.sqrt k * Real.sqrt (n - k : ℕ)) *
            (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) by ring]
    have hstep1 := mul_le_mul_of_nonneg_left hprod_lo
      (show 0 ≤ Real.exp 1 * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) *
        gibbs n k p by unfold gibbs; positivity)
    have hsimp : Real.exp 1 * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) *
        gibbs n k p * ((Real.sqrt k * Real.sqrt (n - k : ℕ)) * Q) =
        Real.exp 1 * Real.sqrt n * (gibbs n k p * Q) := by
      have hsqk_ne : Real.sqrt k * Real.sqrt (n - k : ℕ) ≠ 0 :=
        ne_of_gt (mul_pos (Real.sqrt_pos.mpr hk_pos) (Real.sqrt_pos.mpr hnk_pos))
      field_simp [hsqk_ne]
    rw [hsimp, ← hpow_id] at hstep1
    have hstep2 := mul_le_mul_of_nonneg_left hfn_hi (show 0 ≤ p ^ k * (1 - p) ^ (n - k) by positivity)
    linarith [show Real.exp 1 * Real.sqrt n * (p ^ k * (1 - p) ^ (n - k) * ((n : ℝ) / Real.exp 1) ^ n) =
      p ^ k * (1 - p) ^ (n - k) * (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) by ring]

private lemma gibbs_le_one {n k : ℕ} {p : ℝ}
    (hk1 : 1 ≤ k) (hnk1 : 1 ≤ n - k) (hp0 : 0 < p) (hp1 : p < 1) :
    gibbs n k p ≤ 1 := by
  have hkn : k ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have h1mp : 0 < 1 - p := by linarith
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  have hg_pos : 0 < gibbs n k p := by unfold gibbs; positivity
  rw [← Real.log_le_log_iff hg_pos zero_lt_one, Real.log_one]
  unfold gibbs
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hl1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos hn_pos hp0) hk_pos)) (Nat.cast_nonneg k)
  have hl2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos hn_pos h1mp) hnk_pos)) (Nat.cast_nonneg (n - k))
  have hsum_zero : (k : ℝ) * ((n : ℝ) * p / (k : ℝ) - 1) +
      ((n - k : ℕ) : ℝ) * ((n : ℝ) * (1 - p) / ((n - k : ℕ) : ℝ) - 1) = 0 := by
    field_simp [ne_of_gt hk_pos, ne_of_gt hnk_pos]
    rw [hnk_cast]
    ring
  linarith

private lemma gibbs_ge_exp_neg_four {n k : ℕ} {p : ℝ}
    (hk1 : 1 ≤ k) (hnk1 : 1 ≤ n - k) (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    (hnp : 1 / 2 ≤ (n : ℝ) * p) (hdiff : ((k : ℝ) - (n : ℝ) * p) ^ 2 ≤ 1) :
    Real.exp (-4) ≤ gibbs n k p := by
  have hkn : k ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have h1mp : 1 / 2 ≤ 1 - p := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  have hg_pos : 0 < gibbs n k p := by unfold gibbs; positivity
  rw [← Real.log_le_log_iff (Real.exp_pos _) hg_pos, Real.log_exp]
  suffices hneg : Real.log ((gibbs n k p)⁻¹) ≤ 4 by
    rw [Real.log_inv] at hneg
    linarith
  have hinv_eq : (gibbs n k p)⁻¹ =
      ((k : ℝ) / ((n : ℝ) * p)) ^ k * (((n - k : ℕ) : ℝ) / ((n : ℝ) * (1 - p))) ^ (n - k) := by
    unfold gibbs
    rw [mul_inv, ← inv_pow, ← inv_pow, inv_div, inv_div]
  rw [hinv_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hl1 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hk_pos (mul_pos hn_pos hp0))) (Nat.cast_nonneg k)
  have hl2 := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hnk_pos (mul_pos hn_pos h1mp_pos)))
    (Nat.cast_nonneg (n - k))
  have halg : (k : ℝ) * ((k : ℝ) / ((n : ℝ) * p) - 1) +
      ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) / ((n : ℝ) * (1 - p)) - 1) =
      ((k : ℝ) - (n : ℝ) * p) ^ 2 / ((n : ℝ) * p * (1 - p)) := by
    have hnp_ne : (n : ℝ) * p ≠ 0 := ne_of_gt (mul_pos hn_pos hp0)
    have hn1mp_ne : (n : ℝ) * (1 - p) ≠ 0 := ne_of_gt (mul_pos hn_pos h1mp_pos)
    field_simp [hnp_ne, hn1mp_ne]
    rw [hnk_cast]
    ring
  have hden_ge : 1 / 4 ≤ (n : ℝ) * p * (1 - p) := by nlinarith
  have hfrac_le : ((k : ℝ) - (n : ℝ) * p) ^ 2 / ((n : ℝ) * p * (1 - p)) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma mode_bounds (n j : ℕ) :
    ((n : ℝ) + 1) * prob j - 1 < (mode n j : ℝ) ∧ (mode n j : ℝ) ≤ ((n : ℝ) + 1) * prob j := by
  let q : ℕ := 2 ^ (j + 1)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hdiv := Nat.div_add_mod (n + 1) q
  have hmod := Nat.mod_lt (n + 1) hq_pos
  have hle_nat : mode n j * q ≤ n + 1 := Nat.div_mul_le_self (n + 1) q
  have hlt_nat : n + 1 < (mode n j + 1) * q := by
    change n + 1 < ((n + 1) / q + 1) * q
    rw [Nat.add_mul, one_mul, mul_comm _ q]
    omega
  have hle_r : (mode n j : ℝ) * (q : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hle_nat
  have hlt_r : (n : ℝ) + 1 < ((mode n j : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hlt_nat
  have hp_eq : prob j = ((q : ℝ))⁻¹ := by
    rw [prob_eq_inv_pow]
    dsimp [q]
    push_cast
    rfl
  rw [hp_eq]
  constructor
  · have hm := mul_lt_mul_of_pos_right hlt_r (inv_pos.mpr hq_r)
    rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hq_r), mul_one] at hm
    linarith
  · have hm := mul_le_mul_of_nonneg_right hle_r (inv_nonneg.mpr (le_of_lt hq_r))
    rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hq_r), mul_one] at hm
    exact hm

private lemma factor_lower {n j : ℕ} (hn4 : 4 ≤ n) (hj : 2 ^ (j + 1) ≤ n + 1) :
    Real.exp (-6) / Real.sqrt 2 * ((n : ℝ) * prob j)⁻¹ ^ (0 : ℕ) *
      (1 / Real.sqrt ((n : ℝ) * prob j)) ≤ binMass n (prob j) (mode n j) := by
  simp only [pow_zero, mul_one]
  let k := mode n j
  let p := prob j
  have hk1 : 1 ≤ k := Nat.div_pos hj (by positivity)
  have hk_half : k ≤ (n + 1) / 2 := by
    unfold k mode
    exact Nat.div_le_div_left (by
      have h1 : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using h1) (by decide)
  have hnk1 : 1 ≤ n - k := by omega
  have hp0 : 0 < p := prob_pos j
  have hp_half : p ≤ 1 / 2 := prob_le_half j
  have hp1 : p < 1 := by linarith
  have hmb := mode_bounds n j
  have hnp1 : 1 ≤ ((n : ℝ) + 1) * p := by
    have hpow_r : (2 : ℝ) ^ (j + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast hj
    dsimp [p]
    rw [prob_eq_inv_pow]
    exact (le_mul_inv_iff₀ (by positivity)).mpr (by linarith)
  have hnp_half : 1 / 2 ≤ (n : ℝ) * p := by linarith
  have hdiff : ((k : ℝ) - (n : ℝ) * p) ^ 2 ≤ 1 := by
    have hlo : -1 < (k : ℝ) - (n : ℝ) * p := by linarith [hmb.1]
    have hhi : (k : ℝ) - (n : ℝ) * p < 1 := by linarith [hmb.2]
    nlinarith
  have hst := (binMass_stirling_bounds hk1 hnk1 hp0 hp1).1
  have hgibbs := gibbs_ge_exp_neg_four hk1 hnk1 hp0 hp_half hnp_half hdiff
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_le_2np : (k : ℝ) ≤ 2 * (n : ℝ) * p := by
    have hn4r : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
    have h1 : ((n : ℝ) + 1) * p ≤ 2 * (n : ℝ) * p :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hp0)
    linarith [hmb.2]
  have hnk_le_n : ((n - k : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n k)
  have hsq_prod : Real.sqrt k * Real.sqrt (n - k : ℕ) ≤ Real.sqrt (2 * (n : ℝ) * p) * Real.sqrt n :=
    mul_le_mul (Real.sqrt_le_sqrt hk_le_2np) (Real.sqrt_le_sqrt hnk_le_n)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hratio : 1 / Real.sqrt (2 * (n : ℝ) * p) ≤
      Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ)) := by
    have hpos1 : 0 < Real.sqrt k * Real.sqrt (n - k : ℕ) :=
      mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    have hpos2 : 0 < Real.sqrt (2 * (n : ℝ) * p) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ hpos2 hpos1, one_mul]
    exact le_trans hsq_prod (le_of_eq (mul_comm _ _))
  have hexp6 : (Real.exp 1) ^ (-2 : ℤ) * Real.exp (-4) = Real.exp (-6) := by
    have h1 : (Real.exp 1) ^ (-2 : ℤ) = Real.exp (-2) := by
      rw [zpow_neg, zpow_two, ← sq, ← Real.exp_nat_mul, ← Real.exp_neg]
      norm_num
    rw [h1, ← Real.exp_add]
    norm_num
  have hsq_split : Real.exp (-6) / Real.sqrt 2 * (1 / Real.sqrt ((n : ℝ) * p)) =
      Real.exp (-6) * (1 / Real.sqrt (2 * (n : ℝ) * p)) := by
    rw [show 2 * (n : ℝ) * p = 2 * ((n : ℝ) * p) by ring, Real.sqrt_mul (by norm_num) ((n : ℝ) * p)]
    ring
  rw [hsq_split, ← hexp6]
  have hm := mul_le_mul hratio hgibbs (by positivity) (by positivity)
  have hm2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ (Real.exp 1) ^ (-2 : ℤ) by positivity)
  dsimp [k, p] at hst hm2 ⊢
  linarith [show (Real.exp 1) ^ (-2 : ℤ) * (Real.exp (-4) * (1 / Real.sqrt (2 * (n : ℝ) * prob j))) =
      (Real.exp 1) ^ (-2 : ℤ) * (1 / Real.sqrt (2 * (n : ℝ) * prob j) * Real.exp (-4)) by ring,
    show (Real.exp 1) ^ (-2 : ℤ) * (Real.sqrt n / (Real.sqrt (mode n j) * Real.sqrt (n - mode n j : ℕ)) *
        gibbs n (mode n j) (prob j)) =
      (Real.exp 1) ^ (-2 : ℤ) * (Real.sqrt n / (Real.sqrt (mode n j) * Real.sqrt (n - mode n j : ℕ))) *
        gibbs n (mode n j) (prob j) by ring]

private lemma factor_upper {n j : ℕ} (hn4 : 4 ≤ n) (hj : 2 ^ (j + 2) ≤ n + 1) :
    binMass n (prob j) (mode n j) ≤
      Real.exp 1 * Real.sqrt 6 * (1 / Real.sqrt ((n : ℝ) * prob j)) := by
  let k := mode n j
  let p := prob j
  have hj1 : 2 ^ (j + 1) ≤ n + 1 :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega : j + 1 ≤ j + 2)) hj
  have hk1 : 1 ≤ k := Nat.div_pos hj1 (by positivity)
  have hk_half : k ≤ (n + 1) / 2 := by
    unfold k mode
    exact Nat.div_le_div_left (by
      have h1 : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using h1) (by decide)
  have hnk_ge : n - k ≥ n - (n + 1) / 2 := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hp0 : 0 < p := prob_pos j
  have hp_half : p ≤ 1 / 2 := prob_le_half j
  have hp1 : p < 1 := by linarith
  have hmb := mode_bounds n j
  have hnp2 : 2 ≤ ((n : ℝ) + 1) * p := by
    have hpow_r : (2 : ℝ) ^ (j + 2) ≤ (n : ℝ) + 1 := by exact_mod_cast hj
    have hp2 : (2 : ℝ) * (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (j + 2) := by ring
    dsimp [p]
    rw [prob_eq_inv_pow]
    exact (le_mul_inv_iff₀ (by positivity)).mpr (by linarith)
  have hk_ge : (n : ℝ) * p / 2 ≤ (k : ℝ) := by linarith [hmb.1]
  have hnk_r : (n : ℝ) / 3 ≤ ((n - k : ℕ) : ℝ) := by
    have hnat : n ≤ 3 * (n - k) := by omega
    have hcast : (n : ℝ) ≤ 3 * ((n - k : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hprod_ge : (n : ℝ) ^ 2 * p / 6 ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) := by
    have hm := mul_le_mul hk_ge hnk_r (by positivity) (by positivity)
    linarith [show ((n : ℝ) * p / 2) * ((n : ℝ) / 3) = (n : ℝ) ^ 2 * p / 6 by ring]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq_ge : (n : ℝ) * Real.sqrt p / Real.sqrt 6 ≤
      Real.sqrt k * Real.sqrt (n - k : ℕ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg k)]
    have hlhs : (n : ℝ) * Real.sqrt p / Real.sqrt 6 = Real.sqrt ((n : ℝ) ^ 2 * p / 6) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hn_pos)]
    rw [hlhs]
    exact Real.sqrt_le_sqrt hprod_ge
  have hratio : Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ)) ≤
      Real.sqrt 6 * (1 / Real.sqrt ((n : ℝ) * p)) := by
    have hpos1 : 0 < Real.sqrt k * Real.sqrt (n - k : ℕ) :=
      mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    have hpos2 : 0 < Real.sqrt ((n : ℝ) * p) := Real.sqrt_pos.mpr (mul_pos hn_pos hp0)
    rw [one_div, ← div_eq_mul_inv, div_le_div_iff₀ hpos1 hpos2]
    rw [Real.sqrt_mul (le_of_lt hn_pos) p]
    have hpos6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hpos6)
    have hlhs : Real.sqrt 6 * ((n : ℝ) * Real.sqrt p / Real.sqrt 6) =
        Real.sqrt n * (Real.sqrt n * Real.sqrt p) := by
      have hsqn : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos)
      field_simp [ne_of_gt hpos6]
      linarith [congrArg (· * Real.sqrt p) hsqn]
    linarith
  have hst := (binMass_stirling_bounds hk1 hnk1 hp0 hp1).2
  have hgibbs := gibbs_le_one hk1 hnk1 hp0 hp1
  have hm1 : Real.exp 1 * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) * gibbs n k p ≤
      Real.exp 1 * (Real.sqrt n / (Real.sqrt k * Real.sqrt (n - k : ℕ))) :=
    mul_le_of_le_one_right (by positivity) hgibbs
  have hm2 := mul_le_mul_of_nonneg_left hratio (le_of_lt (Real.exp_pos 1))
  dsimp [p, k] at hst hm1 hm2
  linarith [show Real.exp 1 * (Real.sqrt 6 * (1 / Real.sqrt ((n : ℝ) * prob j))) =
    Real.exp 1 * Real.sqrt 6 * (1 / Real.sqrt ((n : ℝ) * prob j)) by ring]

private lemma sum_range_add_one (K : ℕ) :
    ∑ j ∈ range K, ((j : ℝ) + 1) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma sum_log_inv_sqrt (n K : ℕ) (hn : 1 ≤ n) (C : ℝ) (hC : 0 < C) :
    ∑ j ∈ range K, Real.log (C * (1 / Real.sqrt ((n : ℝ) * prob j))) =
      (K : ℝ) * Real.log C - (K : ℝ) / 2 * Real.log n +
        Real.log 2 / 4 * (K : ℝ) * ((K : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ j : ℕ, Real.log (C * (1 / Real.sqrt ((n : ℝ) * prob j))) =
      Real.log C - 1 / 2 * Real.log n + Real.log 2 / 2 * ((j : ℝ) + 1) := by
    intro j
    have hp_pos : 0 < prob j := prob_pos j
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) * prob j) := Real.sqrt_pos.mpr (mul_pos hn_pos hp_pos)
    rw [one_div, Real.log_mul (ne_of_gt hC) (inv_ne_zero (ne_of_gt hsq_pos)),
      Real.log_inv, Real.log_sqrt (le_of_lt (mul_pos hn_pos hp_pos)),
      Real.log_mul (ne_of_gt hn_pos) (ne_of_gt hp_pos),
      prob_eq_inv_pow, Real.log_inv, Real.log_pow]
    push_cast
    ring
  simp_rw [hterm, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    sum_range_add_one]
  ring

private lemma log_modalMass_sandwich {n : ℕ} (hn4 : 4 ≤ n) :
    |Real.log (modalMass n) / (Real.log n) ^ 2 - (-(1 / (4 * Real.log 2)))| ≤
      20 / Real.log n + 20 / (Real.log n) ^ 2 := by
  let M : ℕ := Nat.log 2 (n + 1)
  have hpow_le : 2 ^ M ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hpow_gt : n + 1 < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by decide) (n + 1)
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have hle1 : M ≤ 1 := by omega
    interval_cases M <;> omega
  let L : ℝ := Real.log n
  let l2 : ℝ := Real.log 2
  have hl2_gt : (1 / 2 : ℝ) < l2 := by
    dsimp [l2]
    linarith [Real.log_two_gt_d9]
  have hl2_lt : l2 < 1 := by
    dsimp [l2]
    linarith [Real.log_two_lt_d9]
  have hl2_pos : 0 < l2 := by linarith
  have hL_gt1 : 1 < L := by
    dsimp [L]
    have h4 : Real.log 4 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (Nat.cast_le.mpr hn4)
    have h4_eq : Real.log 4 = 2 * l2 := by
      dsimp [l2]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hL_pos : 0 < L := by linarith
  have hMl2_le : (M : ℝ) * l2 ≤ L + l2 := by
    have h1 : Real.log ((2 : ℝ) ^ M) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpow_le)
    have h2 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by positivity) (by
        have hn4r : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
        linarith)
    rw [Real.log_pow] at h1
    rw [Real.log_mul (by norm_num) (by positivity)] at h2
    dsimp [L, l2]
    linarith
  have hL_le_M1 : L ≤ ((M : ℝ) + 1) * l2 := by
    have h1 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by
        have hn4r : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
        linarith)
    have h2 : Real.log ((n : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (M + 1)) :=
      Real.log_le_log (by positivity) (le_of_lt (by exact_mod_cast hpow_gt))
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at h2
    dsimp [L, l2]
    linarith
  have hM_le_2L : (M : ℝ) ≤ 2 * L + 2 := by nlinarith
  have hquad_id : ∀ K : ℝ,
      -(K / 2) * L + l2 / 4 * K * (K + 1) - (-(L ^ 2 / (4 * l2))) =
        l2 / 4 * (K - L / l2) ^ 2 + l2 / 4 * K := by
    intro K
    field_simp [ne_of_gt hl2_pos]
    ring
  have htail_ge : cylinder n prob (mode n) M * Real.exp (-4) ≤ modalMass n := by
    refine le_ciInf fun d => ?_
    refine le_trans ?_ (cylinder_tail_ge n M d hpow_gt)
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (cylinder_pos n M))
    rw [Real.exp_le_exp]
    have hpow_r : (2 : ℝ) ^ M ≤ (n : ℝ) + 1 := by exact_mod_cast hpow_le
    have hpow_lt : (n : ℝ) + 1 < 2 * (2 : ℝ) ^ M := by
      have hc : (n : ℝ) + 1 < (2 : ℝ) ^ (M + 1) := by exact_mod_cast hpow_gt
      rw [pow_succ'] at hc
      exact hc
    rw [one_div, inv_pow]
    have hinv_le : (n : ℝ) * ((2 : ℝ) ^ M)⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hlog_lo : -(L ^ 2 / (4 * l2)) - 20 * L - 20 ≤ Real.log (modalMass n) := by
    have h1 : Real.log (cylinder n prob (mode n) M * Real.exp (-4)) ≤ Real.log (modalMass n) :=
      Real.log_le_log (mul_pos (cylinder_pos n M) (Real.exp_pos _)) htail_ge
    rw [Real.log_mul (ne_of_gt (cylinder_pos n M)) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
    unfold cylinder at h1
    rw [Real.log_prod (fun j _ => ne_of_gt (binMass_pos_of_le (prob_pos j)
      (by linarith [prob_le_half j]) (mode_le_n n j)))] at h1
    let Clo : ℝ := Real.exp (-6) / Real.sqrt 2
    have hClo_pos : 0 < Clo := by dsimp [Clo]; positivity
    have hsum_ge : ∑ j ∈ range M, Real.log (Clo * (1 / Real.sqrt ((n : ℝ) * prob j))) ≤
        ∑ j ∈ range M, Real.log (binMass n (prob j) (mode n j)) := by
      refine sum_le_sum fun j hj => ?_
      have hj_lt : j < M := mem_range.mp hj
      have hj_pow : 2 ^ (j + 1) ≤ n + 1 :=
        le_trans (Nat.pow_le_pow_right (by decide) (by omega : j + 1 ≤ M)) hpow_le
      have hfl := factor_lower hn4 hj_pow
      simp only [pow_zero, mul_one] at hfl
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      exact Real.log_le_log
        (mul_pos hClo_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (mul_pos hn_pos (prob_pos j))))) hfl
    rw [sum_log_inv_sqrt n M (by omega) Clo hClo_pos] at hsum_ge
    have hClo_ge : -7 ≤ Real.log Clo := by
      dsimp [Clo]
      rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))),
        Real.log_exp, Real.log_sqrt (by norm_num)]
      linarith
    have hMClo : -7 * (M : ℝ) ≤ (M : ℝ) * Real.log Clo := by
      nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have hq := hquad_id (M : ℝ)
    have hsq_nn : 0 ≤ l2 / 4 * ((M : ℝ) - L / l2) ^ 2 + l2 / 4 * (M : ℝ) := by positivity
    dsimp [L, l2] at hq hsq_nn hM_le_2L ⊢
    linarith
  have hlog_hi : Real.log (modalMass n) ≤ -(L ^ 2 / (4 * l2)) + 20 * L + 20 := by
    let K : ℕ := M - 1
    have hKM : (K : ℝ) = (M : ℝ) - 1 := by
      dsimp [K]
      rw [Nat.cast_sub (by omega)]
      simp
    have h1 : Real.log (modalMass n) ≤ Real.log (cylinder n prob (mode n) K) :=
      Real.log_le_log (modalMass_pos_all n) (modalMass_le_cylinder n K)
    unfold cylinder at h1
    rw [Real.log_prod (fun j _ => ne_of_gt (binMass_pos_of_le (prob_pos j)
      (by linarith [prob_le_half j]) (mode_le_n n j)))] at h1
    let Chi : ℝ := Real.exp 1 * Real.sqrt 6
    have hChi_pos : 0 < Chi := by dsimp [Chi]; positivity
    have hsum_le : ∑ j ∈ range K, Real.log (binMass n (prob j) (mode n j)) ≤
        ∑ j ∈ range K, Real.log (Chi * (1 / Real.sqrt ((n : ℝ) * prob j))) := by
      refine sum_le_sum fun j hj => ?_
      have hj_lt : j < K := mem_range.mp hj
      have hj_pow : 2 ^ (j + 2) ≤ n + 1 :=
        le_trans (Nat.pow_le_pow_right (by decide) (by omega : j + 2 ≤ M)) hpow_le
      exact Real.log_le_log (binMass_pos_of_le (prob_pos j)
        (by linarith [prob_le_half j]) (mode_le_n n j)) (factor_upper hn4 hj_pow)
    rw [sum_log_inv_sqrt n K (by omega) Chi hChi_pos] at hsum_le
    have hChi_le : Real.log Chi ≤ 3 := by
      dsimp [Chi]
      rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))),
        Real.log_exp]
      have hsq6 : Real.sqrt 6 ≤ Real.exp 2 := by
        have h3 : Real.sqrt 6 ≤ 3 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        exact le_trans h3 he2
      have hl6 : Real.log (Real.sqrt 6) ≤ 2 := by
        have := Real.log_le_log (Real.sqrt_pos.mpr (by norm_num)) hsq6
        rwa [Real.log_exp] at this
      linarith
    have hKChi : (K : ℝ) * Real.log Chi ≤ 3 * (K : ℝ) := by
      nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    have hdiv_hi : L / l2 ≤ (M : ℝ) + 1 := (div_le_iff₀ hl2_pos).mpr hL_le_M1
    have hdiv_lo : (M : ℝ) - 1 ≤ L / l2 := by
      rw [le_div_iff₀ hl2_pos]
      linarith [hMl2_le]
    have hdiff_lo : -2 ≤ (K : ℝ) - L / l2 := by linarith
    have hdiff_hi : (K : ℝ) - L / l2 ≤ 0 := by linarith
    have hdiff_sq : ((K : ℝ) - L / l2) ^ 2 ≤ 4 := by nlinarith
    have hq := hquad_id (K : ℝ)
    have hK_le : (K : ℝ) ≤ (M : ℝ) := by linarith [hKM]
    have hq_ub : l2 / 4 * ((K : ℝ) - L / l2) ^ 2 + l2 / 4 * (K : ℝ) ≤ 1 + (M : ℝ) := by nlinarith
    dsimp [L, l2] at hq hKChi hq_ub hK_le hM_le_2L ⊢
    linarith
  have hdiv_eq : -(L ^ 2 / (4 * l2)) / L ^ 2 = -(1 / (4 * l2)) := by
    field_simp [ne_of_gt hL_pos, ne_of_gt hl2_pos]
  have herr_eq : (20 * L + 20) / L ^ 2 = 20 / L + 20 / L ^ 2 := by
    field_simp [ne_of_gt hL_pos]
  rw [abs_le]
  constructor
  · have hd := div_le_div_of_nonneg_right hlog_lo (sq_nonneg L)
    have hsub : (-(L ^ 2 / (4 * l2)) - 20 * L - 20) / L ^ 2 =
        -(L ^ 2 / (4 * l2)) / L ^ 2 - (20 * L + 20) / L ^ 2 := by ring
    rw [hsub, hdiv_eq, herr_eq] at hd
    dsimp [L, l2] at hd
    linarith
  · have hd := div_le_div_of_nonneg_right hlog_hi (sq_nonneg L)
    have hadd : (-(L ^ 2 / (4 * l2)) + 20 * L + 20) / L ^ 2 =
        -(L ^ 2 / (4 * l2)) / L ^ 2 + (20 * L + 20) / L ^ 2 := by ring
    rw [hadd, hdiv_eq, herr_eq] at hd
    dsimp [L, l2] at hd
    linarith

theorem OMA.solution : OMA.R_mo_190458_R1.H3 := by
  refine ⟨modalMass_pos_all, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (20 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have h1' : Tendsto (fun n : ℕ => (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have h2 : Tendsto (fun n : ℕ => (20 : ℝ) / (Real.log (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    have hm : Tendsto (fun n : ℕ => ((20 : ℝ) / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ)))
        atTop (𝓝 (0 * 0)) := h1.mul h1'
    rw [mul_zero] at hm
    exact hm.congr fun n => by rw [div_mul_div_comm, mul_one, ← sq]
  have hsum : Tendsto (fun n : ℕ => (20 : ℝ) / Real.log (n : ℝ) +
      20 / (Real.log (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [eventually_ge_atTop 4] with n hn4
  simpa [Real.norm_eq_abs] using log_modalMass_sandwich hn4
