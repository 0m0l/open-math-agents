import OMAStatements.S_arxiv_2604_01245

open OMA.S_arxiv_2604_01245

namespace OMA.P_arxiv_2604_01245

lemma norm_two_padicComplex : ‖(2 : ℂ_[2])‖ = 1 / 2 := by
  have h1 : (((2 : ℚ_[2]) : PadicAlgCl 2) : ℂ_[2]) = (2 : ℂ_[2]) := by
    rw [PadicComplex.coe_eq, map_ofNat, map_ofNat]
  calc
    ‖(2 : ℂ_[2])‖ = ‖(((2 : ℚ_[2]) : PadicAlgCl 2) : ℂ_[2])‖ := by rw [h1]
    _ = ‖((2 : ℚ_[2]) : PadicAlgCl 2)‖ := PadicComplex.norm_extends 2 _
    _ = ‖(2 : ℚ_[2])‖ := PadicAlgCl.norm_extends 2 _
    _ = 1 / 2 := by simpa using Padic.norm_p (p := 2)

lemma padicAlgCl_norm_ne_three (a : PadicAlgCl 2) : ‖a‖ ≠ 3 := by
  intro ha
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ha
    norm_num at ha
  let P : Polynomial ℚ_[2] := minpoly ℚ_[2] a
  have hP_int : IsIntegral ℚ_[2] a := Algebra.IsIntegral.isIntegral a
  have hP_deg : 0 < P.natDegree := minpoly.natDegree_pos hP_int
  have hspec : spectralValue P = 3 := by
    rw [← PadicAlgCl.spectralNorm_eq 2 a] at ha
    exact ha
  have hmem : ∃ n, spectralValueTerms P n = 3 := by
    by_contra hno
    push_neg at hno
    have hle3 : ∀ n, spectralValueTerms P n ≤ 3 := fun n =>
      hspec ▸ le_ciSup (spectralValueTerms_bddAbove P) n
    have hlt3 : ∀ n, spectralValueTerms P n < 3 := fun n =>
      lt_of_le_of_ne (hle3 n) (hno n)
    have hne : (Finset.range P.natDegree).Nonempty := ⟨0, Finset.mem_range.mpr hP_deg⟩
    let M : ℝ := (Finset.range P.natDegree).sup' hne (spectralValueTerms P)
    obtain ⟨n₀, _, hn₀⟩ := Finset.exists_mem_eq_sup' (s := Finset.range P.natDegree)
      hne (spectralValueTerms P)
    have hM_lt : M < 3 := by
      dsimp [M]
      rw [hn₀]
      exact hlt3 n₀
    have hleM : ∀ n, spectralValueTerms P n ≤ max M 0 := by
      intro n
      by_cases hn : n < P.natDegree
      · exact le_trans (Finset.le_sup' (spectralValueTerms P) (Finset.mem_range.mpr hn))
          (le_max_left _ _)
      · rw [spectralValueTerms_of_natDegree_le P (not_lt.mp hn)]
        exact le_max_right _ _
    have hsup_le : spectralValue P ≤ max M 0 := ciSup_le hleM
    have hmax_lt : max M 0 < 3 := max_lt hM_lt (by norm_num)
    linarith
  obtain ⟨n, hn⟩ := hmem
  have hn_lt : n < P.natDegree := by
    by_contra hge
    rw [spectralValueTerms_of_natDegree_le P (not_lt.mp hge)] at hn
    norm_num at hn
  rw [spectralValueTerms_of_lt_natDegree P hn_lt] at hn
  set m : ℕ := P.natDegree - n
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hn_lt
  have hpow : ‖P.coeff n‖ = (3 : ℝ) ^ m := by
    have h1 : (‖P.coeff n‖ ^ (1 / (m : ℝ))) ^ (m : ℝ) = (3 : ℝ) ^ (m : ℝ) := by
      have hm_cast : (P.natDegree : ℝ) - (n : ℝ) = (m : ℝ) := by
        simp [m, Nat.cast_sub hn_lt.le]
      rw [hm_cast] at hn
      rw [hn]
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (Nat.cast_ne_zero.mpr hm_pos.ne'),
      Real.rpow_one, Real.rpow_natCast] at h1
    exact h1
  have hcoeff_ne : P.coeff n ≠ 0 := by
    intro hc
    rw [hc, norm_zero] at hpow
    have : (0 : ℝ) < 3 ^ m := by positivity
    linarith
  obtain ⟨t, ht⟩ := Padic.padicNormE.image hcoeff_ne
  have h2pow : (3 : ℝ) ^ m = (2 : ℝ) ^ (-t) := by
    rw [← hpow, ht]
    push_cast
    rfl
  cases le_or_gt 0 (-t) with
  | inl hge =>
    lift -t to ℕ using hge with k hk
    rw [zpow_natCast] at h2pow
    have hnat : 3 ^ m = 2 ^ k := by exact_mod_cast h2pow
    have h2dvd : 2 ∣ 3 ^ m := by
      rw [hnat]
      cases k with
      | zero =>
        simp at hnat
        have : 1 < 3 ^ m := one_lt_pow₀ (by norm_num) hm_pos.ne'
        omega
      | succ k' => exact dvd_pow_self 2 (Nat.succ_ne_zero k')
    have h2_3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
    omega
  | inr hlt =>
    have hpos : 0 < t := by omega
    lift t to ℕ using hpos.le with k hk
    rw [zpow_neg, zpow_natCast] at h2pow
    have hmul : (3 : ℝ) ^ m * (2 : ℝ) ^ k = 1 := by
      rw [h2pow]
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      exact inv_mul_cancel₀ hne
    have hnat : 3 ^ m * 2 ^ k = 1 := by exact_mod_cast hmul
    have h1lt : 1 < 3 ^ m * 2 ^ k := by
      have : 1 < 3 ^ m := one_lt_pow₀ (by norm_num) hm_pos.ne'
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    omega

lemma padicComplex_norm_ne_three (w : ℂ_[2]) : ‖w‖ ≠ 3 := by
  intro hw
  have hd : DenseRange ((↑) : PadicAlgCl 2 → ℂ_[2]) := UniformSpace.Completion.denseRange_coe
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (hd w) 1 one_pos
  rw [dist_eq_norm] at ha
  have hne : ‖w‖ ≠ ‖-(w - (a : ℂ_[2]))‖ := by
    rw [norm_neg, hw]
    exact ne_of_gt (lt_trans ha (by norm_num))
  have ha_eq : ‖(a : ℂ_[2])‖ = 3 := by
    have hsub : (a : ℂ_[2]) = w + (-(w - (a : ℂ_[2]))) := by ring
    rw [hsub, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_neg, hw]
    exact max_eq_left (le_of_lt (lt_trans ha (by norm_num)))
  rw [PadicComplex.norm_extends] at ha_eq
  exact padicAlgCl_norm_ne_three a ha_eq

lemma exists_expM (k : ℕ) : ∃ m : ℕ, 4 ^ (k + 21) < 3 ^ (k + 21) * 2 ^ m := by
  refine ⟨2 * (k + 21) + 1, ?_⟩
  have h1 : 4 ^ (k + 21) = 2 ^ (2 * (k + 21)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h2 : 1 ≤ 3 ^ (k + 21) := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 2 ^ (2 * (k + 21)) < 2 ^ (2 * (k + 21) + 1) :=
    Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  calc
    4 ^ (k + 21) = 2 ^ (2 * (k + 21)) := h1
    _ < 2 ^ (2 * (k + 21) + 1) := h3
    _ = 1 * 2 ^ (2 * (k + 21) + 1) := (one_mul _).symm
    _ ≤ 3 ^ (k + 21) * 2 ^ (2 * (k + 21) + 1) := Nat.mul_le_mul_right _ h2

noncomputable def expM (k : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_expM k)

lemma expM_spec (k : ℕ) : 4 ^ (k + 21) < 3 ^ (k + 21) * 2 ^ expM k := by
  classical
  exact Nat.find_spec (exists_expM k)

lemma expM_pos (k : ℕ) : 0 < expM k := by
  classical
  by_contra h0
  have hzero : expM k = 0 := by omega
  have hs := expM_spec k
  rw [hzero, pow_zero, mul_one] at hs
  have hle : 3 ^ (k + 21) ≤ 4 ^ (k + 21) := Nat.pow_le_pow_left (by norm_num) _
  omega

lemma expM_pred_le (k : ℕ) : 3 ^ (k + 21) * 2 ^ (expM k - 1) ≤ 4 ^ (k + 21) := by
  classical
  have hlt : expM k - 1 < expM k := Nat.sub_lt (expM_pos k) one_pos
  have hnot := Nat.find_min (exists_expM k) hlt
  exact not_lt.mp hnot

noncomputable def yZero (k : ℕ) : ℂ_[2] :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq ((2 : ℂ_[2]) ^ expM k)
    (by positivity : 0 < 16 * (k + 21)))

lemma yZero_pow (k : ℕ) : yZero k ^ (16 * (k + 21)) = (2 : ℂ_[2]) ^ expM k :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ((2 : ℂ_[2]) ^ expM k)
    (by positivity : 0 < 16 * (k + 21)))

noncomputable def ySeq (k : ℕ) : ℕ → ℂ_[2]
  | 0 => yZero k
  | j + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (ySeq k j) zero_lt_two)

lemma ySeq_zero (k : ℕ) : ySeq k 0 = yZero k := rfl

lemma ySeq_succ (k j : ℕ) : ySeq k (j + 1) ^ 2 = ySeq k j :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (ySeq k j) zero_lt_two)

lemma norm_yZero_pow16_bounds (k : ℕ) :
    (29 / 40 : ℝ) < ‖yZero k‖ ^ 16 ∧ ‖yZero k‖ ^ 16 < 3 / 4 ∧
      (1 / 2 : ℝ) * 3 ^ (k + 21) ≤ (4 * ‖yZero k‖ ^ 16) ^ (k + 21) := by
  set n := k + 21
  have hn_ge : 21 ≤ n := Nat.le_add_left 21 k
  have hnorm_pow : ‖yZero k‖ ^ (16 * n) = (1 / 2 : ℝ) ^ expM k := by
    rw [← norm_pow, yZero_pow, norm_pow, norm_two_padicComplex]
  have h4pow : (4 * ‖yZero k‖ ^ 16) ^ n = (4 : ℝ) ^ n / (2 : ℝ) ^ expM k := by
    rw [mul_pow, ← pow_mul, hnorm_pow, one_div, inv_pow, div_eq_mul_inv]
  have hlt3 : (4 * ‖yZero k‖ ^ 16) ^ n < 3 ^ n := by
    rw [h4pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast expM_spec k
  have hge_half : (1 / 2 : ℝ) * 3 ^ n ≤ (4 * ‖yZero k‖ ^ 16) ^ n := by
    rw [h4pow, le_div_iff₀ (by positivity)]
    have hm1 : expM k = (expM k - 1) + 1 := (Nat.sub_add_cancel (expM_pos k)).symm
    have hpred : (3 : ℝ) ^ n * (2 : ℝ) ^ (expM k - 1) ≤ (4 : ℝ) ^ n := by
      exact_mod_cast expM_pred_le k
    have hpow2 : (2 : ℝ) ^ expM k = (2 : ℝ) ^ (expM k - 1) * 2 := by
      conv_lhs => rw [hm1, pow_add, pow_one]
    calc
      1 / 2 * (3 : ℝ) ^ n * (2 : ℝ) ^ expM k
          = 1 / 2 * (3 : ℝ) ^ n * ((2 : ℝ) ^ (expM k - 1) * 2) := by rw [hpow2]
      _ = (3 : ℝ) ^ n * (2 : ℝ) ^ (expM k - 1) := by ring
      _ ≤ (4 : ℝ) ^ n := hpred
  have h_upper : 4 * ‖yZero k‖ ^ 16 < 3 := by
    by_contra hge
    have hle : (3 : ℝ) ^ n ≤ (4 * ‖yZero k‖ ^ 16) ^ n :=
      pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) n
    linarith
  have h_pow21 : (29 : ℝ) ^ 21 * 2 < 30 ^ 21 := by norm_num
  have h29_lt : (29 / 10 : ℝ) ^ n < (1 / 2 : ℝ) * 3 ^ n := by
    have hratio : (29 / 30 : ℝ) ^ n ≤ (29 / 30 : ℝ) ^ 21 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn_ge
    have h29_21 : (29 / 30 : ℝ) ^ 21 < 1 / 2 := by
      rw [div_pow, div_lt_iff₀ (by positivity)]
      linarith
    have hlt_half : (29 / 30 : ℝ) ^ n < 1 / 2 := lt_of_le_of_lt hratio h29_21
    have h3pos : (0 : ℝ) < 3 ^ n := by positivity
    calc
      (29 / 10 : ℝ) ^ n = (29 / 30 : ℝ) ^ n * 3 ^ n := by
        rw [← mul_pow]
        norm_num
      _ < (1 / 2 : ℝ) * 3 ^ n := mul_lt_mul_of_pos_right hlt_half h3pos
  have h_lower : (29 / 10 : ℝ) < 4 * ‖yZero k‖ ^ 16 := by
    by_contra hle
    have hpow_le : (4 * ‖yZero k‖ ^ 16) ^ n ≤ (29 / 10 : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) (not_lt.mp hle) n
    linarith
  refine ⟨by linarith, by linarith, hge_half⟩

lemma norm_yZero_lt_one (k : ℕ) : ‖yZero k‖ < 1 := by
  have h := (norm_yZero_pow16_bounds k).2.1
  by_contra hge
  have h1 : (1 : ℝ) ≤ ‖yZero k‖ ^ 16 := one_le_pow₀ (not_lt.mp hge)
  linarith

lemma ySeq_mem (k : ℕ) : ySeq k ∈ tiltMaxIdeal 2 := by
  refine ⟨fun j => ySeq_succ k j, ?_⟩
  rw [ySeq_zero]
  exact norm_yZero_lt_one k

lemma norm_ySeq_lt_one (k j : ℕ) : ‖ySeq k j‖ < 1 := by
  induction j with
  | zero => exact norm_yZero_lt_one k
  | succ j ih =>
    by_contra hge
    have h1 : 1 ≤ ‖ySeq k (j + 1)‖ ^ 2 := one_le_pow₀ (not_lt.mp hge)
    rw [← norm_pow, ySeq_succ] at h1
    linarith

lemma norm_theta_tail_bound (r : ℝ) (hr0 : 0 ≤ r) (hr16 : r ^ 16 < 3 / 4) (j : ℕ) :
    2 ^ (j + 4) * r ^ (2 ^ (2 * (j + 4))) ≤ (16 / 81 : ℝ) * (2 / 3 : ℝ) ^ j := by
  have hpow_eq : ∀ m : ℕ, 2 ^ (2 * (m + 4)) = 16 * 4 ^ (m + 2) := by
    intro m
    calc
      2 ^ (2 * (m + 4)) = 4 ^ (m + 4) := by rw [pow_mul]; norm_num
      _ = 4 ^ 2 * 4 ^ (m + 2) := by rw [← pow_add]; ring_nf
      _ = 16 * 4 ^ (m + 2) := by norm_num
  have hr16_pow : r ^ 16 < 3 / 4 := hr16
  have hr_r16 : (r ^ 16) ^ 16 < (3 / 4 : ℝ) ^ 16 :=
    pow_lt_pow_left₀ hr16_pow (by positivity) (by norm_num)
  induction j with
  | zero =>
    rw [zero_add, show 2 * 4 = 8 by norm_num, show (2 : ℕ) ^ 8 = 16 * 16 by norm_num, pow_mul]
    have h34 : (3 / 4 : ℝ) ^ 16 ≤ 1 / 81 := by norm_num
    nlinarith
  | succ j ih =>
    have hpow_step : 2 ^ (2 * (j + 1 + 4)) = 2 ^ (2 * (j + 4)) + 3 * 2 ^ (2 * (j + 4)) := by
      rw [show 2 * (j + 1 + 4) = 2 * (j + 4) + 2 by ring, pow_add]
      ring
    have hge16 : 256 ≤ 3 * 2 ^ (2 * (j + 4)) := by
      have : 256 ≤ 2 ^ (2 * (j + 4)) := by
        rw [hpow_eq j]
        have : 16 ≤ 4 ^ (j + 2) := by
          calc
            16 = 4 ^ 2 := by norm_num
            _ ≤ 4 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith
      omega
    have hr_le1 : r ≤ 1 := by
      by_contra hgt
      have : (1 : ℝ) ≤ r ^ 16 := one_le_pow₀ (not_le.mp hgt).le
      linarith
    have htail : r ^ (3 * 2 ^ (2 * (j + 4))) ≤ 1 / 3 := by
      have h1 : r ^ (3 * 2 ^ (2 * (j + 4))) ≤ r ^ 256 :=
        pow_le_pow_of_le_one hr0 hr_le1 hge16
      have h256 : r ^ 256 = (r ^ 16) ^ 16 := by rw [← pow_mul]
      have h34 : (3 / 4 : ℝ) ^ 16 ≤ 1 / 3 := by norm_num
      linarith
    calc
      2 ^ (j + 1 + 4) * r ^ (2 ^ (2 * (j + 1 + 4)))
          = 2 * (2 ^ (j + 4) * r ^ (2 ^ (2 * (j + 4)))) * r ^ (3 * 2 ^ (2 * (j + 4))) := by
            rw [show j + 1 + 4 = (j + 4) + 1 by ring, pow_succ', hpow_step, pow_add]
            ring
      _ ≤ 2 * ((16 / 81 : ℝ) * (2 / 3 : ℝ) ^ j) * (1 / 3 : ℝ) := by
            apply mul_le_mul
            · apply mul_le_mul_of_nonneg_left ih (by norm_num)
            · exact htail
            · positivity
            · positivity
      _ = (16 / 81 : ℝ) * (2 / 3 : ℝ) ^ (j + 1) := by
            rw [pow_succ']
            ring

noncomputable def uVal (k : ℕ) : ℂ_[2] := thetaB 2 (ySeq k)
noncomputable def vVal (k : ℕ) : ℂ_[2] := thetaPhiB 2 (ySeq k)

lemma norm_uVal_bounds (k : ℕ) :
    (29 / 10 : ℝ) < ‖uVal k‖ ∧ ‖uVal k‖ < 3 ∧ (1 / 2 : ℝ) * 3 ^ (k + 21) ≤ ‖uVal k‖ ^ (k + 21) := by
  let A : ℕ → ℂ_[2] := fun j => ((2 : ℂ_[2])⁻¹) ^ j * ySeq k 0 ^ (2 ^ (2 * j))
  let B : ℕ → ℂ_[2] := fun j => (2 : ℂ_[2]) ^ (j + 1) * ySeq k (2 * (j + 1))
  have hA_norm : ∀ j, ‖A j‖ = 2 ^ j * ‖yZero k‖ ^ (2 ^ (2 * j)) := by
    intro j
    simp [A, norm_mul, norm_pow, norm_inv, norm_two_padicComplex, ySeq_zero]
  have hB_norm : ∀ j, ‖B j‖ ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    intro j
    rw [show B j = (2 : ℂ_[2]) ^ (j + 1) * ySeq k (2 * (j + 1)) from rfl, norm_mul, norm_pow,
      norm_two_padicComplex]
    exact mul_le_of_le_one_right (by positivity) (norm_ySeq_lt_one k (2 * (j + 1))).le
  have hB_sum : Summable B := by
    apply Summable.of_norm_bounded (g := fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1))
    · exact ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (1 / 2)).congr (fun j => by rw [pow_succ'])
    · exact hB_norm
  have hA_tail_sum : Summable (fun j => A (j + 4)) := by
    apply Summable.of_norm_bounded (g := fun j : ℕ => (16 / 81 : ℝ) * (2 / 3 : ℝ) ^ j)
    · exact (summable_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left _
    · intro j
      rw [hA_norm]
      exact norm_theta_tail_bound ‖yZero k‖ (norm_nonneg _) (norm_yZero_pow16_bounds k).2.1 j
  have hA_sum : Summable A := (summable_nat_add_iff 4).mp hA_tail_sum
  have hS1_eq : ∑' j, A j = A 2 + (A 0 + A 1 + A 3 + ∑' j, A (j + 4)) := by
    have hsplit := hA_sum.sum_add_tsum_nat_add 4
    rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    ring
  have hB_bound : ‖∑' j, B j‖ ≤ 1 := by
    have hg : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j) 2 := by
      have hsum_g := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).hasSum
      rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hsum_g
    have hg' : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) 1 := by
      simpa [pow_succ'] using hg.mul_left (1 / 2 : ℝ)
    exact tsum_of_norm_bounded hg' hB_norm
  have hA_tail_bound : ‖∑' j, A (j + 4)‖ ≤ 16 / 27 := by
    have hg : HasSum (fun j : ℕ => (2 / 3 : ℝ) ^ j) 3 := by
      have hsum_g := (summable_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).hasSum
      rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        show (1 - (2 / 3 : ℝ))⁻¹ = 3 by norm_num] at hsum_g
    have hg' : HasSum (fun j : ℕ => (16 / 81 : ℝ) * (2 / 3 : ℝ) ^ j) (16 / 27) := by
      simpa [show (16 / 81 : ℝ) * 3 = 16 / 27 by norm_num] using hg.mul_left (16 / 81 : ℝ)
    refine tsum_of_norm_bounded hg' (fun j => ?_)
    rw [hA_norm]
    exact norm_theta_tail_bound ‖yZero k‖ (norm_nonneg _) (norm_yZero_pow16_bounds k).2.1 j
  have hy16 := norm_yZero_pow16_bounds k
  have hA2 : ‖A 2‖ = 4 * ‖yZero k‖ ^ 16 := by
    rw [hA_norm 2]
    norm_num
  have hA0_lt : ‖A 0‖ < 29 / 10 := by
    rw [hA_norm 0]
    simp only [pow_zero, mul_zero, one_mul]
    linarith [norm_yZero_lt_one k]
  have hA1_lt : ‖A 1‖ < 29 / 10 := by
    rw [hA_norm 1]
    have hpow4 : (2 ^ 1 * ‖yZero k‖ ^ (2 ^ (2 * 1))) ^ 4 = 16 * ‖yZero k‖ ^ 16 := by
      norm_num; ring
    have h12 : (2 ^ 1 * ‖yZero k‖ ^ (2 ^ (2 * 1))) ^ 4 < (29 / 10 : ℝ) ^ 4 := by
      rw [hpow4]
      linarith [hy16.2.1]
    by_contra hge
    have : (29 / 10 : ℝ) ^ 4 ≤ (2 ^ 1 * ‖yZero k‖ ^ (2 ^ (2 * 1))) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 4
    linarith
  have hA3_lt : ‖A 3‖ < 29 / 10 := by
    rw [hA_norm 3]
    have hpow64 : 2 ^ 3 * ‖yZero k‖ ^ (2 ^ (2 * 3)) = 8 * (‖yZero k‖ ^ 16) ^ 4 := by
      norm_num; ring
    rw [hpow64]
    have h4 : (‖yZero k‖ ^ 16) ^ 4 < (3 / 4 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hy16.2.1 (by positivity) (by norm_num)
    linarith
  have hrest_lt : ‖(A 0 + A 1 + A 3 + ∑' j, A (j + 4)) + ∑' j, B j‖ < 29 / 10 := by
    have h1 : ‖A 0 + A 1 + A 3 + ∑' j, A (j + 4)‖ ≤
        max (max (max ‖A 0‖ ‖A 1‖) ‖A 3‖) ‖∑' j, A (j + 4)‖ := by
      calc
        ‖A 0 + A 1 + A 3 + ∑' j, A (j + 4)‖
            ≤ max ‖A 0 + A 1 + A 3‖ ‖∑' j, A (j + 4)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ max (max ‖A 0 + A 1‖ ‖A 3‖) ‖∑' j, A (j + 4)‖ :=
            max_le_max_right _ (IsUltrametricDist.norm_add_le_max _ _)
        _ ≤ max (max (max ‖A 0‖ ‖A 1‖) ‖A 3‖) ‖∑' j, A (j + 4)‖ :=
            max_le_max_right _ (max_le_max_right _ (IsUltrametricDist.norm_add_le_max _ _))
    have h2 : ‖A 0 + A 1 + A 3 + ∑' j, A (j + 4)‖ < 29 / 10 := by
      apply lt_of_le_of_lt h1
      simp only [max_lt_iff]
      exact ⟨⟨⟨hA0_lt, hA1_lt⟩, hA3_lt⟩, by linarith⟩
    apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    rw [max_lt_iff]
    exact ⟨h2, by linarith⟩
  have hu_eq : uVal k = A 2 + ((A 0 + A 1 + A 3 + ∑' j, A (j + 4)) + ∑' j, B j) := by
    change (∑' j, A j) + ∑' j, B j = _
    rw [hS1_eq]
    ring
  have hne : ‖A 2‖ ≠ ‖(A 0 + A 1 + A 3 + ∑' j, A (j + 4)) + ∑' j, B j‖ := by
    apply ne_of_gt
    have : 29 / 10 < ‖A 2‖ := by rw [hA2]; linarith [hy16.1]
    linarith
  have hnorm_u : ‖uVal k‖ = 4 * ‖yZero k‖ ^ 16 := by
    rw [hu_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, max_eq_left, hA2]
    have : 29 / 10 < ‖A 2‖ := by rw [hA2]; linarith [hy16.1]
    linarith
  rw [hnorm_u]
  refine ⟨by linarith [hy16.1], by linarith [hy16.2.1], hy16.2.2⟩

lemma norm_vVal_lt_three (k : ℕ) : ‖vVal k‖ < 3 := by
  let C : ℕ → ℂ_[2] := fun j => ((2 : ℂ_[2])⁻¹) ^ j * ySeq k 0 ^ (2 ^ (2 * j + 1))
  let D : ℕ → ℂ_[2] := fun j => (2 : ℂ_[2]) ^ (j + 1) * ySeq k (2 * j + 1)
  have hC_norm : ∀ j, ‖C j‖ = 2 ^ j * ‖yZero k‖ ^ (2 ^ (2 * j + 1)) := by
    intro j
    simp [C, norm_mul, norm_pow, norm_inv, norm_two_padicComplex, ySeq_zero]
  have hD_norm : ∀ j, ‖D j‖ ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    intro j
    rw [show D j = (2 : ℂ_[2]) ^ (j + 1) * ySeq k (2 * j + 1) from rfl, norm_mul, norm_pow,
      norm_two_padicComplex]
    exact mul_le_of_le_one_right (by positivity) (norm_ySeq_lt_one k (2 * j + 1)).le
  have hD_sum : Summable D := by
    apply Summable.of_norm_bounded (g := fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1))
    · exact ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (1 / 2)).congr (fun j => by rw [pow_succ'])
    · exact hD_norm
  have hC_le_A : ∀ j, ‖C j‖ ≤ 2 ^ j * ‖yZero k‖ ^ (2 ^ (2 * j)) := by
    intro j
    rw [hC_norm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_of_le_one (norm_nonneg _) (norm_yZero_lt_one k).le
    rw [pow_succ]
    omega
  have hC_tail_sum : Summable (fun j => C (j + 4)) := by
    apply Summable.of_norm_bounded (g := fun j : ℕ => (16 / 81 : ℝ) * (2 / 3 : ℝ) ^ j)
    · exact (summable_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left _
    · intro j
      exact le_trans (hC_le_A (j + 4))
        (norm_theta_tail_bound ‖yZero k‖ (norm_nonneg _) (norm_yZero_pow16_bounds k).2.1 j)
  have hC_sum : Summable C := (summable_nat_add_iff 4).mp hC_tail_sum
  have hS1_eq : ∑' j, C j = C 0 + C 1 + C 2 + C 3 + ∑' j, C (j + 4) := by
    have hsplit := hC_sum.sum_add_tsum_nat_add 4
    rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
  have hD_bound : ‖∑' j, D j‖ ≤ 1 := by
    have hg : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j) 2 := by
      have hsum_g := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).hasSum
      rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hsum_g
    have hg' : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) 1 := by
      simpa [pow_succ'] using hg.mul_left (1 / 2 : ℝ)
    exact tsum_of_norm_bounded hg' hD_norm
  have hC_tail_bound : ‖∑' j, C (j + 4)‖ ≤ 16 / 27 := by
    have hg : HasSum (fun j : ℕ => (2 / 3 : ℝ) ^ j) 3 := by
      have hsum_g := (summable_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).hasSum
      rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        show (1 - (2 / 3 : ℝ))⁻¹ = 3 by norm_num] at hsum_g
    have hg' : HasSum (fun j : ℕ => (16 / 81 : ℝ) * (2 / 3 : ℝ) ^ j) (16 / 27) := by
      simpa [show (16 / 81 : ℝ) * 3 = 16 / 27 by norm_num] using hg.mul_left (16 / 81 : ℝ)
    refine tsum_of_norm_bounded hg' (fun j => ?_)
    exact le_trans (hC_le_A (j + 4))
      (norm_theta_tail_bound ‖yZero k‖ (norm_nonneg _) (norm_yZero_pow16_bounds k).2.1 j)
  have hy16 := norm_yZero_pow16_bounds k
  have hC0_lt : ‖C 0‖ < 3 := by
    rw [hC_norm 0]
    simp only [pow_zero, mul_zero, zero_add, pow_one, one_mul]
    have : ‖yZero k‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_yZero_lt_one k).le
    linarith
  have hC1_lt : ‖C 1‖ < 3 := by
    rw [hC_norm 1]
    have hsq : (2 ^ 1 * ‖yZero k‖ ^ (2 ^ (2 * 1 + 1))) ^ 2 = 4 * ‖yZero k‖ ^ 16 := by
      norm_num; ring
    have hlt9 : (2 ^ 1 * ‖yZero k‖ ^ (2 ^ (2 * 1 + 1))) ^ 2 < 3 ^ 2 := by
      rw [hsq]
      linarith [hy16.2.1]
    by_contra hge
    have : (3 : ℝ) ^ 2 ≤ (2 ^ 1 * ‖yZero k‖ ^ (2 ^ (2 * 1 + 1))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 2
    linarith
  have hC2_lt : ‖C 2‖ < 3 := by
    rw [hC_norm 2]
    have h32 : 2 ^ 2 * ‖yZero k‖ ^ (2 ^ (2 * 2 + 1)) = 4 * (‖yZero k‖ ^ 16) ^ 2 := by
      norm_num; ring
    rw [h32]
    have h2 : (‖yZero k‖ ^ 16) ^ 2 < (3 / 4 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hy16.2.1 (by positivity) (by norm_num)
    linarith
  have hC3_lt : ‖C 3‖ < 3 := by
    apply lt_of_le_of_lt (hC_le_A 3)
    have h64 : 2 ^ 3 * ‖yZero k‖ ^ (2 ^ (2 * 3)) = 8 * (‖yZero k‖ ^ 16) ^ 4 := by
      norm_num; ring
    rw [h64]
    have h4 : (‖yZero k‖ ^ 16) ^ 4 < (3 / 4 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hy16.2.1 (by positivity) (by norm_num)
    linarith
  have hv_eq : vVal k = (C 0 + C 1 + C 2 + C 3 + ∑' j, C (j + 4)) + ∑' j, D j := by
    change (∑' j, C j) + ∑' j, D j = _
    rw [hS1_eq]
  rw [hv_eq]
  have h1 : ‖C 0 + C 1 + C 2 + C 3 + ∑' j, C (j + 4)‖ ≤
      max (max (max (max ‖C 0‖ ‖C 1‖) ‖C 2‖) ‖C 3‖) ‖∑' j, C (j + 4)‖ := by
    calc
      ‖C 0 + C 1 + C 2 + C 3 + ∑' j, C (j + 4)‖
          ≤ max ‖C 0 + C 1 + C 2 + C 3‖ ‖∑' j, C (j + 4)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max (max ‖C 0 + C 1 + C 2‖ ‖C 3‖) ‖∑' j, C (j + 4)‖ :=
          max_le_max_right _ (IsUltrametricDist.norm_add_le_max _ _)
      _ ≤ max (max (max ‖C 0 + C 1‖ ‖C 2‖) ‖C 3‖) ‖∑' j, C (j + 4)‖ :=
          max_le_max_right _ (max_le_max_right _ (IsUltrametricDist.norm_add_le_max _ _))
      _ ≤ max (max (max (max ‖C 0‖ ‖C 1‖) ‖C 2‖) ‖C 3‖) ‖∑' j, C (j + 4)‖ :=
          max_le_max_right _ (max_le_max_right _ (max_le_max_right _
            (IsUltrametricDist.norm_add_le_max _ _)))
  have h2 : ‖C 0 + C 1 + C 2 + C 3 + ∑' j, C (j + 4)‖ < 3 := by
    apply lt_of_le_of_lt h1
    simp only [max_lt_iff]
    exact ⟨⟨⟨⟨hC0_lt, hC1_lt⟩, hC2_lt⟩, hC3_lt⟩, by linarith⟩
  apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
  rw [max_lt_iff]
  exact ⟨h2, by linarith⟩

noncomputable def coeffA (k : ℕ) : ℂ_[2] :=
  if k = 0 then 0 else -((uVal k)⁻¹) ^ (2 ^ k)

noncomputable def coeffD (n : ℕ) : ℂ_[2] :=
  ∏ k ∈ Finset.range (n + 1), if n.testBit k then coeffA k else 1

lemma coeffD_zero : coeffD 0 = 1 := by
  simp [coeffD]

lemma coeffD_eq_prod_of_gt {n B : ℕ} (hB : n < B) :
    coeffD n = ∏ k ∈ Finset.range B, if n.testBit k then coeffA k else 1 := by
  unfold coeffD
  have hle : n + 1 ≤ B := hB
  rw [← Finset.prod_subset (Finset.range_mono hle)]
  intro k _ hnot
  have hge : n + 1 ≤ k := by
    rw [Finset.mem_range] at hnot
    omega
  have hlt : n < 2 ^ k :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [Nat.testBit_eq_false_of_lt hlt]
  simp

lemma testBit_succ (n j : ℕ) : n.testBit (j + 1) = (n / 2).testBit j := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', Nat.div_div_eq_div_mul,
    Nat.mul_comm 2 (2 ^ j)]

lemma nat_eq_sum_testBit (n B : ℕ) (hB : n < 2 ^ B) :
    n = ∑ k ∈ Finset.range B, if n.testBit k then 2 ^ k else 0 := by
  induction B generalizing n with
  | zero =>
    simp only [pow_zero] at hB
    have hn : n = 0 := by omega
    subst hn
    simp
  | succ B ih =>
    rw [Finset.sum_range_succ']
    have hdiv : n / 2 < 2 ^ B := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      rwa [pow_succ] at hB
    have hih := ih (n / 2) hdiv
    have hbit0 : (if n.testBit 0 then 2 ^ 0 else 0) = n % 2 := by
      simp only [Nat.testBit_zero, pow_zero]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm]
    have hbits : ∑ k ∈ Finset.range B, (if n.testBit (k + 1) then 2 ^ (k + 1) else 0) =
        2 * ∑ k ∈ Finset.range B, (if (n / 2).testBit k then 2 ^ k else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [testBit_succ]
      split_ifs <;> ring
    rw [hbits, ← hih, hbit0]
    omega

lemma testBit_add_two_pow {n k j : ℕ} (hk : n.testBit k = false) :
    (n + 2 ^ k).testBit j = if j = k then true else n.testBit j := by
  induction k generalizing n j with
  | zero =>
    have hmod : n % 2 = 0 := by
      simpa [Nat.testBit_zero] using hk
    have hn : n = 2 * (n / 2) := by omega
    cases j with
    | zero =>
      rw [pow_zero, hn]
      simp [Nat.testBit_zero]
    | succ j =>
      rw [pow_zero, hn, testBit_succ, testBit_succ, show (2 * (n / 2) + 1) / 2 = n / 2 by omega,
        show (2 * (n / 2)) / 2 = n / 2 by omega]
      simp
  | succ k ih =>
    cases j with
    | zero =>
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [hpow]
      simp [Nat.testBit_zero]
    | succ j =>
      have htb_n : (n / 2).testBit k = false := by
        rwa [testBit_succ] at hk
      have hdiv : (n + 2 ^ (k + 1)) / 2 = n / 2 + 2 ^ k := by
        rw [pow_succ']
        omega
      rw [testBit_succ, hdiv, ih htb_n, testBit_succ]
      simp

lemma coeffD_add_two_pow {n k : ℕ} (hk : n.testBit k = false) :
    coeffD (n + 2 ^ k) = coeffD n * coeffA k := by
  let B := n + 2 ^ k + 1
  have h1 : n < B := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  have h2 : n + 2 ^ k < B := Nat.lt_succ_self _
  rw [coeffD_eq_prod_of_gt h1, coeffD_eq_prod_of_gt h2]
  have hk_mem : k ∈ Finset.range B := by
    rw [Finset.mem_range]
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_succ_of_le (Nat.le_add_left _ _))
  rw [← Finset.mul_prod_erase (Finset.range B) _ hk_mem,
      ← Finset.mul_prod_erase (Finset.range B) _ hk_mem]
  have hterm1 : (if (n + 2 ^ k).testBit k then coeffA k else 1) = coeffA k := by
    rw [testBit_add_two_pow hk]
    simp
  have hterm2 : (if n.testBit k then coeffA k else 1) = 1 := by
    rw [hk]
    simp
  rw [hterm1, hterm2, one_mul, mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hne : j ≠ k := (Finset.mem_erase.mp hj).1
  rw [testBit_add_two_pow hk, if_neg hne]

lemma summable_coeffD_mul_pow (x : ℂ_[2]) (hx : ‖x‖ ≤ 3) :
    Summable (fun n : ℕ => coeffD n * x ^ n) := by
  have hx_lt : ‖x‖ < 3 := lt_of_le_of_ne hx (padicComplex_norm_ne_three x)
  let ρ : ℝ := (‖x‖ + 3) / 2
  have hρ_lt : ρ < 3 := by dsimp [ρ]; linarith
  have hx_lt_ρ : ‖x‖ < ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg x) hx_lt_ρ
  have h_ev : ∃ K : ℕ, ∀ k, K ≤ k → ρ ≤ ‖uVal k‖ := by
    have htend : Filter.Tendsto (fun k : ℕ => (ρ / 3) ^ (k + 21)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by rw [div_lt_one (by norm_num)]; exact hρ_lt)).comp (Filter.tendsto_add_atTop_nat 21)
    obtain ⟨K, hK⟩ :=
      (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
    refine ⟨K, fun k hk => ?_⟩
    have hpow_lt : (ρ / 3) ^ (k + 21) < 1 / 2 := hK k hk
    have hmul_lt : ρ ^ (k + 21) < (1 / 2 : ℝ) * 3 ^ (k + 21) := by
      have h3pos : (0 : ℝ) < 3 ^ (k + 21) := by positivity
      calc
        ρ ^ (k + 21) = (ρ / 3) ^ (k + 21) * 3 ^ (k + 21) := by
          rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)]
        _ < (1 / 2 : ℝ) * 3 ^ (k + 21) := mul_lt_mul_of_pos_right hpow_lt h3pos
    have hu := (norm_uVal_bounds k).2.2
    by_contra hlt
    have hpow_le : ‖uVal k‖ ^ (k + 21) ≤ ρ ^ (k + 21) :=
      pow_le_pow_left₀ (norm_nonneg _) (not_le.mp hlt).le (k + 21)
    linarith
  obtain ⟨K, hK⟩ := h_ev
  let C : ℝ := ∏ k ∈ Finset.range K, max 1 ((3 / (29 / 10 : ℝ)) ^ (2 ^ k))
  let q : ℝ := ‖x‖ / ρ
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [div_lt_one hρ_pos]; exact hx_lt_ρ
  have h_shift_bound : ∀ m : ℕ, ‖coeffD (m + 2 ^ K) * x ^ (m + 2 ^ K)‖ ≤ C * q ^ m := by
    intro m
    set n := m + 2 ^ K
    have hnq : n < n + K + 1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have hlt2 : n < 2 ^ (n + K + 1) :=
      lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ_of_le (Nat.le_add_right _ _)))
    have hB_ge : K ≤ n + K + 1 := Nat.le_succ_of_le (Nat.le_add_left _ _)
    rw [norm_mul, coeffD_eq_prod_of_gt hnq, norm_prod, norm_pow]
    have hsum := nat_eq_sum_testBit n (n + K + 1) hlt2
    have hpow_x :
        ‖x‖ ^ n = ∏ k ∈ Finset.range (n + K + 1), if n.testBit k then ‖x‖ ^ (2 ^ k) else 1 := by
      conv_lhs => rw [hsum]
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro k _
      split_ifs <;> simp
    rw [hpow_x, ← Finset.prod_mul_distrib]
    have hsplit_prod : ∏ k ∈ Finset.range (n + K + 1),
          (‖if n.testBit k then coeffA k else 1‖ * (if n.testBit k then ‖x‖ ^ (2 ^ k) else 1)) =
        (∏ k ∈ Finset.range K,
          (‖if n.testBit k then coeffA k else 1‖ * (if n.testBit k then ‖x‖ ^ (2 ^ k) else 1))) *
        (∏ k ∈ Finset.Ico K (n + K + 1),
          (‖if n.testBit k then coeffA k else 1‖ * (if n.testBit k then ‖x‖ ^ (2 ^ k) else 1))) := by
      rw [← Finset.prod_range_mul_prod_Ico _ hB_ge]
    rw [hsplit_prod]
    have h_low : ∏ k ∈ Finset.range K,
          (‖if n.testBit k then coeffA k else 1‖ * (if n.testBit k then ‖x‖ ^ (2 ^ k) else 1)) ≤ C := by
      apply Finset.prod_le_prod
      · intro k _; positivity
      · intro k _
        cases htb : n.testBit k
        · simp only [Bool.false_eq_true, ↓reduceIte, norm_one, mul_one]
          exact le_max_left _ _
        · simp only [↓reduceIte]
          cases k with
          | zero =>
            simp only [coeffA, ↓reduceIte, norm_zero, zero_mul]
            exact le_trans zero_le_one (le_max_left _ _)
          | succ k' =>
            have hk_ne : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
            simp only [coeffA, if_neg hk_ne, norm_neg, norm_pow, norm_inv]
            have hu_gt := (norm_uVal_bounds (k' + 1)).1
            rw [← mul_pow]
            have hle_ratio : ‖uVal (k' + 1)‖⁻¹ * ‖x‖ ≤ 3 / (29 / 10 : ℝ) := by
              rw [inv_mul_eq_div]
              exact div_le_div₀ (by positivity) hx (by norm_num) hu_gt.le
            exact le_trans (pow_le_pow_left₀ (by positivity) hle_ratio _) (le_max_right _ _)
    have h_high : ∏ k ∈ Finset.Ico K (n + K + 1),
          (‖if n.testBit k then coeffA k else 1‖ * (if n.testBit k then ‖x‖ ^ (2 ^ k) else 1)) ≤
        q ^ (∑ k ∈ Finset.Ico K (n + K + 1), if n.testBit k then 2 ^ k else 0) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod
      · intro k _; positivity
      · intro k hk_mem
        have hk_ge : K ≤ k := (Finset.mem_Ico.mp hk_mem).1
        cases htb : n.testBit k
        · simp only [Bool.false_eq_true, ↓reduceIte, norm_one, mul_one, pow_zero, le_refl]
        · simp only [↓reduceIte]
          cases k with
          | zero =>
            simp only [coeffA, ↓reduceIte, norm_zero, zero_mul]
            positivity
          | succ k' =>
            have hk_ne : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
            simp only [coeffA, if_neg hk_ne, norm_neg, norm_pow, norm_inv]
            rw [← mul_pow]
            apply pow_le_pow_left₀ (by positivity)
            rw [inv_mul_eq_div]
            exact div_le_div_of_nonneg_left (norm_nonneg x) hρ_pos (hK _ hk_ge)
    have h_exp : m ≤ ∑ k ∈ Finset.Ico K (n + K + 1), if n.testBit k then 2 ^ k else 0 := by
      have hsplit_sum : n = (∑ k ∈ Finset.range K, if n.testBit k then 2 ^ k else 0) +
          (∑ k ∈ Finset.Ico K (n + K + 1), if n.testBit k then 2 ^ k else 0) := by
        conv_lhs => rw [hsum]
        exact (Finset.sum_range_add_sum_Ico _ hB_ge).symm
      have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.range M, 2 ^ k < 2 ^ M := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          rw [Finset.sum_range_succ, pow_succ']
          omega
      have hlow_sum : ∑ k ∈ Finset.range K, (if n.testBit k then 2 ^ k else 0) < 2 ^ K := by
        calc
          ∑ k ∈ Finset.range K, (if n.testBit k then 2 ^ k else 0)
              ≤ ∑ k ∈ Finset.range K, 2 ^ k := by
                apply Finset.sum_le_sum
                intro k _
                split_ifs
                · exact le_rfl
                · exact Nat.zero_le _
          _ < 2 ^ K := hgeom K
      have h_eq : m + 2 ^ K = (∑ k ∈ Finset.range K, if n.testBit k then 2 ^ k else 0) +
          (∑ k ∈ Finset.Ico K (n + K + 1), if n.testBit k then 2 ^ k else 0) := hsplit_sum
      linarith [h_eq, hlow_sum]
    have hq_exp : q ^ (∑ k ∈ Finset.Ico K (n + K + 1), if n.testBit k then 2 ^ k else 0) ≤ q ^ m :=
      pow_le_pow_of_le_one hq0 hq1.le h_exp
    have h_high_le : ∏ k ∈ Finset.Ico K (n + K + 1),
          (‖if n.testBit k then coeffA k else 1‖ * (if n.testBit k then ‖x‖ ^ (2 ^ k) else 1)) ≤ q ^ m :=
      le_trans h_high hq_exp
    exact mul_le_mul h_low h_high_le (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  rw [← summable_nat_add_iff (2 ^ K)]
  exact Summable.of_norm_bounded (summable_geometric_of_lt_one hq0 hq1 |>.mul_left C) h_shift_bound

noncomputable def counterF : MvPowerSeries (Fin 2) ℂ_[2] :=
  fun m => if m 1 = 1 then coeffD (m 0) else 0

lemma counterF_constantCoeff : MvPowerSeries.constantCoeff counterF = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_apply]
  simp [counterF]

lemma counterF_coeff_y : MvPowerSeries.coeff (Finsupp.single 1 1) counterF ≠ 0 := by
  rw [MvPowerSeries.coeff_apply]
  simp [counterF, coeffD_zero]

noncomputable def embedNat : ℕ → (Fin 2 →₀ ℕ) :=
  fun n => Finsupp.single 0 n + Finsupp.single 1 1

lemma embedNat_injective : Function.Injective embedNat := by
  intro a b hab
  have h0 : (embedNat a) 0 = (embedNat b) 0 := congrArg (fun f => f 0) hab
  simpa [embedNat] using h0

lemma terms_counterF_eq_zero {z : ℂ_[2] × ℂ_[2]} {m : Fin 2 →₀ ℕ}
    (hm : m ∉ Set.range embedNat) : terms 2 counterF z m = 0 := by
  have hm1 : m 1 ≠ 1 := by
    intro h1
    apply hm
    refine ⟨m 0, ?_⟩
    ext i
    fin_cases i <;> simp [embedNat, h1]
  simp [terms, MvPowerSeries.coeff_apply, counterF, hm1]

lemma summable_counterF (z : ℂ_[2] × ℂ_[2]) (h1 : ‖z.1‖ ≤ 3) (_h2 : ‖z.2‖ ≤ 3) :
    Summable (terms 2 counterF z) := by
  have hs : Summable (fun n : ℕ => terms 2 counterF z (embedNat n)) := by
    have hfun : (fun n : ℕ => terms 2 counterF z (embedNat n)) =
        fun n : ℕ => (coeffD n * z.1 ^ n) * z.2 := by
      ext n
      simp [terms, MvPowerSeries.coeff_apply, counterF, embedNat]
    rw [hfun]
    exact (summable_coeffD_mul_pow z.1 h1).mul_right z.2
  refine (embedNat_injective.summable_iff ?_).mp hs
  intro m hm
  exact terms_counterF_eq_zero hm

lemma tsum_coeffD_uVal (k : ℕ) (hk : 0 < k) :
    ∑' n : ℕ, coeffD n * (uVal k) ^ n = 0 := by
  let f : ℕ → ℂ_[2] := fun n => coeffD n * (uVal k) ^ n
  have hsum : Summable f := summable_coeffD_mul_pow (uVal k) (norm_uVal_bounds k).2.1.le
  let S : Set ℕ := {n : ℕ | n.testBit k = false}
  have hS_sum : Summable (f ∘ (↑) : S → ℂ_[2]) := hsum.subtype S
  have hSc_sum : Summable (f ∘ (↑) : (Sᶜ : Set ℕ) → ℂ_[2]) := hsum.subtype Sᶜ
  have hsplit := hS_sum.tsum_add_tsum_compl hSc_sum
  let e : S ≃ (Sᶜ : Set ℕ) :=
    { toFun := fun ⟨n, hn⟩ => ⟨n + 2 ^ k, by
        change (n + 2 ^ k).testBit k ≠ false
        rw [testBit_add_two_pow hn, if_pos rfl]
        simp⟩
      invFun := fun ⟨m, hm⟩ => ⟨m - 2 ^ k, by
        have htb : m.testBit k = true := by
          by_contra hfalse
          exact hm (Bool.eq_false_iff.mpr hfalse)
        have hm_ge : 2 ^ k ≤ m := by
          by_contra hlt
          rw [Nat.testBit_eq_false_of_lt (not_le.mp hlt)] at htb
          cases htb
        have hm1 : (m - 2 ^ k) + 2 ^ k = m := Nat.sub_add_cancel hm_ge
        have hdiv : ((m - 2 ^ k) + 2 ^ k) / 2 ^ k = (m - 2 ^ k) / 2 ^ k + 1 :=
          Nat.add_div_right _ (by positivity)
        rw [hm1] at hdiv
        have hm_mod : m / 2 ^ k % 2 = 1 := by
          simpa [Nat.testBit, Nat.shiftRight_eq_div_pow] using htb
        have hsub_mod : (m - 2 ^ k) / 2 ^ k % 2 = 0 := by omega
        change (m - 2 ^ k).testBit k = false
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hsub_mod]⟩
      left_inv := fun ⟨n, _⟩ => by ext; simp
      right_inv := fun ⟨m, hm⟩ => by
        ext
        have htb : m.testBit k = true := by
          by_contra hfalse
          exact hm (Bool.eq_false_iff.mpr hfalse)
        have hm_ge : 2 ^ k ≤ m := by
          by_contra hlt
          have := Nat.testBit_eq_false_of_lt (not_le.mp hlt)
          rw [this] at htb
          cases htb
        exact Nat.sub_add_cancel hm_ge }
  have hcompl_eq : (∑' y : (Sᶜ : Set ℕ), f y) = ∑' x : S, f (x.1 + 2 ^ k) := by
    rw [← e.tsum_eq]
    rfl
  have hneg : ∀ x : S, f (x.1 + 2 ^ k) = - f x.1 := by
    intro ⟨n, hn⟩
    dsimp [f]
    rw [coeffD_add_two_pow hn, pow_add]
    have hu_ne : uVal k ≠ 0 := by
      intro hu0
      have hgt := (norm_uVal_bounds k).1
      rw [hu0, norm_zero] at hgt
      linarith
    have hcoeffA : coeffA k = -((uVal k)⁻¹) ^ (2 ^ k) := by
      simp [coeffA, hk.ne']
    rw [hcoeffA]
    have hinv : ((uVal k)⁻¹) ^ (2 ^ k) * (uVal k) ^ (2 ^ k) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hu_ne, one_pow]
    calc
      coeffD n * -((uVal k)⁻¹) ^ (2 ^ k) * ((uVal k) ^ n * (uVal k) ^ (2 ^ k))
          = -(coeffD n * (uVal k) ^ n) * (((uVal k)⁻¹) ^ (2 ^ k) * (uVal k) ^ (2 ^ k)) := by ring
      _ = -(coeffD n * (uVal k) ^ n) := by rw [hinv, mul_one]
  rw [← hsplit, hcompl_eq]
  have h1 : (∑' x : S, f (x.1 + 2 ^ k)) = ∑' x : S, - f x.1 := by
    congr 1; ext x; exact hneg x
  rw [h1, tsum_neg, add_neg_cancel]

lemma evalAt_counterF_uv (k : ℕ) (hk : 0 < k) :
    evalAt 2 counterF (uVal k, vVal k) = 0 := by
  unfold evalAt
  have htsum : (∑' m : Fin 2 →₀ ℕ, terms 2 counterF (uVal k, vVal k) m) =
      ∑' n : ℕ, terms 2 counterF (uVal k, vVal k) (embedNat n) := by
    symm
    apply embedNat_injective.tsum_eq
    intro m hm
    by_contra hnot
    exact hm (terms_counterF_eq_zero hnot)
  rw [htsum]
  have hfun : (fun n : ℕ => terms 2 counterF (uVal k, vVal k) (embedNat n)) =
      fun n : ℕ => (coeffD n * (uVal k) ^ n) * vVal k := by
    ext n
    simp [terms, MvPowerSeries.coeff_apply, counterF, embedNat]
  rw [hfun, tsum_mul_right, tsum_coeffD_uVal k hk, zero_mul]

end OMA.P_arxiv_2604_01245

open OMA.P_arxiv_2604_01245 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2604_01245.main) := by
  intro hmain
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hcomp, _, _⟩ := hmain 2 counterF 3
    counterF_constantCoeff
    (Or.inr counterF_coeff_y)
    (by norm_num)
    summable_counterF
  let zSeq : ℕ → ℂ_[2] × ℂ_[2] := fun j => (uVal (j + 1), vVal (j + 1))
  have hz_mem : ∀ j : ℕ,
      zSeq j ∈ {z : ℂ_[2] × ℂ_[2] | z ∈ BCHalf 2 ∧ ‖z.1‖ ≤ 3 ∧ ‖z.2‖ ≤ 3 ∧ evalAt 2 counterF z = 0} := by
    intro j
    refine ⟨⟨ySeq (j + 1), ySeq_mem (j + 1), rfl⟩,
      (norm_uVal_bounds (j + 1)).2.1.le,
      (norm_vVal_lt_three (j + 1)).le,
      evalAt_counterF_uv (j + 1) (Nat.succ_pos j)⟩
  obtain ⟨z_star, hz_star_mem, φ, hφ_mono, hφ_tend⟩ := hcomp.isSeqCompact hz_mem
  have hz1_le : ‖z_star.1‖ ≤ 3 := hz_star_mem.2.1
  have hz1_ne : ‖z_star.1‖ ≠ 3 := padicComplex_norm_ne_three z_star.1
  have hz1_lt : ‖z_star.1‖ < 3 := lt_of_le_of_ne hz1_le hz1_ne
  let ρ : ℝ := (‖z_star.1‖ + 3) / 2
  have hz1_lt_ρ : ‖z_star.1‖ < ρ := by dsimp [ρ]; linarith
  have hρ_lt_3 : ρ < 3 := by dsimp [ρ]; linarith
  have h_tend_u : Filter.Tendsto (fun j : ℕ => ‖uVal (φ j + 1)‖) Filter.atTop (nhds ‖z_star.1‖) :=
    (continuous_norm.comp continuous_fst).continuousAt.tendsto.comp hφ_tend
  have h_ev_lt : ∀ᶠ j in Filter.atTop, ‖uVal (φ j + 1)‖ < ρ :=
    h_tend_u.eventually (gt_mem_nhds hz1_lt_ρ)
  have h_tend_pow : Filter.Tendsto (fun j : ℕ => (ρ / 3) ^ (φ j + 1 + 21)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by rw [div_lt_one (by norm_num)]; exact hρ_lt_3)).comp
      ((Filter.tendsto_add_atTop_nat 21).comp ((Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop))
  have h_ev_pow : ∀ᶠ j in Filter.atTop, (ρ / 3) ^ (φ j + 1 + 21) < 1 / 2 :=
    h_tend_pow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨j, hj1, hj2⟩ := (h_ev_lt.and h_ev_pow).exists
  have hpow_u : ‖uVal (φ j + 1)‖ ^ (φ j + 1 + 21) < ρ ^ (φ j + 1 + 21) :=
    pow_lt_pow_left₀ hj1 (norm_nonneg _) (by positivity)
  have hpow_ρ : ρ ^ (φ j + 1 + 21) < (1 / 2 : ℝ) * 3 ^ (φ j + 1 + 21) := by
    have h3pos : (0 : ℝ) < 3 ^ (φ j + 1 + 21) := by positivity
    calc
      ρ ^ (φ j + 1 + 21) = (ρ / 3) ^ (φ j + 1 + 21) * 3 ^ (φ j + 1 + 21) := by
        rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)]
      _ < (1 / 2 : ℝ) * 3 ^ (φ j + 1 + 21) := mul_lt_mul_of_pos_right hj2 h3pos
  have hu_ge := (norm_uVal_bounds (φ j + 1)).2.2
  linarith
