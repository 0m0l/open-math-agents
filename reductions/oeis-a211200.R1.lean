import OMAStatements.S_oeis_a211200

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma H_one : OMA.S_oeis_a211200.H 1 = 1 := by
  unfold OMA.S_oeis_a211200.H
  norm_num

private lemma H_succ (n : ℕ) :
    OMA.S_oeis_a211200.H (n + 1) = OMA.S_oeis_a211200.H n + 1 / ((n + 1 : ℕ) : ℝ) := by
  unfold OMA.S_oeis_a211200.H
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert]
  · ring
  · simp only [Finset.mem_Icc]
    omega

private lemma H_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ OMA.S_oeis_a211200.H n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 1 + d := ⟨n - 1, by omega⟩
  induction d with
  | zero =>
    rw [Nat.add_zero, H_one]
  | succ d ih =>
    have heq : 1 + (d + 1) = (1 + d) + 1 := by omega
    rw [heq, H_succ]
    have ihd := ih (by omega)
    have hpos : (0 : ℝ) ≤ 1 / (((1 + d) + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma H_pos {n : ℕ} (hn : 1 ≤ n) : 0 < OMA.S_oeis_a211200.H n := by
  linarith [H_ge_one hn]

private lemma H_mono {m n : ℕ} (hmn : m ≤ n) :
    OMA.S_oeis_a211200.H m ≤ OMA.S_oeis_a211200.H n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have heq : m + (d + 1) = (m + d) + 1 := by omega
    rw [heq, H_succ]
    have ihd := ih (by omega)
    have hpos : (0 : ℝ) ≤ 1 / (((m + d) + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma H_le_mul {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    OMA.S_oeis_a211200.H k ≤ ((k : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hHp_ge1 : 1 ≤ OMA.S_oeis_a211200.H p := H_ge_one hp
  obtain ⟨d, rfl⟩ : ∃ d, k = p + d := ⟨k - p, by omega⟩
  induction d with
  | zero =>
    simp [ne_of_gt hp_pos]
  | succ d ih =>
    have ihd := ih (by omega)
    have heq : p + (d + 1) = (p + d) + 1 := by omega
    rw [heq, H_succ]
    have hle_den : (p : ℝ) ≤ (((p + d) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show p ≤ (p + d) + 1 by omega)
    have hinv : 1 / (((p + d) + 1 : ℕ) : ℝ) ≤ 1 / (p : ℝ) :=
      one_div_le_one_div_of_le hp_pos hle_den
    have hinv_Hp : 1 / (p : ℝ) ≤ (1 / (p : ℝ)) * OMA.S_oeis_a211200.H p := by
      have hpos_inv : 0 ≤ 1 / (p : ℝ) := by positivity
      nlinarith
    have hcast : ((((p + d) + 1 : ℕ) : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p =
        (((p + d : ℕ) : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p +
          (1 / (p : ℝ)) * OMA.S_oeis_a211200.H p := by
      push_cast
      ring
    linarith

private lemma exp_inv_succ_le {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (1 / ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : (- (1 / ((m + 1 : ℕ) : ℝ))) + 1 ≤ Real.exp (- (1 / ((m + 1 : ℕ) : ℝ))) :=
    Real.add_one_le_exp (- (1 / ((m + 1 : ℕ) : ℝ)))
  have hsub : (- (1 / ((m + 1 : ℕ) : ℝ))) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hsub, Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / ((m + 1 : ℕ) : ℝ)) := Real.exp_pos _
  rw [le_inv_comm₀ (by positivity) hexp_pos] at h1
  have hinv_eq : ((m : ℝ) / ((m + 1 : ℕ) : ℝ))⁻¹ = ((m + 1 : ℕ) : ℝ) / (m : ℝ) :=
    inv_div (m : ℝ) ((m + 1 : ℕ) : ℝ)
  linarith

private lemma exp_H_le_mul {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    Real.exp (OMA.S_oeis_a211200.H k) ≤
      ((k : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  obtain ⟨d, rfl⟩ : ∃ d, k = p + d := ⟨k - p, by omega⟩
  induction d with
  | zero =>
    simp [ne_of_gt hp_pos]
  | succ d ih =>
    have ihd := ih (by omega)
    have heq : p + (d + 1) = (p + d) + 1 := by omega
    rw [heq, H_succ, Real.exp_add]
    have hstep := exp_inv_succ_le (m := p + d) (by omega)
    have hexp_pos : 0 ≤ Real.exp (OMA.S_oeis_a211200.H (p + d)) := le_of_lt (Real.exp_pos _)
    have hexp_step_pos : 0 ≤ Real.exp (1 / (((p + d) + 1 : ℕ) : ℝ)) := le_of_lt (Real.exp_pos _)
    have hmul : Real.exp (OMA.S_oeis_a211200.H (p + d)) *
          Real.exp (1 / (((p + d) + 1 : ℕ) : ℝ)) ≤
        ((((p + d : ℕ) : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p)) *
          ((((p + d) + 1 : ℕ) : ℝ) / ((p + d : ℕ) : ℝ)) :=
      mul_le_mul ihd hstep hexp_step_pos (by positivity)
    have hpd_pos : (0 : ℝ) < ((p + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < p + d by omega)
    have hsimp : ((((p + d : ℕ) : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p)) *
          ((((p + d) + 1 : ℕ) : ℝ) / ((p + d : ℕ) : ℝ)) =
        ((((p + d) + 1 : ℕ) : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p) := by
      field_simp
    linarith

private lemma H_sub_le {p k : ℕ} (hpk : p ≤ k) :
    OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p ≤
      ((k - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ) := by
  have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨d, rfl⟩ : ∃ d, k = p + d := ⟨k - p, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have ihd := ih (by omega)
    have heq : p + (d + 1) = (p + d) + 1 := by omega
    rw [heq, H_succ]
    have hsub1 : p + d - p = d := by omega
    have hsub2 : (p + d) + 1 - p = d + 1 := by omega
    rw [hsub1] at ihd
    rw [hsub2]
    have hden : ((p + 1 : ℕ) : ℝ) ≤ (((p + d) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show p + 1 ≤ (p + d) + 1 by omega)
    have hinv : 1 / (((p + d) + 1 : ℕ) : ℝ) ≤ 1 / ((p + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hp1_pos hden
    have hadd : ((d : ℝ) / ((p + 1 : ℕ) : ℝ)) + 1 / ((p + 1 : ℕ) : ℝ) =
        ((d + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    linarith

private lemma H_sub_ge {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    ((k - p : ℕ) : ℝ) / (k : ℝ) ≤ OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨d, hkd⟩ : ∃ d, k = p + d := ⟨k - p, by omega⟩
  subst hkd
  induction d with
  | zero => simp
  | succ d ih =>
    have ihd := ih (by omega) (by positivity)
    have heq : p + (d + 1) = (p + d) + 1 := by omega
    rw [heq, H_succ]
    have hsub1 : p + d - p = d := by omega
    have hsub2 : (p + d) + 1 - p = d + 1 := by omega
    rw [hsub1] at ihd
    rw [hsub2]
    have hpd_pos : (0 : ℝ) < ((p + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < p + d by omega)
    have hden : ((p + d : ℕ) : ℝ) ≤ (((p + d) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show p + d ≤ (p + d) + 1 by omega)
    have h1 : ((d : ℝ) / (((p + d) + 1 : ℕ) : ℝ)) ≤ ((d : ℝ) / ((p + d : ℕ) : ℝ)) := by
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
      · simp
      · exact div_le_div_of_nonneg_left (by positivity) hpd_pos hden
    have hadd : ((d : ℝ) / (((p + d) + 1 : ℕ) : ℝ)) + 1 / (((p + d) + 1 : ℕ) : ℝ) =
        ((d + 1 : ℕ) : ℝ) / (((p + d) + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    linarith

private lemma log_H_le {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    Real.log (OMA.S_oeis_a211200.H k) ≤
      Real.log (OMA.S_oeis_a211200.H p) +
        (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) / OMA.S_oeis_a211200.H p := by
  have hHp : 0 < OMA.S_oeis_a211200.H p := H_pos hp
  have hHk : 0 < OMA.S_oeis_a211200.H k := H_pos (by omega)
  have hdiv : 0 < OMA.S_oeis_a211200.H k / OMA.S_oeis_a211200.H p := div_pos hHk hHp
  have hlog := Real.log_le_sub_one_of_pos hdiv
  rw [Real.log_div (ne_of_gt hHk) (ne_of_gt hHp)] at hlog
  have hsub : OMA.S_oeis_a211200.H k / OMA.S_oeis_a211200.H p - 1 =
      (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) / OMA.S_oeis_a211200.H p := by
    field_simp
  linarith

private lemma one_sub_inv_le_log {u : ℝ} (hu : 0 < u) :
    1 - 1 / u ≤ Real.log u := by
  have hinv : 0 < u⁻¹ := inv_pos.mpr hu
  have h := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at h
  have heq : u⁻¹ = 1 / u := (one_div u).symm
  linarith

private lemma two_sub_e_div_le_log {u : ℝ} (hu : 0 < u) :
    2 - (272 / 100 : ℝ) / u ≤ Real.log u := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlt : Real.exp 1 < 272 / 100 := by
    linarith [Real.exp_one_lt_d9]
  have hdiv_pos : 0 < u / Real.exp 1 := div_pos hu he_pos
  have h1 := one_sub_inv_le_log hdiv_pos
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt he_pos), Real.log_exp] at h1
  have hinv_eq : 1 / (u / Real.exp 1) = Real.exp 1 / u := by field_simp
  rw [hinv_eq] at h1
  have hbound : Real.exp 1 / u ≤ (272 / 100 : ℝ) / u :=
    div_le_div_of_nonneg_right (le_of_lt hlt) (le_of_lt hu)
  linarith

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair (by exact ne_of_lt hp.one_lt)]
  ring

private lemma sigma_one_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  have hmem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hle : 1 ^ 1 ≤ ∑ d ∈ n.divisors, d ^ 1 :=
    Finset.single_le_sum (fun d _ => Nat.zero_le (d ^ 1)) hmem
  omega

private lemma sigma_ge_three_of_sq {d k : ℕ} (hd : 1 < d) (hsq : d * d = k) :
    1 + d + k ≤ ArithmeticFunction.sigma 1 k := by
  rw [ArithmeticFunction.sigma_apply]
  let s : Finset ℕ := {1, d, k}
  have hsub : s ⊆ k.divisors := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    have hk_pos : k ≠ 0 := by nlinarith
    rcases hx with rfl | rfl | rfl
    · exact ⟨one_dvd k, hk_pos⟩
    · exact ⟨⟨x, hsq.symm⟩, hk_pos⟩
    · exact ⟨dvd_refl x, hk_pos⟩
  have hle : ∑ x ∈ s, x ^ 1 ≤ ∑ x ∈ k.divisors, x ^ 1 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hd_lt_k : d < k := by nlinarith
  have hsum_s : ∑ x ∈ s, x ^ 1 = 1 + d + k := by
    simp only [s]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    ring
  omega

private lemma sigma_ge_four_of_mul {d m k : ℕ} (hd : 1 < d) (hdm : d < m) (hmul : d * m = k) :
    1 + d + m + k ≤ ArithmeticFunction.sigma 1 k := by
  rw [ArithmeticFunction.sigma_apply]
  let s : Finset ℕ := {1, d, m, k}
  have hk_gt : m < k := by nlinarith
  have hsub : s ⊆ k.divisors := by
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    have hk_ne0 : k ≠ 0 := by omega
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨one_dvd k, hk_ne0⟩
    · exact ⟨⟨m, hmul.symm⟩, hk_ne0⟩
    · exact ⟨⟨d, by linarith [mul_comm d x]⟩, hk_ne0⟩
    · exact ⟨dvd_refl x, hk_ne0⟩
  have hle : ∑ x ∈ s, x ^ 1 ≤ ∑ x ∈ k.divisors, x ^ 1 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hsum_s : ∑ x ∈ s, x ^ 1 = 1 + d + m + k := by
    simp only [s]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    ring
  omega

private lemma f_le_of_witness {p k : ℕ} {A L C : ℝ}
    (hp2 : 2 ≤ p) (hpk : p ≤ k)
    (hA1 : 1 < A) (hA_le : A ≤ OMA.S_oeis_a211200.H p)
    (hL_pos : 0 < L) (hL_le : L ≤ Real.log (OMA.S_oeis_a211200.H p))
    (hC1 : 1 ≤ C)
    (hC_log : 1 + (((k - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) / (A * L) ≤ C)
    (hC_sig : C * (k : ℝ) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) ≤
      (p : ℝ) * ((ArithmeticFunction.sigma 1 k : ℕ) : ℝ)) :
    OMA.S_oeis_a211200.f k ≤ OMA.S_oeis_a211200.f p := by
  unfold OMA.S_oeis_a211200.f
  apply Nat.floor_mono
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hHp_pos : 0 < OMA.S_oeis_a211200.H p := by linarith
  have hlogHp_pos : 0 < Real.log (OMA.S_oeis_a211200.H p) := lt_of_lt_of_le hL_pos hL_le
  have hHk_le1 : OMA.S_oeis_a211200.H k ≤ ((k : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p :=
    H_le_mul hp1 hpk
  have hHk_le : OMA.S_oeis_a211200.H k ≤ C * ((k : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p := by
    have hprod_nonneg : 0 ≤ ((k : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p := by positivity
    nlinarith
  set δ : ℝ := ((k - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hdiff_le : OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p ≤ δ := H_sub_le hpk
  have hdiff_nonneg : 0 ≤ OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p :=
    sub_nonneg.mpr (H_mono hpk)
  have hAL_le : A * L ≤ OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p) :=
    mul_le_mul hA_le hL_le (le_of_lt hL_pos) (le_of_lt hHp_pos)
  have hquot_le : (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) /
        (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p)) ≤ δ / (A * L) := by
    calc
      (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) /
          (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p))
        ≤ δ / (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p)) :=
          div_le_div_of_nonneg_right hdiff_le (by positivity)
      _ ≤ δ / (A * L) :=
          div_le_div_of_nonneg_left hδ_nonneg (by positivity) hAL_le
  have hlog_le : Real.log (OMA.S_oeis_a211200.H k) ≤ C * Real.log (OMA.S_oeis_a211200.H p) := by
    have hbase := log_H_le hp1 hpk
    have hrew : Real.log (OMA.S_oeis_a211200.H p) +
          (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) / OMA.S_oeis_a211200.H p =
        Real.log (OMA.S_oeis_a211200.H p) *
          (1 + (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) /
            (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p))) := by
      field_simp
    rw [hrew] at hbase
    have h1_le_C : 1 + (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) /
          (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p)) ≤ C := by
      linarith
    exact le_trans hbase (by nlinarith)
  have hexp_le : Real.exp (OMA.S_oeis_a211200.H k) ≤
      ((k : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p) := exp_H_le_mul hp1 hpk
  have hlogHk_nonneg : 0 ≤ Real.log (OMA.S_oeis_a211200.H k) :=
    Real.log_nonneg (H_ge_one (by omega))
  have hprod_le : Real.exp (OMA.S_oeis_a211200.H k) * Real.log (OMA.S_oeis_a211200.H k) ≤
      C * ((k : ℝ) / (p : ℝ)) *
        (Real.exp (OMA.S_oeis_a211200.H p) * Real.log (OMA.S_oeis_a211200.H p)) := by
    have hm := mul_le_mul hexp_le hlog_le hlogHk_nonneg (by positivity)
    linarith
  set Np : ℝ := OMA.S_oeis_a211200.H p +
    Real.exp (OMA.S_oeis_a211200.H p) * Real.log (OMA.S_oeis_a211200.H p)
  set Nk : ℝ := OMA.S_oeis_a211200.H k +
    Real.exp (OMA.S_oeis_a211200.H k) * Real.log (OMA.S_oeis_a211200.H k)
  have hNk_le : Nk ≤ C * ((k : ℝ) / (p : ℝ)) * Np := by
    dsimp [Nk, Np]
    linarith
  have hNp_pos : 0 ≤ Np := by
    dsimp [Np]
    positivity
  have hsig_p_pos : (0 : ℝ) < ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) := by
    exact_mod_cast sigma_one_pos hp1
  have hsig_k_pos : (0 : ℝ) < ((ArithmeticFunction.sigma 1 k : ℕ) : ℝ) := by
    exact_mod_cast sigma_one_pos (by omega)
  rw [div_le_div_iff₀ hsig_k_pos hsig_p_pos]
  have h1 : Nk * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) ≤
      (C * ((k : ℝ) / (p : ℝ)) * Np) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hNk_le (le_of_lt hsig_p_pos)
  have h2 : (C * ((k : ℝ) / (p : ℝ)) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ)) ≤
      ((ArithmeticFunction.sigma 1 k : ℕ) : ℝ) := by
    rw [div_eq_mul_inv]
    have hmul_p : (C * ((k : ℝ) * (p : ℝ)⁻¹) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ)) * (p : ℝ) =
        C * (k : ℝ) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) := by
      field_simp
    nlinarith
  have h3 : (C * ((k : ℝ) / (p : ℝ)) * Np) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) =
      Np * (C * ((k : ℝ) / (p : ℝ)) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ)) := by ring
  nlinarith

private lemma H_three : OMA.S_oeis_a211200.H 3 = 11 / 6 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, H_succ, show (2 : ℕ) = 1 + 1 from rfl, H_succ, H_one]
  norm_num

private lemma H_five : OMA.S_oeis_a211200.H 5 = 137 / 60 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, H_succ, show (4 : ℕ) = 3 + 1 from rfl, H_succ, H_three]
  norm_num

private lemma H_seven : OMA.S_oeis_a211200.H 7 = 363 / 140 := by
  rw [show (7 : ℕ) = 6 + 1 from rfl, H_succ, show (6 : ℕ) = 5 + 1 from rfl, H_succ, H_five]
  norm_num

private lemma H_eleven : OMA.S_oeis_a211200.H 11 = 83711 / 27720 := by
  rw [show (11 : ℕ) = 10 + 1 from rfl, H_succ,
      show (10 : ℕ) = 9 + 1 from rfl, H_succ,
      show (9 : ℕ) = 8 + 1 from rfl, H_succ,
      show (8 : ℕ) = 7 + 1 from rfl, H_succ, H_seven]
  norm_num

private lemma H_23_ge : (183 / 50 : ℝ) ≤ OMA.S_oeis_a211200.H 23 := by
  have h11 := H_eleven
  have h15 := H_sub_ge (p := 11) (k := 15) (by omega) (by omega)
  have h19 := H_sub_ge (p := 15) (k := 19) (by omega) (by omega)
  have h23 := H_sub_ge (p := 19) (k := 23) (by omega) (by omega)
  norm_num at h15 h19 h23 ⊢
  linarith

private lemma not_record_of_f_le {p k : ℕ} (hp1 : 1 ≤ p) (hpk : p < k)
    (hle : OMA.S_oeis_a211200.f k ≤ OMA.S_oeis_a211200.f p) :
    ¬ OMA.S_oeis_a211200.IsRecordIndex k := by
  rintro ⟨_, hrec⟩
  have hlt := hrec p hp1 hpk
  omega

private lemma not_record_small_pair {p k S : ℕ} {A : ℝ}
    (hp_prime : p.Prime) (hpk : p < k)
    (hA_gt1 : 1 < A) (hA_le : A ≤ OMA.S_oeis_a211200.H p)
    (hS_le : S ≤ ArithmeticFunction.sigma 1 k)
    (hcert : (1 + (((k - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) / (A - 1)) *
        (k : ℝ) * ((p + 1 : ℕ) : ℝ) ≤ (p : ℝ) * (S : ℝ)) :
    ¬ OMA.S_oeis_a211200.IsRecordIndex k := by
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hA_pos : 0 < A := by linarith
  have hL : 1 - 1 / A ≤ Real.log (OMA.S_oeis_a211200.H p) := by
    have hHp : 0 < OMA.S_oeis_a211200.H p := by linarith
    have hinv : 1 / OMA.S_oeis_a211200.H p ≤ 1 / A :=
      one_div_le_one_div_of_le hA_pos hA_le
    linarith [one_sub_inv_le_log hHp]
  have hL_pos : 0 < 1 - 1 / A := by
    have : 1 / A < 1 := (div_lt_one hA_pos).mpr hA_gt1
    linarith
  have hAL : A * (1 - 1 / A) = A - 1 := by field_simp
  set C : ℝ := 1 + (((k - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) / (A - 1)
  have hC1 : 1 ≤ C := by
    dsimp [C]
    have hsub_pos : 0 < A - 1 := by linarith
    have hnonneg : 0 ≤ (((k - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) / (A - 1) := by positivity
    linarith
  have hC_log : 1 + (((k - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) / (A * (1 - 1 / A)) ≤ C := by
    rw [hAL]
  have hsig_p : ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) = ((p + 1 : ℕ) : ℝ) := by
    exact_mod_cast sigma_one_prime hp_prime
  have hS_real : (S : ℝ) ≤ ((ArithmeticFunction.sigma 1 k : ℕ) : ℝ) := by exact_mod_cast hS_le
  have hC_sig : C * (k : ℝ) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) ≤
      (p : ℝ) * ((ArithmeticFunction.sigma 1 k : ℕ) : ℝ) := by
    rw [hsig_p]
    have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := by positivity
    exact le_trans hcert (mul_le_mul_of_nonneg_left hS_real hp_nonneg)
  have hfle := f_le_of_witness hp2 (le_of_lt hpk) hA_gt1 hA_le hL_pos hL hC1 hC_log hC_sig
  exact not_record_of_f_le (by omega) hpk hfle

private lemma not_record_even_ge_20 {k : ℕ} (hk_even : 2 ∣ k) (hk20 : 20 ≤ k) :
    ¬ OMA.S_oeis_a211200.IsRecordIndex k := by
  obtain ⟨m, rfl⟩ := hk_even
  have hm10 : 10 ≤ m := by omega
  obtain ⟨p, hp_prime, hmp, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hp_ne_2m : p ≠ 2 * m := by
    rintro rfl
    rcases hp_prime.eq_one_or_self_of_dvd 2 ⟨m, rfl⟩ with h1 | hself <;> omega
  have hpk : p < 2 * m := by omega
  have hp11 : 11 ≤ p := by omega
  have hHp_ge3 : (3 : ℝ) ≤ OMA.S_oeis_a211200.H p := by
    have hmono := H_mono hp11
    rw [H_eleven] at hmono
    linarith
  have hlogHp_ge1 : (1 : ℝ) ≤ Real.log (OMA.S_oeis_a211200.H p) := by
    have h := two_sub_e_div_le_log (by linarith : (0 : ℝ) < OMA.S_oeis_a211200.H p)
    have hdiv : (272 / 100 : ℝ) / OMA.S_oeis_a211200.H p ≤ (272 / 100 : ℝ) / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hHp_ge3
    linarith
  have hδ_le1 : (((2 * m - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 2 * m - p ≤ p + 1 by omega)
  have hC_log : 1 + (((2 * m - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) / ((3 : ℝ) * 1) ≤ 4 / 3 := by
    linarith
  have hsig_k : 1 + 2 + m + 2 * m ≤ ArithmeticFunction.sigma 1 (2 * m) :=
    sigma_ge_four_of_mul (d := 2) (m := m) (by omega) (by omega) rfl
  have hsig_k_real : (3 * (m : ℝ) + 3) ≤ ((ArithmeticFunction.sigma 1 (2 * m) : ℕ) : ℝ) := by
    have : ((1 + 2 + m + 2 * m : ℕ) : ℝ) ≤ ((ArithmeticFunction.sigma 1 (2 * m) : ℕ) : ℝ) := by
      exact_mod_cast hsig_k
    push_cast at this
    linarith
  have hsig_p : ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) = (p : ℝ) + 1 := by
    have := sigma_one_prime hp_prime
    exact_mod_cast this
  have hC_sig : (4 / 3 : ℝ) * ((2 * m : ℕ) : ℝ) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) ≤
      (p : ℝ) * ((ArithmeticFunction.sigma 1 (2 * m) : ℕ) : ℝ) := by
    rw [hsig_p]
    have hmp_real : (m : ℝ) < (p : ℝ) := by exact_mod_cast hmp
    have hp_pos : (0 : ℝ) ≤ (p : ℝ) := by positivity
    have h1 : (p : ℝ) * (3 * (m : ℝ) + 3) ≤
        (p : ℝ) * ((ArithmeticFunction.sigma 1 (2 * m) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hsig_k_real hp_pos
    push_cast
    nlinarith
  have hfle := f_le_of_witness (A := 3) (L := 1) (C := 4 / 3)
    (by omega) (le_of_lt hpk) (by norm_num) hHp_ge3 (by norm_num) hlogHp_ge1
    (by norm_num) hC_log hC_sig
  exact not_record_of_f_le (by omega) hpk hfle

private lemma not_record_odd_three_dvd_ge_45 {k : ℕ}
    (hk_odd : ¬ 2 ∣ k) (hk3 : 3 ∣ k) (hk45 : 45 ≤ k) :
    ¬ OMA.S_oeis_a211200.IsRecordIndex k := by
  obtain ⟨r, rfl⟩ := hk3
  have hr15 : 15 ≤ r := by omega
  set n := (3 * r - 1) / 2
  have hk_eq : 3 * r = 2 * n + 1 := by omega
  have hn22 : 22 ≤ n := by omega
  obtain ⟨p, hp_prime, hnp, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hpk : p < 3 * r := by omega
  have hp23 : 23 ≤ p := by omega
  have hHp_ge : (183 / 50 : ℝ) ≤ OMA.S_oeis_a211200.H p :=
    le_trans H_23_ge (H_mono hp23)
  have hlogHp_ge : (5 / 4 : ℝ) ≤ Real.log (OMA.S_oeis_a211200.H p) := by
    have h := two_sub_e_div_le_log (by linarith : (0 : ℝ) < OMA.S_oeis_a211200.H p)
    have hdiv : (272 / 100 : ℝ) / OMA.S_oeis_a211200.H p ≤ (272 / 100 : ℝ) / (183 / 50) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hHp_ge
    linarith
  have hδ_le1 : (((3 * r - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (show 3 * r - p ≤ p + 1 by omega)
  have hC_log : 1 + (((3 * r - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) /
      ((183 / 50 : ℝ) * (5 / 4)) ≤ 5 / 4 := by
    have hdiv : (((3 * r - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) / ((183 / 50 : ℝ) * (5 / 4)) ≤
        1 / ((183 / 50 : ℝ) * (5 / 4)) :=
      div_le_div_of_nonneg_right hδ_le1 (by norm_num)
    linarith
  have hsig_k : 1 + 3 + r + 3 * r ≤ ArithmeticFunction.sigma 1 (3 * r) :=
    sigma_ge_four_of_mul (d := 3) (m := r) (by omega) (by omega) rfl
  have hsig_k_real : (4 * (r : ℝ) + 4) ≤ ((ArithmeticFunction.sigma 1 (3 * r) : ℕ) : ℝ) := by
    have : ((1 + 3 + r + 3 * r : ℕ) : ℝ) ≤ ((ArithmeticFunction.sigma 1 (3 * r) : ℕ) : ℝ) := by
      exact_mod_cast hsig_k
    push_cast at this
    linarith
  have hsig_p : ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) = (p : ℝ) + 1 := by
    have := sigma_one_prime hp_prime
    exact_mod_cast this
  have hC_sig : (5 / 4 : ℝ) * ((3 * r : ℕ) : ℝ) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) ≤
      (p : ℝ) * ((ArithmeticFunction.sigma 1 (3 * r) : ℕ) : ℝ) := by
    rw [hsig_p]
    have hlt_2p : 3 * r < 2 * p := by omega
    have hlt_real : (3 * (r : ℝ)) < 2 * (p : ℝ) := by exact_mod_cast hlt_2p
    have hp_pos : (0 : ℝ) ≤ (p : ℝ) := by positivity
    have h1 : (p : ℝ) * (4 * (r : ℝ) + 4) ≤
        (p : ℝ) * ((ArithmeticFunction.sigma 1 (3 * r) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hsig_k_real hp_pos
    push_cast
    nlinarith
  have hfle := f_le_of_witness (A := 183 / 50) (L := 5 / 4) (C := 5 / 4)
    (by omega) (le_of_lt hpk) (by norm_num) hHp_ge (by norm_num) hlogHp_ge
    (by norm_num) hC_log hC_sig
  exact not_record_of_f_le (by omega) hpk hfle

private lemma not_record_small_composites {k : ℕ}
    (hk : k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 18 ∨ k = 21 ∨ k = 25 ∨ k = 27 ∨ k = 33 ∨ k = 35 ∨ k = 39 ∨ k = 49) :
    ¬ OMA.S_oeis_a211200.IsRecordIndex k := by
  have hH11_ge3 : (3 : ℝ) ≤ OMA.S_oeis_a211200.H 11 := by rw [H_eleven]; norm_num
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_record_small_pair (p := 3) (S := 7) (A := 11 / 6)
      (by norm_num) (by omega) (by norm_num) (by rw [H_three])
      (sigma_ge_three_of_sq (d := 2) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 5) (S := 12) (A := 137 / 60)
      (by norm_num) (by omega) (by norm_num) (by rw [H_five])
      (sigma_ge_four_of_mul (d := 2) (m := 3) (by omega) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 7) (S := 15) (A := 363 / 140)
      (by norm_num) (by omega) (by norm_num) (by rw [H_seven])
      (sigma_ge_four_of_mul (d := 2) (m := 4) (by omega) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 7) (S := 13) (A := 363 / 140)
      (by norm_num) (by omega) (by norm_num) (by rw [H_seven])
      (sigma_ge_three_of_sq (d := 3) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 7) (S := 18) (A := 363 / 140)
      (by norm_num) (by omega) (by norm_num) (by rw [H_seven])
      (sigma_ge_four_of_mul (d := 2) (m := 5) (by omega) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 11) (S := 21) (A := 3)
      (by norm_num) (by omega) (by norm_num) hH11_ge3
      (sigma_ge_four_of_mul (d := 2) (m := 6) (by omega) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 13) (S := 24) (A := 3)
      (by norm_num) (by omega) (by norm_num) (le_trans hH11_ge3 (H_mono (by omega)))
      (sigma_ge_four_of_mul (d := 2) (m := 7) (by omega) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 13) (S := 24) (A := 3)
      (by norm_num) (by omega) (by norm_num) (le_trans hH11_ge3 (H_mono (by omega)))
      (sigma_ge_four_of_mul (d := 3) (m := 5) (by omega) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 13) (S := 27) (A := 3)
      (by norm_num) (by omega) (by norm_num) (le_trans hH11_ge3 (H_mono (by omega)))
      (sigma_ge_four_of_mul (d := 2) (m := 8) (by omega) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 17) (S := 30) (A := 3)
      (by norm_num) (by omega) (by norm_num) (le_trans hH11_ge3 (H_mono (by omega)))
      (sigma_ge_four_of_mul (d := 2) (m := 9) (by omega) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 19) (S := 32) (A := 3)
      (by norm_num) (by omega) (by norm_num) (le_trans hH11_ge3 (H_mono (by omega)))
      (sigma_ge_four_of_mul (d := 3) (m := 7) (by omega) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 23) (S := 31) (A := 3)
      (by norm_num) (by omega) (by norm_num) (le_trans hH11_ge3 (H_mono (by omega)))
      (sigma_ge_three_of_sq (d := 5) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 23) (S := 40) (A := 3)
      (by norm_num) (by omega) (by norm_num) (le_trans hH11_ge3 (H_mono (by omega)))
      (sigma_ge_four_of_mul (d := 3) (m := 9) (by omega) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 31) (S := 48) (A := 3)
      (by norm_num) (by omega) (by norm_num) (le_trans hH11_ge3 (H_mono (by omega)))
      (sigma_ge_four_of_mul (d := 3) (m := 11) (by omega) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 31) (S := 48) (A := 3)
      (by norm_num) (by omega) (by norm_num) (le_trans hH11_ge3 (H_mono (by omega)))
      (sigma_ge_four_of_mul (d := 5) (m := 7) (by omega) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 37) (S := 56) (A := 3)
      (by norm_num) (by omega) (by norm_num) (le_trans hH11_ge3 (H_mono (by omega)))
      (sigma_ge_four_of_mul (d := 3) (m := 13) (by omega) (by omega) rfl) (by norm_num)
  · exact not_record_small_pair (p := 47) (S := 57) (A := 3)
      (by norm_num) (by omega) (by norm_num) (le_trans hH11_ge3 (H_mono (by omega)))
      (sigma_ge_three_of_sq (d := 7) (by omega) rfl) (by norm_num)

private lemma extract_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, 1 ≤ k → ∃ e m : ℕ, k = p ^ e * m ∧ ¬ p ∣ m := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1
    by_cases hdvd : p ∣ k
    · obtain ⟨k', rfl⟩ := hdvd
      have hp2 : 2 ≤ p := hp.two_le
      have hk'1 : 1 ≤ k' := by nlinarith
      have hk'_lt : k' < p * k' := by nlinarith
      obtain ⟨e', m, heq, hndvd⟩ := ih k' hk'_lt hk'1
      exact ⟨e' + 1, m, by rw [heq, pow_succ']; ring, hndvd⟩
    · exact ⟨0, k, by simp, hdvd⟩

private lemma composite_lt_55_cases {k : ℕ}
    (hk2 : 2 ≤ k) (hk_lt : k < 55) (hnp : ¬ k.Prime)
    (hn2 : ¬ 2 ∣ k) (hn3 : ¬ 3 ∣ k) :
    k = 25 ∨ k = 35 ∨ k = 49 := by
  have hk_odd_3 :
      k = 5 ∨ k = 7 ∨ k = 11 ∨ k = 13 ∨ k = 17 ∨ k = 19 ∨ k = 23 ∨
      k = 25 ∨ k = 29 ∨ k = 31 ∨ k = 35 ∨ k = 37 ∨ k = 41 ∨ k = 43 ∨
      k = 47 ∨ k = 49 ∨ k = 53 := by
    by_contra h
    rcases (show k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 by omega) with
        h0 | h1 | h2 | h3 | h4 | h5
    · exact hn2 ⟨3 * (k / 6), by omega⟩
    · omega
    · exact hn2 ⟨3 * (k / 6) + 1, by omega⟩
    · exact hn3 ⟨2 * (k / 6) + 1, by omega⟩
    · exact hn2 ⟨3 * (k / 6) + 2, by omega⟩
    · omega
  rcases hk_odd_3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hnp (by norm_num))
  · exact False.elim (hnp (by norm_num))
  · exact False.elim (hnp (by norm_num))
  · exact False.elim (hnp (by norm_num))
  · exact False.elim (hnp (by norm_num))
  · exact False.elim (hnp (by norm_num))
  · exact False.elim (hnp (by norm_num))
  · exact Or.inl rfl
  · exact False.elim (hnp (by norm_num))
  · exact False.elim (hnp (by norm_num))
  · exact Or.inr (Or.inl rfl)
  · exact False.elim (hnp (by norm_num))
  · exact False.elim (hnp (by norm_num))
  · exact False.elim (hnp (by norm_num))
  · exact False.elim (hnp (by norm_num))
  · exact Or.inr (Or.inr rfl)
  · exact False.elim (hnp (by norm_num))

private lemma main_from_hyps
    (h1 : ∀ p a : ℕ, p.Prime → 5 ≤ p → 2 ≤ a → 55 ≤ p ^ a →
      ¬ OMA.S_oeis_a211200.IsRecordIndex (p ^ a))
    (h2 : ∀ a b : ℕ, 5 ≤ a → 5 ≤ b → Nat.Coprime a b → 55 ≤ a * b →
      ¬ OMA.S_oeis_a211200.IsRecordIndex (a * b)) :
    type_of% @OMA.S_oeis_a211200.main := by
  intro k hrec
  have hk1 : 1 ≤ k := hrec.1
  rcases eq_or_lt_of_le hk1 with rfl | hk_gt1
  · exact Or.inl rfl
  · by_cases hkp : k.Prime
    · exact Or.inr hkp
    · exfalso
      by_cases hd2 : 2 ∣ k
      · by_cases hk20 : 20 ≤ k
        · exact not_record_even_ge_20 hd2 hk20 hrec
        · obtain ⟨m, rfl⟩ := hd2
          have hm_ne1 : m ≠ 1 := fun hm => by subst hm; exact hkp (by norm_num)
          have hk_cases :
              2 * m = 4 ∨ 2 * m = 6 ∨ 2 * m = 8 ∨ 2 * m = 10 ∨
              2 * m = 12 ∨ 2 * m = 14 ∨ 2 * m = 16 ∨ 2 * m = 18 := by omega
          rcases hk_cases with h | h | h | h | h | h | h | h <;>
            exact not_record_small_composites (by omega) hrec
      · by_cases hd3 : 3 ∣ k
        · by_cases hk45 : 45 ≤ k
          · exact not_record_odd_three_dvd_ge_45 hd2 hd3 hk45 hrec
          · obtain ⟨r, rfl⟩ := hd3
            have hr_ne1 : r ≠ 1 := fun hr => by subst hr; exact hkp (by norm_num)
            have hr_odd : ¬ 2 ∣ r := fun ⟨t, ht⟩ => hd2 ⟨3 * t, by omega⟩
            have hr_cases :
                3 * r = 9 ∨ 3 * r = 15 ∨ 3 * r = 21 ∨ 3 * r = 27 ∨
                3 * r = 33 ∨ 3 * r = 39 := by
              by_contra hc
              have := hr_odd ⟨r / 2, by omega⟩
              exact this
            rcases hr_cases with h | h | h | h | h | h <;>
              exact not_record_small_composites (by omega) hrec
        · by_cases hk55 : 55 ≤ k
          · set p := k.minFac
            have hp_prime : p.Prime := Nat.minFac_prime (by omega)
            have hp_dvd : p ∣ k := Nat.minFac_dvd k
            have hp5 : 5 ≤ p := by
              have hp2 : 2 ≤ p := hp_prime.two_le
              have hp_ne2 : p ≠ 2 := fun h => hd2 (h ▸ hp_dvd)
              have hp_ne3 : p ≠ 3 := fun h => hd3 (h ▸ hp_dvd)
              have hp_ne4 : p ≠ 4 := fun h => (by norm_num : ¬ Nat.Prime 4) (h ▸ hp_prime)
              omega
            obtain ⟨e, m, hkem, hndvd⟩ := extract_prime_pow hp_prime k (by omega)
            have he_pos : 1 ≤ e := by
              rcases e with _ | e'
              · simp only [pow_zero, one_mul] at hkem
                exact False.elim (hndvd (hkem ▸ hp_dvd))
              · omega
            have hm_pos : 1 ≤ m := by
              rcases m with _ | m'
              · simp at hkem; omega
              · omega
            rcases eq_or_lt_of_le hm_pos with rfl | hm_gt1
            · rw [mul_one] at hkem
              have he2 : 2 ≤ e := by
                rcases eq_or_lt_of_le he_pos with rfl | hgt
                · rw [pow_one] at hkem
                  exact False.elim (hkp (hkem ▸ hp_prime))
                · omega
              rw [hkem] at hrec hk55
              exact h1 p e hp_prime hp5 he2 hk55 hrec
            · set q := m.minFac
              have hq_prime : q.Prime := Nat.minFac_prime (by omega)
              have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
              have hq_dvd_k : q ∣ k := by
                rw [hkem]
                exact dvd_mul_of_dvd_right hq_dvd_m (p ^ e)
              have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_k
              have hq_le_m : q ≤ m := Nat.minFac_le (by omega)
              have hm5 : 5 ≤ m := by omega
              have hpe5 : 5 ≤ p ^ e := by
                have hp_le_pe : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he_pos
                rw [pow_one] at hp_le_pe
                exact le_trans hp5 hp_le_pe
              have hcop : Nat.Coprime (p ^ e) m :=
                (hp_prime.coprime_iff_not_dvd.mpr hndvd).pow_left e
              rw [hkem] at hrec hk55
              exact h2 (p ^ e) m hpe5 hm5 hcop hk55 hrec
          · rcases composite_lt_55_cases (by omega) (by omega) hkp hd2 hd3 with rfl | rfl | rfl <;>
              exact not_record_small_composites (by simp) hrec

namespace OMA.R_oeis_a211200_R1

/-- Prime-power exclusion: no nontrivial prime power p^a ≥ 55 with p ≥ 5 prime and a ≥ 2 is a
strict record index of A207709. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → 5 ≤ p → 2 ≤ a → 55 ≤ p ^ a →
    ¬ OMA.S_oeis_a211200.IsRecordIndex (p ^ a)

/-- Multi-prime exclusion: no product a * b ≥ 55 of coprime factors a, b ≥ 5 is a strict record
index of A207709. -/
def H2 : Prop :=
  ∀ a b : ℕ, 5 ≤ a → 5 ≤ b → Nat.Coprime a b → 55 ≤ a * b →
    ¬ OMA.S_oeis_a211200.IsRecordIndex (a * b)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a211200.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a211200.main) :
    H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro p a hp hp5 ha2 hge55 hrec
    rcases hmain (p ^ a) hrec with h1 | hprime
    · omega
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
      have hdvd : p ∣ p ^ (b + 2) := ⟨p ^ (b + 1), by ring⟩
      have hgt : p < p ^ (b + 2) := by
        have hpb : 1 ≤ p ^ b := Nat.one_le_pow b p (by omega)
        have h2le : 2 ≤ p * p ^ b := by nlinarith
        have hmul : p * 2 ≤ p * (p * p ^ b) := Nat.mul_le_mul_left p h2le
        have heq : p ^ (b + 2) = p * (p * p ^ b) := by ring
        omega
      rcases hprime.eq_one_or_self_of_dvd p hdvd with hp1 | hpself <;> omega
  · intro a b ha5 hb5 _ hge55 hrec
    rcases hmain (a * b) hrec with h1 | hprime
    · omega
    · have hdvd : a ∣ a * b := ⟨b, rfl⟩
      have hlt : a < a * b := by nlinarith
      rcases hprime.eq_one_or_self_of_dvd a hdvd with ha1 | haself <;> omega

end OMA.R_oeis_a211200_R1
