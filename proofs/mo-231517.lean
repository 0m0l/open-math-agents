import OMAStatements.S_mo_231517
import Mathlib

namespace OMA.Aux231517

open MeasureTheory Filter Real Finset
open scoped Nat

lemma bp_lt (ε : ℕ → Bool) (n : ℕ) : OMA.S_mo_231517.bitPrefix ε n < 2 ^ n := by
  induction n with
  | zero => simp [OMA.S_mo_231517.bitPrefix]
  | succ n ih =>
    unfold OMA.S_mo_231517.bitPrefix at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

lemma bp_split (ε : ℕ → Bool) (a i : ℕ) (h : a ≤ i) :
    ∃ q : ℕ, OMA.S_mo_231517.bitPrefix ε i = OMA.S_mo_231517.bitPrefix ε a + 2 ^ a * q := by
  induction i, h using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ i hai ih =>
    obtain ⟨q, hq⟩ := ih
    unfold OMA.S_mo_231517.bitPrefix at hq ⊢
    rw [Finset.sum_range_succ, hq]
    split_ifs
    · refine ⟨q + 2 ^ (i - a), ?_⟩
      rw [mul_add, ← pow_add, Nat.add_sub_cancel' hai]; ring
    · exact ⟨q, by simp⟩

noncomputable def lα : ℝ := liouvilleNumber 2

lemma key_cos (ε : ℕ → Bool) (n i : ℕ) (hi1 : n ! ≤ i) (hi2 : i + 5 ≤ (n+1)!) :
    1/2 ≤ Real.cos (2 * π * ((OMA.S_mo_231517.bitPrefix ε i : ℝ) * lα)
      - 2 * π * ((OMA.S_mo_231517.bitPrefix ε (n !) : ℝ) * lα)) := by
  obtain ⟨q, hq⟩ := bp_split ε (n !) i hi1
  obtain ⟨p, hp⟩ := LiouvilleNumber.partialSum_eq_rat (m := 2) (by norm_num) n
  have hsplit := LiouvilleNumber.partialSum_add_remainder (m := 2) (by norm_num) n
  have hR0 := LiouvilleNumber.remainder_pos (m := 2) (by norm_num) n
  have hR1 := LiouvilleNumber.remainder_lt' n (m := 2) (by norm_num)
  have hlt := bp_lt ε i
  have hp' : LiouvilleNumber.partialSum 2 n = (p:ℝ) / (2:ℝ) ^ (n !) := by
    simpa using hp
  set R := LiouvilleNumber.remainder 2 n with hR
  have e1 : 2 * π * ((OMA.S_mo_231517.bitPrefix ε i : ℝ) * lα)
      - 2 * π * ((OMA.S_mo_231517.bitPrefix ε (n !) : ℝ) * lα)
      = 2 * π * ((2:ℝ) ^ (n !) * q * R) + ((q * p : ℕ) : ℝ) * (2 * π) := by
    rw [hq, lα, ← hsplit, hp']
    push_cast
    field_simp
    ring
  rw [e1, Real.cos_add_nat_mul_two_pi]
  have ht0 : 0 ≤ (2:ℝ) ^ (n !) * q * R := by positivity
  have ht1 : (2:ℝ) ^ (n !) * q * R ≤ 1/16 := by
    have h1 : ((2:ℝ) ^ (n !) * q) ≤ 2 ^ i := by
      have : 2 ^ (n !) * q < 2 ^ i := by omega
      exact_mod_cast this.le
    have h2 : R ≤ 2 / 2 ^ ((n+1)!) := by
      have := hR1.le
      norm_num at this
      rwa [div_eq_mul_inv]
    have h3 : (2:ℝ)^i * 32 ≤ 2 ^ ((n+1)!) := by
      calc (2:ℝ)^i * 32 = 2^(i+5) := by ring
        _ ≤ 2^((n+1)!) := pow_le_pow_right₀ (by norm_num) hi2
    have h4 : (0:ℝ) < 2 ^ ((n+1)!) := by positivity
    calc (2:ℝ) ^ (n !) * q * R ≤ 2^i * (2 / 2^((n+1)!)) := by gcongr
      _ ≤ 1/16 := by
        rw [mul_div_assoc', div_le_iff₀ h4]; linarith
  have hc := Real.one_sub_sq_div_two_le_cos (x := 2 * π * ((2:ℝ) ^ (n !) * q * R))
  have hpi := Real.pi_lt_four
  have hy0 : 0 ≤ 2 * π * ((2:ℝ) ^ (n !) * q * R) := by positivity
  have hy1 : 2 * π * ((2:ℝ) ^ (n !) * q * R) ≤ 1/2 := by nlinarith [Real.pi_pos]
  nlinarith


noncomputable def Cs (ε : ℕ → Bool) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, Real.cos (2 * π * ((OMA.S_mo_231517.bitPrefix ε i : ℝ) * lα))

noncomputable def Sn (ε : ℕ → Bool) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, Real.sin (2 * π * ((OMA.S_mo_231517.bitPrefix ε i : ℝ) * lα))

lemma fact_bound (n N : ℕ) (hn : 6 ≤ n) (hN : N + 4 = (n+1)!) : 6 * n ! ≤ N := by
  have h1 : (n+1)! = (n+1) * n ! := Nat.factorial_succ n
  have h2 : n ≤ n ! := Nat.self_le_factorial n
  have h3 : 7 * n ! ≤ (n+1) * n ! := Nat.mul_le_mul_right _ (by omega)
  omega

lemma sum_bound (ε : ℕ → Bool) (n N : ℕ) (hn : 6 ≤ n) (hN : N + 4 = (n+1)!) :
    (N:ℝ) / 4 ≤ |Cs ε N| + |Sn ε N| := by
  set c := 2 * π * ((OMA.S_mo_231517.bitPrefix ε (n !) : ℝ) * lα) with hc
  have hfb := fact_bound n N hn hN
  have key : ∑ i ∈ range N,
      Real.cos (2 * π * ((OMA.S_mo_231517.bitPrefix ε i : ℝ) * lα) - c)
      = Real.cos c * Cs ε N + Real.sin c * Sn ε N := by
    rw [Cs, Sn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.cos_sub]; ring
  have hle : n ! ≤ N := by omega
  have lower : (N:ℝ) / 4 ≤ ∑ i ∈ range N,
      Real.cos (2 * π * ((OMA.S_mo_231517.bitPrefix ε i : ℝ) * lα) - c) := by
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    have h1 : ∑ i ∈ range (n !), (-1:ℝ) ≤ ∑ i ∈ range (n !),
        Real.cos (2 * π * ((OMA.S_mo_231517.bitPrefix ε i : ℝ) * lα) - c) :=
      Finset.sum_le_sum (fun i _ => Real.neg_one_le_cos _)
    have h2 : ∑ i ∈ Ico (n !) N, (1/2:ℝ) ≤ ∑ i ∈ Ico (n !) N,
        Real.cos (2 * π * ((OMA.S_mo_231517.bitPrefix ε i : ℝ) * lα) - c) :=
      Finset.sum_le_sum (fun i hi => key_cos ε n i (Finset.mem_Ico.1 hi).1
        (by have := (Finset.mem_Ico.1 hi).2; omega))
    simp only [Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul] at h1 h2
    have h3 : ((N - n ! : ℕ) : ℝ) = (N:ℝ) - (n ! : ℝ) := by push_cast [hle]; ring
    rw [h3] at h2
    have h4 : (6:ℝ) * (n ! : ℝ) ≤ N := by exact_mod_cast hfb
    linarith
  have upper : Real.cos c * Cs ε N + Real.sin c * Sn ε N ≤ |Cs ε N| + |Sn ε N| := by
    have a1 : Real.cos c * Cs ε N ≤ |Cs ε N| := by
      calc Real.cos c * Cs ε N ≤ |Real.cos c * Cs ε N| := le_abs_self _
        _ = |Real.cos c| * |Cs ε N| := abs_mul _ _
        _ ≤ |Cs ε N| := mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    have a2 : Real.sin c * Sn ε N ≤ |Sn ε N| := by
      calc Real.sin c * Sn ε N ≤ |Real.sin c * Sn ε N| := le_abs_self _
        _ = |Real.sin c| * |Sn ε N| := abs_mul _ _
        _ ≤ |Sn ε N| := mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    linarith
  linarith

lemma wa_eq (ε : ℕ → Bool) (x : ℝ) (N : ℕ) :
    (N:ℝ) * OMA.S_mo_231517.weightedAverage lα (fun y => Real.cos (2 * π * y)) ε x N
      = Real.cos (2 * π * x) * Cs ε N - Real.sin (2 * π * x) * Sn ε N := by
  have hs : ∑ i ∈ range N, Real.cos (2 * π * (x + (OMA.S_mo_231517.bitPrefix ε i : ℝ) * lα))
      = Real.cos (2 * π * x) * Cs ε N - Real.sin (2 * π * x) * Sn ε N := by
    rw [Cs, Sn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_add, Real.cos_add]
  unfold OMA.S_mo_231517.weightedAverage
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0; simp [Cs, Sn]
  · rw [← hs, mul_div_cancel₀]
    exact_mod_cast h0.ne'

lemma exists_good {P : ℝ → Prop} (h : ∀ᵐ x ∂(volume.restrict (Set.Ico (0:ℝ) 1)), P x)
    (lo hi : ℝ) (h0 : 0 ≤ lo) (hlh : lo < hi) (h1 : hi ≤ 1) :
    ∃ x, x ∈ Set.Ico lo hi ∧ P x := by
  have h' : ∀ᵐ x ∂(volume.restrict (Set.Ico lo hi)), P x :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ico_subset_Ico h0 h1) h
  have hm : ∀ᵐ x ∂(volume.restrict (Set.Ico lo hi)), x ∈ Set.Ico lo hi :=
    ae_restrict_mem measurableSet_Ico
  have : (ae (volume.restrict (Set.Ico lo hi))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ico]
    simp only [ENNReal.ofReal_eq_zero, not_le]
    linarith
  exact (hm.and h').exists

lemma final (ε : ℕ → Bool) (x1 x2 : ℝ) (hx1 : x1 ∈ Set.Ico (0:ℝ) (1/8))
    (hx2 : x2 ∈ Set.Ico (1/4:ℝ) (3/8))
    (h1 : Tendsto (OMA.S_mo_231517.weightedAverage lα (fun y => Real.cos (2 * π * y)) ε x1)
      atTop (nhds 0))
    (h2 : Tendsto (OMA.S_mo_231517.weightedAverage lα (fun y => Real.cos (2 * π * y)) ε x2)
      atTop (nhds 0)) : False := by
  set D := Real.sin (2 * π * x2 - 2 * π * x1) with hDdef
  obtain ⟨hx1a, hx1b⟩ := hx1
  obtain ⟨hx2a, hx2b⟩ := hx2
  have hD : 0 < D := Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])
  obtain ⟨M1, hM1⟩ := Metric.tendsto_atTop.1 h1 (D/32) (by positivity)
  obtain ⟨M2, hM2⟩ := Metric.tendsto_atTop.1 h2 (D/32) (by positivity)
  set n := max 6 (M1 + M2 + 4) with hn
  have hn6 : 6 ≤ n := le_max_left _ _
  have hn2 : M1 + M2 + 4 ≤ n := le_max_right _ _
  have hf := Nat.self_le_factorial (n+1)
  set N := (n+1)! - 4 with hNdef
  have hN4 : N + 4 = (n+1)! := by omega
  have hb := sum_bound ε n N hn6 hN4
  have hfb := fact_bound n N hn6 hN4
  have hNpos : (0:ℝ) < N := by
    have : 0 < N := by have := Nat.factorial_pos n; omega
    exact_mod_cast this
  have a1 := hM1 N (by omega)
  have a2 := hM2 N (by omega)
  rw [Real.dist_eq, sub_zero] at a1 a2
  have w1 := wa_eq ε x1 N
  have w2 := wa_eq ε x2 N
  set A1 := (N:ℝ) * OMA.S_mo_231517.weightedAverage lα (fun y => Real.cos (2 * π * y)) ε x1 N
  set A2 := (N:ℝ) * OMA.S_mo_231517.weightedAverage lα (fun y => Real.cos (2 * π * y)) ε x2 N
  have hA1 : |A1| ≤ N * (D/32) := by
    rw [abs_mul, abs_of_pos hNpos]; exact mul_le_mul_of_nonneg_left a1.le hNpos.le
  have hA2 : |A2| ≤ N * (D/32) := by
    rw [abs_mul, abs_of_pos hNpos]; exact mul_le_mul_of_nonneg_left a2.le hNpos.le
  have hDe : D = Real.sin (2 * π * x2) * Real.cos (2 * π * x1)
      - Real.cos (2 * π * x2) * Real.sin (2 * π * x1) := Real.sin_sub _ _
  have eu : D * Cs ε N = Real.sin (2 * π * x2) * A1 - Real.sin (2 * π * x1) * A2 := by
    rw [w1, w2, hDe]; ring
  have ev : D * Sn ε N = Real.cos (2 * π * x2) * A1 - Real.cos (2 * π * x1) * A2 := by
    rw [w1, w2, hDe]; ring
  have bnd : ∀ a b u v : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * u - b * v| ≤ |u| + |v| := by
    intro a b u v ha hb
    calc |a * u - b * v| ≤ |a * u| + |b * v| := abs_sub _ _
      _ = |a| * |u| + |b| * |v| := by rw [abs_mul, abs_mul]
      _ ≤ |u| + |v| := add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
          (mul_le_of_le_one_left (abs_nonneg _) hb)
  have bu := bnd _ _ A1 A2 (Real.abs_sin_le_one (2 * π * x2)) (Real.abs_sin_le_one (2 * π * x1))
  have bv := bnd _ _ A1 A2 (Real.abs_cos_le_one (2 * π * x2)) (Real.abs_cos_le_one (2 * π * x1))
  rw [← eu] at bu
  rw [← ev] at bv
  rw [abs_mul, abs_of_pos hD] at bu bv
  have cu : |Cs ε N| ≤ N / 16 := by
    by_contra hcon
    have hcon' := not_le.1 hcon
    nlinarith
  have cv : |Sn ε N| ≤ N / 16 := by
    by_contra hcon
    have hcon' := not_le.1 hcon
    nlinarith
  linarith

end OMA.Aux231517

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231517.main) := by
  intro h
  have hirr : Irrational OMA.Aux231517.lα := by
    have := (liouville_liouvilleNumber (m := 2) (by norm_num)).irrational
    simpa [OMA.Aux231517.lα] using this
  have hper : OMA.S_mo_231517.OnePeriodic (fun y => Real.cos (2 * Real.pi * y)) := by
    intro x
    simp only
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hint : MeasureTheory.IntegrableOn (fun y => Real.cos (2 * Real.pi * y))
      (Set.Ico (0:ℝ) 1) := by
    have hc : Continuous (fun y : ℝ => Real.cos (2 * Real.pi * y)) := by fun_prop
    exact (hc.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have H := h OMA.Aux231517.lα hirr _ hper hint
  have hI : ∫ y in Set.Ico (0:ℝ) 1, Real.cos (2 * Real.pi * y) = 0 := by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) Real.two_pi_pos.ne']
    simp [integral_cos]
  rw [hI] at H
  have : MeasureTheory.IsProbabilityMeasure OMA.S_mo_231517.coinLaw := by
    unfold OMA.S_mo_231517.coinLaw; infer_instance
  obtain ⟨ε, hε⟩ := H.exists
  obtain ⟨x1, hx1, g1⟩ := OMA.Aux231517.exists_good hε 0 (1/8) le_rfl (by norm_num) (by norm_num)
  obtain ⟨x2, hx2, g2⟩ := OMA.Aux231517.exists_good hε (1/4) (3/8) (by norm_num) (by norm_num)
    (by norm_num)
  exact OMA.Aux231517.final ε x1 x2 hx1 hx2 g1 g2
