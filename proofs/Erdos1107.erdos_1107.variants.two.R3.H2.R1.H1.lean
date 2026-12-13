import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R3_H2_R1

-- Credit: @SOL644
/-!
The pole at 1 gives a short substitute for the prime number theorem in progressions.
In 4 F(1+2t) - F(1+t), terms with p^t ≥ 4 are nonpositive. The remaining primes
each contribute o(1) as p grows, while the whole difference grows like 1/(4t).
-/

namespace SevenModEight

open Filter Finset ArithmeticFunction.vonMangoldt
open scoped Topology

noncomputable def weight (t : ℝ) (n : ℕ) : ℝ :=
  residueClass (7 : ZMod 8) n / (n : ℝ) ^ (1 + t)

lemma summable_weight {t : ℝ} (ht : 0 < t) : Summable (weight t) :=
  LSeries.summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one (7 : ZMod 8)).trans_lt <|
      by exact_mod_cast (show (1 : ℝ) < 1 + t by linarith)

-- The real-axis calculation follows Mathlib's LSeries_residueClass_lower_bound.
open Complex LSeries in
lemma pole : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    |(∑' n, weight t n) - 1 / (4 * t)| ≤ C := by
  let a : ZMod 8 := 7
  have ha : IsUnit a := by decide
  have hc : ContinuousOn (fun x : ℝ ↦ (LFunctionResidueClassAux a x).re) (Set.Icc 1 2) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun _ _ ↦ trivial) |>.comp continuous_ofReal.continuousOn fun x hx ↦ by
        simpa only [Set.mem_ofPred_eq, ofReal_re] using hx.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C, fun t ht ht' => ?_⟩
  have hx : (1 : ℝ) < 1 + t := by linarith
  have he : (∑' n, weight t n) =
      (LFunctionResidueClassAux a (1 + t : ℝ)).re + (Nat.totient 8 : ℝ)⁻¹ / (1 + t - 1) := by
    refine ofReal_injective ?_
    unfold weight
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_inv, ofReal_sub, ofReal_one, ofReal_add]
    simp_rw [← ofReal_one, ← ofReal_add, ← LFunctionResidueClassAux_real ha hx,
      eqOn_LFunctionResidueClassAux ha (show 1 < ((1 + t : ℝ) : ℂ).re by simpa using hx)]
    simp only [ofReal_add, ofReal_one, sub_add_cancel, LSeries, term]
    refine tsum_congr fun n ↦ ?_
    split_ifs with hn
    · simp [hn]
    · rfl
  rw [he, show Nat.totient 8 = 4 by decide, add_sub_cancel_left,
    show ((4 : ℕ) : ℝ)⁻¹ / t = 1 / (4 * t) by push_cast; ring, add_sub_cancel_right]
  simpa [Real.norm_eq_abs] using hC (1+t) ⟨hx.le, by linarith⟩

-- The total weight of any m primes is bounded by B + εm, uniformly in the set.
lemma small_weights (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ S : Finset ℕ, (∑ p ∈ S, Real.log p / (p : ℝ)) ≤ B + S.card * ε := by
  have ht : Tendsto (fun p : ℕ => Real.log p / (p : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨∑ p ∈ range M, Real.log p / (p : ℝ), fun S => ?_⟩
  rw [← sum_filter_add_sum_filter_not S (fun p => p < M)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
    intro i _ _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hi)) (by positivity)
  · refine (sum_le_card_nsmul _ _ ε (fun p hp => (hM p (by simpa using
      (mem_filter.mp hp).2)).le)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) hε.le

lemma tail_factor (p m d : ℕ) (hm : 0 < m) (h : 2^m < p^d) :
    4 ≤ (p : ℝ) ^ (2 * (d : ℝ) / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h' : (2 : ℝ)^m ≤ (p : ℝ)^d := by exact_mod_cast h.le
  have aux := Real.rpow_le_rpow (by positivity) h' (show (0 : ℝ) ≤ 2 / m by positivity)
  rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast_mul (by positivity),
    show (m : ℝ) * (2 / m) = 2 by field_simp,
    show (d : ℝ) * (2 / m) = 2 * d / m by ring] at aux
  norm_num at aux
  exact aux

abbrev good (p : ℕ) : Prop := p.Prime ∧ p % 8 = 7

noncomputable def other (p : ℕ) : ℝ :=
  (if p.Prime then 0 else residueClass (7 : ZMod 8) p) / (p : ℝ)

-- Only the primes in S can escape the factor of four. Prime powers cost a fixed sum.
lemma compare (S : Finset ℕ) {t : ℝ} (ht : 0 < t)
    (hlarge : ∀ p, good p → p ∉ S → 4 ≤ (p : ℝ) ^ t) :
    (∑' p, weight (2*t) p) ≤ (∑' p, weight t p) / 4 + (∑' p, other p) +
      ∑ p ∈ S, Real.log p / (p : ℝ) := by
  let head := (↑S : Set ℕ).indicator (fun p => Real.log p / (p : ℝ))
  have hz : ∀ p ∉ S, head p = 0 := fun p hp => Set.indicator_of_notMem hp _
  have hs : Summable head := summable_of_ne_finset_zero hz
  have he : (∑' p, head p) = ∑ p ∈ S, Real.log p / (p : ℝ) := by
    rw [tsum_eq_sum hz]
    exact sum_congr rfl fun p hp => Set.indicator_of_mem hp _
  have ho : Summable other := summable_residueClass_non_primes_div (7 : ZMod 8)
  have hw := (summable_weight ht).div_const 4
  rw [← he, ← tsum_div_const, ← hw.tsum_add ho, ← (hw.add ho).tsum_add hs]
  refine (summable_weight (by positivity : 0 < 2*t)).tsum_le_tsum ?_ ((hw.add ho).add hs)
  intro p
  have hr := residueClass_nonneg (7 : ZMod 8) p
  have hw0 : 0 ≤ weight t p / 4 := by unfold weight; positivity
  have hhead : 0 ≤ head p := by
    by_cases hp : p ∈ S
    · simp only [head, Set.indicator_of_mem (show p ∈ (S : Set ℕ) from hp)]
      rcases Nat.eq_zero_or_pos p with rfl | h
      · simp
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast h)) (by positivity)
    · exact le_of_eq (hz p hp).symm
  have hbase : weight (2*t) p ≤ residueClass (7 : ZMod 8) p / (p : ℝ) := by
    rcases Nat.eq_zero_or_pos p with rfl | h
    · simp [weight]
    apply div_le_div_of_nonneg_left hr (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ p by exact_mod_cast h)
      (show (1 : ℝ) ≤ 1 + 2*t by linarith)
  by_cases hp : p.Prime
  · simp only [other, if_pos hp, zero_div, add_zero]
    have hrp : residueClass (7 : ZMod 8) p = if p % 8 = 7 then Real.log p else 0 := by
      have h7 : ((p : ZMod 8) = 7) ↔ p % 8 = 7 := by
        rw [show (7 : ZMod 8) = ((7 : ℕ) : ZMod 8) by norm_cast, ZMod.natCast_eq_natCast_iff']
      simp only [residueClass, Set.indicator_apply, Set.mem_ofPred_eq, h7,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    by_cases h7 : p % 8 = 7
    · by_cases hmem : p ∈ S
      · rw [hrp, if_pos h7] at hbase
        exact hbase.trans ((le_add_of_nonneg_left hw0).trans_eq (by simp [head, hmem]))
      · refine le_add_of_le_of_nonneg ?_ hhead
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
        unfold weight
        rw [show 1 + 2*t = 1+t+t by ring, Real.rpow_add hp0, div_div]
        exact div_le_div_of_nonneg_left hr (by positivity)
          (mul_le_mul_of_nonneg_left (hlarge p ⟨hp,h7⟩ hmem) (by positivity))
    · rw [hrp, if_neg h7, zero_div] at hbase
      exact hbase.trans (add_nonneg hw0 hhead)
  · simp only [other, if_neg hp]
    exact le_add_of_le_of_nonneg (hbase.trans (le_add_of_nonneg_left hw0)) hhead

lemma growth (d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ k ≤ Nat.log 2 n, (Nat.nth good k)^d ≤ n := by
  by_cases hd : d = 0
  · filter_upwards [eventually_ge_atTop 1] with n hn k _
    simpa [hd] using hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  let ε : ℝ := 1 / (64 * d)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨B, hB⟩ := small_weights ε hε
  obtain ⟨C, hC⟩ := pole
  obtain ⟨M, hM⟩ := exists_nat_gt (max (4 * (d : ℝ)) ((B + (∑' p, other p) + 5*C/4) / ε))
  filter_upwards [eventually_ge_atTop (2^M)] with n hn k hk
  let m := Nat.log 2 n
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hm : M ≤ m := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0.ne').mpr hn
  have ⟨hm1, hm2⟩ := max_lt_iff.mp (hM.trans_le (Nat.cast_le.mpr hm))
  have hm0 : (0 : ℝ) < m := by linarith
  let t : ℝ := 2 * d / (m : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : 2 * t ≤ 1 := by
    unfold t
    rw [← mul_div_assoc, div_le_iff₀ hm0]
    linarith
  by_contra! hbad
  let S := (range (Nat.nth good k)).filter good
  have hcard : S.card ≤ m := by
    unfold S
    rw [← Nat.count_eq_card_filter_range]
    exact (Nat.le_nth_of_count_le le_rfl).trans hk
  have hlarge : ∀ p, good p → p ∉ S → 4 ≤ (p : ℝ) ^ t := by
    intro p hp hmem
    have hle : Nat.nth good k ≤ p := le_of_not_gt fun hlt =>
      hmem (mem_filter.mpr ⟨mem_range.mpr hlt, hp⟩)
    exact tail_factor p m d (by exact_mod_cast hm0)
      ((Nat.pow_log_le_self 2 hn0.ne').trans_lt (hbad.trans_le (Nat.pow_le_pow_left hle d)))
  have hcmp := compare S ht hlarge
  have hu := (abs_le.mp (hC t ht (by linarith))).2
  have hl := (abs_le.mp (hC (2*t) (by positivity) ht2)).1
  have hsmall := (hB S).trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (show (S.card : ℝ) ≤ m by exact_mod_cast hcard) hε.le) B)
  -- Subtracting a quarter of the first pole from the second leaves 2mε.
  have hscale : 1 / (4*t) = 8 * ((m : ℝ) * ε) := by
    unfold t ε
    field_simp
    ring
  have hscale' : 1 / (4*(2*t)) = 4 * ((m : ℝ) * ε) := by
    rw [show 4*(2*t) = 4*t*2 by ring, ← div_div, hscale]
    ring
  rw [hscale] at hu
  rw [hscale'] at hl
  linarith only [hu, hl, hcmp, hsmall, (div_lt_iff₀ hε).mp hm2]

end SevenModEight

theorem OMA.solution : OMA.R_Erdos1107_erdos_1107_variants_two_R3_H2_R1.H1 := by
  exact SevenModEight.growth
