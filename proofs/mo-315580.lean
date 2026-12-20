import OMAStatements.S_mo_315580

namespace OMA.P_mo_315580

open OMA.S_mo_315580
open MeasureTheory Filter Topology

-- ============================================================================
-- Part 4: Low-dimensional calibrations (n = 1, 2)
-- ============================================================================

private lemma unitBallVol_pos (n : ℕ) : 0 < unitBallVol n := by
  unfold unitBallVol
  apply div_pos
  · exact pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n
  · exact Real.Gamma_pos_of_pos (by positivity)

private lemma torusWodzickiResidue_pos (n : ℕ) (hn : 1 ≤ n) : 0 < torusWodzickiResidue n := by
  unfold torusWodzickiResidue unitSphereArea
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact mul_pos (pow_pos (by positivity) n) (mul_pos hn' (unitBallVol_pos n))

private lemma part4 :
    torusWodzickiResidue 1 = 4 * Real.pi ∧
    1 / ((1 : ℝ) * (2 * Real.pi) ^ 1) * torusWodzickiResidue 1 = 2 ∧
    1 / (2 * Real.pi) ^ 1 * torusWodzickiResidue 1 = 2 ∧
    torusWodzickiResidue 2 = 8 * Real.pi ^ 3 ∧
    1 / ((2 : ℝ) * (2 * Real.pi) ^ 2) * torusWodzickiResidue 2 = Real.pi ∧
    1 / (2 * Real.pi) ^ 2 * torusWodzickiResidue 2 = 2 * Real.pi := by
  have hG32 : Real.Gamma ((1 : ℝ) / 2 + 1) = Real.sqrt Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
    ring
  have hB1 : unitBallVol 1 = 2 := by
    unfold unitBallVol
    simp only [Nat.cast_one, pow_one, hG32]
    have hsq : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp [hsq]
  have hB2 : unitBallVol 2 = Real.pi := by
    unfold unitBallVol
    have hG2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
      rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    simp only [Nat.cast_ofNat, hG2, div_one, Real.sq_sqrt (le_of_lt Real.pi_pos)]
  have hW1 : torusWodzickiResidue 1 = 4 * Real.pi := by
    unfold torusWodzickiResidue unitSphereArea
    rw [hB1]; norm_num; ring
  have hW2 : torusWodzickiResidue 2 = 8 * Real.pi ^ 3 := by
    unfold torusWodzickiResidue unitSphereArea
    rw [hB2]; norm_num; ring
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  refine ⟨hW1, ?_, ?_, hW2, ?_, ?_⟩
  · rw [hW1]; field_simp [hpi]; ring
  · rw [hW1]; field_simp [hpi]; ring
  · rw [hW2]; field_simp [hpi]; ring
  · rw [hW2]; field_simp [hpi]; ring

-- ============================================================================
-- Part 2: Connes Tauberian / Dixmier-trace identity
-- ============================================================================

private lemma harmonic_bounds_strong (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ∧
    (1 ≤ N → ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ≤ Real.log (N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    constructor
    · have hstep : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
        rw [← Real.log_div (by positivity) (ne_of_gt hk1_pos)]
        have h1 : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) = 1 + 1 / ((k : ℝ) + 1) := by
          push_cast; field_simp [ne_of_gt hk1_pos]
        rw [h1]
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((k : ℝ) + 1))
        linarith
      linarith [ih.1]
    · intro _
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := by omega
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hstep : 1 / ((k : ℝ) + 1) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          rw [← Real.log_div (by positivity) (ne_of_gt hk_pos)]
          have h1 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = ((k : ℝ) / ((k : ℝ) + 1))⁻¹ := by
            push_cast; field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
          rw [h1, Real.log_inv]
          have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) / ((k : ℝ) + 1))
          have h3 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
            field_simp [ne_of_gt hk1_pos]; ring
          linarith
        linarith [ih.2 hk1]

private lemma tendsto_harmonic_div_log :
    Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1)) / Real.log (N : ℝ))
      atTop (nhds 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (1 : ℝ))
    (h := fun N : ℕ => 1 + 1 / Real.log (N : ℝ))
  · exact tendsto_const_nhds
  · have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun N : ℕ => 1 / Real.log (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog
    simpa using tendsto_const_nhds.add hinv
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [le_div_iff₀ hlog_pos, one_mul]
    exact le_trans (Real.log_le_log (by positivity) (by linarith)) (harmonic_bounds_strong N).1
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [div_le_iff₀ hlog_pos]
    have h1 : (1 + 1 / Real.log (N : ℝ)) * Real.log (N : ℝ) = Real.log (N : ℝ) + 1 := by
      field_simp [ne_of_gt hlog_pos]
    rw [h1]
    exact (harmonic_bounds_strong N).2 (by omega)

private lemma tendsto_dixmierAvg {μ : ℕ → ℝ} {L : ℝ} (hμ : ∀ j, 0 < μ j)
    (hL : Tendsto (fun j : ℕ => ((j : ℝ) + 1) * μ j) atTop (nhds L)) :
    Tendsto (dixmierAvg μ) atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ j : ℕ in atTop, |((j : ℝ) + 1) * μ j - L| < ε / 2 := by
    rw [Metric.tendsto_atTop] at hL
    rcases hL (ε / 2) (by linarith) with ⟨J, hJ⟩
    exact eventually_atTop.mpr ⟨J, fun j hj => by simpa [Real.dist_eq] using hJ j hj⟩
  rcases eventually_atTop.mp hev with ⟨J, hJ⟩
  have hH := tendsto_harmonic_div_log
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Finite prefix / log N → 0
  let C : ℝ := ∑ j ∈ Finset.range J, μ j
  let CH : ℝ := ∑ j ∈ Finset.range J, (1 : ℝ) / ((j : ℝ) + 1)
  have hpref : Tendsto (fun N : ℕ => (C + (|L| + ε / 2) * CH) / Real.log (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hH_ev : ∀ᶠ N : ℕ in atTop,
      |(∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1)) / Real.log (N : ℝ) - 1| * (|L| + ε / 2) < ε / 4 := by
    have h1 : Tendsto (fun N : ℕ =>
        |(∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1)) / Real.log (N : ℝ) - 1| * (|L| + ε / 2))
        atTop (nhds (|1 - 1| * (|L| + ε / 2))) :=
      ((hH.sub tendsto_const_nhds).abs).mul tendsto_const_nhds
    simp only [sub_self, abs_zero, zero_mul] at h1
    exact h1.eventually (gt_mem_nhds (by linarith))
  have hpref_ev : ∀ᶠ N : ℕ in atTop,
      (C + (|L| + ε / 2) * CH) / Real.log (N : ℝ) < ε / 4 :=
    hpref.eventually (gt_mem_nhds (by linarith))
  rcases eventually_atTop.mp (hH_ev.and (hpref_ev.and (eventually_ge_atTop (max J 2)))) with ⟨N0, hN0⟩
  refine ⟨N0, fun N hN => ?_⟩
  rcases hN0 N hN with ⟨hH1, hP1, hNJ2⟩
  have hNJ : J ≤ N := le_trans (le_max_left J 2) hNJ2
  have hN2 : 2 ≤ N := le_trans (le_max_right J 2) hNJ2
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [Real.dist_eq]
  unfold dixmierAvg
  -- Split ∑_{j < N} = ∑_{j < J} + ∑_{J ≤ j < N}
  have hsplit_μ : ∑ j ∈ Finset.range N, μ j = C + ∑ j ∈ Finset.Ico J N, μ j := by
    rw [← Finset.sum_range_add_sum_Ico _ hNJ]
  have hsplit_H : ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) =
      CH + ∑ j ∈ Finset.Ico J N, (1 : ℝ) / ((j : ℝ) + 1) := by
    rw [← Finset.sum_range_add_sum_Ico _ hNJ]
  have htail_hi : ∑ j ∈ Finset.Ico J N, μ j ≤
      (L + ε / 2) * ∑ j ∈ Finset.Ico J N, (1 : ℝ) / ((j : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjJ : J ≤ j := (Finset.mem_Ico.mp hj).1
    have h1 := (abs_lt.mp (hJ j hjJ)).2
    have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [mul_one_div, le_div_iff₀ hpos, mul_comm]
    linarith
  have htail_lo : (L - ε / 2) * ∑ j ∈ Finset.Ico J N, (1 : ℝ) / ((j : ℝ) + 1) ≤
      ∑ j ∈ Finset.Ico J N, μ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjJ : J ≤ j := (Finset.mem_Ico.mp hj).1
    have h1 := (abs_lt.mp (hJ j hjJ)).1
    have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [mul_one_div, div_le_iff₀ hpos, mul_comm]
    linarith
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg (fun j _ => le_of_lt (hμ j))
  have hCH_nonneg : 0 ≤ CH := Finset.sum_nonneg (fun j _ => by positivity)
  let HN : ℝ := (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1)) / Real.log (N : ℝ)
  have hHN_tail : (∑ j ∈ Finset.Ico J N, (1 : ℝ) / ((j : ℝ) + 1)) / Real.log (N : ℝ) =
      HN - CH / Real.log (N : ℝ) := by
    dsimp only [HN]; rw [hsplit_H, add_div]; ring
  have habs_H : |HN - 1| * (|L| + ε / 2) < ε / 4 := hH1
  have hL_le : |L| ≤ |L| + ε / 2 := by linarith
  have h1 : |(L + ε / 2) * (HN - 1)| ≤ |HN - 1| * (|L| + ε / 2) := by
    rw [abs_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact le_trans (abs_add_le L (ε / 2)) (by rw [abs_of_pos (by linarith : 0 < ε / 2)])
  have h2 : |(L - ε / 2) * (HN - 1)| ≤ |HN - 1| * (|L| + ε / 2) := by
    rw [abs_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact le_trans (abs_sub L (ε / 2)) (by rw [abs_of_pos (by linarith : 0 < ε / 2)])
  have hhi : (∑ j ∈ Finset.range N, μ j) / Real.log (N : ℝ) - L < ε := by
    calc (∑ j ∈ Finset.range N, μ j) / Real.log (N : ℝ) - L
        = C / Real.log (N : ℝ) + (∑ j ∈ Finset.Ico J N, μ j) / Real.log (N : ℝ) - L := by
          rw [hsplit_μ, add_div]
      _ ≤ C / Real.log (N : ℝ) + (L + ε / 2) * (HN - CH / Real.log (N : ℝ)) - L := by
          rw [← hHN_tail, ← mul_div_assoc]
          linarith [div_le_div_of_nonneg_right htail_hi (le_of_lt hlog_pos)]
      _ = (C - (L + ε / 2) * CH) / Real.log (N : ℝ) + (L + ε / 2) * (HN - 1) + ε / 2 := by
          field_simp [ne_of_gt hlog_pos]; ring
      _ ≤ (C + (|L| + ε / 2) * CH) / Real.log (N : ℝ) + |(L + ε / 2) * (HN - 1)| + ε / 2 := by
          have hsub : C - (L + ε / 2) * CH ≤ C + (|L| + ε / 2) * CH := by
            have : -(L + ε / 2) ≤ |L| + ε / 2 := by
              have := neg_le_abs L; linarith
            nlinarith
          have := div_le_div_of_nonneg_right hsub (le_of_lt hlog_pos)
          linarith [le_abs_self ((L + ε / 2) * (HN - 1))]
      _ < ε / 4 + ε / 4 + ε / 2 := by linarith
      _ = ε := by ring
  have hlo : -ε < (∑ j ∈ Finset.range N, μ j) / Real.log (N : ℝ) - L := by
    have hstep : (L - ε / 2) * (HN - CH / Real.log (N : ℝ)) - L ≤
        (∑ j ∈ Finset.range N, μ j) / Real.log (N : ℝ) - L := by
      rw [hsplit_μ, add_div, ← hHN_tail, ← mul_div_assoc]
      have hC0 : 0 ≤ C / Real.log (N : ℝ) := div_nonneg hC_nonneg (le_of_lt hlog_pos)
      linarith [div_le_div_of_nonneg_right htail_lo (le_of_lt hlog_pos)]
    have halg : (L - ε / 2) * (HN - CH / Real.log (N : ℝ)) - L =
        -((L - ε / 2) * CH) / Real.log (N : ℝ) + (L - ε / 2) * (HN - 1) - ε / 2 := by
      field_simp [ne_of_gt hlog_pos]; ring
    have hch_bound : -((C + (|L| + ε / 2) * CH) / Real.log (N : ℝ)) ≤
        -((L - ε / 2) * CH) / Real.log (N : ℝ) := by
      rw [neg_div, neg_le_neg_iff]
      apply div_le_div_of_nonneg_right _ (le_of_lt hlog_pos)
      have : L - ε / 2 ≤ |L| + ε / 2 := by linarith [le_abs_self L]
      nlinarith
    have h2' : -((|L| + ε / 2) * |HN - 1|) ≤ (L - ε / 2) * (HN - 1) := by
      have := neg_abs_le ((L - ε / 2) * (HN - 1))
      linarith
    linarith
  exact abs_lt.mpr ⟨hlo, hhi⟩

-- Helper: (s - 1) * ∑' j, (j + 1)^(-s) → 1 as s → 1⁺
private lemma summable_nat_add_one_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-s)) := by
  have hs0 : 0 < s - 1 := by linarith
  have hstep : ∀ a : ℝ, 0 < a →
      (a + 1) ^ (-s) ≤ (a ^ (1 - s) - (a + 1) ^ (1 - s)) / (s - 1) := by
    intro a ha
    let f : ℝ → ℝ := fun x => -(x ^ (1 - s) / (s - 1))
    have hderiv : ∀ x ∈ Set.Icc a (a + 1), HasDerivAt f (x ^ (-s)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ (1 - s)) ((1 - s) * x ^ (1 - s - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hxpos))
      have h2 := (h1.div_const (s - 1)).neg
      have hderiv_eq : -((1 - s) * x ^ (1 - s - 1) / (s - 1)) = x ^ (-s) := by
        have hsub : 1 - s - 1 = -s := by ring
        rw [hsub]; field_simp [ne_of_gt hs0]; ring
      rwa [hderiv_eq] at h2
    have hcont : ContinuousOn f (Set.Icc a (a + 1)) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope f (fun x => x ^ (-s)) (by linarith : a < a + 1) hcont
      (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx)) with ⟨c, hc, hceq⟩
    have hf_diff : f (a + 1) - f a = (a ^ (1 - s) - (a + 1) ^ (1 - s)) / (s - 1) := by
      dsimp only [f]; ring
    have hval : c ^ (-s) = (a ^ (1 - s) - (a + 1) ^ (1 - s)) / (s - 1) := by
      rw [hceq, hf_diff]; ring
    rw [← hval]
    exact Real.rpow_le_rpow_of_nonpos (lt_trans ha hc.1) (le_of_lt hc.2) (by linarith)
  apply summable_of_sum_range_le (c := 1 + 1 / (s - 1))
  · intro j; positivity
  · intro N
    cases N with
    | zero => simp; positivity
    | succ M =>
      have hbound : ∀ k : ℕ, 1 ≤ k →
          ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ (-s) ≤ 1 + (1 - (k : ℝ) ^ (1 - s)) / (s - 1) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_range_succ]
          have hst := hstep (m : ℝ) (Nat.cast_pos.mpr (by omega))
          have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith [show (1 - ((m : ℝ) + 1) ^ (1 - s)) / (s - 1) =
            (1 - (m : ℝ) ^ (1 - s)) / (s - 1) + ((m : ℝ) ^ (1 - s) - ((m : ℝ) + 1) ^ (1 - s)) / (s - 1) by ring]
      have h1 := hbound (M + 1) (by omega)
      have h2 : 0 ≤ (((M + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by positivity
      linarith [show (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) =
        1 / (s - 1) - (((M + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) by ring]

private lemma rpow_tail_bounds {s : ℝ} (hs : 1 < s) (J : ℕ) :
    ((J : ℝ) + 1) ^ (1 - s) / (s - 1) ≤ ∑' j : ℕ, ((j + J : ℕ) + 1 : ℝ) ^ (-s) ∧
    ∑' j : ℕ, ((j + J : ℕ) + 1 : ℝ) ^ (-s) ≤
      ((J : ℝ) + 1) ^ (-s) + ((J : ℝ) + 1) ^ (1 - s) / (s - 1) := by
  have hs0 : 0 < s - 1 := by linarith
  have hsum : Summable (fun j : ℕ => ((j + J : ℕ) + 1 : ℝ) ^ (-s)) := by
    have h := (summable_nat_add_iff J).mpr (summable_nat_add_one_rpow hs)
    refine h.congr (fun j => ?_)
    push_cast; ring_nf
  -- Telescoping bounds on each term: for k ≥ 1,
  -- (k + 1)^(1 - s) - k^(1 - s) = -(s - 1) * ∫_k^(k+1) x^(-s) dx
  -- Actually by MVT on f(x) = x^(1 - s) / (1 - s), f'(x) = x^(-s) is decreasing!
  -- So for a > 0: (a + 1)^(-s) ≤ (a^(1-s) - (a+1)^(1-s)) / (s - 1) ≤ a^(-s).
  have hstep : ∀ a : ℝ, 0 < a →
      (a + 1) ^ (-s) ≤ (a ^ (1 - s) - (a + 1) ^ (1 - s)) / (s - 1) ∧
      (a ^ (1 - s) - (a + 1) ^ (1 - s)) / (s - 1) ≤ a ^ (-s) := by
    intro a ha
    have ha1 : 0 < a + 1 := by linarith
    let f : ℝ → ℝ := fun x => -(x ^ (1 - s) / (s - 1))
    have hderiv : ∀ x ∈ Set.Icc a (a + 1), HasDerivAt f (x ^ (-s)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ (1 - s)) ((1 - s) * x ^ (1 - s - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hxpos))
      have h2 := (h1.div_const (s - 1)).neg
      have hderiv_eq : -((1 - s) * x ^ (1 - s - 1) / (s - 1)) = x ^ (-s) := by
        have hsub : 1 - s - 1 = -s := by ring
        rw [hsub]
        field_simp [ne_of_gt hs0]
        ring
      rw [hderiv_eq] at h2
      exact h2
    have hcont : ContinuousOn f (Set.Icc a (a + 1)) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Set.Ioo a (a + 1)) :=
      fun x hx => (hderiv x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    rcases exists_hasDerivAt_eq_slope f (fun x => x ^ (-s)) (by linarith : a < a + 1) hcont
      (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx)) with ⟨c, hc, hceq⟩
    have hf_diff : f (a + 1) - f a = (a ^ (1 - s) - (a + 1) ^ (1 - s)) / (s - 1) := by
      dsimp only [f]; ring
    have hval : c ^ (-s) = (a ^ (1 - s) - (a + 1) ^ (1 - s)) / (s - 1) := by
      rw [hceq, hf_diff]; ring
    rw [← hval]
    have hcpos : 0 < c := lt_trans ha hc.1
    constructor
    · exact Real.rpow_le_rpow_of_nonpos hcpos (le_of_lt hc.2) (by linarith)
    · exact Real.rpow_le_rpow_of_nonpos ha (le_of_lt hc.1) (by linarith)
  -- Partial sum bounds (lower for all N, upper for all N ≥ 1)
  have hpart_lo : ∀ N : ℕ,
      (((J : ℝ) + 1) ^ (1 - s) - ((N + J : ℕ) + 1 : ℝ) ^ (1 - s)) / (s - 1) ≤
        ∑ j ∈ Finset.range N, ((j + J : ℕ) + 1 : ℝ) ^ (-s) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hst := (hstep ((k + J : ℕ) + 1 : ℝ) (by positivity)).2
      have hcast : (((k + 1 + J : ℕ) + 1 : ℝ)) = ((k + J : ℕ) + 1 : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hdiff : (((J : ℝ) + 1) ^ (1 - s) - (((k + J : ℕ) + 1 : ℝ) + 1) ^ (1 - s)) / (s - 1) =
          (((J : ℝ) + 1) ^ (1 - s) - ((k + J : ℕ) + 1 : ℝ) ^ (1 - s)) / (s - 1) +
          (((k + J : ℕ) + 1 : ℝ) ^ (1 - s) - (((k + J : ℕ) + 1 : ℝ) + 1) ^ (1 - s)) / (s - 1) := by ring
      linarith
  have hpart_hi : ∀ N : ℕ, 1 ≤ N →
      ∑ j ∈ Finset.range N, ((j + J : ℕ) + 1 : ℝ) ^ (-s) ≤
        ((J : ℝ) + 1) ^ (-s) +
          (((J : ℝ) + 1) ^ (1 - s) - ((N + J : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp [add_comm (1 : ℝ) (J : ℝ)]
    | succ k hk ih =>
      rw [Finset.sum_range_succ]
      have hst := (hstep ((k + J : ℕ) : ℝ) (by positivity)).1
      have hcast : ((k + 1 + J : ℕ) : ℝ) = ((k + J : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hdiff : (((J : ℝ) + 1) ^ (1 - s) - (((k + J : ℕ) : ℝ) + 1) ^ (1 - s)) / (s - 1) =
          (((J : ℝ) + 1) ^ (1 - s) - ((k + J : ℕ) : ℝ) ^ (1 - s)) / (s - 1) +
          (((k + J : ℕ) : ℝ) ^ (1 - s) - (((k + J : ℕ) : ℝ) + 1) ^ (1 - s)) / (s - 1) := by ring
      linarith
  have hlim_sum : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, ((j + J : ℕ) + 1 : ℝ) ^ (-s))
      atTop (nhds (∑' j : ℕ, ((j + J : ℕ) + 1 : ℝ) ^ (-s))) := hsum.hasSum.tendsto_sum_nat
  have hlim_zero1 : Tendsto (fun N : ℕ => ((N + J : ℕ) + 1 : ℝ) ^ (1 - s)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => ((N + J : ℕ) + 1 : ℝ)) atTop atTop := by
      have h0 : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      exact (h0.atTop_add (tendsto_const_nhds (x := (J : ℝ) + 1))).congr (fun N => by push_cast; ring)
    exact ((tendsto_rpow_neg_atTop hs0).comp h1).congr (fun N => by dsimp only [Function.comp]; congr 1; ring)
  have hlim_zero2 : Tendsto (fun N : ℕ => ((N + J : ℕ) : ℝ) ^ (1 - s)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => ((N + J : ℕ) : ℝ)) atTop atTop := by
      have h0 : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      exact (h0.atTop_add (tendsto_const_nhds (x := (J : ℝ)))).congr (fun N => by push_cast; ring)
    exact ((tendsto_rpow_neg_atTop hs0).comp h1).congr (fun N => by dsimp only [Function.comp]; congr 1; ring)
  constructor
  · have hlim_lo : Tendsto (fun N : ℕ => (((J : ℝ) + 1) ^ (1 - s) - ((N + J : ℕ) + 1 : ℝ) ^ (1 - s)) / (s - 1))
        atTop (nhds (((J : ℝ) + 1) ^ (1 - s) / (s - 1))) := by
      simpa using ((tendsto_const_nhds.sub hlim_zero1).div_const (s - 1))
    exact le_of_tendsto_of_tendsto hlim_lo hlim_sum (Eventually.of_forall hpart_lo)
  · have hlim_hi : Tendsto (fun N : ℕ => ((J : ℝ) + 1) ^ (-s) +
        (((J : ℝ) + 1) ^ (1 - s) - ((N + J : ℕ) : ℝ) ^ (1 - s)) / (s - 1))
        atTop (nhds (((J : ℝ) + 1) ^ (-s) + ((J : ℝ) + 1) ^ (1 - s) / (s - 1))) := by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds.sub hlim_zero2).div_const (s - 1))
    exact le_of_tendsto_of_tendsto hlim_sum hlim_hi (eventually_ge_atTop 1 |>.mono hpart_hi)

private lemma tendsto_rpow_tail (J : ℕ) :
    Tendsto (fun s : ℝ => (s - 1) * ∑' j : ℕ, ((j + J : ℕ) + 1 : ℝ) ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have hJpos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hlo : Tendsto (fun s : ℝ => ((J : ℝ) + 1) ^ (1 - s)) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    have hc : ContinuousAt (fun s : ℝ => ((J : ℝ) + 1) ^ (1 - s)) 1 :=
      (Real.continuousAt_const_rpow (ne_of_gt hJpos)).comp (continuousAt_const.sub continuousAt_id)
    simpa using hc.continuousWithinAt.tendsto
  have hhi : Tendsto (fun s : ℝ => (s - 1) * ((J : ℝ) + 1) ^ (-s) + ((J : ℝ) + 1) ^ (1 - s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    have h1 : Tendsto (fun s : ℝ => s - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      have hc : ContinuousAt (fun s : ℝ => s - 1) 1 := continuousAt_id.sub continuousAt_const
      simpa using hc.continuousWithinAt.tendsto (s := Set.Ioi 1)
    have h2 : Tendsto (fun s : ℝ => ((J : ℝ) + 1) ^ (-s)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (((J : ℝ) + 1) ^ (-1 : ℝ))) := by
      have hc : ContinuousAt (fun s : ℝ => ((J : ℝ) + 1) ^ (-s)) 1 :=
        (Real.continuousAt_const_rpow (ne_of_gt hJpos)).comp continuousAt_neg
      exact hc.continuousWithinAt.tendsto
    simpa using (h1.mul h2).add hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : 1 < s := hs
    have hs0 : 0 < s - 1 := by linarith
    have h := (rpow_tail_bounds hs1 J).1
    have := mul_le_mul_of_nonneg_left h (le_of_lt hs0)
    rwa [mul_div_cancel₀ _ (ne_of_gt hs0)] at this
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : 1 < s := hs
    have hs0 : 0 < s - 1 := by linarith
    have h := (rpow_tail_bounds hs1 J).2
    have := mul_le_mul_of_nonneg_left h (le_of_lt hs0)
    rwa [mul_add, mul_div_cancel₀ _ (ne_of_gt hs0)] at this

private lemma tendsto_specZeta {μ : ℕ → ℝ} {L : ℝ} (hμ : ∀ j, 0 < μ j) (hL0 : 0 ≤ L)
    (hL : Tendsto (fun j : ℕ => ((j : ℝ) + 1) * μ j) atTop (nhds L)) :
    Tendsto (fun s : ℝ => (s - 1) * specZeta μ s) (nhdsWithin 1 (Set.Ioi 1)) (nhds L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ j : ℕ in atTop, |((j : ℝ) + 1) * μ j - L| < ε / 2 := by
    rw [Metric.tendsto_atTop] at hL
    rcases hL (ε / 2) (by linarith) with ⟨J, hJ⟩
    exact eventually_atTop.mpr ⟨J, fun j hj => by simpa [Real.dist_eq] using hJ j hj⟩
  rcases eventually_atTop.mp hev with ⟨J, hJ⟩
  have htail_lim := tendsto_rpow_tail J
  -- Upper bound: eventually (s - 1) * specZeta μ s < L + ε
  have hupper_lim : Tendsto (fun s : ℝ => (s - 1) * (∑ j ∈ Finset.range J, (μ j) ^ s) +
      (L + ε / 2) ^ s * ((s - 1) * ∑' j : ℕ, ((j + J : ℕ) + 1 : ℝ) ^ (-s)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (L + ε / 2)) := by
    have hpref : Tendsto (fun s : ℝ => (s - 1) * ∑ j ∈ Finset.range J, (μ j) ^ s)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
      have h1 : Tendsto (fun s : ℝ => s - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
        have hc : ContinuousAt (fun s : ℝ => s - 1) 1 := continuousAt_id.sub continuousAt_const
        simpa using hc.continuousWithinAt.tendsto (s := Set.Ioi 1)
      have h2 : Tendsto (fun s : ℝ => ∑ j ∈ Finset.range J, (μ j) ^ s)
          (nhdsWithin 1 (Set.Ioi 1)) (nhds (∑ j ∈ Finset.range J, (μ j) ^ (1 : ℝ))) :=
        tendsto_finsetSum _ (fun j _ => (Real.continuousAt_const_rpow (ne_of_gt (hμ j))).continuousWithinAt.tendsto)
      simpa using h1.mul h2
    have hpow : Tendsto (fun s : ℝ => (L + ε / 2) ^ s) (nhdsWithin 1 (Set.Ioi 1)) (nhds (L + ε / 2)) := by
      have hc : ContinuousAt (fun s : ℝ => (L + ε / 2) ^ s) 1 :=
        Real.continuousAt_const_rpow (by linarith)
      simpa [Real.rpow_one] using hc.continuousWithinAt.tendsto
    simpa using hpref.add (hpow.mul htail_lim)
  have hupper_ev : ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1),
      (s - 1) * specZeta μ s < L + ε := by
    filter_upwards [self_mem_nhdsWithin, hupper_lim.eventually (gt_mem_nhds (by linarith : L + ε / 2 < L + ε))] with s hs hlim
    have hs1 : 1 < s := hs
    have hs0 : 0 < s - 1 := by linarith
    have htail_sum : Summable (fun j : ℕ => ((j + J : ℕ) + 1 : ℝ) ^ (-s)) := by
      have h := (summable_nat_add_iff J).mpr (summable_nat_add_one_rpow hs1)
      exact h.congr (fun j => by push_cast; ring_nf)
    have hμ_tail_le : ∀ j : ℕ, (μ (j + J)) ^ s ≤ (L + ε / 2) ^ s * ((j + J : ℕ) + 1 : ℝ) ^ (-s) := by
      intro j
      have h1 := (abs_lt.mp (hJ (j + J) (Nat.le_add_left J j))).2
      have hpos : (0 : ℝ) < ((j + J : ℕ) + 1 : ℝ) := by positivity
      have hμ_le : μ (j + J) ≤ (L + ε / 2) * ((j + J : ℕ) + 1 : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; push_cast at h1 ⊢; linarith
      calc (μ (j + J)) ^ s ≤ ((L + ε / 2) * ((j + J : ℕ) + 1 : ℝ)⁻¹) ^ s :=
            Real.rpow_le_rpow (le_of_lt (hμ _)) hμ_le (by linarith)
        _ = (L + ε / 2) ^ s * (((j + J : ℕ) + 1 : ℝ)⁻¹) ^ s :=
            Real.mul_rpow (by linarith) (by positivity)
        _ = (L + ε / 2) ^ s * ((j + J : ℕ) + 1 : ℝ) ^ (-s) := by
            rw [Real.inv_rpow (le_of_lt hpos), ← Real.rpow_neg (le_of_lt hpos)]
    have hμ_tail_sum : Summable (fun j : ℕ => (μ (j + J)) ^ s) :=
      Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (le_of_lt (hμ _)) s)
        hμ_tail_le (htail_sum.mul_left _)
    have hμ_sum : Summable (fun j : ℕ => (μ j) ^ s) := (summable_nat_add_iff J).mp hμ_tail_sum
    have hsplit : specZeta μ s = ∑ j ∈ Finset.range J, (μ j) ^ s + ∑' j : ℕ, (μ (j + J)) ^ s := by
      unfold specZeta
      rw [← hμ_sum.sum_add_tsum_nat_add J]
    have htsum_le : ∑' j : ℕ, (μ (j + J)) ^ s ≤ (L + ε / 2) ^ s * ∑' j : ℕ, ((j + J : ℕ) + 1 : ℝ) ^ (-s) := by
      rw [← tsum_mul_left]
      exact hμ_tail_sum.tsum_le_tsum hμ_tail_le (htail_sum.mul_left _)
    have hspec_le : (s - 1) * specZeta μ s ≤ (s - 1) * (∑ j ∈ Finset.range J, (μ j) ^ s) +
        (L + ε / 2) ^ s * ((s - 1) * ∑' j : ℕ, ((j + J : ℕ) + 1 : ℝ) ^ (-s)) := by
      rw [hsplit, mul_add]
      have := mul_le_mul_of_nonneg_left htsum_le (le_of_lt hs0)
      linarith
    linarith
  -- Lower bound: eventually L - ε < (s - 1) * specZeta μ s
  have hlower_ev : ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1),
      L - ε < (s - 1) * specZeta μ s := by
    by_cases hLeps : L ≤ ε / 2
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : 0 < s - 1 := by have : 1 < s := hs; linarith
      have hnn : 0 ≤ specZeta μ s := tsum_nonneg (fun j => Real.rpow_nonneg (le_of_lt (hμ j)) s)
      have : 0 ≤ (s - 1) * specZeta μ s := mul_nonneg (le_of_lt hs0) hnn
      linarith
    · push Not at hLeps
      have hLsub_pos : 0 < L - ε / 2 := by linarith
      have hlower_lim : Tendsto (fun s : ℝ => (L - ε / 2) ^ s *
          ((s - 1) * ∑' j : ℕ, ((j + J : ℕ) + 1 : ℝ) ^ (-s)))
          (nhdsWithin 1 (Set.Ioi 1)) (nhds (L - ε / 2)) := by
        have hpow : Tendsto (fun s : ℝ => (L - ε / 2) ^ s) (nhdsWithin 1 (Set.Ioi 1)) (nhds (L - ε / 2)) := by
          have hc : ContinuousAt (fun s : ℝ => (L - ε / 2) ^ s) 1 :=
            Real.continuousAt_const_rpow (ne_of_gt hLsub_pos)
          simpa [Real.rpow_one] using hc.continuousWithinAt.tendsto
        simpa using hpow.mul htail_lim
      filter_upwards [self_mem_nhdsWithin, hlower_lim.eventually (lt_mem_nhds (by linarith : L - ε < L - ε / 2))] with s hs hlim
      have hs1 : 1 < s := hs
      have hs0 : 0 < s - 1 := by linarith
      have htail_sum : Summable (fun j : ℕ => ((j + J : ℕ) + 1 : ℝ) ^ (-s)) := by
        have h := (summable_nat_add_iff J).mpr (summable_nat_add_one_rpow hs1)
        exact h.congr (fun j => by push_cast; ring_nf)
      have hμ_tail_le : ∀ j : ℕ, (μ (j + J)) ^ s ≤ (L + ε / 2) ^ s * ((j + J : ℕ) + 1 : ℝ) ^ (-s) := by
        intro j
        have h1 := (abs_lt.mp (hJ (j + J) (Nat.le_add_left J j))).2
        have hpos : (0 : ℝ) < ((j + J : ℕ) + 1 : ℝ) := by positivity
        have hμ_le : μ (j + J) ≤ (L + ε / 2) * ((j + J : ℕ) + 1 : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; push_cast at h1 ⊢; linarith
        calc (μ (j + J)) ^ s ≤ ((L + ε / 2) * ((j + J : ℕ) + 1 : ℝ)⁻¹) ^ s :=
              Real.rpow_le_rpow (le_of_lt (hμ _)) hμ_le (by linarith)
          _ = (L + ε / 2) ^ s * (((j + J : ℕ) + 1 : ℝ)⁻¹) ^ s :=
              Real.mul_rpow (by linarith) (by positivity)
          _ = (L + ε / 2) ^ s * ((j + J : ℕ) + 1 : ℝ) ^ (-s) := by
              rw [Real.inv_rpow (le_of_lt hpos), ← Real.rpow_neg (le_of_lt hpos)]
      have hμ_tail_ge : ∀ j : ℕ, (L - ε / 2) ^ s * ((j + J : ℕ) + 1 : ℝ) ^ (-s) ≤ (μ (j + J)) ^ s := by
        intro j
        have h1 := (abs_lt.mp (hJ (j + J) (Nat.le_add_left J j))).1
        have hpos : (0 : ℝ) < ((j + J : ℕ) + 1 : ℝ) := by positivity
        have hμ_ge : (L - ε / 2) * ((j + J : ℕ) + 1 : ℝ)⁻¹ ≤ μ (j + J) := by
          rw [← div_eq_mul_inv, div_le_iff₀ hpos, mul_comm]; push_cast at h1 ⊢; linarith
        calc (L - ε / 2) ^ s * ((j + J : ℕ) + 1 : ℝ) ^ (-s)
            = (L - ε / 2) ^ s * (((j + J : ℕ) + 1 : ℝ)⁻¹) ^ s := by
              rw [Real.inv_rpow (le_of_lt hpos), ← Real.rpow_neg (le_of_lt hpos)]
          _ = ((L - ε / 2) * ((j + J : ℕ) + 1 : ℝ)⁻¹) ^ s :=
              (Real.mul_rpow (le_of_lt hLsub_pos) (by positivity)).symm
          _ ≤ (μ (j + J)) ^ s :=
              Real.rpow_le_rpow (by positivity) hμ_ge (by linarith)
      have hμ_tail_sum : Summable (fun j : ℕ => (μ (j + J)) ^ s) :=
        Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (le_of_lt (hμ _)) s)
          hμ_tail_le (htail_sum.mul_left _)
      have hμ_sum : Summable (fun j : ℕ => (μ j) ^ s) := (summable_nat_add_iff J).mp hμ_tail_sum
      have hsplit : specZeta μ s = ∑ j ∈ Finset.range J, (μ j) ^ s + ∑' j : ℕ, (μ (j + J)) ^ s := by
        unfold specZeta
        rw [← hμ_sum.sum_add_tsum_nat_add J]
      have hpref_nn : 0 ≤ ∑ j ∈ Finset.range J, (μ j) ^ s :=
        Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (le_of_lt (hμ j)) s)
      have htsum_ge : (L - ε / 2) ^ s * ∑' j : ℕ, ((j + J : ℕ) + 1 : ℝ) ^ (-s) ≤
          ∑' j : ℕ, (μ (j + J)) ^ s := by
        rw [← tsum_mul_left]
        exact (htail_sum.mul_left _).tsum_le_tsum hμ_tail_ge hμ_tail_sum
      have hspec_ge : (L - ε / 2) ^ s * ((s - 1) * ∑' j : ℕ, ((j + J : ℕ) + 1 : ℝ) ^ (-s)) ≤
          (s - 1) * specZeta μ s := by
        rw [hsplit, mul_add]
        have h1 := mul_le_mul_of_nonneg_left htsum_ge (le_of_lt hs0)
        have h2 : 0 ≤ (s - 1) * ∑ j ∈ Finset.range J, (μ j) ^ s := mul_nonneg (le_of_lt hs0) hpref_nn
        linarith
      linarith
  filter_upwards [hupper_ev, hlower_ev] with s hhi hlo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

-- ============================================================================
-- Part 3: Trace properties
-- ============================================================================

private lemma part3 :
    (∀ (μ : ℕ → ℝ) (σ : ℕ ≃ ℕ) (s : ℝ), specZeta (μ ∘ σ) s = specZeta μ s) ∧
    (∀ (μ : ℕ → ℝ) (c L : ℝ), (∀ j : ℕ, 0 ≤ μ j) → 0 < c →
      Tendsto (fun s : ℝ => (s - 1) * specZeta μ s) (nhdsWithin 1 (Set.Ioi 1)) (nhds L) →
      Tendsto (fun s : ℝ => (s - 1) * specZeta (fun j => c * μ j) s)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (c * L))) ∧
    (∀ (μ ν : ℕ → ℝ) (L₁ L₂ : ℝ),
      (∀ j : ℕ, 0 < μ j) → (∀ j : ℕ, 0 < ν j) → 0 ≤ L₁ → 0 ≤ L₂ →
      Tendsto (fun j : ℕ => ((j : ℝ) + 1) * μ j) atTop (nhds L₁) →
      Tendsto (fun j : ℕ => ((j : ℝ) + 1) * ν j) atTop (nhds L₂) →
      Tendsto (dixmierAvg (fun j => μ j + ν j)) atTop (nhds (L₁ + L₂)) ∧
      Tendsto (fun s : ℝ => (s - 1) * specZeta (fun j => μ j + ν j) s)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (L₁ + L₂))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ σ s
    exact Equiv.tsum_eq σ (fun j => (μ j) ^ s)
  · intro μ c L hμ hc hlim
    have hcs : Tendsto (fun s : ℝ => c ^ s) (nhdsWithin 1 (Set.Ioi 1)) (nhds c) := by
      have h1 : ContinuousAt (fun s : ℝ => c ^ s) 1 :=
        (Real.continuousAt_const_rpow (ne_of_gt hc))
      simpa [Real.rpow_one] using h1.continuousWithinAt.tendsto
    have hmul := hcs.mul hlim
    refine hmul.congr (fun s => ?_)
    unfold specZeta
    have hterm : ∀ j, (c * μ j) ^ s = c ^ s * (μ j) ^ s :=
      fun j => Real.mul_rpow (le_of_lt hc) (hμ j)
    simp_rw [hterm, tsum_mul_left]
    ring
  · intro μ ν L₁ L₂ hμ hν hL₁ hL₂ ht1 ht2
    have hsum_pos : ∀ j, 0 < μ j + ν j := fun j => add_pos (hμ j) (hν j)
    have hsum_lim : Tendsto (fun j : ℕ => ((j : ℝ) + 1) * (μ j + ν j)) atTop (nhds (L₁ + L₂)) := by
      have := ht1.add ht2
      refine this.congr (fun j => ?_)
      ring
    exact ⟨tendsto_dixmierAvg hsum_pos hsum_lim,
           tendsto_specZeta hsum_pos (add_nonneg hL₁ hL₂) hsum_lim⟩

-- ============================================================================
-- Part 1: Flat n-torus calibration via layer-cake + unit-cube comparison
-- ============================================================================

private lemma euclidNormSq_eq_norm_sq {n : ℕ} (k : Fin n → ℤ) :
    euclidNormSq k = ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => (k i : ℝ))‖ ^ 2 := by
  unfold euclidNormSq
  rw [EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  congr 1
  ext i
  simp [Real.norm_eq_abs, sq_abs]

private lemma volume_unitCube {n : ℕ} (k : Fin n → ℤ) :
    volume ({x : EuclideanSpace ℝ (Fin n) | ∀ i, (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1}) = 1 := by
  let S : Set (Fin n → ℝ) := Set.univ.pi (fun i => Set.Ico (k i : ℝ) ((k i : ℝ) + 1))
  have hpre : ({x : EuclideanSpace ℝ (Fin n) | ∀ i, (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1}) =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' S := by
    ext x
    simp [S, Set.mem_pi, Set.mem_Ico]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi (fun i => measurableSet_Ico)).nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

private lemma lintegral_norm_rpow_exterior {n : ℕ} (hn : 1 ≤ n) {A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n),
      (if A ≤ ‖x‖ then ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) + t))) else 0) =
    ENNReal.ofReal ((n : ℝ) * unitBallVol n / t * A ^ (-t)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnt_pos : (0 : ℝ) < (n : ℝ) + t := by linarith
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x => if A ≤ ‖x‖ then ‖x‖ ^ (-((n : ℝ) + t)) else 0
  have hf_meas : Measurable f := by
    apply Measurable.ite
    · exact measurableSet_le measurable_const measurable_norm
    · exact measurable_norm.pow_const _
    · exact measurable_const
  have hf_nn : ∀ x, 0 ≤ f x := fun x => by
    dsimp only [f]; split_ifs
    · exact Real.rpow_nonneg (norm_nonneg x) _
    · exact le_refl 0
  have heq_fn : (fun x : EuclideanSpace ℝ (Fin n) =>
      if A ≤ ‖x‖ then ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) + t))) else 0) =
      fun x => ENNReal.ofReal (f x) := by
    ext x; dsimp only [f]; split_ifs <;> simp
  rw [heq_fn, MeasureTheory.lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hf_nn) hf_meas.aemeasurable]
  let B : ℝ := A ^ (-((n : ℝ) + t))
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hA _
  -- Compute volume {x | u < f x} for u ∈ Ioi 0
  have hslice : ∀ u ∈ Set.Ioi (0 : ℝ),
      volume {x : EuclideanSpace ℝ (Fin n) | u < f x} =
        if u < B then
          ENNReal.ofReal (unitBallVol n * (u ^ (-((n : ℝ) / ((n : ℝ) + t))) - A ^ n))
        else 0 := by
    intro u hu
    have hu_pos : 0 < u := hu
    by_cases huB : u < B
    · rw [if_pos huB]
      let R : ℝ := u ^ (-(1 / ((n : ℝ) + t)))
      have hR_pos : 0 < R := Real.rpow_pos_of_pos hu_pos _
      have hAR : A < R := by
        have h1 : A = B ^ (-(1 / ((n : ℝ) + t))) := by
          dsimp only [B]
          rw [← Real.rpow_mul (le_of_lt hA)]
          have : -((n : ℝ) + t) * -(1 / ((n : ℝ) + t)) = 1 := by field_simp [ne_of_gt hnt_pos]
          rw [this, Real.rpow_one]
        rw [h1]
        exact Real.rpow_lt_rpow_of_neg hu_pos huB (neg_lt_zero.mpr (by positivity))
      have hset : {x : EuclideanSpace ℝ (Fin n) | u < f x} =
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ Metric.ball 0 A := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, f]
        by_cases hAx : A ≤ ‖x‖
        · rw [if_pos hAx]
          have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hA hAx
          constructor
          · intro hlt
            refine ⟨?_, not_lt.mpr hAx⟩
            have h1 := Real.rpow_lt_rpow_of_neg hu_pos hlt (neg_lt_zero.mpr (by positivity) : -(1 / ((n : ℝ) + t)) < 0)
            rw [← Real.rpow_mul (le_of_lt hx_pos)] at h1
            have h2 : -((n : ℝ) + t) * -(1 / ((n : ℝ) + t)) = 1 := by field_simp [ne_of_gt hnt_pos]
            rwa [h2, Real.rpow_one] at h1
          · rintro ⟨hlt, _⟩
            have h1 := Real.rpow_lt_rpow_of_neg hx_pos hlt (by linarith : -((n : ℝ) + t) < 0)
            dsimp only [R] at h1
            rw [← Real.rpow_mul (le_of_lt hu_pos)] at h1
            have h2 : -(1 / ((n : ℝ) + t)) * -((n : ℝ) + t) = 1 := by field_simp [ne_of_gt hnt_pos]
            rwa [h2, Real.rpow_one] at h1
        · rw [if_neg hAx]
          constructor
          · intro h; linarith
          · rintro ⟨_, h⟩; exact absurd (not_le.mp hAx) h
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      rw [hset, MeasureTheory.measure_sdiff (Metric.ball_subset_ball (le_of_lt hAR))
        measurableSet_ball.nullMeasurableSet (by rw [EuclideanSpace.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]
      rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
      simp only [Fintype.card_fin]
      have hR_pow : R ^ n = u ^ (-((n : ℝ) / ((n : ℝ) + t))) := by
        dsimp only [R]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu_pos)]
        congr 1; ring
      have hsub_nn : 0 ≤ R ^ n - A ^ n := sub_nonneg.mpr (pow_le_pow_left₀ (le_of_lt hA) (le_of_lt hAR) n)
      have hV_nn : 0 ≤ Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := le_of_lt (unitBallVol_pos n)
      rw [← ENNReal.ofReal_pow (le_of_lt hR_pos), ← ENNReal.ofReal_pow (le_of_lt hA),
        ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hR_pos) n),
        ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hA) n),
        ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg (le_of_lt hA) n) hV_nn)]
      congr 1
      unfold unitBallVol
      rw [← hR_pow]; ring
    · rw [if_neg huB]
      have hempty : {x : EuclideanSpace ℝ (Fin n) | u < f x} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, f]
        by_cases hAx : A ≤ ‖x‖
        · rw [if_pos hAx]
          have hle : ‖x‖ ^ (-((n : ℝ) + t)) ≤ B :=
            Real.rpow_le_rpow_of_nonpos hA hAx (by linarith)
          exact le_trans hle (not_lt.mp huB)
        · rw [if_neg hAx]; exact le_of_lt hu_pos
      rw [hempty, measure_empty]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hslice]
  have hIoo : ∫⁻ u in Set.Ioi (0 : ℝ),
      (if u < B then ENNReal.ofReal (unitBallVol n * (u ^ (-((n : ℝ) / ((n : ℝ) + t))) - A ^ n)) else 0) =
      ∫⁻ u in Set.Ioc (0 : ℝ) B,
        ENNReal.ofReal (unitBallVol n * (u ^ (-((n : ℝ) / ((n : ℝ) + t))) - A ^ n)) := by
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi,
      ← MeasureTheory.lintegral_indicator measurableSet_Ioc]
    apply MeasureTheory.lintegral_congr_ae
    have hneB : ∀ᵐ u : ℝ ∂volume, u ≠ B := by
      rw [ae_iff]; simp
    filter_upwards [hneB] with u hu
    by_cases h1 : 0 < u <;> by_cases h2 : u < B
    · simp [Set.indicator, h1, h2, le_of_lt h2]
    · have : ¬(u ≤ B) := fun h => h2 (lt_of_le_of_ne h hu)
      simp [Set.indicator, h1, h2, this]
    · simp [Set.indicator, h1]
    · simp [Set.indicator, h1]
  rw [hIoo]
  let g : ℝ → ℝ := fun u => unitBallVol n * (u ^ (-((n : ℝ) / ((n : ℝ) + t))) - A ^ n)
  have hexp : -1 < -((n : ℝ) / ((n : ℝ) + t)) := by
    rw [neg_lt_neg_iff, div_lt_one hnt_pos]; linarith
  have hg_int : IntervalIntegrable g volume 0 B := by
    apply IntervalIntegrable.const_mul
    exact (intervalIntegral.intervalIntegrable_rpow' hexp).sub intervalIntegrable_const
  have hg_nn : ∀ u ∈ Set.Ioc (0 : ℝ) B, 0 ≤ g u := by
    intro u ⟨hu0, huB⟩
    apply mul_nonneg (le_of_lt (unitBallVol_pos n))
    rw [sub_nonneg]
    have h1 : A ^ n = B ^ (-((n : ℝ) / ((n : ℝ) + t))) := by
      dsimp only [B]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hA)]
      congr 1; field_simp [ne_of_gt hnt_pos]
    rw [h1]
    exact Real.rpow_le_rpow_of_nonpos hu0 huB (neg_nonpos.mpr (by positivity))
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int.1 (ae_restrict_of_forall_mem measurableSet_Ioc hg_nn)]
  rw [← intervalIntegral.integral_of_le (le_of_lt hB_pos)]
  congr 1
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' hexp) intervalIntegrable_const,
    integral_rpow (Or.inl hexp), intervalIntegral.integral_const]
  have h1 : -((n : ℝ) / ((n : ℝ) + t)) + 1 = t / ((n : ℝ) + t) := by
    field_simp [ne_of_gt hnt_pos]; ring
  rw [h1, Real.zero_rpow (ne_of_gt (by positivity : 0 < t / ((n : ℝ) + t))), sub_zero]
  have hBpow : B ^ (t / ((n : ℝ) + t)) = A ^ (-t) := by
    dsimp only [B]
    rw [← Real.rpow_mul (le_of_lt hA)]
    congr 1; field_simp [ne_of_gt hnt_pos]
  have hBmul : B * A ^ n = A ^ (-t) := by
    dsimp only [B]
    rw [← Real.rpow_natCast, ← Real.rpow_add hA]
    congr 1; ring
  rw [hBpow, sub_zero, smul_eq_mul, hBmul]
  field_simp [ne_of_gt ht, ne_of_gt hnt_pos]
  ring

private lemma tendsto_torusLaplacianZeta (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ => t * torusLaplacianZeta n t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((n : ℝ) * unitBallVol n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hV_pos : 0 < (n : ℝ) * unitBallVol n := mul_pos hn_pos (unitBallVol_pos n)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  -- Choose ε ∈ (0, 1/2) such that ((1 + ε)^n - 1) * V < δ/2 and (1 - (1 - ε)^n) * V < δ/2
  have hcont_hi : ContinuousAt (fun ε : ℝ => (1 + ε) ^ n * ((n : ℝ) * unitBallVol n)) 0 :=
    ((continuousAt_const.add continuousAt_id).pow n).mul continuousAt_const
  have hcont_lo : ContinuousAt (fun ε : ℝ => (1 - ε) ^ n * ((n : ℝ) * unitBallVol n)) 0 :=
    ((continuousAt_const.sub continuousAt_id).pow n).mul continuousAt_const
  have hev_hi : ∀ᶠ ε in nhds (0 : ℝ), (1 + ε) ^ n * ((n : ℝ) * unitBallVol n) < (n : ℝ) * unitBallVol n + δ / 2 :=
    hcont_hi.eventually (gt_mem_nhds (by simp; linarith))
  have hev_lo : ∀ᶠ ε in nhds (0 : ℝ), (n : ℝ) * unitBallVol n - δ / 2 < (1 - ε) ^ n * ((n : ℝ) * unitBallVol n) :=
    hcont_lo.eventually (lt_mem_nhds (by simp; linarith))
  have hev_eps : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ε < 1 / 2 ∧
      (1 + ε) ^ n * ((n : ℝ) * unitBallVol n) < (n : ℝ) * unitBallVol n + δ / 2 ∧
      (n : ℝ) * unitBallVol n - δ / 2 < (1 - ε) ^ n * ((n : ℝ) * unitBallVol n) := by
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      nhdsWithin_le_nhds hev_hi, nhdsWithin_le_nhds hev_lo] with ε h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rcases (hev_eps.and self_mem_nhdsWithin).exists with ⟨ε, ⟨hε_half, hε_hi, hε_lo⟩, hε_pos⟩
  have h1m_pos : 0 < 1 - ε := by linarith
  have h1p_pos : 0 < 1 + ε := by linarith
  let R : ℝ := Real.sqrt (n : ℝ) / ε + Real.sqrt (n : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  have hR_ge : Real.sqrt (n : ℝ) / ε ≤ R := by
    dsimp only [R]; have := Real.sqrt_nonneg (n : ℝ); linarith
  have hRsub_pos : 0 < R - Real.sqrt (n : ℝ) := by
    have h1 : 0 < Real.sqrt (n : ℝ) / ε := by positivity
    have h2 : R - Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) / ε + 1 := by dsimp only [R]; ring
    linarith
  have hRadd_pos : 0 < R + Real.sqrt (n : ℝ) := by positivity
  -- Define kVec and unit cube Q k
  let kVec : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) :=
    fun k => (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => (k i : ℝ))
  let Q : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k => {x | ∀ i, (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1}
  have hQ_meas : ∀ k, MeasurableSet (Q k) := fun k => by
    have : Q k = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1} := by
      ext x; simp [Q]
    rw [this]
    exact MeasurableSet.iInter (fun i =>
      (measurableSet_le measurable_const (EuclideanSpace.proj i).continuous.measurable).inter
      (measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const))
  have hQ_disj : Pairwise (fun k1 k2 => Disjoint (Q k1) (Q k2)) := by
    intro k1 k2 hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    ext i
    have h1 := hx1 i
    have h2 := hx2 i
    have hlt1 : k1 i < k2 i + 1 := by exact_mod_cast (by linarith : ((k1 i : ℝ) < (k2 i : ℝ) + 1))
    have hlt2 : k2 i < k1 i + 1 := by exact_mod_cast (by linarith : ((k2 i : ℝ) < (k1 i : ℝ) + 1))
    omega
  have hQ_dist : ∀ k (x : EuclideanSpace ℝ (Fin n)), x ∈ Q k → ‖x - kVec k‖ ≤ Real.sqrt (n : ℝ) := by
    intro k x hx
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc ∑ i : Fin n, ‖(x - kVec k) i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hi := hx i
          have hsub : (x - kVec k) i = x i - (k i : ℝ) := rfl
          rw [hsub, Real.norm_eq_abs, sq_abs]
          nlinarith
      _ = (n : ℝ) := by simp
  -- Finite set of lattice points with 0 < ‖kVec k‖ < R
  let Kfin : Finset (Fin n → ℤ) :=
    (Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(Nat.ceil R : ℤ)) (Nat.ceil R : ℤ))).filter
      (fun k => k ≠ 0 ∧ ‖kVec k‖ < R)
  have hKfin_mem : ∀ k : Fin n → ℤ, k ≠ 0 → ‖kVec k‖ < R → k ∈ Kfin := by
    intro k hk0 hkR
    simp only [Kfin, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i => ?_, hk0, hkR⟩
    have hi : |(k i : ℝ)| ≤ ‖kVec k‖ := by
      have hsq : |(k i : ℝ)| ^ 2 ≤ ‖kVec k‖ ^ 2 := by
        rw [sq_abs, ← euclidNormSq_eq_norm_sq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ((k j : ℝ))) (Finset.mem_univ i)
      nlinarith [norm_nonneg (kVec k), abs_nonneg (k i : ℝ)]
    have hiR : |(k i : ℝ)| ≤ (Nat.ceil R : ℤ) :=
      le_trans (le_trans hi (le_of_lt hkR)) (by exact_mod_cast Nat.le_ceil R)
    have h1 := abs_le.mp hiR
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  -- For any t > 0, compare tail sum with exterior lintegral
  have htail_bounds : ∀ t : ℝ, 0 < t →
      (1 - ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n / t * (R + Real.sqrt (n : ℝ)) ^ (-t)) ≤
        ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ‖kVec k.val‖ ^ (-((n : ℝ) + t)) ∧
      ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ‖kVec k.val‖ ^ (-((n : ℝ) + t)) ≤
        (1 + ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n / t * (R - Real.sqrt (n : ℝ)) ^ (-t)) ∧
      Summable (fun k : {k : Fin n → ℤ // R ≤ ‖kVec k‖} => ‖kVec k.val‖ ^ (-((n : ℝ) + t))) := by
    intro t ht
    let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, Q k.val
    have hU_lo : {x : EuclideanSpace ℝ (Fin n) | R + Real.sqrt (n : ℝ) ≤ ‖x‖} ⊆ U := by
      intro x hx
      let k : Fin n → ℤ := fun i => Int.floor (x i)
      have hxQ : x ∈ Q k := fun i => ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩
      have hd := hQ_dist k x hxQ
      have hkR : R ≤ ‖kVec k‖ := by
        have htri : ‖x‖ ≤ ‖kVec k‖ + ‖x - kVec k‖ := by
          have : x = kVec k + (x - kVec k) := by abel
          calc ‖x‖ = ‖kVec k + (x - kVec k)‖ := by rw [← this]
            _ ≤ ‖kVec k‖ + ‖x - kVec k‖ := norm_add_le _ _
        linarith [Set.mem_ofPred_eq.mp hx]
      exact Set.mem_iUnion.mpr ⟨⟨k, hkR⟩, hxQ⟩
    have hU_hi : U ⊆ {x : EuclideanSpace ℝ (Fin n) | R - Real.sqrt (n : ℝ) ≤ ‖x‖} := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨⟨k, hkR⟩, hxQ⟩
      have hd := hQ_dist k x hxQ
      have htri : ‖kVec k‖ ≤ ‖x‖ + ‖x - kVec k‖ := by
        have : kVec k = x - (x - kVec k) := by abel
        calc ‖kVec k‖ = ‖x - (x - kVec k)‖ := by rw [← this]
          _ ≤ ‖x‖ + ‖x - kVec k‖ := norm_sub_le _ _
      exact Set.mem_ofPred_eq.mpr (by linarith)
    let g : EuclideanSpace ℝ (Fin n) → ENNReal := fun x => ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) + t)))
    have hcube_bounds : ∀ k : {k : Fin n → ℤ // R ≤ ‖kVec k‖},
        ENNReal.ofReal ((1 + ε) ^ (-((n : ℝ) + t)) * ‖kVec k.val‖ ^ (-((n : ℝ) + t))) ≤
          ∫⁻ x in Q k.val, g x ∧
        ∫⁻ x in Q k.val, g x ≤
          ENNReal.ofReal ((1 - ε) ^ (-((n : ℝ) + t)) * ‖kVec k.val‖ ^ (-((n : ℝ) + t))) := by
      intro ⟨k, hkR⟩
      have hk_pos : 0 < ‖kVec k‖ := lt_of_lt_of_le hR_pos hkR
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ ε * ‖kVec k‖ := by
        have := mul_le_mul_of_nonneg_left (le_trans hR_ge hkR) (le_of_lt hε_pos)
        rwa [mul_div_cancel₀ _ (ne_of_gt hε_pos)] at this
      have hpt : ∀ x ∈ Q k,
          ENNReal.ofReal ((1 + ε) ^ (-((n : ℝ) + t)) * ‖kVec k‖ ^ (-((n : ℝ) + t))) ≤ g x ∧
          g x ≤ ENNReal.ofReal ((1 - ε) ^ (-((n : ℝ) + t)) * ‖kVec k‖ ^ (-((n : ℝ) + t))) := by
        intro x hx
        have hd := hQ_dist k x hx
        have hx_hi : ‖x‖ ≤ (1 + ε) * ‖kVec k‖ := by
          have htri : ‖x‖ ≤ ‖kVec k‖ + ‖x - kVec k‖ := by
            have : x = kVec k + (x - kVec k) := by abel
            calc ‖x‖ = ‖kVec k + (x - kVec k)‖ := by rw [← this]
              _ ≤ ‖kVec k‖ + ‖x - kVec k‖ := norm_add_le _ _
          linarith
        have hx_lo : (1 - ε) * ‖kVec k‖ ≤ ‖x‖ := by
          have htri : ‖kVec k‖ ≤ ‖x‖ + ‖x - kVec k‖ := by
            have : kVec k = x - (x - kVec k) := by abel
            calc ‖kVec k‖ = ‖x - (x - kVec k)‖ := by rw [← this]
              _ ≤ ‖x‖ + ‖x - kVec k‖ := norm_sub_le _ _
          linarith
        have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (mul_pos h1m_pos hk_pos) hx_lo
        constructor
        · apply ENNReal.ofReal_le_ofReal
          rw [← Real.mul_rpow (le_of_lt h1p_pos) (le_of_lt hk_pos)]
          exact Real.rpow_le_rpow_of_nonpos hx_pos hx_hi (by linarith)
        · apply ENNReal.ofReal_le_ofReal
          rw [← Real.mul_rpow (le_of_lt h1m_pos) (le_of_lt hk_pos)]
          exact Real.rpow_le_rpow_of_nonpos (mul_pos h1m_pos hk_pos) hx_lo (by linarith)
      constructor
      · calc ENNReal.ofReal ((1 + ε) ^ (-((n : ℝ) + t)) * ‖kVec k‖ ^ (-((n : ℝ) + t)))
            = ∫⁻ _x in Q k, ENNReal.ofReal ((1 + ε) ^ (-((n : ℝ) + t)) * ‖kVec k‖ ^ (-((n : ℝ) + t))) := by
              rw [MeasureTheory.setLIntegral_const, volume_unitCube k, mul_one]
          _ ≤ ∫⁻ x in Q k, g x := MeasureTheory.setLIntegral_mono_ae' (hQ_meas k) (ae_of_all _ (fun x hx => (hpt x hx).1))
      · calc ∫⁻ x in Q k, g x
            ≤ ∫⁻ _x in Q k, ENNReal.ofReal ((1 - ε) ^ (-((n : ℝ) + t)) * ‖kVec k‖ ^ (-((n : ℝ) + t))) :=
              MeasureTheory.setLIntegral_mono_ae' (hQ_meas k) (ae_of_all _ (fun x hx => (hpt x hx).2))
          _ = ENNReal.ofReal ((1 - ε) ^ (-((n : ℝ) + t)) * ‖kVec k‖ ^ (-((n : ℝ) + t))) := by
              rw [MeasureTheory.setLIntegral_const, volume_unitCube k, mul_one]
    have hU_int : ∫⁻ x in U, g x = ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ∫⁻ x in Q k.val, g x :=
      MeasureTheory.lintegral_iUnion (fun k => hQ_meas k.val)
        (fun k1 k2 hne => hQ_disj (fun h => hne (Subtype.ext h))) g
    have hI_lo : ENNReal.ofReal ((n : ℝ) * unitBallVol n / t * (R + Real.sqrt (n : ℝ)) ^ (-t)) ≤
        ∫⁻ x in U, g x := by
      rw [← lintegral_norm_rpow_exterior hn hRadd_pos ht]
      calc ∫⁻ x : EuclideanSpace ℝ (Fin n),
            (if R + Real.sqrt (n : ℝ) ≤ ‖x‖ then ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) + t))) else 0)
          = ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | R + Real.sqrt (n : ℝ) ≤ ‖x‖}, g x := by
            rw [← MeasureTheory.lintegral_indicator (measurableSet_le measurable_const measurable_norm)]
            simp [Set.indicator, g]
        _ ≤ ∫⁻ x in U, g x := MeasureTheory.lintegral_mono_set hU_lo
    have hI_hi : ∫⁻ x in U, g x ≤
        ENNReal.ofReal ((n : ℝ) * unitBallVol n / t * (R - Real.sqrt (n : ℝ)) ^ (-t)) := by
      rw [← lintegral_norm_rpow_exterior hn hRsub_pos ht]
      calc ∫⁻ x in U, g x
          ≤ ∫⁻ x in {x : EuclideanSpace ℝ (Fin n) | R - Real.sqrt (n : ℝ) ≤ ‖x‖}, g x :=
            MeasureTheory.lintegral_mono_set hU_hi
        _ = ∫⁻ x : EuclideanSpace ℝ (Fin n),
            (if R - Real.sqrt (n : ℝ) ≤ ‖x‖ then ENNReal.ofReal (‖x‖ ^ (-((n : ℝ) + t))) else 0) := by
            rw [← MeasureTheory.lintegral_indicator (measurableSet_le measurable_const measurable_norm)]
            simp [Set.indicator, g]
    have htsum_hi_enn : ENNReal.ofReal ((1 + ε) ^ (-((n : ℝ) + t))) *
        ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ENNReal.ofReal (‖kVec k.val‖ ^ (-((n : ℝ) + t))) ≤
        ENNReal.ofReal ((n : ℝ) * unitBallVol n / t * (R - Real.sqrt (n : ℝ)) ^ (-t)) := by
      rw [← ENNReal.tsum_mul_left]
      calc ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖},
            ENNReal.ofReal ((1 + ε) ^ (-((n : ℝ) + t))) * ENNReal.ofReal (‖kVec k.val‖ ^ (-((n : ℝ) + t)))
          = ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖},
            ENNReal.ofReal ((1 + ε) ^ (-((n : ℝ) + t)) * ‖kVec k.val‖ ^ (-((n : ℝ) + t))) := by
            congr 1; ext k; rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt h1p_pos) _)]
        _ ≤ ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ∫⁻ x in Q k.val, g x :=
            ENNReal.tsum_le_tsum (fun k => (hcube_bounds k).1)
        _ = ∫⁻ x in U, g x := hU_int.symm
        _ ≤ ENNReal.ofReal ((n : ℝ) * unitBallVol n / t * (R - Real.sqrt (n : ℝ)) ^ (-t)) := hI_hi
    have htsum_ne_top : (∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖},
        ENNReal.ofReal (‖kVec k.val‖ ^ (-((n : ℝ) + t)))) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (by simp [Real.rpow_pos_of_pos h1p_pos])] at htsum_hi_enn
      exact absurd (top_le_iff.mp htsum_hi_enn) ENNReal.ofReal_ne_top
    have hsumm : Summable (fun k : {k : Fin n → ℤ // R ≤ ‖kVec k‖} => ‖kVec k.val‖ ^ (-((n : ℝ) + t))) :=
      ENNReal.summable_toReal htsum_ne_top |>.congr (fun k =>
        ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _))
    have htsum_eq : ENNReal.ofReal (∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ‖kVec k.val‖ ^ (-((n : ℝ) + t))) =
        ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ENNReal.ofReal (‖kVec k.val‖ ^ (-((n : ℝ) + t))) :=
      ENNReal.ofReal_tsum_of_nonneg (fun k => Real.rpow_nonneg (norm_nonneg _) _) hsumm
    have htsum_lo_enn : ENNReal.ofReal ((n : ℝ) * unitBallVol n / t * (R + Real.sqrt (n : ℝ)) ^ (-t)) ≤
        ENNReal.ofReal ((1 - ε) ^ (-((n : ℝ) + t))) *
          ENNReal.ofReal (∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ‖kVec k.val‖ ^ (-((n : ℝ) + t))) := by
      rw [htsum_eq, ← ENNReal.tsum_mul_left]
      calc ENNReal.ofReal ((n : ℝ) * unitBallVol n / t * (R + Real.sqrt (n : ℝ)) ^ (-t))
          ≤ ∫⁻ x in U, g x := hI_lo
        _ = ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ∫⁻ x in Q k.val, g x := hU_int
        _ ≤ ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖},
            ENNReal.ofReal ((1 - ε) ^ (-((n : ℝ) + t)) * ‖kVec k.val‖ ^ (-((n : ℝ) + t))) :=
            ENNReal.tsum_le_tsum (fun k => (hcube_bounds k).2)
        _ = ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖},
            ENNReal.ofReal ((1 - ε) ^ (-((n : ℝ) + t))) * ENNReal.ofReal (‖kVec k.val‖ ^ (-((n : ℝ) + t))) := by
            congr 1; ext k; rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt h1m_pos) _)]
    refine ⟨?_, ?_, hsumm⟩
    · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt h1m_pos) _)] at htsum_lo_enn
      have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (le_of_lt h1m_pos) _)
        (tsum_nonneg (fun k => Real.rpow_nonneg (norm_nonneg _) _)))).mp htsum_lo_enn
      have hmul := mul_le_mul_of_nonneg_left hreal (Real.rpow_nonneg (le_of_lt h1m_pos) ((n : ℝ) + t))
      calc (1 - ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n / t * (R + Real.sqrt (n : ℝ)) ^ (-t))
          ≤ (1 - ε) ^ ((n : ℝ) + t) * ((1 - ε) ^ (-((n : ℝ) + t)) *
              ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ‖kVec k.val‖ ^ (-((n : ℝ) + t))) := hmul
        _ = ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ‖kVec k.val‖ ^ (-((n : ℝ) + t)) := by
            rw [← mul_assoc, ← Real.rpow_add h1m_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    · rw [← htsum_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt h1p_pos) _)] at htsum_hi_enn
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htsum_hi_enn
      have hmul := mul_le_mul_of_nonneg_left hreal (Real.rpow_nonneg (le_of_lt h1p_pos) ((n : ℝ) + t))
      calc ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ‖kVec k.val‖ ^ (-((n : ℝ) + t))
          = (1 + ε) ^ ((n : ℝ) + t) * ((1 + ε) ^ (-((n : ℝ) + t)) *
              ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ‖kVec k.val‖ ^ (-((n : ℝ) + t))) := by
            rw [← mul_assoc, ← Real.rpow_add h1p_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (1 + ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n / t * (R - Real.sqrt (n : ℝ)) ^ (-t)) := hmul
  -- Now compare torusLaplacianZeta n t with the tail sum + finite sum over Kfin
  have hlo_lim : Tendsto (fun t : ℝ =>
      (1 - ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n * (R + Real.sqrt (n : ℝ)) ^ (-t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - ε) ^ n * ((n : ℝ) * unitBallVol n))) := by
    have h1 : ContinuousAt (fun t : ℝ => (1 - ε) ^ ((n : ℝ) + t)) 0 :=
      (Real.continuousAt_const_rpow (ne_of_gt h1m_pos)).comp (continuousAt_const.add continuousAt_id)
    have h2 : ContinuousAt (fun t : ℝ => (R + Real.sqrt (n : ℝ)) ^ (-t)) 0 :=
      (Real.continuousAt_const_rpow (ne_of_gt hRadd_pos)).comp continuousAt_neg
    have h3 : Tendsto (fun t : ℝ => (1 - ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n * (R + Real.sqrt (n : ℝ)) ^ (-t)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - ε) ^ ((n : ℝ) + 0) * ((n : ℝ) * unitBallVol n * (R + Real.sqrt (n : ℝ)) ^ (-0 : ℝ)))) :=
      (h1.continuousWithinAt.tendsto (s := Set.Ioi 0)).mul
        (tendsto_const_nhds.mul (h2.continuousWithinAt.tendsto (s := Set.Ioi 0)))
    simpa [Real.rpow_natCast] using h3
  have hhi_lim : Tendsto (fun t : ℝ =>
      t * (∑ k ∈ Kfin, ‖kVec k‖ ^ (-((n : ℝ) + t))) +
      (1 + ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n * (R - Real.sqrt (n : ℝ)) ^ (-t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 + ε) ^ n * ((n : ℝ) * unitBallVol n))) := by
    have hfin : Tendsto (fun t : ℝ => t * ∑ k ∈ Kfin, ‖kVec k‖ ^ (-((n : ℝ) + t)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * ∑ k ∈ Kfin, ‖kVec k‖ ^ (-((n : ℝ) + 0)))) := by
      apply continuousWithinAt_id.tendsto.mul
      apply tendsto_finsetSum
      intro k hk
      have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2.1
      have hkn : ‖kVec k‖ ≠ 0 := by
        intro h0
        apply hk0
        ext i
        have : (kVec k) i = 0 := by rw [norm_eq_zero.mp h0]; rfl
        exact Int.cast_eq_zero.mp this
      exact ((Real.continuousAt_const_rpow hkn).comp ((continuousAt_const.add continuousAt_id).neg)).continuousWithinAt.tendsto
    have h1 : ContinuousAt (fun t : ℝ => (1 + ε) ^ ((n : ℝ) + t)) 0 :=
      (Real.continuousAt_const_rpow (ne_of_gt h1p_pos)).comp (continuousAt_const.add continuousAt_id)
    have h2 : ContinuousAt (fun t : ℝ => (R - Real.sqrt (n : ℝ)) ^ (-t)) 0 :=
      (Real.continuousAt_const_rpow (ne_of_gt hRsub_pos)).comp continuousAt_neg
    have h3 : Tendsto (fun t : ℝ => (1 + ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n * (R - Real.sqrt (n : ℝ)) ^ (-t)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 + ε) ^ ((n : ℝ) + 0) * ((n : ℝ) * unitBallVol n * (R - Real.sqrt (n : ℝ)) ^ (-0 : ℝ)))) :=
      (h1.continuousWithinAt.tendsto (s := Set.Ioi 0)).mul
        (tendsto_const_nhds.mul (h2.continuousWithinAt.tendsto (s := Set.Ioi 0)))
    simpa [Real.rpow_natCast] using hfin.add h3
  filter_upwards [self_mem_nhdsWithin,
    hlo_lim.eventually (lt_mem_nhds (by linarith : (n : ℝ) * unitBallVol n - δ < (1 - ε) ^ n * ((n : ℝ) * unitBallVol n))),
    hhi_lim.eventually (gt_mem_nhds (by linarith : (1 + ε) ^ n * ((n : ℝ) * unitBallVol n) < (n : ℝ) * unitBallVol n + δ))] with
    t ht hlo_ev hhi_ev
  have ht_pos : 0 < t := ht
  rcases htail_bounds t ht_pos with ⟨htail_lo, htail_hi, htail_summ⟩
  -- Relate torusLaplacianZeta n t to tail sum + Kfin sum
  have hterm_eq : ∀ k : {k : Fin n → ℤ // k ≠ 0},
      (euclidNormSq k.val) ^ (-((n : ℝ) + t) / 2) = ‖kVec k.val‖ ^ (-((n : ℝ) + t)) := by
    intro k
    rw [euclidNormSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hzeta_eq : torusLaplacianZeta n t =
      ∑' k : {k : Fin n → ℤ // k ≠ 0}, ‖kVec k.val‖ ^ (-((n : ℝ) + t)) := by
    unfold torusLaplacianZeta; exact tsum_congr hterm_eq
  -- Split {k // k ≠ 0} into {k // R ≤ ‖kVec k‖} and Kfin
  let toNZ : {k : Fin n → ℤ // R ≤ ‖kVec k‖} → {k : Fin n → ℤ // k ≠ 0} :=
    fun k => ⟨k.val, fun h0 => by
      have : ‖kVec k.val‖ = 0 := by rw [h0]; simp [kVec]; rfl
      linarith [k.2]⟩
  have htoNZ_inj : Function.Injective toNZ := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : {k : Fin n → ℤ // k ≠ 0} → Fin n → ℤ) h)
  -- Summability of full sum
  let Fset : Finset {k : Fin n → ℤ // k ≠ 0} :=
    Kfin.attach.map ⟨fun (k : {x // x ∈ Kfin}) => ⟨k.val, (Finset.mem_filter.mp k.2).2.1⟩,
      fun a b h => Subtype.ext (congrArg (Subtype.val : {k : Fin n → ℤ // k ≠ 0} → Fin n → ℤ) h)⟩
  have hcompl : ∀ k : {k : Fin n → ℤ // k ≠ 0}, k ∉ Fset → ∃ k', toNZ k' = k := by
    intro k hk
    by_cases hR : R ≤ ‖kVec k.val‖
    · exact ⟨⟨k.val, hR⟩, Subtype.ext rfl⟩
    · exfalso; apply hk
      simp only [Fset, Finset.mem_map, Finset.mem_attach, true_and]
      exact ⟨⟨k.val, hKfin_mem k.val k.2 (not_le.mp hR)⟩, Subtype.ext rfl⟩
  have hfull_summ : Summable (fun k : {k : Fin n → ℤ // k ≠ 0} => ‖kVec k.val‖ ^ (-((n : ℝ) + t))) := by
    rw [← Finset.summable_compl_iff Fset]
    have hsub : ∀ x : ((Fset : Set {k : Fin n → ℤ // k ≠ 0})ᶜ : Set _), ∃ k', toNZ k' = x.val :=
      fun x => hcompl x.val x.2
    choose g hg using hsub
    have hg_inj : Function.Injective g := fun a b h => Subtype.ext (by rw [← hg a, ← hg b, h])
    exact (htail_summ.comp_injective hg_inj).congr (fun x => by
      dsimp only [Function.comp]
      have hgx : (g x).val = x.val.val := congrArg Subtype.val (hg x)
      rw [hgx])
  have hzeta_ge : ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ‖kVec k.val‖ ^ (-((n : ℝ) + t)) ≤
      torusLaplacianZeta n t := by
    rw [hzeta_eq]
    exact htail_summ.tsum_le_tsum_of_inj toNZ htoNZ_inj (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      (fun _ => le_refl _) hfull_summ
  have hzeta_le : torusLaplacianZeta n t ≤
      (∑ k ∈ Kfin, ‖kVec k‖ ^ (-((n : ℝ) + t))) +
      ∑' k : {k : Fin n → ℤ // R ≤ ‖kVec k‖}, ‖kVec k.val‖ ^ (-((n : ℝ) + t)) := by
    rw [hzeta_eq, ← hfull_summ.sum_add_tsum_compl (s := Fset)]
    have hF_eq : ∑ k ∈ Fset, ‖kVec k.val‖ ^ (-((n : ℝ) + t)) = ∑ k ∈ Kfin, ‖kVec k‖ ^ (-((n : ℝ) + t)) := by
      dsimp only [Fset]
      rw [Finset.sum_map]
      exact Finset.sum_attach Kfin (fun k => ‖kVec k‖ ^ (-((n : ℝ) + t)))
    rw [hF_eq]
    gcongr
    have hsub : ∀ x : ((Fset : Set {k : Fin n → ℤ // k ≠ 0})ᶜ : Set _), ∃ k', toNZ k' = x.val :=
      fun x => hcompl x.val x.2
    choose g hg using hsub
    have hg_inj : Function.Injective g := fun a b h => Subtype.ext (by rw [← hg a, ← hg b, h])
    exact ((htail_summ.comp_injective hg_inj).congr (fun x => by
      dsimp only [Function.comp]
      have hgx : (g x).val = x.val.val := congrArg Subtype.val (hg x)
      rw [hgx])).tsum_le_tsum_of_inj
      g hg_inj (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (fun x => by
        have hgx : (g x).val = x.val.val := congrArg Subtype.val (hg x)
        rw [hgx]) htail_summ
  have hmul_lo : (1 - ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n * (R + Real.sqrt (n : ℝ)) ^ (-t)) ≤
      t * torusLaplacianZeta n t := by
    have h1 := mul_le_mul_of_nonneg_left (le_trans htail_lo hzeta_ge) (le_of_lt ht_pos)
    have h2 : t * ((1 - ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n / t * (R + Real.sqrt (n : ℝ)) ^ (-t))) =
        (1 - ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n * (R + Real.sqrt (n : ℝ)) ^ (-t)) := by
      field_simp [ne_of_gt ht_pos]
    linarith
  have hmul_hi : t * torusLaplacianZeta n t ≤
      t * (∑ k ∈ Kfin, ‖kVec k‖ ^ (-((n : ℝ) + t))) +
      (1 + ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n * (R - Real.sqrt (n : ℝ)) ^ (-t)) := by
    have h1 := mul_le_mul_of_nonneg_left (le_trans hzeta_le (add_le_add (le_refl _) htail_hi)) (le_of_lt ht_pos)
    have h2 : t * ((1 + ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n / t * (R - Real.sqrt (n : ℝ)) ^ (-t))) =
        (1 + ε) ^ ((n : ℝ) + t) * ((n : ℝ) * unitBallVol n * (R - Real.sqrt (n : ℝ)) ^ (-t)) := by
      field_simp [ne_of_gt ht_pos]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma part1 (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun s : ℝ => (s - 1) * torusPowerZeta n s)
      (nhdsWithin 1 (Set.Ioi 1))
      (nhds (1 / ((n : ℝ) * (2 * Real.pi) ^ n) * torusWodzickiResidue n)) ∧
    Tendsto (fun s : ℝ => s * torusLaplacianZeta n s)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / (2 * Real.pi) ^ n * torusWodzickiResidue n)) ∧
    1 / (2 * Real.pi) ^ n * torusWodzickiResidue n =
      (n : ℝ) * (1 / ((n : ℝ) * (2 * Real.pi) ^ n) * torusWodzickiResidue n) ∧
    0 < torusWodzickiResidue n ∧
    (1 / (2 * Real.pi) ^ n * torusWodzickiResidue n =
      1 / ((n : ℝ) * (2 * Real.pi) ^ n) * torusWodzickiResidue n ↔ n = 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2pi_ne : (2 * Real.pi) ^ n ≠ 0 := ne_of_gt (pow_pos (by positivity) n)
  have hres1 : 1 / ((n : ℝ) * (2 * Real.pi) ^ n) * torusWodzickiResidue n = unitBallVol n := by
    unfold torusWodzickiResidue unitSphereArea
    field_simp [ne_of_gt hn_pos, h2pi_ne]
  have hres2 : 1 / (2 * Real.pi) ^ n * torusWodzickiResidue n = (n : ℝ) * unitBallVol n := by
    unfold torusWodzickiResidue unitSphereArea
    field_simp [h2pi_ne]
  have hlap := tendsto_torusLaplacianZeta n hn
  refine ⟨?_, ?_, ?_, torusWodzickiResidue_pos n hn, ?_⟩
  · rw [hres1]
    have hmap : Tendsto (fun s : ℝ => (n : ℝ) * (s - 1))
        (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun s : ℝ => (n : ℝ) * (s - 1)) 1 :=
          continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
        simpa using hc.continuousWithinAt.tendsto
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_pos hn_pos (sub_pos.mpr hs)
    have hcomp := (hlap.comp hmap).div_const (n : ℝ)
    have hlim : (n : ℝ) * unitBallVol n / (n : ℝ) = unitBallVol n := by
      field_simp [ne_of_gt hn_pos]
    rw [hlim] at hcomp
    refine hcomp.congr (fun s => ?_)
    dsimp only [Function.comp]
    have hzeta_eq : torusLaplacianZeta n ((n : ℝ) * (s - 1)) = torusPowerZeta n s := by
      unfold torusLaplacianZeta torusPowerZeta
      congr 1; ext k; congr 1; ring
    rw [hzeta_eq]
    field_simp [ne_of_gt hn_pos]
  · rw [hres2]; exact hlap
  · rw [hres1, hres2]
  · rw [hres1, hres2]
    have hVne : unitBallVol n ≠ 0 := ne_of_gt (unitBallVol_pos n)
    constructor
    · intro h
      have h1 : (n : ℝ) = 1 := by
        have : (n : ℝ) * unitBallVol n = 1 * unitBallVol n := by simpa using h
        exact mul_right_cancel₀ hVne this
      exact_mod_cast h1
    · rintro rfl; simp

end OMA.P_mo_315580

theorem OMA.solution : type_of% @OMA.S_mo_315580.main :=
  ⟨OMA.P_mo_315580.part1,
   fun _ _ hμ hL0 hL => ⟨OMA.P_mo_315580.tendsto_dixmierAvg hμ hL,
                         OMA.P_mo_315580.tendsto_specZeta hμ hL0 hL⟩,
   OMA.P_mo_315580.part3,
   OMA.P_mo_315580.part4⟩
