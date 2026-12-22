import OMAStatements.S_oeis_a123078

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private noncomputable def blockSum (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 1000, Nat.nth Nat.Prime (j + i)

private def GoodIdx (j : ℕ) : Prop :=
  1000 ∣ blockSum j

private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have hp0 : Nat.Prime (Nat.nth Nat.Prime 0) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
  have hge : 2 ≤ Nat.nth Nat.Prime 0 := hp0.two_le
  have hle : Nat.nth Nat.Prime 0 ≤ 2 := by
    rw [Nat.nth_zero]
    exact csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ Nat.prime_two
  omega

private lemma nth_prime_mod_two_of_pos {k : ℕ} (hk : 1 ≤ k) :
    Nat.nth Nat.Prime k % 2 = 1 := by
  have hpk : Nat.Prime (Nat.nth Nat.Prime k) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have hgt : 2 < Nat.nth Nat.Prime k := by
    rw [← nth_prime_zero]
    exact nth_prime_strictMono (by omega)
  rcases hpk.eq_two_or_odd with h2 | hodd
  · omega
  · exact hodd

private lemma blockSum_zero_mod_two : blockSum 0 % 2 = 1 := by
  rw [blockSum, Finset.sum_range_succ']
  simp only [zero_add, nth_prime_zero]
  have hodd : (∑ i ∈ Finset.range 999, Nat.nth Nat.Prime (i + 1)) % 2 = 1 := by
    rw [Finset.sum_nat_mod]
    have hcongr :
        (∑ i ∈ Finset.range 999, Nat.nth Nat.Prime (i + 1) % 2) =
        ∑ _i ∈ Finset.range 999, 1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact nth_prime_mod_two_of_pos (by omega)
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

private lemma not_goodIdx_zero : ¬ GoodIdx 0 := by
  intro hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hmod := congr_arg (· % 2) hm
  rw [blockSum_zero_mod_two] at hmod
  omega

private lemma pos_of_goodIdx {j : ℕ} (hj : GoodIdx j) : 1 ≤ j := by
  rcases j with _ | j
  · exact False.elim (not_goodIdx_zero hj)
  · omega

private lemma blockSum_strictMono : StrictMono blockSum := by
  intro j₁ j₂ hj
  rw [blockSum, blockSum]
  refine Finset.sum_lt_sum_of_nonempty (by simp) fun i _ => ?_
  exact nth_prime_strictMono (by omega)

private lemma isMean_iff_exists_goodIdx (m : ℕ) :
    OMA.S_oeis_a123078.IsMean m ↔ ∃ j : ℕ, GoodIdx j ∧ 1000 * m = blockSum j := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, ⟨m, hj.symm⟩, hj⟩
  · rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩

private lemma infinite_of_nth_unbounded {p : ℕ → Prop}
    (hunb : ∀ M : ℕ, ∃ k : ℕ, M < Nat.nth p k) :
    (Set.ofPred p).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x : ℕ, p x → x ≤ M := by
    refine ⟨hfin.toFinset.sup id, fun x hx => ?_⟩
    exact Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hx)
  obtain ⟨k, hk⟩ := hunb M
  have hle : Nat.nth p k ≤ M := by
    rw [Nat.nth_eq_sInf]
    set S : Set ℕ := {x | p x ∧ ∀ r < k, Nat.nth p r < x}
    rcases S.eq_empty_or_nonempty with hemp | ⟨x, hx⟩
    · simp [hemp]
    · exact le_trans (csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ hx) (hM x hx.1)
  omega

private lemma infinite_isMean_of_infinite_goodIdx (hinf : (Set.ofPred GoodIdx).Infinite) :
    (Set.ofPred OMA.S_oeis_a123078.IsMean).Infinite := by
  refine hinf.image (f := fun j => blockSum j / 1000) ?_ |>.mono ?_
  · intro j₁ hj₁ j₂ hj₂ hdiv
    dsimp only at hdiv
    obtain ⟨m₁, hm₁⟩ := hj₁
    obtain ⟨m₂, hm₂⟩ := hj₂
    have heq : blockSum j₁ = blockSum j₂ := by omega
    exact blockSum_strictMono.injective heq
  · rintro m ⟨j, hj, rfl⟩
    dsimp only
    obtain ⟨q, hq⟩ := hj
    refine ⟨j, ?_⟩
    change 1000 * (blockSum j / 1000) = blockSum j
    omega

private lemma nth_isMean_eq_div_blockSum (hinf : (Set.ofPred GoodIdx).Infinite) (k : ℕ) :
    1000 * Nat.nth OMA.S_oeis_a123078.IsMean k = blockSum (Nat.nth GoodIdx k) := by
  have hinfM : (Set.ofPred OMA.S_oeis_a123078.IsMean).Infinite :=
    infinite_isMean_of_infinite_goodIdx hinf
  let _ : DecidablePred GoodIdx := Classical.decPred GoodIdx
  let _ : DecidablePred OMA.S_oeis_a123078.IsMean := Classical.decPred OMA.S_oeis_a123078.IsMean
  induction k using Nat.strong_induction_on with
  | h k ih =>
    set jk := Nat.nth GoodIdx k
    have hjk : GoodIdx jk := Nat.nth_mem_of_infinite hinf k
    obtain ⟨mk, hmk⟩ := hjk
    have hmk_mean : OMA.S_oeis_a123078.IsMean mk := ⟨jk, hmk.symm⟩
    set ak := Nat.nth OMA.S_oeis_a123078.IsMean k
    have hak_mean : OMA.S_oeis_a123078.IsMean ak := Nat.nth_mem_of_infinite hinfM k
    obtain ⟨ja, hja⟩ := hak_mean
    have hja_bs : 1000 * ak = blockSum ja := hja
    have hja_good : GoodIdx ja := ⟨ak, hja_bs.symm⟩
    rcases lt_trichotomy (1000 * ak) (blockSum jk) with hlt | heq | hgt
    · have hja_lt : ja < jk := by
        by_contra hge
        have hle := blockSum_strictMono.monotone (Nat.not_lt.mp hge)
        omega
      set r := Nat.count GoodIdx ja
      have hr_eq : Nat.nth GoodIdx r = ja := Nat.nth_count hja_good
      have hr_lt : r < k := by
        refine (Nat.nth_strictMono hinf).lt_iff_lt.mp ?_
        simpa [hr_eq] using hja_lt
      have hih := ih r hr_lt
      rw [hr_eq, ← hja_bs] at hih
      have hak_eq : Nat.nth OMA.S_oeis_a123078.IsMean r = ak := by omega
      have hr_lt' : Nat.nth OMA.S_oeis_a123078.IsMean r < ak :=
        Nat.nth_strictMono hinfM hr_lt
      omega
    · exact heq
    · have hmk_lt : mk < ak := by omega
      set r := Nat.count OMA.S_oeis_a123078.IsMean mk
      have hr_eq : Nat.nth OMA.S_oeis_a123078.IsMean r = mk := Nat.nth_count hmk_mean
      have hr_lt : r < k := by
        refine (Nat.nth_strictMono hinfM).lt_iff_lt.mp ?_
        simpa [hr_eq] using hmk_lt
      have hih := ih r hr_lt
      rw [hr_eq, ← hmk] at hih
      have hjk_eq : Nat.nth GoodIdx r = jk := blockSum_strictMono.injective hih.symm
      have hr_lt' : Nat.nth GoodIdx r < jk := Nat.nth_strictMono hinf hr_lt
      omega

private lemma blockSum_bounds (j : ℕ) :
    1000 * Nat.nth Nat.Prime j < blockSum j ∧
      blockSum j < 1000 * Nat.nth Nat.Prime (j + 999) := by
  refine ⟨?_, ?_⟩
  · have hlt : ∑ _i ∈ Finset.range 1000, Nat.nth Nat.Prime j <
        ∑ i ∈ Finset.range 1000, Nat.nth Nat.Prime (j + i) := by
      refine Finset.sum_lt_sum (fun i _ => nth_prime_strictMono.monotone (by omega)) ?_
      exact ⟨1, by simp, nth_prime_strictMono (by omega)⟩
    simpa [blockSum] using hlt
  · have hlt : ∑ i ∈ Finset.range 1000, Nat.nth Nat.Prime (j + i) <
        ∑ _i ∈ Finset.range 1000, Nat.nth Nat.Prime (j + 999) := by
      refine Finset.sum_lt_sum
        (fun i hi => nth_prime_strictMono.monotone (by simp at hi; omega)) ?_
      exact ⟨0, by simp, nth_prime_strictMono (by omega)⟩
    simpa [blockSum] using hlt

private lemma shift_nlogn_tendsto_one (C : ℝ) (hC : 0 < C) :
    Filter.Tendsto
      (fun n : ℕ => (C * ((n - 1 : ℕ) : ℝ) * Real.log ((n - 1 : ℕ) : ℝ)) /
        (C * (n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have hratio_n : Filter.Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hsub]
    field_simp [ne_of_gt hnR]
  have hlog_div : Filter.Tendsto
      (fun n : ℕ => Real.log ((n - 1 : ℕ) : ℝ) / Real.log (n : ℝ))
      Filter.atTop (nhds 1) := by
    have hlog_r : Filter.Tendsto
        (fun n : ℕ => Real.log (((n - 1 : ℕ) : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_n
      rwa [Real.log_one] at hc
    have hlog_inf : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ))
        Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hadd : Filter.Tendsto
        (fun n : ℕ => (1 : ℝ) + Real.log (((n - 1 : ℕ) : ℝ) / (n : ℝ)) / Real.log (n : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hlog_r.div_atTop hlog_inf)
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn : Real.log (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    rw [Real.log_div (ne_of_gt hn1) (ne_of_gt hnR)]
    field_simp [hlogn]
    ring
  have hprod := hratio_n.mul hlog_div
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn : Real.log (n : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
  field_simp [ne_of_gt hC, ne_of_gt hnR, hlogn]

private lemma xlogx_ratio_tendsto_one_of_ratio_tendsto_one
    {u : ℕ → ℝ} (hu_ratio : Filter.Tendsto (fun k : ℕ => u k / (1000 * (k : ℝ)))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun k : ℕ => (u k * Real.log (u k)) / (1000 * (k : ℝ) * Real.log (k : ℝ)))
      Filter.atTop (nhds 1) := by
  have hlog_r : Filter.Tendsto (fun k : ℕ => Real.log (u k / (1000 * (k : ℝ))))
      Filter.atTop (nhds 0) := by
    have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp hu_ratio
    rwa [Real.log_one] at hc
  have hlog_inf : Filter.Tendsto (fun k : ℕ => Real.log (k : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div : Filter.Tendsto (fun k : ℕ => Real.log (u k) / Real.log (k : ℝ))
      Filter.atTop (nhds 1) := by
    have hsum : Filter.Tendsto
        (fun k : ℕ => (1 : ℝ) +
          (Real.log (u k / (1000 * (k : ℝ))) + Real.log 1000) / Real.log (k : ℝ))
        Filter.atTop (nhds 1) := by
      have hnum : Filter.Tendsto
          (fun k : ℕ => Real.log (u k / (1000 * (k : ℝ))) + Real.log 1000)
          Filter.atTop (nhds (Real.log 1000)) := by
        simpa using hlog_r.add tendsto_const_nhds
      simpa using tendsto_const_nhds.add (hnum.div_atTop hlog_inf)
    have hu_pos : ∀ᶠ k : ℕ in Filter.atTop, 0 < u k := by
      have hgt := hu_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      filter_upwards [hgt, Filter.eventually_ge_atTop 1] with k hk hk1
      have hkpos : (0 : ℝ) < 1000 * (k : ℝ) := by positivity
      have := (lt_div_iff₀ hkpos).mp hk
      linarith
    refine hsum.congr' ?_
    filter_upwards [hu_pos, Filter.eventually_ge_atTop 3] with k hup hk3
    have hkR : (0 : ℝ) < (k : ℝ) := by positivity
    have h1000k : (0 : ℝ) < 1000 * (k : ℝ) := by positivity
    have hlogk : Real.log (k : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
    rw [Real.log_div (ne_of_gt hup) (ne_of_gt h1000k),
      Real.log_mul (by norm_num) (ne_of_gt hkR)]
    field_simp [hlogk]
    ring
  have hprod := hu_ratio.mul hlog_div
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with k hk3
  have hkR : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk : Real.log (k : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
  field_simp [ne_of_gt hkR, hlogk]

private lemma ratio_tendsto_one_of_xlogx_tendsto_one
    {u v : ℕ → ℝ}
    (hu_nn : ∀ k, 0 ≤ u k)
    (hv_gt : ∀ᶠ k in Filter.atTop, 2 < v k)
    (hratio : Filter.Tendsto (fun k => (u k * Real.log (u k)) / (v k * Real.log (v k)))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun k => u k / v k) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hev := hratio.eventually (Metric.ball_mem_nhds 1 hδ)
  filter_upwards [hev, hv_gt] with k hk hvk
  rw [Real.dist_eq] at hk ⊢
  have hv_pos : 0 < v k := by linarith
  have hlogv_pos : 0 < Real.log (v k) := Real.log_pos (by linarith)
  have hvlogv_pos : 0 < v k * Real.log (v k) := mul_pos hv_pos hlogv_pos
  have hk_bounds := abs_lt.mp hk
  have hlow_q : 1 - δ < (u k * Real.log (u k)) / (v k * Real.log (v k)) := by linarith
  have hhigh_q : (u k * Real.log (u k)) / (v k * Real.log (v k)) < 1 + δ := by linarith
  have hlow_mul : (1 - δ) * (v k * Real.log (v k)) < u k * Real.log (u k) :=
    (lt_div_iff₀ hvlogv_pos).mp hlow_q
  have hhigh_mul : u k * Real.log (u k) < (1 + δ) * (v k * Real.log (v k)) :=
    (div_lt_iff₀ hvlogv_pos).mp hhigh_q
  have hu_gt_one : 1 < u k := by
    by_contra hu_le
    push Not at hu_le
    have hulogu_nonpos : u k * Real.log (u k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hu_nn k) (Real.log_nonpos (hu_nn k) hu_le)
    have hpos_lhs : 0 < (1 - δ) * (v k * Real.log (v k)) :=
      mul_pos (by linarith) hvlogv_pos
    linarith
  rw [abs_lt]
  constructor
  · by_contra hle
    push Not at hle
    have hu_le : u k ≤ (1 - ε) * v k := by
      have := (div_le_iff₀ hv_pos).mp (by linarith : u k / v k ≤ 1 - ε)
      linarith
    have huv : u k < v k := by nlinarith
    have hlogu_lt : Real.log (u k) < Real.log (v k) :=
      Real.log_lt_log (by linarith) huv
    have h1mε_pos : 0 < 1 - ε := by
      by_contra hnp
      push Not at hnp
      have : (1 - ε) * v k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hnp (le_of_lt hv_pos)
      linarith
    have hprod_lt : u k * Real.log (u k) < (1 - ε) * v k * Real.log (v k) := by
      calc
        u k * Real.log (u k) ≤ ((1 - ε) * v k) * Real.log (u k) :=
          mul_le_mul_of_nonneg_right hu_le (le_of_lt (Real.log_pos hu_gt_one))
        _ < ((1 - ε) * v k) * Real.log (v k) :=
          mul_lt_mul_of_pos_left hlogu_lt (mul_pos h1mε_pos hv_pos)
    nlinarith
  · by_contra hge
    push Not at hge
    have hu_ge : (1 + ε) * v k ≤ u k := by
      have := (le_div_iff₀ hv_pos).mp (by linarith : 1 + ε ≤ u k / v k)
      linarith
    have hvu : v k < u k := by nlinarith
    have hlogv_lt : Real.log (v k) < Real.log (u k) :=
      Real.log_lt_log hv_pos hvu
    have hprod_gt : (1 + ε) * v k * Real.log (v k) < u k * Real.log (u k) := by
      calc
        (1 + ε) * v k * Real.log (v k) < ((1 + ε) * v k) * Real.log (u k) :=
          mul_lt_mul_of_pos_left hlogv_lt (by positivity)
        _ ≤ u k * Real.log (u k) :=
          mul_le_mul_of_nonneg_right hu_ge (le_of_lt (Real.log_pos hu_gt_one))
    nlinarith

private lemma main_from_hyps
    (h₁ : Asymptotics.IsEquivalent Filter.atTop
      (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ))
      (fun k : ℕ => (k : ℝ) * Real.log (k : ℝ)))
    (h₂ : Asymptotics.IsEquivalent Filter.atTop
      (fun k : ℕ => (Nat.nth GoodIdx k : ℝ))
      (fun k : ℕ => 1000 * (k : ℝ))) :
    type_of% @OMA.S_oeis_a123078.main := by
  have _hpos := @pos_of_goodIdx
  have _hiff := @isMean_iff_exists_goodIdx
  have hg2_nz : ∀ᶠ k : ℕ in Filter.atTop, 1000 * (k : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    positivity
  have ht2 := (Asymptotics.isEquivalent_iff_tendsto_one hg2_nz).mp h₂
  have hj_atTop : Filter.Tendsto (Nat.nth GoodIdx) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    have hgt := ht2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hgt
    refine ⟨max K (b + 1), fun k hk => ?_⟩
    have hkK : K ≤ k := le_trans (le_max_left _ _) hk
    have hkb : b + 1 ≤ k := le_trans (le_max_right _ _) hk
    have hk0 : 0 < k := by omega
    have hkpos : (0 : ℝ) < 1000 * (k : ℝ) := by positivity
    have hlt := (lt_div_iff₀ hkpos).mp (hK k hkK)
    have hcast : ((b : ℕ) : ℝ) < (Nat.nth GoodIdx k : ℝ) := by
      have : ((b + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkb
      push_cast at this
      linarith
    exact le_of_lt (Nat.cast_lt.mp hcast)
  have hinf_good : (Set.ofPred GoodIdx).Infinite := by
    refine infinite_of_nth_unbounded fun M => ?_
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop_atTop.mp hj_atTop) (M + 1)
    exact ⟨k, hk k le_rfl⟩
  have hg1_nz : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) * Real.log (k : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hkR : (0 : ℝ) < (k : ℝ) := by positivity
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
    positivity
  have ht1 := (Asymptotics.isEquivalent_iff_tendsto_one hg1_nz).mp h₁
  have ht_low_p : Filter.Tendsto
      (fun k : ℕ => (Nat.nth Nat.Prime (Nat.nth GoodIdx k) : ℝ) /
        ((Nat.nth GoodIdx k : ℝ) * Real.log (Nat.nth GoodIdx k : ℝ)))
      Filter.atTop (nhds 1) := ht1.comp hj_atTop
  have hj999_atTop : Filter.Tendsto (fun k : ℕ => Nat.nth GoodIdx k + 999)
      Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_nat 999).comp hj_atTop
  have ht_high_p : Filter.Tendsto
      (fun k : ℕ => (Nat.nth Nat.Prime (Nat.nth GoodIdx k + 999) : ℝ) /
        (((Nat.nth GoodIdx k + 999 : ℕ) : ℝ) * Real.log ((Nat.nth GoodIdx k + 999 : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := ht1.comp hj999_atTop
  have ht2_999 : Filter.Tendsto
      (fun k : ℕ => ((Nat.nth GoodIdx k + 999 : ℕ) : ℝ) / (1000 * (k : ℝ)))
      Filter.atTop (nhds 1) := by
    have hadd : Filter.Tendsto
        (fun k : ℕ => (Nat.nth GoodIdx k : ℝ) / (1000 * (k : ℝ)) +
          (999 : ℝ) / (1000 * (k : ℝ)))
        Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (999 : ℝ) / (1000 * (k : ℝ)))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((Filter.tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 1000)).mpr
            tendsto_natCast_atTop_atTop)
      simpa using ht2.add h0
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkR : (0 : ℝ) < 1000 * (k : ℝ) := by positivity
    push_cast
    field_simp [ne_of_gt hkR]
  have hxlog_low := xlogx_ratio_tendsto_one_of_ratio_tendsto_one ht2
  have hxlog_high := xlogx_ratio_tendsto_one_of_ratio_tendsto_one ht2_999
  have hlow_lim : Filter.Tendsto
      (fun k : ℕ => (Nat.nth Nat.Prime (Nat.nth GoodIdx k) : ℝ) /
        (1000 * (k : ℝ) * Real.log (k : ℝ)))
      Filter.atTop (nhds 1) := by
    have hp := ht_low_p.mul hxlog_low
    rw [mul_one] at hp
    refine hp.congr' ?_
    filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop 2),
      Filter.eventually_ge_atTop 2] with k hjk hk
    have hjkR : (0 : ℝ) < (Nat.nth GoodIdx k : ℝ) := by exact_mod_cast (by omega : 0 < Nat.nth GoodIdx k)
    have hlogjk : Real.log (Nat.nth GoodIdx k : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast hjk))
    have hkR : (0 : ℝ) < (k : ℝ) := by positivity
    have hlogk : Real.log (k : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hk))
    field_simp [ne_of_gt hjkR, hlogjk, ne_of_gt hkR, hlogk]
  have hhigh_lim : Filter.Tendsto
      (fun k : ℕ => (Nat.nth Nat.Prime (Nat.nth GoodIdx k + 999) : ℝ) /
        (1000 * (k : ℝ) * Real.log (k : ℝ)))
      Filter.atTop (nhds 1) := by
    have hp := ht_high_p.mul hxlog_high
    rw [mul_one] at hp
    refine hp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hj999_gt : 1 < Nat.nth GoodIdx k + 999 := by omega
    have hjR : (0 : ℝ) < ((Nat.nth GoodIdx k + 999 : ℕ) : ℝ) := by positivity
    have hlogj : Real.log ((Nat.nth GoodIdx k + 999 : ℕ) : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast hj999_gt))
    have hkR : (0 : ℝ) < (k : ℝ) := by positivity
    have hlogk : Real.log (k : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hk))
    field_simp [ne_of_gt hjR, hlogj, ne_of_gt hkR, hlogk]
  have hmean_k : Filter.Tendsto
      (fun k : ℕ => (Nat.nth OMA.S_oeis_a123078.IsMean k : ℝ) /
        (1000 * (k : ℝ) * Real.log (k : ℝ)))
      Filter.atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hden : (0 : ℝ) < 1000 * (k : ℝ) * Real.log (k : ℝ) :=
        mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hk))
      have hb := (blockSum_bounds (Nat.nth GoodIdx k)).1
      rw [← nth_isMean_eq_div_blockSum hinf_good k] at hb
      have hbR : 1000 * (Nat.nth Nat.Prime (Nat.nth GoodIdx k) : ℝ) <
          1000 * (Nat.nth OMA.S_oeis_a123078.IsMean k : ℝ) := by exact_mod_cast hb
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hden : (0 : ℝ) < 1000 * (k : ℝ) * Real.log (k : ℝ) :=
        mul_pos (by positivity) (Real.log_pos (by exact_mod_cast hk))
      have hb := (blockSum_bounds (Nat.nth GoodIdx k)).2
      rw [← nth_isMean_eq_div_blockSum hinf_good k] at hb
      have hbR : 1000 * (Nat.nth OMA.S_oeis_a123078.IsMean k : ℝ) <
          1000 * (Nat.nth Nat.Prime (Nat.nth GoodIdx k + 999) : ℝ) := by exact_mod_cast hb
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
  have hga_nz : ∀ᶠ n : ℕ in Filter.atTop, 1000 * (n : ℝ) * Real.log (n : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hga_nz]
  have hshift := (hmean_k.comp (Filter.tendsto_sub_atTop_nat 1)).mul
    (shift_nlogn_tendsto_one 1000 (by norm_num))
  rw [mul_one] at hshift
  refine hshift.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  simp only [Function.comp_apply, Pi.div_apply, OMA.S_oeis_a123078.a]
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hlogn1 : Real.log ((n - 1 : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n - 1)))
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn : Real.log (n : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
  field_simp [ne_of_gt hn1, hlogn1, ne_of_gt hnR, hlogn]

namespace OMA.R_oeis_a123078_R1

/-- Prime Number Theorem in index form: the k-th prime is asymptotic to k log k. -/
def H1 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ))
    (fun k : ℕ => (k : ℝ) * Real.log (k : ℝ))

/-- Asymptotic density 1/1000 of starting indices j whose block of 1000 consecutive primes sums to a multiple of 1000. -/
def H2 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun k : ℕ =>
      (Nat.nth (fun j : ℕ => 1000 ∣ ∑ i ∈ Finset.range 1000, Nat.nth Nat.Prime (j + i)) k : ℝ))
    (fun k : ℕ => 1000 * (k : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a123078.main :=
  main_from_hyps

private lemma converse_H2_from_H1_and_main
    (h₁ : H1) (hmain : type_of% @OMA.S_oeis_a123078.main) : H2 := by
  have hga_nz : ∀ᶠ n : ℕ in Filter.atTop, 1000 * (n : ℝ) * Real.log (n : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    positivity
  have hta := (Asymptotics.isEquivalent_iff_tendsto_one hga_nz).mp hmain
  have hinf_mean : (Set.ofPred OMA.S_oeis_a123078.IsMean).Infinite := by
    refine infinite_of_nth_unbounded fun M => ?_
    have hgt := hta.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hgt
    set n := max (max N 3) (M + 1)
    have hnN : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn3 : 3 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have hnM : M + 1 ≤ n := le_max_right _ _
    have hlog : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      refine Real.log_le_log (Real.exp_pos 1) ?_
      have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hden : (0 : ℝ) < 1000 * (n : ℝ) * Real.log (n : ℝ) := by positivity
    have hlt := (lt_div_iff₀ hden).mp (hN n hnN)
    have hcast : ((M : ℕ) : ℝ) < (OMA.S_oeis_a123078.a n : ℝ) := by
      have : ((M + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnM
      push_cast at this
      nlinarith
    exact ⟨n - 1, Nat.cast_lt.mp hcast⟩
  have hinf_good : (Set.ofPred GoodIdx).Infinite := by
    have hsub : Set.ofPred OMA.S_oeis_a123078.IsMean ⊆
        (fun j => blockSum j / 1000) '' Set.ofPred GoodIdx := by
      intro m ⟨j, hj⟩
      have hj_bs : 1000 * m = blockSum j := hj
      refine ⟨j, ⟨m, hj_bs.symm⟩, ?_⟩
      dsimp only
      omega
    exact (hinf_mean.mono hsub).of_image _
  have hj_strict : StrictMono (Nat.nth GoodIdx) := Nat.nth_strictMono hinf_good
  have hj_atTop : Filter.Tendsto (Nat.nth GoodIdx) Filter.atTop Filter.atTop :=
    hj_strict.tendsto_atTop
  have hg1_nz : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) * Real.log (k : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hkR : (0 : ℝ) < (k : ℝ) := by positivity
    have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
    positivity
  have ht1 := (Asymptotics.isEquivalent_iff_tendsto_one hg1_nz).mp h₁
  have ht_low_p := ht1.comp hj_atTop
  have hj999_atTop : Filter.Tendsto (fun k : ℕ => Nat.nth GoodIdx k + 999)
      Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_nat 999).comp hj_atTop
  have ht_high_p := ht1.comp hj999_atTop
  have hj999_equiv : Filter.Tendsto
      (fun k : ℕ =>
        (((Nat.nth GoodIdx k + 999 : ℕ) : ℝ) * Real.log ((Nat.nth GoodIdx k + 999 : ℕ) : ℝ)) /
          ((Nat.nth GoodIdx k : ℝ) * Real.log (Nat.nth GoodIdx k : ℝ)))
      Filter.atTop (nhds 1) := by
    have hr_j : Filter.Tendsto
        (fun k : ℕ => ((Nat.nth GoodIdx k + 999 : ℕ) : ℝ) / (Nat.nth GoodIdx k : ℝ))
        Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (999 : ℝ) / (Nat.nth GoodIdx k : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hj_atTop)
      have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) + (999 : ℝ) / (Nat.nth GoodIdx k : ℝ))
          Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.add h0
      refine h1.congr' ?_
      filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop 1)] with k hjk
      have hjR : (0 : ℝ) < (Nat.nth GoodIdx k : ℝ) := Nat.cast_pos.mpr hjk
      push_cast
      field_simp [ne_of_gt hjR]
    have hlog_r : Filter.Tendsto
        (fun k : ℕ => Real.log (((Nat.nth GoodIdx k + 999 : ℕ) : ℝ) / (Nat.nth GoodIdx k : ℝ)))
        Filter.atTop (nhds 0) := by
      have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp hr_j
      rwa [Real.log_one] at hc
    have hlog_inf : Filter.Tendsto (fun k : ℕ => Real.log (Nat.nth GoodIdx k : ℝ))
        Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hj_atTop)
    have hlog_div : Filter.Tendsto
        (fun k : ℕ => Real.log ((Nat.nth GoodIdx k + 999 : ℕ) : ℝ) /
          Real.log (Nat.nth GoodIdx k : ℝ))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto
          (fun k : ℕ => (1 : ℝ) +
            Real.log (((Nat.nth GoodIdx k + 999 : ℕ) : ℝ) / (Nat.nth GoodIdx k : ℝ)) /
              Real.log (Nat.nth GoodIdx k : ℝ))
          Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.add (hlog_r.div_atTop hlog_inf)
      refine h1.congr' ?_
      filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop 2)] with k hjk
      have hjR : (0 : ℝ) < (Nat.nth GoodIdx k : ℝ) := by exact_mod_cast (by omega : 0 < Nat.nth GoodIdx k)
      have hj999R : (0 : ℝ) < ((Nat.nth GoodIdx k + 999 : ℕ) : ℝ) := by positivity
      have hlogj : Real.log (Nat.nth GoodIdx k : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast hjk))
      rw [Real.log_div (ne_of_gt hj999R) (ne_of_gt hjR)]
      field_simp [hlogj]
      ring
    have hp := hr_j.mul hlog_div
    rw [mul_one] at hp
    refine hp.congr' ?_
    filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop 2)] with k hjk
    have hjR : (0 : ℝ) < (Nat.nth GoodIdx k : ℝ) := by exact_mod_cast (by omega : 0 < Nat.nth GoodIdx k)
    have hlogj : Real.log (Nat.nth GoodIdx k : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast hjk))
    field_simp [ne_of_gt hjR, hlogj]
  have ha_over_jlogj : Filter.Tendsto
      (fun k : ℕ => (Nat.nth OMA.S_oeis_a123078.IsMean k : ℝ) /
        ((Nat.nth GoodIdx k : ℝ) * Real.log (Nat.nth GoodIdx k : ℝ)))
      Filter.atTop (nhds 1) := by
    have hhigh_j : Filter.Tendsto
        (fun k : ℕ => (Nat.nth Nat.Prime (Nat.nth GoodIdx k + 999) : ℝ) /
          ((Nat.nth GoodIdx k : ℝ) * Real.log (Nat.nth GoodIdx k : ℝ)))
        Filter.atTop (nhds 1) := by
      have hp := ht_high_p.mul hj999_equiv
      rw [mul_one] at hp
      refine hp.congr' ?_
      filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop 2)] with k hjk
      simp only [Function.comp_apply, Pi.div_apply]
      have hj999R : (0 : ℝ) < ((Nat.nth GoodIdx k + 999 : ℕ) : ℝ) := by positivity
      have hlog999 : Real.log ((Nat.nth GoodIdx k + 999 : ℕ) : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.nth GoodIdx k + 999)))
      have hjR : (0 : ℝ) < (Nat.nth GoodIdx k : ℝ) := by exact_mod_cast (by omega : 0 < Nat.nth GoodIdx k)
      have hlogj : Real.log (Nat.nth GoodIdx k : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by exact_mod_cast hjk))
      field_simp [ne_of_gt hj999R, hlog999, ne_of_gt hjR, hlogj]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low_p hhigh_j ?_ ?_
    · filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop 2)] with k hjk
      have hden : (0 : ℝ) < (Nat.nth GoodIdx k : ℝ) * Real.log (Nat.nth GoodIdx k : ℝ) :=
        mul_pos (by exact_mod_cast (by omega : 0 < Nat.nth GoodIdx k))
          (Real.log_pos (by exact_mod_cast hjk))
      have hb := (blockSum_bounds (Nat.nth GoodIdx k)).1
      rw [← nth_isMean_eq_div_blockSum hinf_good k] at hb
      have hbR : 1000 * (Nat.nth Nat.Prime (Nat.nth GoodIdx k) : ℝ) <
          1000 * (Nat.nth OMA.S_oeis_a123078.IsMean k : ℝ) := by exact_mod_cast hb
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
    · filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop 2)] with k hjk
      have hden : (0 : ℝ) < (Nat.nth GoodIdx k : ℝ) * Real.log (Nat.nth GoodIdx k : ℝ) :=
        mul_pos (by exact_mod_cast (by omega : 0 < Nat.nth GoodIdx k))
          (Real.log_pos (by exact_mod_cast hjk))
      have hb := (blockSum_bounds (Nat.nth GoodIdx k)).2
      rw [← nth_isMean_eq_div_blockSum hinf_good k] at hb
      have hbR : 1000 * (Nat.nth OMA.S_oeis_a123078.IsMean k : ℝ) <
          1000 * (Nat.nth Nat.Prime (Nat.nth GoodIdx k + 999) : ℝ) := by exact_mod_cast hb
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
  have ha_over_1000k : Filter.Tendsto
      (fun k : ℕ => (Nat.nth OMA.S_oeis_a123078.IsMean k : ℝ) /
        ((1000 * (k : ℝ)) * Real.log (1000 * (k : ℝ))))
      Filter.atTop (nhds 1) := by
    have hta_shift := (hta.comp (Filter.tendsto_add_atTop_nat 1)).mul
      ((shift_nlogn_tendsto_one 1000 (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1))
    -- simpler: directly relate a(k + 1) / (1000 k log (1000 k)) via hta at k + 1
    clear hta_shift
    have hta1 := hta.comp (Filter.tendsto_add_atTop_nat 1)
    have h1000k_ratio : Filter.Tendsto
        (fun k : ℕ => (1000 * ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) /
          ((1000 * (k : ℝ)) * Real.log (1000 * (k : ℝ))))
        Filter.atTop (nhds 1) := by
      have hr : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (k : ℝ))
          Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) + (1 : ℝ) / (k : ℝ))
            Filter.atTop (nhds 1) := by
          have hd : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hd
        refine h0.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        push_cast
        field_simp [ne_of_gt hkR]
      have hlog1 : Filter.Tendsto
          (fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ) / Real.log (1000 * (k : ℝ)))
          Filter.atTop (nhds 1) := by
        have hlog_r : Filter.Tendsto
            (fun k : ℕ => Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)))
            Filter.atTop (nhds 0) := by
          have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
          rwa [Real.log_one] at hc
        have hlog_inf : Filter.Tendsto (fun k : ℕ => Real.log (1000 * (k : ℝ)))
            Filter.atTop Filter.atTop :=
          Real.tendsto_log_atTop.comp
            ((Filter.tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 1000)).mpr
              tendsto_natCast_atTop_atTop)
        have hnum : Filter.Tendsto
            (fun k : ℕ => Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) - Real.log 1000)
            Filter.atTop (nhds (-Real.log 1000)) := by
          simpa using hlog_r.sub tendsto_const_nhds
        have hsum : Filter.Tendsto
            (fun k : ℕ => (1 : ℝ) +
              (Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) - Real.log 1000) /
                Real.log (1000 * (k : ℝ)))
            Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.add (hnum.div_atTop hlog_inf)
        refine hsum.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hk1le : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
        have hkR : (0 : ℝ) < (k : ℝ) := by linarith
        have hk1R : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hlog1000k : Real.log (1000 * (k : ℝ)) ≠ 0 :=
          ne_of_gt (Real.log_pos (by linarith))
        rw [Real.log_div (ne_of_gt hk1R) (ne_of_gt hkR),
          Real.log_mul (by norm_num) (ne_of_gt hkR)]
        field_simp [hlog1000k]
        ring
      have hp := hr.mul hlog1
      rw [mul_one] at hp
      refine hp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk1le : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hkR : (0 : ℝ) < (k : ℝ) := by linarith
      have hlog1000k : Real.log (1000 * (k : ℝ)) ≠ 0 :=
        ne_of_gt (Real.log_pos (by linarith))
      field_simp [ne_of_gt hkR, hlog1000k]
    have hp := hta1.mul h1000k_ratio
    rw [mul_one] at hp
    refine hp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    simp only [Function.comp_apply, Pi.div_apply, OMA.S_oeis_a123078.a, Nat.add_sub_cancel]
    have hk1le : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hk1R : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlogk1 : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1)))
    have hkR : (0 : ℝ) < (k : ℝ) := by linarith
    have hlog1000k : Real.log (1000 * (k : ℝ)) ≠ 0 :=
      ne_of_gt (Real.log_pos (by linarith))
    field_simp [ne_of_gt hk1R, hlogk1, ne_of_gt hkR, hlog1000k]
  have hxlog_j : Filter.Tendsto
      (fun k : ℕ => ((Nat.nth GoodIdx k : ℝ) * Real.log (Nat.nth GoodIdx k : ℝ)) /
        ((1000 * (k : ℝ)) * Real.log (1000 * (k : ℝ))))
      Filter.atTop (nhds 1) := by
    have hdiv := ha_over_1000k.div ha_over_jlogj one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop 2),
      Filter.eventually_ge_atTop 2] with k hjk hk
    simp only [Pi.div_apply]
    have ha_pos : (0 : ℝ) < (Nat.nth OMA.S_oeis_a123078.IsMean k : ℝ) := by
      have hb := (blockSum_bounds (Nat.nth GoodIdx k)).1
      rw [← nth_isMean_eq_div_blockSum hinf_good k] at hb
      have hp_pos : 0 < Nat.nth Nat.Prime (Nat.nth GoodIdx k) :=
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos
      exact Nat.cast_pos.mpr (by omega)
    have hjR : (0 : ℝ) < (Nat.nth GoodIdx k : ℝ) := by exact_mod_cast (by omega : 0 < Nat.nth GoodIdx k)
    have hlogj : Real.log (Nat.nth GoodIdx k : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast hjk))
    have hk1le : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hkR : (0 : ℝ) < (k : ℝ) := by linarith
    have hlog1000k : Real.log (1000 * (k : ℝ)) ≠ 0 :=
      ne_of_gt (Real.log_pos (by linarith))
    field_simp [ne_of_gt ha_pos, ne_of_gt hjR, hlogj, ne_of_gt hkR, hlog1000k]
  have hg2_nz : ∀ᶠ k : ℕ in Filter.atTop, 1000 * (k : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    positivity
  rw [H2, Asymptotics.isEquivalent_iff_tendsto_one hg2_nz]
  refine ratio_tendsto_one_of_xlogx_tendsto_one (fun k => Nat.cast_nonneg _) ?_ hxlog_j
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hkR : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  linarith

end OMA.R_oeis_a123078_R1
