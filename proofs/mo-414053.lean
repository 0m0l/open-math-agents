import OMAStatements.S_mo_414053

open OMA.S_mo_414053
open MeasureTheory Set ENNReal
open scoped NNReal

noncomputable def mo414053_wave (s t : ℝ) : ℂ :=
  Complex.exp (-((s : ℂ) * (t : ℂ)) * Complex.I)

lemma mo414053_wave_norm (s t : ℝ) : ‖mo414053_wave s t‖ = 1 := by
  simpa [mo414053_wave] using Complex.norm_exp_ofReal_mul_I (-(s * t))

lemma mo414053_wave_integral (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) (a : ℝ) :
    1 / 2 ≤ ‖∫ t in Ico a (a + 1), mo414053_wave s t‖ := by
  let J := Ico a (a + 1)
  have hJ : volume J = 1 := by simp [J, Real.volume_Ico]
  have hc : Continuous (mo414053_wave s) := by
    unfold mo414053_wave
    fun_prop
  have hw : IntegrableOn (fun t => mo414053_wave s (t - a)) J :=
    (hc.comp (continuous_id.sub continuous_const)).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hfactor (t : ℝ) :
      mo414053_wave s t = mo414053_wave s a * mo414053_wave s (t - a) := by
    unfold mo414053_wave
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  change 1 / 2 ≤ ‖∫ t in J, mo414053_wave s t‖
  rw [show mo414053_wave s = (fun t => mo414053_wave s a * mo414053_wave s (t - a)) from
    funext hfactor, integral_const_mul, norm_mul, mo414053_wave_norm, one_mul]
  have hlo : (1 / 2 : ℝ) ≤ ∫ t in J, (mo414053_wave s (t - a)).re := by
    have hconst : Integrable (fun _ : ℝ => (1 / 2 : ℝ)) (volume.restrict J) :=
      integrableOn_const (by rw [hJ]; simp)
    have hJreal : (volume.restrict J).real univ = 1 := by
      simp [Measure.real, hJ]
    have hle : (fun _ : ℝ => (1 / 2 : ℝ)) ≤ᵐ[volume.restrict J]
        (fun t => (mo414053_wave s (t - a)).re) := by
      change ∀ᵐ t ∂volume.restrict J, (1 / 2 : ℝ) ≤ (mo414053_wave s (t - a)).re
      rw [ae_restrict_iff' (show MeasurableSet J from measurableSet_Ico)]
      filter_upwards with t ht
      have ht' : 0 ≤ t - a ∧ t - a ≤ 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hprod : 0 ≤ s * (t - a) ∧ s * (t - a) ≤ 1 :=
        ⟨mul_nonneg hs.1 ht'.1, by nlinarith [mul_le_mul hs.2.le ht'.2 ht'.1 zero_le_one]⟩
      have hre : (mo414053_wave s (t - a)).re = Real.cos (-(s * (t - a))) := by
        simp [mo414053_wave, Complex.exp_re,
          Complex.mul_re, Complex.mul_im]
      rw [hre]
      have hsq : (s * (t - a)) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hprod.1 (sub_nonneg.mpr hprod.2)]
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := -(s * (t - a)))]
    simpa [integral_const, hJreal] using
      integral_mono_ae hconst (Complex.reCLM.integrable_comp hw) hle
  change (1 / 2 : ℝ) ≤ ∫ t in J, Complex.reCLM (mo414053_wave s (t - a)) at hlo
  rw [Complex.reCLM.integral_comp_comm hw] at hlo
  exact hlo.trans (Complex.re_le_norm _)

lemma mo414053_fourier_growth {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {p : ℝ} (hp : 1 < p) {C : ℝ≥0}
    (hC : ∀ f : ℝ → X, Integrable f → MemLp f (ENNReal.ofReal p) →
      eLpNorm (fourierT f) (ENNReal.ofReal (p / (p - 1))) volume ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume)
    {n : ℕ} {D : ℝ} (hD : 0 ≤ D) (x : ℕ → X)
    (hx : ∀ i < n, ‖x i‖ ≤ D)
    (hlo : ∀ a : ℕ → ℂ, (∑ i ∈ Finset.range n, ‖a i‖) ≤
      ‖∑ i ∈ Finset.range n, a i • x i‖) :
    (n : ℝ) / 2 ≤ (C : ℝ) * (D * (n : ℝ) ^ (1 / p)) := by
  classical
  let J := fun i : ℕ => Ico (i : ℝ) ((i : ℝ) + 1)
  let f := fun t : ℝ => ∑ i ∈ Finset.range n, (J i).indicator (fun _ => x i) t
  have hmJ (i : ℕ) : MeasurableSet (J i) := measurableSet_Ico
  have hJ (i : ℕ) : volume (J i) = 1 := by simp [J, Real.volume_Ico]
  have hfi : Integrable f := by
    refine integrable_finsetSum _ (fun i _ => (integrable_indicator_iff (hmJ i)).2 ?_)
    exact integrableOn_const (by rw [hJ]; simp)
  have hfp : MemLp f (ENNReal.ofReal p) := by
    have hsum (S : Finset ℕ) : MemLp
        (fun t => ∑ i ∈ S, (J i).indicator (fun _ => x i) t) (ENNReal.ofReal p) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        simp only [Finset.sum_insert hi]
        exact (memLp_indicator_const _ (hmJ i) (x i)
          (Or.inr (by rw [hJ]; simp))).add ih
    exact hsum _
  have hfn (t : ℝ) : ‖f t‖ ≤ ‖(Ico (0 : ℝ) (n : ℝ)).indicator (fun _ => D) t‖ := by
    by_cases h : ∃ i < n, t ∈ J i
    · obtain ⟨i, hi, ht⟩ := h
      have ht' : t ∈ Ico (0 : ℝ) (n : ℝ) := by
        change (i : ℝ) ≤ t ∧ t < (i : ℝ) + 1 at ht
        exact ⟨(Nat.cast_nonneg i).trans ht.1, ht.2.trans_le (by exact_mod_cast hi)⟩
      rw [indicator_of_mem ht', Real.norm_eq_abs, abs_of_nonneg hD]
      have hfi' : f t = x i := by
        refine (Finset.sum_eq_single i (fun j hj hji => indicator_of_notMem ?_ _)
          (fun h => False.elim (h (Finset.mem_range.mpr hi)))).trans (indicator_of_mem ht _)
        intro htj
        change (i : ℝ) ≤ t ∧ t < (i : ℝ) + 1 at ht
        change (j : ℝ) ≤ t ∧ t < (j : ℝ) + 1 at htj
        rcases lt_or_gt_of_ne hji with hij | hij
        · exact htj.2.not_ge ((by exact_mod_cast hij : (j : ℝ) + 1 ≤ i).trans ht.1)
        · exact ht.2.not_ge ((by exact_mod_cast hij : (i : ℝ) + 1 ≤ j).trans htj.1)
      rw [hfi']
      exact hx i hi
    · have hzero : f t = 0 := Finset.sum_eq_zero (fun i hi =>
        indicator_of_notMem (fun ht => h ⟨i, Finset.mem_range.mp hi, ht⟩) _)
      rw [hzero, norm_zero]
      exact norm_nonneg _
  have hFourier (s : ℝ) : fourierT f s =
      ∑ i ∈ Finset.range n, (∫ t in J i, mo414053_wave s t) • x i := by
    have hc : Continuous (mo414053_wave s) := by
      unfold mo414053_wave
      fun_prop
    have hi (i : ℕ) : IntegrableOn (mo414053_wave s) (J i) :=
      hc.integrableOn_Icc.mono_set Ico_subset_Icc_self
    have hpoint (i : ℕ) (t : ℝ) :
        mo414053_wave s t • (J i).indicator (fun _ => x i) t =
          (J i).indicator (fun u => mo414053_wave s u • x i) t := by
      by_cases ht : t ∈ J i <;> simp [ht]
    change (∫ t, mo414053_wave s t • f t) = _
    simp only [f, Finset.smul_sum, hpoint]
    rw [integral_finsetSum _ (fun i _ => (integrable_indicator_iff (hmJ i)).2
      ((hi i).smul_const (x i)))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (hmJ i), integral_smul_const]
  have hout (s : ℝ) : ‖(Ico (0 : ℝ) 1).indicator (fun _ => (n : ℝ) / 2) s‖ ≤
      ‖fourierT f s‖ := by
    by_cases hs : s ∈ Ico (0 : ℝ) 1
    · rw [indicator_of_mem hs, Real.norm_eq_abs, abs_of_nonneg (by positivity), hFourier]
      refine le_trans ?_ (hlo _)
      calc
        (n : ℝ) / 2 = ∑ _i ∈ Finset.range n, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => mo414053_wave_integral s hs i)
    · rw [indicator_of_notMem hs, norm_zero]
      exact norm_nonneg _
  have h := (eLpNorm_mono hout).trans
    ((hC f hfi hfp).trans (mul_le_mul_right (eLpNorm_mono hfn) _))
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp)
  rw [eLpNorm_indicator_const measurableSet_Ico (by positivity) (by simp),
      eLpNorm_indicator_const measurableSet_Ico (by positivity) (by simp)] at h
  have hu : volume (Ico (0 : ℝ) 1) = 1 := by simp [Real.volume_Ico]
  have hv : volume (Ico (0 : ℝ) (n : ℝ)) = n := by simp [Real.volume_Ico]
  rw [hu, hv, one_rpow, mul_one, toReal_ofReal hp0.le] at h
  have hreal := (toReal_le_toReal (by finiteness) (by finiteness)).2 h
  simpa [toReal_mul, ← toReal_rpow, Real.norm_eq_abs, abs_of_nonneg hD,
    abs_of_nonneg (show 0 ≤ (n : ℝ) / 2 by positivity)] using hreal

lemma mo414053_no_fourier_of_uniform_l1 {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {D : ℝ} (hD : 0 ≤ D)
    (hX : ∀ n : ℕ, ∃ x : ℕ → X, (∀ i < n, ‖x i‖ ≤ D) ∧
      ∀ a : ℕ → ℂ, (∑ i ∈ Finset.range n, ‖a i‖) ≤
        ‖∑ i ∈ Finset.range n, a i • x i‖)
    {p : ℝ} (hp : 1 < p) : ¬ HasFourierType X p := by
  rintro ⟨C, hC⟩
  let q := 1 - 1 / p
  let B := 2 * (C : ℝ) * D + 1
  have hq : 0 < q := by
    dsimp [q]
    have hp0 : 0 < p := by linarith
    have := (div_lt_iff₀ hp0).2 (by simpa using hp : (1 : ℝ) < 1 * p)
    linarith
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (B ^ (1 / q))
  have hn0 : 0 < (n : ℝ) := (Real.rpow_pos_of_pos hB _).trans hn
  have hgt := Real.rpow_lt_rpow (Real.rpow_nonneg hB.le _) hn hq
  rw [← Real.rpow_mul hB.le, one_div_mul_cancel hq.ne', Real.rpow_one] at hgt
  obtain ⟨x, hx, hlo⟩ := hX n
  have h := mo414053_fourier_growth hp hC hD x hx hlo
  change B < (n : ℝ) ^ (1 - 1 / p) at hgt
  rw [Real.rpow_sub hn0, Real.rpow_one, lt_div_iff₀ (Real.rpow_pos_of_pos hn0 _)] at hgt
  dsimp [B] at hgt
  nlinarith [Real.rpow_pos_of_pos hn0 (1 / p)]

def mo414053_sparse (g : ℕ → ℕ) : ℕ → Finset ℕ → Prop
  | 0, s => s.card ≤ 2
  | d + 1, s => ∃ (n : ℕ) (u : ℕ → Finset ℕ),
      (∀ i ∈ s, n ≤ g i) ∧ (∀ j < n, mo414053_sparse g d (u j)) ∧
        s ⊆ (Finset.range n).biUnion u

lemma mo414053_sparse_mono {g : ℕ → ℕ} {d : ℕ} {s t : Finset ℕ} (h : s ⊆ t) :
    mo414053_sparse g d t → mo414053_sparse g d s := by
  cases d with
  | zero =>
    exact fun ht => (Finset.card_le_card h).trans ht
  | succ d =>
    rintro ⟨n, u, hn, hu, ht⟩
    exact ⟨n, u, fun i hi => hn i (h hi), hu, h.trans ht⟩

lemma mo414053_sum_sparse_union {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {s : Finset ℕ} {n : ℕ} {u : ℕ → Finset ℕ} (hs : s ⊆ (Finset.range n).biUnion u) :
    ∑ i ∈ s, w i ≤ ∑ j ∈ Finset.range n, ∑ i ∈ u j, w i := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hw i)).trans ?_
  generalize Finset.range n = v
  induction v using Finset.induction_on with
  | empty => simp
  | insert j v hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    calc
      ∑ i ∈ u j ∪ v.biUnion u, w i ≤
          (∑ i ∈ u j, w i) + ∑ i ∈ v.biUnion u, w i := by
        have hd : Disjoint (u j) (v.biUnion u \ u j) := by
          exact Finset.disjoint_left.mpr (fun k hk hz => (Finset.mem_sdiff.mp hz).2 hk)
        have heq : u j ∪ (v.biUnion u \ u j) = u j ∪ v.biUnion u := by
          ext i
          simp
        rw [← heq, Finset.sum_union hd]
        exact add_le_add_right
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => hw i)) _
      _ ≤ _ := add_le_add_right ih _

lemma mo414053_small_mass (g : ℕ → ℕ) (hg : Monotone g) (d : ℕ) (L : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (U : ℕ) (w : ℕ → ℝ), L ≤ U ∧ (∀ i, 0 ≤ w i) ∧
      (∀ i, w i ≠ 0 → L ≤ i ∧ i < U) ∧
      (∑ i ∈ Finset.range U, w i) = 1 ∧
      ∀ s, mo414053_sparse g d s → (∑ i ∈ s, w i) ≤ ε := by
  classical
  induction d generalizing L ε with
  | zero =>
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    have hM0 : 0 < (M : ℝ) := (div_pos (by norm_num) hε).trans hM
    let w : ℕ → ℝ := fun i => if i ∈ Finset.Ico L (L + M) then (1 : ℝ) / M else 0
    refine ⟨L + M, w, by omega, ?_, ?_, ?_, ?_⟩
    · intro i
      unfold w
      split <;> positivity
    · intro i hi
      have hm : i ∈ Finset.Ico L (L + M) := by
        by_contra hm
        exact hi (if_neg hm)
      exact Finset.mem_Ico.mp hm
    · have hsub : Finset.Ico L (L + M) ⊆ Finset.range (L + M) :=
        fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
      simp only [w, ← Finset.sum_filter]
      have heq : (Finset.range (L + M)).filter (· ∈ Finset.Ico L (L + M)) =
          Finset.Ico L (L + M) := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun hi => ⟨hsub hi, hi⟩⟩
      rw [heq]
      simp [Nat.card_Ico, hM0.ne']
    · intro s hs
      have hs' : (s.card : ℝ) ≤ 2 := by exact_mod_cast (show s.card ≤ 2 from hs)
      calc
        ∑ i ∈ s, w i ≤ ∑ _i ∈ s, (1 : ℝ) / M := by
          apply Finset.sum_le_sum
          intro i _
          unfold w
          split
          · rfl
          · positivity
        _ = (s.card : ℝ) / M := by simp [div_eq_mul_inv]
        _ ≤ ε := (div_le_iff₀ hM0).2 (hs'.trans (le_of_lt (by
          have := (div_lt_iff₀ hε).1 hM
          linarith)))
  | succ d ih =>
    let δ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hden (a : ℕ) : 0 < (g a : ℝ) + 1 := by positivity
    have he (a : ℕ) : 0 < δ / ((g a : ℝ) + 1) := div_pos hδ (hden a)
    choose U w hU hw hsupp hsum hsmall using
      fun a : ℕ => ih a (δ / ((g a : ℝ) + 1)) (he a)
    let A : ℕ → ℕ := Nat.rec L (fun _ a => U a)
    have hA0 : A 0 = L := rfl
    have hAs (j : ℕ) : A (j + 1) = U (A j) := rfl
    have hA : Monotone A := monotone_nat_of_le_succ (fun j => by rw [hAs]; exact hU _)
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
    have hM0 : 0 < (M : ℝ) := (div_pos (by norm_num) hδ).trans hM
    have hMδ : 1 < (M : ℝ) * δ := (div_lt_iff₀ hδ).1 hM
    let W : ℕ → ℝ := fun i => (∑ j ∈ Finset.range M, w (A j) i) / M
    have hW (i : ℕ) : 0 ≤ W i :=
      div_nonneg (Finset.sum_nonneg (fun j _ => hw (A j) i)) hM0.le
    have htot (j : ℕ) : (∑ i ∈ Finset.range (A (j+1)), w (A j) i) = 1 := by
      rw [hAs, hsum]
    have hpiece (j : ℕ) (hj : j < M) :
        (∑ i ∈ Finset.range (A M), w (A j) i) = 1 := by
      rw [← htot j]
      symm
      refine Finset.sum_subset (Finset.range_mono (hA (show j + 1 ≤ M by omega))) (fun i _ hi => ?_)
      by_contra h
      exact hi (Finset.mem_range.mpr (by rw [hAs]; exact (hsupp _ _ h).2))
    have hacross (s : Finset ℕ) :
        (∑ i ∈ s, W i) = (∑ j ∈ Finset.range M, ∑ i ∈ s, w (A j) i) / M := by
      simp only [W, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm]
    refine ⟨A M, W, hA (Nat.zero_le M), hW, ?_, ?_, ?_⟩
    · intro i hi
      have hx : ∃ j < M, w (A j) i ≠ 0 := by
        by_contra! h
        exact hi (by simp [W, Finset.sum_eq_zero (fun j hj => h j (Finset.mem_range.mp hj))])
      obtain ⟨j, hj, hj'⟩ := hx
      obtain ⟨hlo, hhi⟩ := hsupp _ _ hj'
      exact ⟨(hA (Nat.zero_le j)).trans hlo, (by rw [← hAs] at hhi; exact hhi.trans_le (hA (show j + 1 ≤ M by omega)))⟩
    · rw [hacross]
      have hsum' := Finset.sum_congr (rfl : Finset.range M = Finset.range M)
        (fun j hj => hpiece j (Finset.mem_range.mp hj))
      rw [hsum']
      simp [hM0.ne']
    · rintro s ⟨n, u, hn, hu, hsu⟩
      by_cases hex : ∃ j, j < M ∧ ∃ i ∈ s, w (A j) i ≠ 0
      · let j₀ := Nat.find hex
        obtain ⟨hj₀, i₀, hi₀, hwi₀⟩ := Nat.find_spec hex
        have hbound (j : ℕ) (hj : j < M) : (∑ i ∈ s, w (A j) i) ≤
            δ + if j = j₀ then 1 else 0 := by
          rcases lt_trichotomy j j₀ with hjlt | hjeq | hjgt
          · have hz : ∀ i ∈ s, w (A j) i = 0 := by
              intro i hi
              by_contra h
              exact Nat.find_min hex hjlt ⟨hj, i, hi, h⟩
            rw [Finset.sum_eq_zero hz, if_neg hjlt.ne]
            linarith
          · rw [if_pos hjeq]
            have hle : (∑ i ∈ s, w (A j) i) ≤ 1 := by
              rw [← htot j]
              calc
                ∑ i ∈ s, w (A j) i =
                    ∑ i ∈ s ∩ Finset.range (A (j+1)), w (A j) i := by
                  symm
                  apply Finset.sum_subset Finset.inter_subset_left
                  intro i hi hin
                  by_contra h
                  exact hin (Finset.mem_inter.mpr ⟨hi, Finset.mem_range.mpr
                    (by rw [hAs]; exact (hsupp _ _ h).2)⟩)
                _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                  (fun i _ _ => hw _ i)
            linarith
          · have hi₀j : i₀ ≤ A j := by
              have ha := (hsupp _ _ hwi₀).2
              rw [← hAs] at ha
              exact ha.le.trans (hA (show Nat.find hex + 1 ≤ j by
                change j₀ + 1 ≤ j; omega))
            have hn' : n ≤ g (A j) := (hn i₀ hi₀).trans (hg hi₀j)
            rw [if_neg hjgt.ne', add_zero]
            calc
              ∑ i ∈ s, w (A j) i ≤ ∑ k ∈ Finset.range n, ∑ i ∈ u k, w (A j) i :=
                mo414053_sum_sparse_union (hw _) hsu
              _ ≤ ∑ _k ∈ Finset.range n, δ / ((g (A j) : ℝ) + 1) :=
                Finset.sum_le_sum (fun k hk => hsmall _ _ (hu k (Finset.mem_range.mp hk)))
              _ ≤ δ := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                rw [← mul_div_assoc, div_le_iff₀ (hden _)]
                have hn'' : (n : ℝ) ≤ (g (A j) : ℝ) := by exact_mod_cast hn'
                nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hn'')]
        rw [hacross, div_le_iff₀ hM0]
        calc
          ∑ j ∈ Finset.range M, ∑ i ∈ s, w (A j) i ≤
              ∑ j ∈ Finset.range M, (δ + if j = j₀ then 1 else 0) :=
            Finset.sum_le_sum (fun j hj => hbound j (Finset.mem_range.mp hj))
          _ = (M : ℝ) * δ + 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hj₀)]
          _ ≤ ε * (M : ℝ) := by dsimp [δ] at *; linarith
      · have hz (j : ℕ) (hj : j ∈ Finset.range M) :
            (∑ i ∈ s, w (A j) i) = 0 := Finset.sum_eq_zero (fun i hi => by
              by_contra h
              exact hex ⟨j, Finset.mem_range.mp hj, i, hi, h⟩)
        rw [hacross, Finset.sum_eq_zero hz, zero_div]
        exact hε.le

open scoped NNReal

inductive MO414053Tree where
  | atom (k : ℕ)
  | leaf (label : ℕ)
  | cut (l r : ℕ) (t : MO414053Tree)
  | join (n : ℕ) (m : ℕ → ℕ) (hm : Monotone m) (ha : n ≤ m 0) (t : Fin n → MO414053Tree)

noncomputable def mo414053_energy (w : ℕ → ℝ) (A : Finset ℕ) (x : ℕ → ℂ) : ℝ :=
  (∑ k ∈ A, Real.sqrt (w k) * ‖x k‖) ^ 2 / ∑ k ∈ A, w k

noncomputable def mo414053_score (w : ℕ → ℕ → ℝ) :
    MO414053Tree → Finset ℕ → (ℕ → ℂ) → ℝ
  | .atom k, A, x => if k ∈ A then ‖x k‖ ^ 2 else 0
  | .leaf l, A, x => mo414053_energy (w l) A x
  | .cut l r t, A, x => mo414053_score w t (A ∩ Finset.Ico l r) x
  | .join _ m _ _ t, A, x =>
      (1 / 4) * ∑ j, mo414053_score w (t j) (A ∩ Finset.Ico (m j) (m (j + 1))) x

lemma mo414053_sum_partition {ι : Type*} [Fintype ι] (A : Finset ℕ)
    (P : ι → Finset ℕ) (hP : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hcover : ∀ i ∈ A, ∃ j, i ∈ P j) (f : ℕ → ℝ) :
    (∑ i ∈ A, f i) = ∑ j, ∑ i ∈ A ∩ P j, f i := by
  classical
  have hU : Finset.univ.biUnion (fun j => A ∩ P j) = A := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    exact ⟨fun ⟨_, hi, _⟩ => hi, fun hi => by
      obtain ⟨j, hj⟩ := hcover i hi
      exact ⟨j, hi, hj⟩⟩
  rw [← Finset.sum_biUnion, hU]
  intro j _ k _ hjk
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hP hjk)

lemma mo414053_energy_partition {ι : Type*} [Fintype ι] (w : ℕ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (A : Finset ℕ) (P : ι → Finset ℕ)
    (hP : Pairwise (fun i j => Disjoint (P i) (P j))) (hcover : ∀ i ∈ A, ∃ j, i ∈ P j)
    (x : ℕ → ℂ) :
    mo414053_energy w A x ≤ ∑ j, mo414053_energy w (A ∩ P j) x := by
  classical
  let a := fun j => ∑ i ∈ A ∩ P j, Real.sqrt (w i) * ‖x i‖
  let b := fun j => ∑ i ∈ A ∩ P j, w i
  have hb (j : ι) : 0 ≤ b j := Finset.sum_nonneg (fun i _ => hw i)
  have hz (j : ι) (h : b j = 0) : a j = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hwi : w i = 0 := le_antisymm
      ((Finset.single_le_sum (fun i _ => hw i) hi).trans (le_of_eq h)) (hw i)
    simp [hwi]
  unfold mo414053_energy
  rw [mo414053_sum_partition A P hP hcover, mo414053_sum_partition A P hP hcover]
  change (∑ j, a j) ^ 2 / (∑ j, b j) ≤ ∑ j, a j ^ 2 / b j
  by_cases hh : ∑ j, b j = 0
  · simp only [hh, _root_.div_zero]
    exact Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (hb j))
  · have hs : 0 < ∑ j, b j := lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => hb j)) (Ne.symm hh)
    rw [div_le_iff₀ hs, mul_comm]
    have hprod (j : ι) : Real.sqrt (b j) * (a j / Real.sqrt (b j)) = a j := by
      rcases (hb j).eq_or_lt with h | h
      · simp [← h, hz j h.symm]
      · field_simp [Real.sqrt_ne_zero'.mpr h]
    have hsq (j : ι) : (a j / Real.sqrt (b j)) ^ 2 = a j ^ 2 / b j := by
      rw [div_pow, Real.sq_sqrt (hb j)]
    simpa only [hprod, Real.sq_sqrt (hb _), hsq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (b j))
        (fun j => a j / Real.sqrt (b j))

lemma mo414053_score_partition {ι : Type*} [Fintype ι] (w : ℕ → ℕ → ℝ)
    (hw : ∀ l k, 0 ≤ w l k) (T : MO414053Tree) (A : Finset ℕ) (P : ι → Finset ℕ)
    (hP : Pairwise (fun i j => Disjoint (P i) (P j))) (hcover : ∀ i ∈ A, ∃ j, i ∈ P j)
    (x : ℕ → ℂ) :
    mo414053_score w T A x ≤ ∑ j, mo414053_score w T (A ∩ P j) x := by
  classical
  induction T generalizing A with
  | atom k =>
    by_cases hk : k ∈ A
    · obtain ⟨j, hj⟩ := hcover k hk
      simp only [mo414053_score, if_pos hk]
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ j))
      · simp [hk, hj]
      · split
        · exact sq_nonneg _
        · rfl
    · simp [mo414053_score, hk]
  | leaf l =>
    exact mo414053_energy_partition (w l) (hw l) A P hP hcover x
  | cut l r t ih =>
    simp only [mo414053_score]
    simpa only [Finset.inter_right_comm] using
      ih (A ∩ Finset.Ico l r) (fun i hi => hcover i (Finset.mem_inter.mp hi).1)
  | join n m hm ha t ih =>
    simp only [mo414053_score, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    simpa only [Finset.inter_right_comm] using
      ih i (A ∩ Finset.Ico (m i) (m (i + 1))) (fun k hk =>
        hcover k (Finset.mem_inter.mp hk).1)

lemma mo414053_score_nonneg (w : ℕ → ℕ → ℝ) (hw : ∀ l k, 0 ≤ w l k)
    (T : MO414053Tree) (A : Finset ℕ) (x : ℕ → ℂ) :
    0 ≤ mo414053_score w T A x := by
  induction T generalizing A with
  | atom k =>
    rw [mo414053_score]
    split <;> positivity
  | leaf l =>
    exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun k _ => hw l k))
  | cut l r t ih => exact ih _
  | join n m hm ha t ih =>
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun j _ => ih j _))

lemma mo414053_score_congr (w : ℕ → ℕ → ℝ) (T : MO414053Tree) (A : Finset ℕ)
    (x y : ℕ → ℂ) (h : ∀ k ∈ A, x k = y k) :
    mo414053_score w T A x = mo414053_score w T A y := by
  induction T generalizing A with
  | atom k =>
    rw [mo414053_score, mo414053_score]
    split_ifs with hk
    · rw [h k hk]
    · rfl
  | leaf l =>
    unfold mo414053_score mo414053_energy
    congr 2
    exact Finset.sum_congr rfl (fun k hk => by rw [h k hk])
  | cut l r t ih =>
    exact ih _ (fun k hk => h k (Finset.mem_inter.mp hk).1)
  | join n m hm ha t ih =>
    simp only [mo414053_score]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => ih j _ (fun k hk => h k (Finset.mem_inter.mp hk).1))

lemma mo414053_score_mul (w : ℕ → ℕ → ℝ) (T : MO414053Tree) (A : Finset ℕ)
    (c : ℂ) (x : ℕ → ℂ) :
    mo414053_score w T A (fun k => c * x k) = ‖c‖ ^ 2 * mo414053_score w T A x := by
  induction T generalizing A with
  | atom k =>
    simp only [mo414053_score]
    split_ifs <;> simp [mul_pow]
  | leaf l =>
    simp only [mo414053_score, mo414053_energy, norm_mul]
    conv_lhs =>
      congr
      · congr
        · arg 2
          intro k
          rw [mul_left_comm]
    rw [← Finset.mul_sum]
    ring
  | cut l r t ih => exact ih _
  | join n m hm ha t ih =>
    simp only [mo414053_score, ih, ← Finset.mul_sum]
    ring

lemma mo414053_partition_disjoint {n : ℕ} (m : ℕ → ℕ) (hm : Monotone m) :
    Pairwise (fun i j : Fin n => Disjoint (Finset.Ico (m i) (m (i + 1)))
      (Finset.Ico (m j) (m (j + 1)))) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Finset.disjoint_left.mpr (fun k hki hkj =>
      (Finset.mem_Ico.mp hki).2.not_ge ((hm (show (i : ℕ) + 1 ≤ j from h)).trans
        (Finset.mem_Ico.mp hkj).1))
  · exact (Finset.disjoint_left.mpr (fun k hkj hki =>
      (Finset.mem_Ico.mp hkj).2.not_ge ((hm (show (j : ℕ) + 1 ≤ i from h)).trans
        (Finset.mem_Ico.mp hki).1))).symm

lemma mo414053_score_le_sum (w : ℕ → ℕ → ℝ) (hw : ∀ l k, 0 ≤ w l k)
    (T : MO414053Tree) (A : Finset ℕ) (x : ℕ → ℂ) :
    mo414053_score w T A x ≤ ∑ k ∈ A, ‖x k‖ ^ 2 := by
  classical
  induction T generalizing A with
  | atom k =>
    simp only [mo414053_score]
    split_ifs with hk
    · exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _) hk
    · exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  | leaf l =>
    unfold mo414053_score mo414053_energy
    by_cases h : ∑ k ∈ A, w l k = 0
    · simp only [h, _root_.div_zero]
      exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
    · rw [div_le_iff₀ (lt_of_le_of_ne (Finset.sum_nonneg (fun k _ => hw l k)) (Ne.symm h)),
        mul_comm]
      simpa only [Real.sq_sqrt (hw l _)] using
        Finset.sum_mul_sq_le_sq_mul_sq A (fun k => Real.sqrt (w l k)) (fun k => ‖x k‖)
  | cut l r t ih =>
    exact (ih _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      Finset.inter_subset_left (fun k _ _ => sq_nonneg _))
  | join n m hm ha t ih =>
    rw [mo414053_score]
    have hP := mo414053_partition_disjoint (n := n) m hm
    have hu : ∑ j : Fin n, ∑ k ∈ A ∩ Finset.Ico (m j) (m (j + 1)), ‖x k‖ ^ 2 ≤
        ∑ k ∈ A, ‖x k‖ ^ 2 := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
        intro k hk
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hk
        exact (Finset.mem_inter.mp hj).1
      · intro i _ j _ hij
        exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hP hij)
    calc
      _ ≤ (1 / 4) * ∑ j : Fin n, ∑ k ∈ A ∩ Finset.Ico (m j) (m (j + 1)), ‖x k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => ih j _)) (by norm_num)
      _ ≤ (1 / 4) * ∑ k ∈ A, ‖x k‖ ^ 2 := mul_le_mul_of_nonneg_left hu (by norm_num)
      _ ≤ _ := by linarith [Finset.sum_nonneg (s := A) (fun k _ => sq_nonneg ‖x k‖)]

lemma mo414053_minkowski {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2) := by
  let A := ∑ i ∈ s, a i ^ 2
  let B := ∑ i ∈ s, b i ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc : ∑ i ∈ s, a i * b i ≤ Real.sqrt A * Real.sqrt B := by
    refine (sq_le_sq₀ (Finset.sum_nonneg (fun i hi => mul_nonneg (ha i hi) (hb i hi)))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    exact Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hab : ∑ i ∈ s, (a i + b i) ^ 2 = A + B + 2 * ∑ i ∈ s, a i * b i := by
    simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, A, B]
    ring
  change _ ≤ Real.sqrt A + Real.sqrt B
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), hab]
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

lemma mo414053_score_triangle (w : ℕ → ℕ → ℝ) (hw : ∀ l k, 0 ≤ w l k)
    (T : MO414053Tree) (A : Finset ℕ) (x y : ℕ → ℂ) :
    Real.sqrt (mo414053_score w T A (x + y)) ≤
      Real.sqrt (mo414053_score w T A x) + Real.sqrt (mo414053_score w T A y) := by
  induction T generalizing A with
  | atom k =>
    simp only [mo414053_score]
    split_ifs
    · simpa only [Real.sqrt_sq (norm_nonneg _), Pi.add_apply] using norm_add_le (x k) (y k)
    · simp
  | leaf l =>
    simp only [mo414053_score, mo414053_energy]
    have hn (z : ℕ → ℂ) : 0 ≤ ∑ k ∈ A, Real.sqrt (w l k) * ‖z k‖ :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    simp only [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hn _), ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)
  | cut l r t ih => exact ih _
  | join n m hm ha t ih =>
    let F (z : ℕ → ℂ) (j : Fin n) :=
      mo414053_score w (t j) (A ∩ Finset.Ico (m j) (m (j + 1))) z
    have hF (z : ℕ → ℂ) (j : Fin n) : 0 ≤ F z j := mo414053_score_nonneg w hw _ _ _
    change Real.sqrt ((1 / 4) * ∑ j, F (x + y) j) ≤
      Real.sqrt ((1 / 4) * ∑ j, F x j) + Real.sqrt ((1 / 4) * ∑ j, F y j)
    simp only [Real.sqrt_mul (show 0 ≤ (1 / 4 : ℝ) by norm_num), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hsq (z : ℕ → ℂ) (j : Fin n) : (Real.sqrt (F z j)) ^ 2 = F z j :=
      Real.sq_sqrt (hF z j)
    have hM := mo414053_minkowski (Finset.univ : Finset (Fin n))
      (fun j => Real.sqrt (F x j)) (fun j => Real.sqrt (F y j))
      (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
    simp only [hsq] at hM
    refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum (fun j _ => ?_))) hM
    rw [← hsq (x + y) j]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))).2 (ih j _)


instance : Nonempty MO414053Tree := ⟨.atom 0⟩

def MO414053Seq (_ : ℕ → ℕ → ℝ≥0) : Type := ℕ →₀ ℂ

noncomputable instance (w : ℕ → ℕ → ℝ≥0) : AddCommGroup (MO414053Seq w) :=
  inferInstanceAs (AddCommGroup (ℕ →₀ ℂ))

noncomputable instance (w : ℕ → ℕ → ℝ≥0) : Module ℂ (MO414053Seq w) :=
  inferInstanceAs (Module ℂ (ℕ →₀ ℂ))

def mo414053_coeff {w : ℕ → ℕ → ℝ≥0} (x : MO414053Seq w) : ℕ →₀ ℂ := x

noncomputable def mo414053_raw {w : ℕ → ℕ → ℝ≥0} (x : MO414053Seq w)
    (p : MO414053Tree × ℕ) : ℝ :=
  mo414053_score (fun l k => w l k) p.1 (Finset.range p.2) (mo414053_coeff x)

noncomputable def mo414053_sqNorm {w : ℕ → ℕ → ℝ≥0} (x : MO414053Seq w) : ℝ :=
  ⨆ p, mo414053_raw x p

noncomputable instance (w : ℕ → ℕ → ℝ≥0) : Norm (MO414053Seq w) :=
  ⟨fun x => Real.sqrt (mo414053_sqNorm x)⟩

lemma mo414053_raw_nonneg {w : ℕ → ℕ → ℝ≥0} (x : MO414053Seq w)
    (p : MO414053Tree × ℕ) : 0 ≤ mo414053_raw x p :=
  mo414053_score_nonneg _ (fun _ _ => NNReal.zero_le_coe) _ _ _

lemma mo414053_raw_bdd {w : ℕ → ℕ → ℝ≥0} (x : MO414053Seq w) :
    BddAbove (Set.range (mo414053_raw x)) := by
  refine ⟨∑ k ∈ (mo414053_coeff x).support, ‖mo414053_coeff x k‖ ^ 2, ?_⟩
  rintro _ ⟨⟨T, r⟩, rfl⟩
  refine (mo414053_score_le_sum (fun l k => w l k) (fun _ _ => NNReal.zero_le_coe)
    T (Finset.range r) (mo414053_coeff x)).trans ?_
  calc
    ∑ k ∈ Finset.range r, ‖mo414053_coeff x k‖ ^ 2 =
        ∑ k ∈ Finset.range r ∩ (mo414053_coeff x).support, ‖mo414053_coeff x k‖ ^ 2 := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left (fun k hk hkn => ?_)
      have hz := Finsupp.notMem_support_iff.mp
        (fun h => hkn (Finset.mem_inter.mpr ⟨hk, h⟩))
      simp [hz]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun k _ _ => sq_nonneg _)

lemma mo414053_raw_le {w : ℕ → ℕ → ℝ≥0} (x : MO414053Seq w) (p : MO414053Tree × ℕ) :
    mo414053_raw x p ≤ mo414053_sqNorm x :=
  le_ciSup (mo414053_raw_bdd x) p

lemma mo414053_sqNorm_nonneg {w : ℕ → ℕ → ℝ≥0} (x : MO414053Seq w) :
    0 ≤ mo414053_sqNorm x :=
  (mo414053_raw_nonneg x (.atom 0, 0)).trans (mo414053_raw_le x _)

lemma mo414053_coord_le {w : ℕ → ℕ → ℝ≥0} (x : MO414053Seq w) (k : ℕ) :
    ‖mo414053_coeff x k‖ ≤ ‖x‖ := by
  change _ ≤ Real.sqrt (mo414053_sqNorm x)
  rw [← Real.sqrt_sq (norm_nonneg (mo414053_coeff x k))]
  apply Real.sqrt_le_sqrt
  simpa [mo414053_raw, mo414053_score] using mo414053_raw_le x (.atom k, k + 1)

lemma mo414053_raw_smul {w : ℕ → ℕ → ℝ≥0} (x : MO414053Seq w) (c : ℂ)
    (p : MO414053Tree × ℕ) : mo414053_raw (c • x) p = ‖c‖ ^ 2 * mo414053_raw x p := by
  exact mo414053_score_mul _ _ _ _ _

lemma mo414053_sqNorm_smul {w : ℕ → ℕ → ℝ≥0} (x : MO414053Seq w) (c : ℂ) :
    mo414053_sqNorm (c • x) = ‖c‖ ^ 2 * mo414053_sqNorm x := by
  apply le_antisymm
  · apply ciSup_le
    intro p
    rw [mo414053_raw_smul]
    exact mul_le_mul_of_nonneg_left (mo414053_raw_le x p) (sq_nonneg _)
  · by_cases hc : c = 0
    · simpa [hc] using mo414053_sqNorm_nonneg (c • x)
    · rw [← le_div_iff₀' (sq_pos_of_pos (norm_pos_iff.mpr hc))]
      apply ciSup_le
      intro p
      rw [le_div_iff₀' (sq_pos_of_pos (norm_pos_iff.mpr hc)), ← mo414053_raw_smul]
      exact mo414053_raw_le _ _

lemma mo414053_sqNorm_zero {w : ℕ → ℕ → ℝ≥0} :
    mo414053_sqNorm (0 : MO414053Seq w) = 0 := by
  have h := mo414053_sqNorm_smul (0 : MO414053Seq w) 0
  simpa using h

theorem mo414053_core (w : ℕ → ℕ → ℝ≥0) :
    NormedSpace.Core ℂ (MO414053Seq w) where
  norm_nonneg _ := Real.sqrt_nonneg _
  norm_smul c x := by
    change Real.sqrt (mo414053_sqNorm (c • x)) = ‖c‖ * Real.sqrt (mo414053_sqNorm x)
    rw [mo414053_sqNorm_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  norm_triangle x y := by
    change Real.sqrt (mo414053_sqNorm (x + y)) ≤
      Real.sqrt (mo414053_sqNorm x) + Real.sqrt (mo414053_sqNorm y)
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    apply ciSup_le
    intro p
    have h := mo414053_score_triangle (fun l k => w l k) (fun _ _ => NNReal.zero_le_coe)
      p.1 (Finset.range p.2) (mo414053_coeff x) (mo414053_coeff y)
    change Real.sqrt (mo414053_raw (x + y) p) ≤
      Real.sqrt (mo414053_raw x p) + Real.sqrt (mo414053_raw y p) at h
    have h' := h.trans (add_le_add (Real.sqrt_le_sqrt (mo414053_raw_le x p))
      (Real.sqrt_le_sqrt (mo414053_raw_le y p)))
    exact (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp h'
  norm_eq_zero_iff x := by
    constructor
    · intro h
      change mo414053_coeff x = 0
      ext k
      exact norm_eq_zero.mp (le_antisymm ((mo414053_coord_le x k).trans_eq h) (norm_nonneg _))
    · rintro rfl
      change Real.sqrt (mo414053_sqNorm (0 : MO414053Seq w)) = 0
      rw [mo414053_sqNorm_zero, Real.sqrt_zero]

noncomputable instance (w : ℕ → ℕ → ℝ≥0) : NormedAddCommGroup (MO414053Seq w) :=
  NormedAddCommGroup.ofCore (mo414053_core w)

noncomputable instance (w : ℕ → ℕ → ℝ≥0) : NormedSpace ℂ (MO414053Seq w) :=
  NormedSpace.ofCore (mo414053_core w)

lemma mo414053_score_mono (w : ℕ → ℕ → ℝ) (hw : ∀ l k, 0 ≤ w l k)
    (T : MO414053Tree) (A : Finset ℕ) (x y : ℕ → ℂ) (h : ∀ k ∈ A, ‖x k‖ ≤ ‖y k‖) :
    mo414053_score w T A x ≤ mo414053_score w T A y := by
  induction T generalizing A with
  | atom k =>
    simp only [mo414053_score]
    split_ifs with hk
    · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (h k hk)
    · rfl
  | leaf l =>
    simp only [mo414053_score, mo414053_energy]
    refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg (fun k _ => hw l k))
    refine (sq_le_sq₀ (Finset.sum_nonneg (fun k _ => by positivity))
      (Finset.sum_nonneg (fun k _ => by positivity))).2 ?_
    exact Finset.sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_left (h k hk) (Real.sqrt_nonneg _))
  | cut l r t ih => exact ih _ (fun k hk => h k (Finset.mem_inter.mp hk).1)
  | join n m hm ha t ih =>
    simp only [mo414053_score]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ =>
      ih j _ (fun k hk => h k (Finset.mem_inter.mp hk).1))) (by norm_num)

lemma mo414053_norm_mono {w : ℕ → ℕ → ℝ≥0} (x y : MO414053Seq w)
    (h : ∀ k, ‖mo414053_coeff x k‖ ≤ ‖mo414053_coeff y k‖) : ‖x‖ ≤ ‖y‖ := by
  change Real.sqrt (mo414053_sqNorm x) ≤ Real.sqrt (mo414053_sqNorm y)
  apply Real.sqrt_le_sqrt
  apply ciSup_le
  intro p
  refine le_trans ?_ (mo414053_raw_le y p)
  exact mo414053_score_mono _ (fun _ _ => NNReal.zero_le_coe) _ _ _ _ (fun k _ => h k)

noncomputable def mo414053_single {w : ℕ → ℕ → ℝ≥0} (k : ℕ) (z : ℂ) : MO414053Seq w :=
  Finsupp.single k z

lemma mo414053_norm_single {w : ℕ → ℕ → ℝ≥0} (k : ℕ) :
    ‖(mo414053_single (w := w) k 1)‖ = 1 := by
  have hlo := mo414053_coord_le (mo414053_single (w := w) k 1) k
  change ‖Finsupp.single k (1 : ℂ) k‖ ≤ _ at hlo
  simp at hlo
  refine le_antisymm ?_ hlo
  change Real.sqrt (mo414053_sqNorm (mo414053_single (w := w) k 1)) ≤ 1
  rw [Real.sqrt_le_left (by norm_num)]
  apply ciSup_le
  intro p
  have h := mo414053_score_le_sum (fun l i => w l i) (fun _ _ => NNReal.zero_le_coe)
    p.1 (Finset.range p.2) (Finsupp.single k (1 : ℂ))
  apply h.trans
  by_cases hk : k ∈ Finset.range p.2
  · rw [Finset.sum_eq_single_of_mem k hk (fun i _ hik => by simp [Finsupp.single_eq_of_ne hik])]
    simp
  · rw [Finset.sum_eq_zero (fun i hi => by
      have hik : i ≠ k := fun heq => hk (heq ▸ hi)
      simp [Finsupp.single_eq_of_ne hik])]
    positivity


lemma mo414053_sparse_small {g : ℕ → ℕ} (hg : ∀ i, 1 ≤ g i) (h : ℕ)
    (s : Finset ℕ) (hs : s.card ≤ 2) : mo414053_sparse g h s := by
  induction h with
  | zero => exact hs
  | succ h ih =>
    refine ⟨1, fun _ => s, fun i _ => hg i, fun _ _ => ih, ?_⟩
    simp

lemma mo414053_sparse_image {g g' : ℕ → ℕ} (f : ℕ → ℕ) (hf : ∀ i, g i ≤ g' (f i))
    (h : ℕ) (s : Finset ℕ) (hs : mo414053_sparse g h s) :
    mo414053_sparse g' h (s.image f) := by
  classical
  induction h generalizing s with
  | zero =>
    exact Finset.card_image_le.trans (show s.card ≤ 2 from hs)
  | succ h ih =>
    obtain ⟨n, u, hn, hu, hsu⟩ := hs
    refine ⟨n, fun j => (u j).image f, ?_, fun j hj => ih _ (hu j hj), ?_⟩
    · intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact (hn k hk).trans (hf k)
    · intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j, hj, hjk⟩ := Finset.mem_biUnion.mp (hsu hk)
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image_of_mem f hjk⟩

lemma mo414053_interval_inter {A : Finset ℕ} (hA : ∃ l r, A = Finset.Ico l r)
    (a b : ℕ) : ∃ l r, A ∩ Finset.Ico a b = Finset.Ico l r := by
  obtain ⟨l, r, rfl⟩ := hA
  refine ⟨max l a, min r b, ?_⟩
  ext i
  simp only [Finset.mem_inter, Finset.mem_Ico, max_le_iff, lt_min_iff]
  tauto

lemma mo414053_row_bound (w : ℕ → ℕ → ℝ) (hw : ∀ l k, 0 ≤ w l k)
    (x : ℕ → ℂ) (μ : ℕ → ℝ) (hμ : ∀ k, 0 ≤ μ k) (D : ℝ) (hD : 0 ≤ D)
    (hen : ∀ k, ‖x k‖ ^ 2 ≤ D * μ k)
    (hleaf : ∀ (l : ℕ) (A : Finset ℕ), (∃ a b, A = Finset.Ico a b) →
      ∃ s ⊆ A, s.card ≤ 2 ∧ mo414053_energy (w l) A x ≤
        2 * ∑ k ∈ A, μ k + 2 * ∑ k ∈ s, ‖x k‖ ^ 2)
    (T : MO414053Tree) (A : Finset ℕ) (hA : ∃ a b, A = Finset.Ico a b) (h : ℕ) :
    ∃ s ⊆ A, mo414053_sparse (fun k => k + 1) h s ∧ mo414053_score w T A x ≤
      (2 + (1 / 4 : ℝ) ^ h * D) * (∑ k ∈ A, μ k) + 2 * ∑ k ∈ s, ‖x k‖ ^ 2 := by
  classical
  have hc (h : ℕ) : 0 ≤ (1 / 4 : ℝ) ^ h * D := mul_nonneg (by positivity) hD
  have hmass (s : Finset ℕ) : 0 ≤ ∑ k ∈ s, μ k := Finset.sum_nonneg (fun k _ => hμ k)
  induction T generalizing A h with
  | atom k =>
    let s := {k} ∩ A
    have hs : s ⊆ A := Finset.inter_subset_right
    have hcard : s.card ≤ 2 :=
      (Finset.card_le_card (Finset.inter_subset_left : s ⊆ {k})).trans (by simp)
    refine ⟨s, hs, mo414053_sparse_small (fun _ => by omega) h _ hcard, ?_⟩
    have hr : 0 ≤ 2 + (1 / 4 : ℝ) ^ h * D := by linarith [hc h]
    simp only [mo414053_score]
    split_ifs with hk
    · have hsk : s = {k} := by simp [s, hk]
      rw [hsk, Finset.sum_singleton]
      nlinarith [mul_nonneg hr (hmass A), sq_nonneg ‖x k‖]
    · exact add_nonneg (mul_nonneg hr (hmass A)) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg (fun k _ => sq_nonneg _)))
  | leaf l =>
    obtain ⟨s, hs, hcard, hs'⟩ := hleaf l A hA
    refine ⟨s, hs, mo414053_sparse_small (fun _ => by omega) h _ hcard, hs'.trans ?_⟩
    nlinarith [mul_nonneg (hc h) (hmass A)]
  | cut l r t ih =>
    obtain ⟨s, hs, hsparse, hbound⟩ := ih _ (mo414053_interval_inter hA l r) h
    refine ⟨s, hs.trans Finset.inter_subset_left, hsparse, hbound.trans ?_⟩
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun k _ _ => hμ k))
      (by linarith [hc h])) _
  | join n m hm ha t ih =>
    cases h with
    | zero =>
      refine ⟨∅, Finset.empty_subset _, by simp [mo414053_sparse], ?_⟩
      calc
        mo414053_score w (.join n m hm ha t) A x ≤ ∑ k ∈ A, ‖x k‖ ^ 2 :=
          mo414053_score_le_sum w hw _ _ _
        _ ≤ D * ∑ k ∈ A, μ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun k _ => hen k)
        _ ≤ _ := by simp; nlinarith [hmass A]
    | succ h =>
      let B := fun j : Fin n => A ∩ Finset.Ico (m j) (m (j + 1))
      have hB (j : Fin n) : ∃ a b, B j = Finset.Ico a b := mo414053_interval_inter hA _ _
      choose u hu hthin hub using fun j : Fin n => ih j (B j) (hB j) h
      let S := Finset.univ.biUnion u
      have hS : S ⊆ A := by
        intro k hk
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hk
        exact (Finset.mem_inter.mp (hu j hj)).1
      refine ⟨S, hS, ?_, ?_⟩
      · let U := fun j : ℕ => if hj : j < n then u ⟨j, hj⟩ else ∅
        refine ⟨n, U, ?_, ?_, ?_⟩
        · intro k hk
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hk
          exact (ha.trans ((hm (Nat.zero_le (j : ℕ))).trans
            (Finset.mem_Ico.mp (Finset.mem_inter.mp (hu j hj)).2).1)).trans (Nat.le_succ k)
        · intro j hj
          simpa [U, hj] using hthin ⟨j, hj⟩
        · intro k hk
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hk
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr j.isLt, by simp [U, j.isLt, hj]⟩
      have hdisj : Pairwise (fun i j : Fin n => Disjoint (B i) (B j)) :=
        fun i j hij => Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
          (mo414053_partition_disjoint m hm hij)
      have hm' : (∑ j, ∑ k ∈ B j, μ k) ≤ ∑ k ∈ A, μ k := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hμ k)
          intro k hk
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hk
          exact (Finset.mem_inter.mp hj).1
        · exact fun i _ j _ hij => hdisj hij
      have hu' : (∑ j, ∑ k ∈ u j, ‖x k‖ ^ 2) = ∑ k ∈ S, ‖x k‖ ^ 2 := by
        rw [Finset.sum_biUnion]
        exact fun i _ j _ hij => Disjoint.mono (hu i) (hu j) (hdisj hij)
      change (1 / 4 : ℝ) * (∑ j, mo414053_score w (t j) (B j) x) ≤ _
      calc
        _ ≤ (1 / 4 : ℝ) * ∑ j, ((2 + (1 / 4 : ℝ) ^ h * D) * (∑ k ∈ B j, μ k) +
            2 * ∑ k ∈ u j, ‖x k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hub j)) (by norm_num)
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu', pow_succ]
          have hmul := mul_le_mul_of_nonneg_left hm'
            (show 0 ≤ 2 + (1 / 4 : ℝ) ^ h * D by linarith [hc h])
          linarith [Finset.sum_nonneg (s := S) (fun k _ => sq_nonneg ‖x k‖), hmass A]

open Filter Topology
open OMA.S_mo_414053

abbrev MO414053Space (w : ℕ → ℕ → ℝ≥0) := UniformSpace.Completion (MO414053Seq w)

noncomputable def mo414053_incl {w : ℕ → ℕ → ℝ≥0} :
    MO414053Seq w →L[ℂ] MO414053Space w := UniformSpace.Completion.toComplL

noncomputable def mo414053_basis (w : ℕ → ℕ → ℝ≥0) (k : ℕ) : MO414053Space w :=
  mo414053_incl (mo414053_single k 1)

noncomputable def mo414053_coord0 (w : ℕ → ℕ → ℝ≥0) (k : ℕ) : MO414053Seq w →L[ℂ] ℂ :=
  LinearMap.mkContinuous (Finsupp.lapply k) 1 (fun x => by
    change ‖mo414053_coeff x k‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using mo414053_coord_le x k)

noncomputable def mo414053_coord (w : ℕ → ℕ → ℝ≥0) (k : ℕ) : MO414053Space w →L[ℂ] ℂ :=
  (mo414053_coord0 w k).extend mo414053_incl

lemma mo414053_coord_incl {w : ℕ → ℕ → ℝ≥0} (k : ℕ) (x : MO414053Seq w) :
    mo414053_coord w k (mo414053_incl x) = mo414053_coeff x k :=
  (mo414053_coord0 w k).extend_eq UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) x

lemma mo414053_incl_norm {w : ℕ → ℕ → ℝ≥0} (x : MO414053Seq w) :
    ‖mo414053_incl x‖ = ‖x‖ := UniformSpace.Completion.norm_coe x

noncomputable def mo414053_partial {w : ℕ → ℕ → ℝ≥0} (N : ℕ) (x : MO414053Space w) :
    MO414053Space w := ∑ k ∈ Finset.range N, mo414053_coord w k x • mo414053_basis w k

lemma mo414053_partial_add {w : ℕ → ℕ → ℝ≥0} (N : ℕ) (x y : MO414053Space w) :
    mo414053_partial N (x + y) = mo414053_partial N x + mo414053_partial N y := by
  simp [mo414053_partial, add_smul, Finset.sum_add_distrib]

lemma mo414053_partial_incl {w : ℕ → ℕ → ℝ≥0} (N : ℕ) (x : MO414053Seq w) :
    mo414053_partial N (mo414053_incl x) = mo414053_incl
      (∑ k ∈ Finset.range N, mo414053_single k (mo414053_coeff x k)) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mo414053_coord_incl, mo414053_basis, ← map_smul]
  congr 1
  change ((mo414053_coeff x k) • Finsupp.single k (1 : ℂ)) = Finsupp.single k (mo414053_coeff x k)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

lemma mo414053_coeff_sum {w : ℕ → ℕ → ℝ≥0} (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) :
    mo414053_coeff (∑ j ∈ S, mo414053_single (w := w) j (c j)) k =
      if k ∈ S then c k else 0 := by
  classical
  change (∑ j ∈ S, Finsupp.single j (c j)) k = _
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [if_pos hk]
    calc
      _ = Finsupp.single k (c k) k := Finset.sum_eq_single_of_mem (f := fun j => Finsupp.single j (c j) k) k hk
        (fun j _ hj => Finsupp.single_eq_of_ne hj.symm)
      _ = _ := Finsupp.single_eq_same
  · rw [if_neg hk]
    exact Finset.sum_eq_zero (fun j hj => Finsupp.single_eq_of_ne (fun heq => hk (heq ▸ hj)))

lemma mo414053_partial_contr {w : ℕ → ℕ → ℝ≥0} (N : ℕ) (x : MO414053Space w) :
    ‖mo414053_partial N x‖ ≤ ‖x‖ := by
  refine UniformSpace.Completion.induction_on x (isClosed_le (Continuous.norm ?_)
    continuous_norm) ?_
  · unfold mo414053_partial
    fun_prop
  · intro y
    change ‖mo414053_partial N (mo414053_incl y)‖ ≤ ‖mo414053_incl y‖
    rw [mo414053_partial_incl, mo414053_incl_norm, mo414053_incl_norm]
    apply mo414053_norm_mono
    intro k
    rw [mo414053_coeff_sum]
    split_ifs
    · rfl
    · simp

lemma mo414053_partial_tendsto {w : ℕ → ℕ → ℝ≥0} (x : MO414053Space w) :
    Tendsto (fun N => mo414053_partial N x) atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp
    (UniformSpace.Completion.denseRange_coe (α := MO414053Seq w)) x (ε / 2) (by positivity)
  change dist x (mo414053_incl y) < ε / 2 at hy
  let M := (mo414053_coeff y).support.sup id + 1
  refine ⟨M, fun N hN => ?_⟩
  have heq : mo414053_partial N (mo414053_incl y) = mo414053_incl y := by
    rw [mo414053_partial_incl]
    congr 1
    change mo414053_coeff (∑ j ∈ Finset.range N, mo414053_single j
      (mo414053_coeff y j)) = mo414053_coeff y
    ext k
    rw [mo414053_coeff_sum]
    split_ifs with hk
    · rfl
    · symm
      apply Finsupp.notMem_support_iff.mp
      intro hh
      have hkm : k ≤ (mo414053_coeff y).support.sup id := Finset.le_sup (f := id) hh
      exact hk (Finset.mem_range.mpr (by dsimp [M] at hN; omega))
  have hadd : mo414053_partial N x - mo414053_incl y =
      mo414053_partial N (x - mo414053_incl y) := by
    conv_lhs => rw [show x = (x - mo414053_incl y) + mo414053_incl y by abel,
      mo414053_partial_add, heq]
    abel
  calc
    dist (mo414053_partial N x) x ≤ dist (mo414053_partial N x) (mo414053_incl y) +
        dist (mo414053_incl y) x := dist_triangle _ _ _
    _ ≤ dist x (mo414053_incl y) + dist x (mo414053_incl y) := by
      rw [dist_comm (mo414053_incl y) x, dist_eq_norm, hadd, dist_eq_norm x]
      exact add_le_add_left (mo414053_partial_contr N _) _
    _ < ε := by linarith

lemma mo414053_basis_spec (w : ℕ → ℕ → ℝ≥0) : IsNormalizedBasis (mo414053_basis w) := by
  refine ⟨fun k => (mo414053_incl_norm _).trans (mo414053_norm_single k), fun x => ?_⟩
  refine ⟨fun k => mo414053_coord w k x, mo414053_partial_tendsto x, ?_⟩
  intro a ha
  funext k
  have h := (mo414053_coord w k).continuous.continuousAt.tendsto.comp ha
  apply tendsto_nhds_unique ?_ h
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (k + 1)] with N hN
  simp only [Function.comp_apply, mo414053_basis, ← map_smul, ← map_sum, mo414053_coord_incl]
  have harg (j : ℕ) : a j • mo414053_single (w := w) j 1 = mo414053_single j (a j) := by
    change a j • (Finsupp.single j (1 : ℂ)) = Finsupp.single j (a j)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [harg, mo414053_coeff_sum, if_pos (Finset.mem_range.mpr (by omega : k < N))]

lemma mo414053_score_restrict (w : ℕ → ℕ → ℝ) (hw : ∀ l k, 0 ≤ w l k)
    (T : MO414053Tree) (A B : Finset ℕ) (hBA : B ⊆ A) (x : ℕ → ℂ)
    (hx : ∀ k ∈ A, k ∉ B → x k = 0) :
    mo414053_score w T A x ≤ mo414053_score w T B x := by
  induction T generalizing A B with
  | atom k =>
    by_cases hk : k ∈ B
    · simp [mo414053_score, hk, hBA hk]
    · by_cases ha : k ∈ A
      · simp [mo414053_score, ha, hk, hx k ha hk]
      · simp [mo414053_score, ha, hk]
  | leaf l =>
    simp only [mo414053_score, mo414053_energy]
    have hnum : ∑ k ∈ B, Real.sqrt (w l k) * ‖x k‖ =
        ∑ k ∈ A, Real.sqrt (w l k) * ‖x k‖ :=
      Finset.sum_subset hBA (fun k hk hn => by simp [hx k hk hn])
    rw [← hnum]
    by_cases hb : ∑ k ∈ B, w l k = 0
    · have hzero : (∑ k ∈ B, Real.sqrt (w l k) * ‖x k‖) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hle := (Finset.single_le_sum (f := w l) (fun j _ => hw l j) hk).trans_eq hb
        simp [le_antisymm hle (hw l k)]
      simp [hzero]
    · have hpos := lt_of_le_of_ne (Finset.sum_nonneg (fun k _ => hw l k)) (Ne.symm hb)
      exact div_le_div_of_nonneg_left (sq_nonneg _) hpos
        (Finset.sum_le_sum_of_subset_of_nonneg hBA (fun k _ _ => hw l k))
  | cut l r t ih =>
    exact ih _ _ (Finset.inter_subset_inter hBA (fun _ h => h)) (fun k hk hkn =>
      hx k (Finset.mem_inter.mp hk).1 (fun h => hkn (Finset.mem_inter.mpr
        ⟨h, (Finset.mem_inter.mp hk).2⟩)))
  | join n m hm ha t ih =>
    simp only [mo414053_score]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => ?_)) (by norm_num)
    exact ih j _ _ (Finset.inter_subset_inter hBA (fun _ h => h)) (fun k hk hkn =>
      hx k (Finset.mem_inter.mp hk).1 (fun h => hkn (Finset.mem_inter.mpr
        ⟨h, (Finset.mem_inter.mp hk).2⟩)))

lemma mo414053_score_interval_le {w : ℕ → ℕ → ℝ≥0} (x : MO414053Seq w)
    (T : MO414053Tree) {A : Finset ℕ} (hA : ∃ a b, A = Finset.Ico a b) :
    mo414053_score (fun l k => w l k) T A (mo414053_coeff x) ≤ mo414053_sqNorm x := by
  obtain ⟨a, b, rfl⟩ := hA
  have heq : Finset.range b ∩ Finset.Ico a b = Finset.Ico a b := by
    ext k
    simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]
    tauto
  simpa only [mo414053_raw, mo414053_score, heq] using mo414053_raw_le x (.cut a b T, b)

lemma mo414053_sq_block_estimate {w : ℕ → ℕ → ℝ≥0} (n : ℕ) (m : ℕ → ℕ)
    (hm : Monotone m) (ha : n ≤ m 0) (x : Fin n → MO414053Seq w)
    (hx : ∀ (j : Fin n) (k : ℕ), k ∉ Finset.Ico (m j) (m (j + 1)) → mo414053_coeff (x j) k = 0) :
    (1 / 4) * ∑ j, mo414053_sqNorm (x j) ≤ mo414053_sqNorm (∑ j, x j) ∧
      mo414053_sqNorm (∑ j, x j) ≤ ∑ j, mo414053_sqNorm (x j) := by
  classical
  let W : ℕ → ℕ → ℝ := fun l k => w l k
  have hW (l k : ℕ) : 0 ≤ W l k := NNReal.zero_le_coe
  let P := fun j : Fin n => Finset.Ico (m j) (m (j + 1))
  let z := ∑ j, x j
  have hP : Pairwise (fun i j => Disjoint (P i) (P j)) := mo414053_partition_disjoint m hm
  have hzeq (j : Fin n) (k : ℕ) (hk : k ∈ P j) : mo414053_coeff z k = mo414053_coeff (x j) k := by
    change (∑ i, (mo414053_coeff (x i))) k = _
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    intro i _ hij
    exact hx i k (fun hki => Finset.disjoint_left.mp (hP hij) hki hk)
  have hz0 (k : ℕ) (hk : ∀ j, k ∉ P j) : mo414053_coeff z k = 0 := by
    change (∑ i, (mo414053_coeff (x i))) k = 0
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero (fun j _ => hx j k (hk j))
  change (1 / 4) * ∑ j, mo414053_sqNorm (x j) ≤ mo414053_sqNorm z ∧
    mo414053_sqNorm z ≤ ∑ j, mo414053_sqNorm (x j)
  constructor
  · apply _root_.le_of_forall_pos_le_add
    intro ε hε
    let δ := ε / (n + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hex (j : Fin n) : ∃ p, mo414053_sqNorm (x j) - δ < mo414053_raw (x j) p :=
      (lt_ciSup_iff (mo414053_raw_bdd (x j))).mp (sub_lt_self _ hδ)
    choose p hp using hex
    let T := MO414053Tree.join n m hm ha (fun j => .cut 0 (p j).2 (p j).1)
    have hcut (j : Fin n) : Finset.range (m n) ∩ P j ∩ Finset.Ico 0 (p j).2 =
        Finset.range (p j).2 ∩ P j := by
      ext k
      simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico, Nat.zero_le, true_and, P]
      have h := hm (show (j : ℕ) + 1 ≤ n from j.isLt)
      omega
    have hscore (j : Fin n) : mo414053_raw (x j) (p j) ≤
        mo414053_score W (p j).1 (Finset.range (p j).2 ∩ P j) (mo414053_coeff z) := by
      refine (mo414053_score_restrict W hW (p j).1 (Finset.range (p j).2)
        (Finset.range (p j).2 ∩ P j) Finset.inter_subset_left (mo414053_coeff (x j)) ?_).trans_eq ?_
      · intro k hk hkn
        exact hx j k (fun h => hkn (Finset.mem_inter.mpr ⟨hk, h⟩))
      · exact mo414053_score_congr W _ _ _ _
          (fun k hk => (hzeq j k (Finset.mem_inter.mp hk).2).symm)
    have hsum : (1 / 4 : ℝ) * (∑ j, (mo414053_sqNorm (x j) - δ)) ≤ mo414053_sqNorm z := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ =>
        (hp j).le.trans (hscore j))) (by norm_num)).trans ?_
      have h := mo414053_raw_le z (T, m n)
      change (1 / 4 : ℝ) * (∑ j : Fin n, mo414053_score W (p j).1
        (Finset.range (m n) ∩ P j ∩ Finset.Ico 0 (p j).2) (mo414053_coeff z)) ≤ _ at h
      simpa only [hcut] using h
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    have hεδ : ((n : ℝ) + 1) * δ = ε := by
      dsimp [δ]
      field_simp
    linarith
  · apply ciSup_le
    rintro ⟨T, r⟩
    let B := Finset.range r ∩ Finset.univ.biUnion P
    have hB : B ⊆ Finset.range r := Finset.inter_subset_left
    have hcover (k : ℕ) (hk : k ∈ B) : ∃ j, k ∈ P j := by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hk).2
      exact ⟨j, hj⟩
    refine (mo414053_score_restrict W hW T _ B hB _ (fun k hk hkn =>
      hz0 k (fun j hj => hkn (Finset.mem_inter.mpr ⟨hk,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩⟩)))).trans ?_
    refine (mo414053_score_partition W hW T B P hP hcover _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    have he : B ∩ P j = Finset.range r ∩ P j := by
      ext k
      simp only [B, Finset.mem_inter]
      exact ⟨fun ⟨⟨h, _⟩, hj⟩ => ⟨h, hj⟩,
        fun ⟨h, hj⟩ => ⟨⟨h, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩⟩, hj⟩⟩
    rw [he, mo414053_score_congr W T _ _ (mo414053_coeff (x j))
      (fun k hk => hzeq j k (Finset.mem_inter.mp hk).2)]
    exact mo414053_score_interval_le (x j) T (mo414053_interval_inter
      ⟨0, r, by simp⟩ _ _)

lemma mo414053_asymptotic (w : ℕ → ℕ → ℝ≥0) : IsAsymptoticL2 (mo414053_basis w) := by
  refine ⟨1 / 2, 1, by norm_num, by norm_num, ?_⟩
  intro n m c hm ha
  let x (j : Fin n) := ∑ k ∈ Finset.Ico (m j) (m (j + 1)), mo414053_single (w := w) k (c k)
  have hx (j : Fin n) (k : ℕ) (hk : k ∉ Finset.Ico (m j) (m (j + 1))) :
      mo414053_coeff (x j) k = 0 := by
    simp [x, mo414053_coeff_sum, hk]
  have hb (j : Fin n) : block (mo414053_basis w) m c j = mo414053_incl (x j) := by
    rw [show block (mo414053_basis w) m c j =
      ∑ k ∈ Finset.Ico (m j) (m (j+1)), c k • mo414053_basis w k from rfl]
    dsimp only [x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mo414053_basis, ← map_smul]
    congr 1
    change c k • (Finsupp.single k (1 : ℂ)) = Finsupp.single k (c k)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [hb, mo414053_incl_norm, ← map_sum, one_mul]
  have h := mo414053_sq_block_estimate n m hm ha x hx
  change (1 / 2) * Real.sqrt (∑ j, (Real.sqrt (mo414053_sqNorm (x j))) ^ 2) ≤
      Real.sqrt (mo414053_sqNorm (∑ j, x j)) ∧
    Real.sqrt (mo414053_sqNorm (∑ j, x j)) ≤
      Real.sqrt (∑ j, (Real.sqrt (mo414053_sqNorm (x j))) ^ 2)
  simp only [Real.sq_sqrt (mo414053_sqNorm_nonneg _)]
  rw [← show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num)]
  exact ⟨Real.sqrt_le_sqrt h.1, Real.sqrt_le_sqrt h.2⟩

lemma mo414053_sum_cells (d U : ℕ) (_hd : 0 < d) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (U * d), f k) =
      ∑ j ∈ Finset.range U, ∑ i ∈ Finset.range d, f (j * d + i) := by
  induction U with
  | zero => simp
  | succ U ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma mo414053_div_cell {d : ℕ} (hd : 0 < d) (j i : ℕ) (hi : i < d) :
    (j * d + i) / d = j := by
  rw [Nat.mul_comm j d, Nat.mul_add_div hd, Nat.div_eq_of_lt hi, add_zero]

lemma mo414053_mod_cell {d : ℕ} (j i : ℕ) (hi : i < d) : (j * d + i) % d = i := by
  rw [Nat.mul_comm j d, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

noncomputable def mo414053_weight (d : ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  w (k / d) / d

noncomputable def mo414053_row (d : ℕ) (w : ℕ → ℝ) (i k : ℕ) : ℂ :=
  if k % d = i then ((d : ℝ) * Real.sqrt (mo414053_weight d w k) : ℝ) else 0

lemma mo414053_weight_nonneg (d : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    0 ≤ mo414053_weight d w k := div_nonneg (hw _) (Nat.cast_nonneg _)

lemma mo414053_row_energy (d : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (i k : ℕ) :
    ‖mo414053_row d w i k‖ ^ 2 =
      if k % d = i then (d : ℝ)^2 * mo414053_weight d w k else 0 := by
  unfold mo414053_row
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
      Real.sq_sqrt (mo414053_weight_nonneg d w hw k)]
  · simp

lemma mo414053_row_charge (d : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (i k : ℕ) :
    Real.sqrt (mo414053_weight d w k) * ‖mo414053_row d w i k‖ =
      if k % d = i then (d : ℝ) * mo414053_weight d w k else 0 := by
  unfold mo414053_row
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_left_comm,
      ← pow_two, Real.sq_sqrt (mo414053_weight_nonneg d w hw k)]
  · simp

lemma mo414053_cell_boundaries {d : ℕ} (hd : 0 < d) {i a b : ℕ}
    (S : Finset ℕ) (hS : ∀ k ∈ S, a ≤ k ∧ k < b ∧ k % d = i ∧
      ¬ (a ≤ (k / d) * d ∧ (k / d + 1) * d ≤ b)) : S.card ≤ 2 := by
  classical
  have hins : S.image (· / d) ⊆ {a / d, b / d} := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨ha, hb, hi, hpart⟩ := hS k hk
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! hne
    have hlo := (Nat.div_le_div_right ha).lt_of_ne (Ne.symm hne.1)
    have hhi := (Nat.div_le_div_right hb.le).lt_of_ne hne.2
    exact hpart ⟨(Nat.lt_mul_of_div_lt hlo hd).le,
      ((Nat.mul_le_mul_right d (show k / d + 1 ≤ b / d from hhi))).trans (Nat.div_mul_le_self _ _)⟩
  have hinj : Set.InjOn (· / d) ↑S := by
    intro k hk l hl h
    change k / d = l / d at h
    have hx := (hS k hk).2.2.1
    have hy := (hS l hl).2.2.1
    calc
      k = k / d * d + k % d := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
      _ = l / d * d + l % d := by rw [h, hx, hy]
      _ = l := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hins).trans (Finset.card_insert_le _ _ |>.trans (by simp))

lemma mo414053_row_leaf {d : ℕ} (hd : 0 < d) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (i a b : ℕ) :
    ∃ S ⊆ Finset.Ico a b, S.card ≤ 2 ∧
      mo414053_energy (mo414053_weight d w) (Finset.Ico a b) (mo414053_row d w i) ≤
        2 * ∑ k ∈ Finset.Ico a b, mo414053_weight d w k +
          2 * ∑ k ∈ S, ‖mo414053_row d w i k‖ ^ 2 := by
  classical
  let A := Finset.Ico a b
  let μ := mo414053_weight d w
  let x := mo414053_row d w i
  have hμ : ∀ k, 0 ≤ μ k := mo414053_weight_nonneg d w hw
  let P := fun k : ℕ => a ≤ (k / d) * d ∧ (k / d + 1) * d ≤ b
  let G := A.filter (fun k => k % d = i ∧ P k)
  let S := A.filter (fun k => k % d = i ∧ ¬ P k)
  let J := fun k : ℕ => Finset.Ico ((k / d) * d) ((k / d + 1) * d)
  have hgood (k : ℕ) (hk : k ∈ G) : J k ⊆ A := by
    have hp := (Finset.mem_filter.mp hk).2.2
    exact fun j hj => Finset.mem_Ico.mpr
      ⟨hp.1.trans (Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.trans_le hp.2⟩
  have hcell (k : ℕ) : (d : ℝ) * μ k = ∑ j ∈ J k, μ j := by
    have hμj (j : ℕ) (hj : j ∈ J k) : μ j = μ k := by
      have hh := Finset.mem_Ico.mp hj
      have he : j / d = k / d := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr hh.2)
        · exact (Nat.le_div_iff_mul_le hd).mpr hh.1
      simp only [μ, mo414053_weight, he]
    rw [Finset.sum_congr rfl hμj, Finset.sum_const, nsmul_eq_mul]
    congr 1
    simp only [J, Nat.card_Ico]
    have h : (k / d + 1) * d - k / d * d = d := by rw [Nat.add_mul, one_mul]; omega
    rw [h]
  have hdis (k : ℕ) (hk : k ∈ G) (l : ℕ) (hl : l ∈ G) (hne : k ≠ l) :
      Disjoint (J k) (J l) := by
    have hd' : k / d ≠ l / d := by
      intro hh
      apply hne
      have hkm := (Finset.mem_filter.mp hk).2.1
      have hlm := (Finset.mem_filter.mp hl).2.1
      calc
        k = d * (k / d) + k % d := (Nat.div_add_mod _ _).symm
        _ = d * (l / d) + l % d := by rw [hh, hkm, hlm]
        _ = l := Nat.div_add_mod _ _
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    rcases lt_or_gt_of_ne hd' with h | h
    · exact (Finset.mem_Ico.mp hj).2.not_ge ((Nat.mul_le_mul_right d
        (show k / d + 1 ≤ l / d from h)).trans (Finset.mem_Ico.mp hj').1)
    · exact (Finset.mem_Ico.mp hj').2.not_ge ((Nat.mul_le_mul_right d
        (show l / d + 1 ≤ k / d from h)).trans (Finset.mem_Ico.mp hj).1)
  have hG : ∑ k ∈ G, (d : ℝ) * μ k ≤ ∑ k ∈ A, μ k := by
    simp only [hcell]
    rw [← Finset.sum_biUnion hdis]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => by
        obtain ⟨j, hj, hjk⟩ := Finset.mem_biUnion.mp hk
        exact hgood j hj hjk)
      (fun k _ _ => hμ k)
  have hS : S ⊆ A := Finset.filter_subset _ _
  refine ⟨S, hS, mo414053_cell_boundaries hd (i := i) (a := a) (b := b) S (fun k hk => ?_), ?_⟩
  · obtain ⟨hka, hki, hn⟩ := Finset.mem_filter.mp hk
    exact ⟨(Finset.mem_Ico.mp hka).1, (Finset.mem_Ico.mp hka).2, hki, hn⟩
  let M := ∑ k ∈ A, μ k
  let X := ∑ k ∈ S, ‖x k‖ ^ 2
  let C := ∑ k ∈ G, (d : ℝ) * μ k
  let E := ∑ k ∈ S, Real.sqrt (μ k) * ‖x k‖
  have hdecomp : (∑ k ∈ A, Real.sqrt (μ k) * ‖x k‖) = C + E := by
    have he (k : ℕ) : Real.sqrt (μ k) * ‖x k‖ =
        (if k % d = i ∧ P k then (d : ℝ) * μ k else 0) +
          (if k % d = i ∧ ¬ P k then Real.sqrt (μ k) * ‖x k‖ else 0) := by
      by_cases h : k % d = i <;> by_cases h' : P k <;>
        simp [h, h', mo414053_row_charge d w hw, μ, x]
    simp only [C, E, G, S, Finset.sum_filter, ← Finset.sum_add_distrib, ← he]
  change mo414053_energy μ A x ≤ 2 * M + 2 * X
  unfold mo414053_energy
  rw [hdecomp]
  change (C + E)^2 / M ≤ 2 * M + 2 * X
  have hM : 0 ≤ M := Finset.sum_nonneg (fun k _ => hμ k)
  have hX : 0 ≤ X := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hμ k))
  by_cases hz : M = 0
  · rw [hz]
    simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hX)
  have hEsq : E ^ 2 ≤ M * X := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg hS (fun k _ _ => hμ k)) hX)
    simpa only [E, X, Real.sq_sqrt (hμ _)] using
      Finset.sum_mul_sq_le_sq_mul_sq S (fun k => Real.sqrt (μ k)) (fun k => ‖x k‖)
  rw [div_le_iff₀ (lt_of_le_of_ne hM (Ne.symm hz))]
  have hCsq : C ^ 2 ≤ M ^ 2 := (sq_le_sq₀ hC hM).2 hG
  nlinarith [sq_nonneg (C - E)]

lemma mo414053_weight_sum {d U : ℕ} (hd : 0 < d) (w : ℕ → ℝ) :
    (∑ k ∈ Finset.range (U * d), mo414053_weight d w k) = ∑ j ∈ Finset.range U, w j := by
  rw [mo414053_sum_cells d U hd]
  apply Finset.sum_congr rfl
  intro j hj
  have he (i : ℕ) (hi : i ∈ Finset.range d) :
      mo414053_weight d w (j * d + i) = w j / d := by
    simp [mo414053_weight, mo414053_div_cell hd j i (Finset.mem_range.mp hi)]
  rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

lemma mo414053_weight_zero {d U : ℕ} (hd : 0 < d) {w : ℕ → ℝ}
    (hs : ∀ i ≥ U, w i = 0) {k : ℕ} (hk : U * d ≤ k) :
    mo414053_weight d w k = 0 := by
  simp [mo414053_weight, hs _ ((Nat.le_div_iff_mul_le hd).2 hk)]

lemma mo414053_row_sparse_energy {d : ℕ} (hd : 0 < d) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (i h : ℕ)
    (hsmall : ∀ s, mo414053_sparse (fun j => (j + 1) * d) h s →
      (∑ k ∈ s, w k) ≤ 1 / (4 * (d : ℝ)))
    (s : Finset ℕ) (hs : mo414053_sparse (fun k => k + 1) h s) :
    (∑ k ∈ s, ‖mo414053_row d w i k‖ ^ 2) ≤ 1 / 4 := by
  classical
  let S := s.filter (fun k => k % d = i)
  have hSparse := mo414053_sparse_mono (Finset.filter_subset (fun k => k % d = i) s) hs
  have hlt (k : ℕ) : k + 1 ≤ (k / d + 1) * d := by
    have h := Nat.mod_lt k hd
    rw [Nat.add_mul, one_mul]
    have he := Nat.div_add_mod k d
    rw [Nat.mul_comm d (k / d)] at he
    omega
  have hinj : Set.InjOn (· / d) ↑S := by
    intro k hk l hl h
    change k / d = l / d at h
    have hkm := (Finset.mem_filter.mp hk).2
    have hlm := (Finset.mem_filter.mp hl).2
    calc
      k = d * (k / d) + k % d := (Nat.div_add_mod _ _).symm
      _ = d * (l / d) + l % d := by rw [h, hkm, hlm]
      _ = l := Nat.div_add_mod _ _
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  calc
    ∑ k ∈ s, ‖mo414053_row d w i k‖ ^ 2 =
        ∑ k ∈ S, (d : ℝ) * w (k / d) := by
      simp only [mo414053_row_energy d w hw, S, Finset.sum_filter, mo414053_weight]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs
      · field_simp
      · rfl
    _ = (d : ℝ) * ∑ k ∈ S.image (· / d), w k := by
      rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (d : ℝ) * (1 / (4 * (d : ℝ))) := mul_le_mul_of_nonneg_left
      (hsmall _ (mo414053_sparse_image (· / d) hlt h S hSparse)) (Nat.cast_nonneg _)
    _ = 1 / 4 := by field_simp

lemma mo414053_row_depth (d : ℕ) : (1 / 4 : ℝ) ^ d * (d : ℝ) ^ 2 ≤ 1 := by
  have hd : (d : ℝ) ≤ 2 ^ d := by
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [Nat.cast_succ, pow_succ]
      have h : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      linarith
  have hsq := (sq_le_sq₀ (show 0 ≤ (d : ℝ) by positivity) (show 0 ≤ (2 : ℝ) ^ d by positivity)).2 hd
  calc
    _ ≤ (1 / 4 : ℝ) ^ d * (2 ^ d) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 := by rw [← pow_mul, Nat.mul_comm d 2, pow_mul, ← mul_pow]; norm_num

structure MO414053Piece (d L : ℕ) where
  U : ℕ
  w : ℕ → ℝ
  start_le : L ≤ U
  nonneg : ∀ i, 0 ≤ w i
  support : ∀ i, w i ≠ 0 → L ≤ i ∧ i < U
  total : ∑ i ∈ Finset.range U, w i = 1
  small : ∀ s, mo414053_sparse (fun j => (j + 1) * d) d s →
    (∑ i ∈ s, w i) ≤ 1 / (4 * (d : ℝ))

noncomputable def mo414053_pick (d L : ℕ) (hd : 0 < d) : MO414053Piece d L := by
  classical
  have hex := mo414053_small_mass (fun j => (j + 1) * d)
    (fun _ _ h => Nat.mul_le_mul_right d (Nat.add_le_add_right h 1)) d L
    (1 / (4 * (d : ℝ))) (by positivity)
  exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.1,
    hex.choose_spec.choose_spec.2.1, hex.choose_spec.choose_spec.2.2.1,
    hex.choose_spec.choose_spec.2.2.2.1, hex.choose_spec.choose_spec.2.2.2.2⟩

noncomputable def mo414053_start : ℕ → ℕ
  | 0 => 0
  | n + 1 => (mo414053_pick (n + 1) (mo414053_start n) (Nat.succ_pos n)).U * (n + 1)

noncomputable def mo414053_piece (n : ℕ) : MO414053Piece (n + 1) (mo414053_start n) :=
  mo414053_pick (n + 1) (mo414053_start n) (Nat.succ_pos n)

lemma mo414053_start_succ (n : ℕ) :
    mo414053_start (n + 1) = (mo414053_piece n).U * (n + 1) := rfl

lemma mo414053_start_mono : Monotone mo414053_start := by
  apply monotone_nat_of_le_succ
  intro n
  rw [mo414053_start_succ]
  exact (mo414053_piece n).start_le.trans (by
    calc
      (mo414053_piece n).U = (mo414053_piece n).U * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_pos _))

noncomputable def mo414053_weights (l k : ℕ) : ℝ≥0 :=
  ⟨mo414053_weight (l + 1) (mo414053_piece l).w k,
    mo414053_weight_nonneg _ _ (mo414053_piece l).nonneg _⟩

lemma mo414053_weights_support (l k : ℕ) (h : (mo414053_weights l k : ℝ) ≠ 0) :
    mo414053_start l ≤ k ∧ k < mo414053_start (l + 1) := by
  have hn : (mo414053_piece l).w (k / (l + 1)) ≠ 0 := by
    intro hk
    apply h
    change mo414053_weight (l + 1) (mo414053_piece l).w k = 0
    simp [mo414053_weight, hk]
  obtain ⟨hlo, hhi⟩ := (mo414053_piece l).support _ hn
  exact ⟨hlo.trans (Nat.div_le_self _ _), by
    rw [mo414053_start_succ]
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos l)).mp hhi⟩

lemma mo414053_weights_disjoint (l j k : ℕ) (h : l ≠ j) (hl : (mo414053_weights l k : ℝ) ≠ 0) :
    (mo414053_weights j k : ℝ) = 0 := by
  by_contra hj
  obtain ⟨hl₁, hl₂⟩ := mo414053_weights_support l k hl
  obtain ⟨hj₁, hj₂⟩ := mo414053_weights_support j k hj
  rcases lt_or_gt_of_ne h with hlj | hjl
  · exact hl₂.not_ge ((mo414053_start_mono (show l + 1 ≤ j from hlj)).trans hj₁)
  · exact hj₂.not_ge ((mo414053_start_mono (show j + 1 ≤ l from hjl)).trans hl₁)

noncomputable def mo414053_rowSeq (l i : ℕ) : MO414053Seq mo414053_weights :=
  Finsupp.onFinset (Finset.range (mo414053_start (l + 1)))
    (mo414053_row (l + 1) (mo414053_piece l).w i) (fun k hk => by
      by_contra! h
      have hh := mo414053_weight_zero (Nat.succ_pos l)
        (fun j hj => by by_contra hn; exact (Nat.not_lt_of_ge hj) ((mo414053_piece l).support j hn).2)
        (show (mo414053_piece l).U * (l + 1) ≤ k by
          rw [← mo414053_start_succ]; exact Nat.not_lt.mp (fun hh => h (Finset.mem_range.mpr hh)))
      exact hk (by simp [mo414053_row, hh]))

lemma mo414053_row_coeff (l i k : ℕ) :
    mo414053_coeff (mo414053_rowSeq l i) k =
      mo414053_row (l + 1) (mo414053_piece l).w i k := rfl

lemma mo414053_rows_bound (l i : ℕ) : ‖mo414053_rowSeq l i‖ ≤ 2 := by
  classical
  let d := l + 1
  let p := mo414053_piece l
  let μ := mo414053_weight d p.w
  let x := mo414053_row d p.w i
  have hμ : ∀ k, 0 ≤ μ k := mo414053_weight_nonneg d p.w p.nonneg
  have hmass (A : Finset ℕ) : (∑ k ∈ A, μ k) ≤ 1 := by
    have htotal : ∑ k ∈ Finset.range (p.U * d), μ k = 1 :=
      (mo414053_weight_sum (Nat.succ_pos l) p.w).trans p.total
    rw [← htotal]
    calc
      ∑ k ∈ A, μ k = ∑ k ∈ A ∩ Finset.range (p.U * d), μ k := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left (fun k hk hn => ?_)
        refine mo414053_weight_zero (U := p.U) (Nat.succ_pos l) (fun j hj => ?_) ?_
        · by_contra h
          exact (Nat.not_lt_of_ge hj) (p.support j h).2
        · exact Nat.not_lt.mp (fun h => hn (Finset.mem_inter.mpr ⟨hk, Finset.mem_range.mpr h⟩))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun k _ _ => hμ k)
  have he (k : ℕ) : ‖x k‖ ^ 2 ≤ (d : ℝ)^2 * μ k := by
    rw [mo414053_row_energy _ _ p.nonneg]
    split_ifs
    · rfl
    · exact mul_nonneg (sq_nonneg _) (hμ k)
  have hleaf (j : ℕ) (A : Finset ℕ) (hA : ∃ a b, A = Finset.Ico a b) :
      ∃ s ⊆ A, s.card ≤ 2 ∧ mo414053_energy (fun k => mo414053_weights j k) A x ≤
        2 * ∑ k ∈ A, μ k + 2 * ∑ k ∈ s, ‖x k‖ ^ 2 := by
    by_cases hj : j = l
    · subst j
      obtain ⟨a, b, rfl⟩ := hA
      exact mo414053_row_leaf (Nat.succ_pos l) p.w p.nonneg i a b
    · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      have hz : (∑ k ∈ A, Real.sqrt (mo414053_weights j k : ℝ) * ‖x k‖) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases h : μ k = 0
        · simp [x, mo414053_row, show mo414053_weight d p.w k = 0 from h]
        · have hz' := mo414053_weights_disjoint l j k (Ne.symm hj) h
          simp [hz']
      simp only [mo414053_energy, hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div,
        Finset.sum_empty, mul_zero, add_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun k _ => hμ k))
  change Real.sqrt (mo414053_sqNorm (mo414053_rowSeq l i)) ≤ 2
  rw [Real.sqrt_le_left (by norm_num)]
  apply ciSup_le
  rintro ⟨T, r⟩
  let A := Finset.range r
  have hA : ∃ a b, A = Finset.Ico a b := ⟨0, r, by simp [A]⟩
  obtain ⟨s, _, hs, hb⟩ := mo414053_row_bound (fun j k => mo414053_weights j k)
    (fun _ _ => NNReal.zero_le_coe) x μ hμ ((d : ℝ)^2) (sq_nonneg _) he hleaf T A hA d
  change mo414053_score (fun j k => mo414053_weights j k) T A (fun k =>
    mo414053_coeff (mo414053_rowSeq l i) k) ≤ _
  simp only [mo414053_row_coeff]
  refine hb.trans ?_
  have hsmall := mo414053_row_sparse_energy (Nat.succ_pos l) p.w p.nonneg i d p.small s hs
  have hdepth := mo414053_row_depth d
  have hsum : 0 ≤ ∑ k ∈ A, μ k := Finset.sum_nonneg (fun k _ => hμ k)
  have hmul := mul_le_mul_of_nonneg_right hdepth hsum
  linarith [hmass A]

lemma mo414053_rows_lower (l : ℕ) (a : ℕ → ℂ) :
    (∑ i ∈ Finset.range (l + 1), ‖a i‖) ≤
      ‖∑ i ∈ Finset.range (l + 1), a i • mo414053_rowSeq l i‖ := by
  classical
  let d := l + 1
  let p := mo414053_piece l
  let μ := mo414053_weight d p.w
  let z : MO414053Seq mo414053_weights := ∑ i ∈ Finset.range d, a i • mo414053_rowSeq l i
  have hk (k : ℕ) : mo414053_coeff z k =
      a (k % d) * mo414053_row d p.w (k % d) k := by
    change (∑ i ∈ Finset.range d, a i • mo414053_coeff (mo414053_rowSeq l i)) k = _
    rw [Finsupp.finsetSum_apply]
    have hm : k % d ∈ Finset.range d := Finset.mem_range.mpr (Nat.mod_lt k (Nat.succ_pos l))
    have hz (i : ℕ) (hi : i ∈ Finset.range d) (hne : i ≠ k % d) :
        (a i • mo414053_coeff (mo414053_rowSeq l i)) k = 0 := by
      change a i * mo414053_coeff (mo414053_rowSeq l i) k = 0
      rw [mo414053_row_coeff]
      simp [mo414053_row, hne.symm, d]
    exact Finset.sum_eq_single_of_mem (k % d) hm hz
  have hcharge (j i : ℕ) (hi : i < d) :
      Real.sqrt (μ (j * d + i)) * ‖mo414053_coeff z (j * d + i)‖ = p.w j * ‖a i‖ := by
    rw [hk, mo414053_mod_cell j i hi, norm_mul, mul_left_comm, mo414053_row_charge _ _ p.nonneg,
      if_pos (mo414053_mod_cell j i hi)]
    have hd : 0 < d := Nat.succ_pos l
    have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [mo414053_weight, mo414053_div_cell hd j i hi]
    field_simp
  have hmass : ∑ k ∈ Finset.range (p.U * d), μ k = 1 :=
    (mo414053_weight_sum (Nat.succ_pos l) p.w).trans p.total
  have hnum : ∑ k ∈ Finset.range (p.U * d), Real.sqrt (μ k) * ‖mo414053_coeff z k‖ =
      ∑ i ∈ Finset.range d, ‖a i‖ := by
    rw [mo414053_sum_cells d p.U (Nat.succ_pos l)]
    have he (j : ℕ) : (∑ i ∈ Finset.range d,
        Real.sqrt (μ (j * d + i)) * ‖mo414053_coeff z (j * d + i)‖) =
        p.w j * ∑ i ∈ Finset.range d, ‖a i‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact hcharge j i (Finset.mem_range.mp hi)
    simp only [he, ← Finset.sum_mul, p.total, one_mul]
  have h := mo414053_raw_le z (.leaf l, p.U * d)
  change mo414053_energy μ (Finset.range (p.U * d)) (mo414053_coeff z) ≤ _ at h
  unfold mo414053_energy at h
  rw [hnum, hmass, div_one] at h
  change _ ≤ Real.sqrt (mo414053_sqNorm z)
  rwa [← Real.sqrt_sq (Finset.sum_nonneg (fun i _ => norm_nonneg (a i))),
    Real.sqrt_le_sqrt_iff (mo414053_sqNorm_nonneg z)]

lemma mo414053_space_has_copies : ∀ n : ℕ,
    ∃ x : ℕ → MO414053Space mo414053_weights, (∀ i < n, ‖x i‖ ≤ 2) ∧
      ∀ a : ℕ → ℂ, (∑ i ∈ Finset.range n, ‖a i‖) ≤ ‖∑ i ∈ Finset.range n, a i • x i‖ := by
  intro n
  cases n with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | succ l =>
    refine ⟨fun i => mo414053_incl (mo414053_rowSeq l i),
      fun i _ => (mo414053_incl_norm _).le.trans (mo414053_rows_bound l i), fun a => ?_⟩
    simp only [← map_smul, ← map_sum, mo414053_incl_norm]
    exact mo414053_rows_lower l a

theorem OMA.solution : type_of% @OMA.S_mo_414053.main := by
  refine ⟨MO414053Space mo414053_weights, inferInstance, inferInstance, inferInstance,
    mo414053_basis mo414053_weights, mo414053_basis_spec _, mo414053_asymptotic _, ?_⟩
  intro p hp _
  exact mo414053_no_fourier_of_uniform_l1 (D := 2) (by norm_num)
    mo414053_space_has_copies hp
