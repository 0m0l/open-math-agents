import OMAReductions.R_aist_optimal_komlos_constant_R1

-- Step aist-optimal-komlos-constant.R1.H1: hypothesis H1 of reduction aist-optimal-komlos-constant.R1
-- Credit: @jguo0513-gif
-- Proof of Akbas-Sra (arXiv:2609.27172) Lemma 2.5 for the product-cosine density on (-C, C)^d.

namespace OMA.P_aist_optimal_komlos_constant_R1_H1

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators Classical

/-! ### Part 1: 1D open convex subsets of (-3, 3) -/

private lemma open_convex_subset_Ioo_eq {I : Set ℝ} (hopen : IsOpen I) (hconv : Convex ℝ I)
    (hsub : I ⊆ Ioo (-3 : ℝ) 3) (hne : I.Nonempty) :
    I = Ioo (sInf I) (sSup I) ∧ -3 ≤ sInf I ∧ sSup I ≤ 3 ∧ sInf I < sSup I := by
  have hbd_lo : BddBelow I := ⟨-3, fun x hx => le_of_lt (hsub hx).1⟩
  have hbd_hi : BddAbove I := ⟨3, fun x hx => le_of_lt (hsub hx).2⟩
  have hlo : -3 ≤ sInf I := le_csInf hne (fun x hx => le_of_lt (hsub hx).1)
  have hhi : sSup I ≤ 3 := csSup_le hne (fun x hx => le_of_lt (hsub hx).2)
  have heq : I = Ioo (sInf I) (sSup I) := by
    ext x
    constructor
    · intro hx
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hx
      have h1 : x - δ / 2 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        have : x - δ / 2 - x = -(δ / 2) := by ring
        rw [this, abs_neg, abs_of_pos (by linarith)]; linarith)
      have h2 : x + δ / 2 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        have : x + δ / 2 - x = δ / 2 := by ring
        rw [this, abs_of_pos (by linarith)]; linarith)
      have ha : sInf I ≤ x - δ / 2 := csInf_le hbd_lo h1
      have hb : x + δ / 2 ≤ sSup I := le_csSup hbd_hi h2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨s₁, hs₁, h1⟩ := exists_lt_of_csInf_lt hne ha
      obtain ⟨s₂, hs₂, h2⟩ := exists_lt_of_lt_csSup hne hb
      exact hconv.ordConnected.out hs₁ hs₂ ⟨le_of_lt h1, le_of_lt h2⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀' : x₀ ∈ Ioo (sInf I) (sSup I) := heq ▸ hx₀
  exact ⟨heq, hlo, hhi, lt_trans hx₀'.1 hx₀'.2⟩

private lemma volume_real_open_convex_subset_Ioo {I : Set ℝ} (hopen : IsOpen I) (hconv : Convex ℝ I)
    (hsub : I ⊆ Ioo (-3 : ℝ) 3) (hne : I.Nonempty) :
    (volume I).toReal = sSup I - sInf I := by
  obtain ⟨heq, -, -, hlt⟩ := open_convex_subset_Ioo_eq hopen hconv hsub hne
  conv_lhs => rw [heq]
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]

private lemma mem_neg_one_or_one_of_volume_gt_two {I : Set ℝ} (hopen : IsOpen I) (hconv : Convex ℝ I)
    (hsub : I ⊆ Ioo (-3 : ℝ) 3) (hvol : 2 < (volume I).toReal) :
    (-1 : ℝ) ∈ I ∨ (1 : ℝ) ∈ I := by
  have hne : I.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty, ENNReal.toReal_zero] at hvol
    linarith
  obtain ⟨heq, hlo, hhi, -⟩ := open_convex_subset_Ioo_eq hopen hconv hsub hne
  have hlen : sSup I - sInf I = (volume I).toReal :=
    (volume_real_open_convex_subset_Ioo hopen hconv hsub hne).symm
  rw [heq]
  by_cases h : sInf I < -1
  · left; exact ⟨h, by linarith⟩
  · right; exact ⟨by linarith, by linarith⟩

/-! ### Part 2: Measure-theoretic and Fubini helpers -/

private lemma map_add_const_measure_eq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure E} {w : E} (hinv : Measure.map (· + w) ν = ν)
    {S : Set E} (hS : MeasurableSet S) :
    ν ((· + w) ⁻¹' S) = ν S := by
  rw [← Measure.map_apply (measurable_add_const w) hS, hinv]

private lemma map_sub_const_measure_eq {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure E} {w : E} (hinv : Measure.map (· - w) ν = ν)
    {S : Set E} (hS : MeasurableSet S) :
    ν ((· - w) ⁻¹' S) = ν S := by
  rw [← Measure.map_apply (measurable_sub_const w) hS, hinv]

private lemma map_sub_const_of_map_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} {u : E}
    (hinv : ∀ t : ℝ, Measure.map (· + t • u) ν = ν) (t : ℝ) :
    Measure.map (· - t • u) ν = ν := by
  have heq : (fun y : E => y - t • u) = (fun y : E => y + (-t) • u) := by
    ext y; simp [sub_eq_add_neg]
  rw [heq]
  exact hinv (-t)

private lemma measurable_measure_prodMk_left' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] {S : Set (X × Y)} (hS : MeasurableSet S) :
    Measurable (fun x : X => μ (Prod.mk x ⁻¹' S)) := by
  have heq : (fun x : X => μ (Prod.mk x ⁻¹' S)) =
      fun x => ∫⁻ y, S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y) ∂μ := by
    ext x
    have hfib : (fun y => S.indicator (fun _ => (1 : ℝ≥0∞)) (x, y)) =
        (Prod.mk x ⁻¹' S).indicator (fun _ => 1) := by
      ext y; by_cases h : (x, y) ∈ S <;> simp [h]
    rw [hfib, lintegral_indicator (hS.preimage measurable_prodMk_left), setLIntegral_one]
  rw [heq]
  exact (measurable_const.indicator hS).lintegral_prod_right'

private lemma symmDiff_measure_add_two_inter {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hνB : ν B = ν A) (hfin : ν A ≠ ⊤) :
    (ν (symmDiff A B)).toReal + 2 * (ν (A ∩ B)).toReal = 2 * (ν A).toReal := by
  have hdisj1 : Disjoint (A \ B) (A ∩ B) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
  have hunion1 : (A \ B) ∪ (A ∩ B) = A := diff_union_inter A B
  have h1 : ν (A \ B) + ν (A ∩ B) = ν A := by
    rw [← measure_union hdisj1 (hA.inter hB), hunion1]
  have hdisj2 : Disjoint (B \ A) (A ∩ B) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1
  have hunion2 : (B \ A) ∪ (A ∩ B) = B := by
    rw [Set.inter_comm]; exact diff_union_inter B A
  have h2 : ν (B \ A) + ν (A ∩ B) = ν B := by
    rw [← measure_union hdisj2 (hA.inter hB), hunion2]
  have hdisj3 : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hsd : ν (symmDiff A B) = ν (A \ B) + ν (B \ A) :=
    measure_union hdisj3 (hB.diff hA)
  have hsum : ν (symmDiff A B) + (ν (A ∩ B) + ν (A ∩ B)) = ν A + ν A := by
    rw [hsd]
    calc ν (A \ B) + ν (B \ A) + (ν (A ∩ B) + ν (A ∩ B))
        = (ν (A \ B) + ν (A ∩ B)) + (ν (B \ A) + ν (A ∩ B)) := by ac_rfl
      _ = ν A + ν B := by rw [h1, h2]
      _ = ν A + ν A := by rw [hνB]
  have hfin_sd : ν (symmDiff A B) ≠ ⊤ := by
    intro htop
    have : ν A + ν A = ⊤ := by rw [← hsum, htop, top_add]
    exact ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩ this
  have hfin_inter : ν (A ∩ B) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hfin_sd (ENNReal.add_ne_top.mpr ⟨hfin_inter, hfin_inter⟩),
    ENNReal.toReal_add hfin_inter hfin_inter,
    ENNReal.toReal_add hfin hfin] at hreal
  linarith

private lemma lintegral_Ioo_sq_abs_sub {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ s₂ in Ioo (-3 : ℝ) 3, g |s₁ - s₂| ∂volume ∂volume =
      2 * ∫⁻ t in Ioo (0 : ℝ) 6, ENNReal.ofReal (6 - t) * g t ∂volume := by
  have hsplit : ∀ s₁ ∈ Ioo (-3 : ℝ) 3,
      ∫⁻ s₂ in Ioo (-3 : ℝ) 3, g |s₁ - s₂| ∂volume =
        (∫⁻ t in Ioo (0 : ℝ) (s₁ + 3), g t ∂volume) +
        (∫⁻ t in Ioo (0 : ℝ) (3 - s₁), g t ∂volume) := by
    intro s₁ hs₁
    have h1 : (Ioo (-3 : ℝ) 3 : Set ℝ) =ᵐ[volume] (Ioo (-3 : ℝ) s₁ ∪ Ioo s₁ 3 : Set ℝ) := by
      have hsub : Ioo (-3 : ℝ) s₁ ∪ Ioo s₁ 3 ⊆ Ioo (-3 : ℝ) 3 := by
        rintro x (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
        · exact ⟨hx1, lt_trans hx2 hs₁.2⟩
        · exact ⟨lt_trans hs₁.1 hx1, hx2⟩
      have hdiff : Ioo (-3 : ℝ) 3 \ (Ioo (-3 : ℝ) s₁ ∪ Ioo s₁ 3) ⊆ {s₁} := by
        rintro x ⟨⟨hx1, hx2⟩, hnot⟩
        simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
        simp only [mem_singleton_iff]
        rcases hnot.1 with h | h <;> rcases hnot.2 with h' | h' <;> linarith
      rw [ae_eq_set]
      constructor
      · exact measure_mono_null hdiff (by simp)
      · rw [diff_eq_empty.mpr hsub]; simp
    rw [setLIntegral_congr h1, lintegral_union isOpen_Ioo.measurableSet
      (Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr (le_of_lt h1.2) h2.1)]
    congr 1
    · have hcongr : Set.EqOn (fun s₂ => g |s₁ - s₂|) (fun s₂ => g (s₁ - s₂)) (Ioo (-3 : ℝ) s₁) := by
        intro s₂ hs₂
        dsimp only
        rw [abs_of_pos (sub_pos.mpr hs₂.2)]
      rw [setLIntegral_congr_fun isOpen_Ioo.measurableSet hcongr]
      rw [← lintegral_indicator isOpen_Ioo.measurableSet, ← lintegral_indicator isOpen_Ioo.measurableSet]
      rw [← lintegral_sub_left_eq_self (fun x => (Ioo (-3 : ℝ) s₁).indicator (fun s₂ => g (s₁ - s₂)) x) s₁]
      congr 1; ext t
      by_cases ht : t ∈ Ioo (0 : ℝ) (s₁ + 3)
      · have hs : s₁ - t ∈ Ioo (-3 : ℝ) s₁ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simp [ht, hs]
      · have hs : s₁ - t ∉ Ioo (-3 : ℝ) s₁ := by
          intro h; apply ht; exact ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [ht, hs]
    · have hcongr : Set.EqOn (fun s₂ => g |s₁ - s₂|) (fun s₂ => g (s₂ - s₁)) (Ioo s₁ 3) := by
        intro s₂ hs₂
        dsimp only
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs₂.1)]
      rw [setLIntegral_congr_fun isOpen_Ioo.measurableSet hcongr]
      rw [← lintegral_indicator isOpen_Ioo.measurableSet, ← lintegral_indicator isOpen_Ioo.measurableSet]
      rw [← lintegral_add_left_eq_self (fun x => (Ioo s₁ 3).indicator (fun s₂ => g (s₂ - s₁)) x) s₁]
      congr 1; ext t
      by_cases ht : t ∈ Ioo (0 : ℝ) (3 - s₁)
      · have hs : s₁ + t ∈ Ioo s₁ 3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp [ht, hs]
      · have hs : s₁ + t ∉ Ioo s₁ 3 := by
          intro h; apply ht; exact ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [ht, hs]
  rw [setLIntegral_congr_fun isOpen_Ioo.measurableSet hsplit]
  have hm1 : Measurable (fun s₁ : ℝ => ∫⁻ t in Ioo (0 : ℝ) (s₁ + 3), g t ∂volume) := by
    have : (fun s₁ : ℝ => ∫⁻ t in Ioo (0 : ℝ) (s₁ + 3), g t ∂volume) =
        fun s₁ => ∫⁻ t, ({p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 + 3}.indicator (fun p => g p.2)) (s₁, t) ∂volume := by
      ext s₁
      rw [← lintegral_indicator isOpen_Ioo.measurableSet]
      congr 1
    rw [this]
    refine Measurable.lintegral_prod_right' ?_
    refine (hg.comp measurable_snd).indicator ?_
    exact (isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd (continuous_fst.add continuous_const)).measurableSet
  rw [lintegral_add_left hm1]
  have hpart1 : ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ t in Ioo (0 : ℝ) (s₁ + 3), g t ∂volume ∂volume =
      ∫⁻ t in Ioo (0 : ℝ) 6, ENNReal.ofReal (6 - t) * g t ∂volume := by
    let F : ℝ → ℝ → ℝ≥0∞ := fun s₁ t =>
      if -3 < s₁ ∧ s₁ < 3 ∧ 0 < t ∧ t < s₁ + 3 then g t else 0
    have hFm : Measurable (Function.uncurry F) := by
      have hset : MeasurableSet {p : ℝ × ℝ | -3 < p.1 ∧ p.1 < 3 ∧ 0 < p.2 ∧ p.2 < p.1 + 3} :=
        ((isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_fst continuous_const).inter
            ((isOpen_lt continuous_const continuous_snd).inter
              (isOpen_lt continuous_snd (continuous_fst.add continuous_const))))).measurableSet
      exact Measurable.ite hset (hg.comp measurable_snd) measurable_const
    have hL : ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ t in Ioo (0 : ℝ) (s₁ + 3), g t ∂volume ∂volume =
        ∫⁻ s₁, ∫⁻ t, F s₁ t ∂volume ∂volume := by
      rw [← lintegral_indicator isOpen_Ioo.measurableSet]
      congr 1; ext s₁
      by_cases hs : s₁ ∈ Ioo (-3 : ℝ) 3
      · simp only [Set.indicator_of_mem hs, ← lintegral_indicator isOpen_Ioo.measurableSet]
        congr 1; ext t
        by_cases ht : t ∈ Ioo (0 : ℝ) (s₁ + 3)
        · simp [F, hs.1, hs.2, ht.1, ht.2]
        · have hnot : ¬ (-3 < s₁ ∧ s₁ < 3 ∧ 0 < t ∧ t < s₁ + 3) := by
            rintro ⟨_, _, h1, h2⟩; exact ht ⟨h1, h2⟩
          simp [F, ht, hnot]
      · simp only [Set.indicator_of_notMem hs]
        symm; refine (lintegral_eq_zero_iff (hFm.comp (measurable_const.prodMk measurable_id))).mpr ?_
        filter_upwards with t
        have hnot : ¬ (-3 < s₁ ∧ s₁ < 3 ∧ 0 < t ∧ t < s₁ + 3) := by
          rintro ⟨h1, h2, _, _⟩; exact hs ⟨h1, h2⟩
        simp [F, hnot]
    rw [hL, lintegral_lintegral_swap hFm.aemeasurable]
    rw [← lintegral_indicator isOpen_Ioo.measurableSet]
    congr 1; ext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 6
    · simp only [Set.indicator_of_mem ht]
      have hfib : (fun s₁ => F s₁ t) = (Ioo (t - 3) 3).indicator (fun _ => g t) := by
        ext s₁
        by_cases hs : s₁ ∈ Ioo (t - 3) 3
        · have hcond : -3 < s₁ ∧ s₁ < 3 ∧ 0 < t ∧ t < s₁ + 3 :=
            ⟨by linarith [hs.1, ht.1], hs.2, ht.1, by linarith [hs.1]⟩
          simp [F, hs, hcond]
        · have hcond : ¬ (-3 < s₁ ∧ s₁ < 3 ∧ 0 < t ∧ t < s₁ + 3) := by
            rintro ⟨_, h2, _, h4⟩; exact hs ⟨by linarith, h2⟩
          simp [F, hs, hcond]
      rw [hfib, lintegral_indicator isOpen_Ioo.measurableSet, setLIntegral_const, Real.volume_Ioo]
      have : 3 - (t - 3) = 6 - t := by ring
      rw [this, mul_comm]
    · simp only [Set.indicator_of_notMem ht]
      refine (lintegral_eq_zero_iff (hFm.comp (measurable_id.prodMk measurable_const))).mpr ?_
      filter_upwards with s₁
      have hcond : ¬ (-3 < s₁ ∧ s₁ < 3 ∧ 0 < t ∧ t < s₁ + 3) := by
        rintro ⟨_, h2, h3, h4⟩; exact ht ⟨h3, by linarith⟩
      simp [F, hcond]
  have hpart2 : ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ t in Ioo (0 : ℝ) (3 - s₁), g t ∂volume ∂volume =
      ∫⁻ t in Ioo (0 : ℝ) 6, ENNReal.ofReal (6 - t) * g t ∂volume := by
    let F : ℝ → ℝ → ℝ≥0∞ := fun s₁ t =>
      if -3 < s₁ ∧ s₁ < 3 ∧ 0 < t ∧ t < 3 - s₁ then g t else 0
    have hFm : Measurable (Function.uncurry F) := by
      have hset : MeasurableSet {p : ℝ × ℝ | -3 < p.1 ∧ p.1 < 3 ∧ 0 < p.2 ∧ p.2 < 3 - p.1} :=
        ((isOpen_lt continuous_const continuous_fst).inter
          ((isOpen_lt continuous_fst continuous_const).inter
            ((isOpen_lt continuous_const continuous_snd).inter
              (isOpen_lt continuous_snd (continuous_const.sub continuous_fst))))).measurableSet
      exact Measurable.ite hset (hg.comp measurable_snd) measurable_const
    have hL : ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ t in Ioo (0 : ℝ) (3 - s₁), g t ∂volume ∂volume =
        ∫⁻ s₁, ∫⁻ t, F s₁ t ∂volume ∂volume := by
      rw [← lintegral_indicator isOpen_Ioo.measurableSet]
      congr 1; ext s₁
      by_cases hs : s₁ ∈ Ioo (-3 : ℝ) 3
      · simp only [Set.indicator_of_mem hs, ← lintegral_indicator isOpen_Ioo.measurableSet]
        congr 1; ext t
        by_cases ht : t ∈ Ioo (0 : ℝ) (3 - s₁)
        · simp [F, hs.1, hs.2, ht.1, ht.2]
        · have hnot : ¬ (-3 < s₁ ∧ s₁ < 3 ∧ 0 < t ∧ t < 3 - s₁) := by
            rintro ⟨_, _, h1, h2⟩; exact ht ⟨h1, h2⟩
          simp [F, ht, hnot]
      · simp only [Set.indicator_of_notMem hs]
        symm; refine (lintegral_eq_zero_iff (hFm.comp (measurable_const.prodMk measurable_id))).mpr ?_
        filter_upwards with t
        have hnot : ¬ (-3 < s₁ ∧ s₁ < 3 ∧ 0 < t ∧ t < 3 - s₁) := by
          rintro ⟨h1, h2, _, _⟩; exact hs ⟨h1, h2⟩
        simp [F, hnot]
    rw [hL, lintegral_lintegral_swap hFm.aemeasurable]
    rw [← lintegral_indicator isOpen_Ioo.measurableSet]
    congr 1; ext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 6
    · simp only [Set.indicator_of_mem ht]
      have hfib : (fun s₁ => F s₁ t) = (Ioo (-3 : ℝ) (3 - t)).indicator (fun _ => g t) := by
        ext s₁
        by_cases hs : s₁ ∈ Ioo (-3 : ℝ) (3 - t)
        · have hcond : -3 < s₁ ∧ s₁ < 3 ∧ 0 < t ∧ t < 3 - s₁ :=
            ⟨hs.1, by linarith [hs.2, ht.1], ht.1, by linarith [hs.2]⟩
          simp [F, hs, hcond]
        · have hcond : ¬ (-3 < s₁ ∧ s₁ < 3 ∧ 0 < t ∧ t < 3 - s₁) := by
            rintro ⟨h1, _, _, h4⟩; exact hs ⟨h1, by linarith⟩
          simp [F, hs, hcond]
      rw [hfib, lintegral_indicator isOpen_Ioo.measurableSet, setLIntegral_const, Real.volume_Ioo]
      have : 3 - t - -3 = 6 - t := by ring
      rw [this, mul_comm]
    · simp only [Set.indicator_of_notMem ht]
      refine (lintegral_eq_zero_iff (hFm.comp (measurable_id.prodMk measurable_const))).mpr ?_
      filter_upwards with s₁
      have hcond : ¬ (-3 < s₁ ∧ s₁ < 3 ∧ 0 < t ∧ t < 3 - s₁) := by
        rintro ⟨h1, _, h3, h4⟩; exact ht ⟨h3, by linarith⟩
      simp [F, hcond]
  rw [hpart1, hpart2, two_mul]

private lemma measurable_measure_symmDiff_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [SigmaFinite ν] {K : Set E} (hK : IsOpen K) (w : E) :
    Measurable (fun t : ℝ => ν (symmDiff K ((· - t • w) ⁻¹' K))) := by
  have hS : MeasurableSet {p : ℝ × E | p.2 ∈ symmDiff K ((· - p.1 • w) ⁻¹' K)} := by
    have h1 : MeasurableSet {p : ℝ × E | p.2 ∈ K} := (hK.preimage continuous_snd).measurableSet
    have h2 : MeasurableSet {p : ℝ × E | p.2 - p.1 • w ∈ K} :=
      (hK.preimage (continuous_snd.sub (continuous_fst.smul continuous_const))).measurableSet
    have heq : {p : ℝ × E | p.2 ∈ symmDiff K ((· - p.1 • w) ⁻¹' K)} =
        symmDiff {p : ℝ × E | p.2 ∈ K} {p : ℝ × E | p.2 - p.1 • w ∈ K} := by
      ext ⟨t, y⟩; simp [Set.mem_symmDiff]
    rw [heq]
    exact h1.symmDiff h2
  exact measurable_measure_prodMk_left' ν hS

private lemma measurable_measure_inter_shift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [SigmaFinite ν] {K : Set E} (hK : IsOpen K) (w : E) :
    Measurable (fun t : ℝ => ν (K ∩ (· - t • w) ⁻¹' K)) := by
  have hS : MeasurableSet {p : ℝ × E | p.2 ∈ K ∧ p.2 - p.1 • w ∈ K} :=
    ((hK.preimage continuous_snd).inter
      (hK.preimage (continuous_snd.sub (continuous_fst.smul continuous_const)))).measurableSet
  exact measurable_measure_prodMk_left' ν hS

/-! ### Part 3: Barycenter lies in an open convex set -/

private lemma barycenter_mem_open_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} {K : Set E}
    (hopen : IsOpen K) (hconv : Convex ℝ K)
    (hpos : 0 < ν K) (hfin : ν K ≠ ⊤)
    (hint : IntegrableOn id K ν) :
    ((ν K).toReal⁻¹ • ∫ y in K, y ∂ν) ∈ K := by
  by_contra hb
  obtain ⟨f, hfa⟩ := geometric_hahn_banach_open_point hconv hopen hb
  set a : ℝ := f ((ν K).toReal⁻¹ • ∫ y in K, y ∂ν) with ha_def
  have hposR : 0 < (ν K).toReal := ENNReal.toReal_pos (ne_of_gt hpos) hfin
  have hcomm : ∫ y in K, f y ∂ν = f (∫ y in K, y ∂ν) := f.integral_comp_comm hint
  have hfb_eq : a = (ν K).toReal⁻¹ * ∫ y in K, f y ∂ν := by
    rw [ha_def, map_smul, smul_eq_mul, hcomm]
  have hint_f : IntegrableOn (fun y => f y) K ν := f.integrable_comp hint
  have hint_const : IntegrableOn (fun _ : E => a) K ν := integrableOn_const (hs := hfin)
  have hint_diff : Integrable (fun y => a - f y) (ν.restrict K) := hint_const.sub hint_f
  have hnonneg : 0 ≤ᵐ[ν.restrict K] fun y => a - f y := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with y hy
    exact le_of_lt (sub_pos.mpr (hfa y hy))
  have hsupp : K ⊆ Function.support (fun y => a - f y) := by
    intro y hy
    simp only [Function.mem_support, ne_eq, sub_eq_zero]
    exact ne_of_gt (hfa y hy)
  have hsupp_pos : 0 < (ν.restrict K) (Function.support (fun y => a - f y)) := by
    calc 0 < ν K := hpos
      _ = (ν.restrict K) K := by rw [Measure.restrict_apply_self]
      _ ≤ (ν.restrict K) (Function.support (fun y => a - f y)) := measure_mono hsupp
  have hpos_int : 0 < ∫ y in K, (a - f y) ∂ν :=
    (integral_pos_iff_support_of_nonneg_ae hnonneg hint_diff).mpr hsupp_pos
  have hdiff_eq : ∫ y in K, (a - f y) ∂ν = a * (ν K).toReal - ∫ y in K, f y ∂ν := by
    rw [integral_sub hint_const hint_f, setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
  have hlt : ∫ y in K, f y ∂ν < a * (ν K).toReal := by linarith
  have hlt2 : (ν K).toReal⁻¹ * ∫ y in K, f y ∂ν < a := by
    rw [inv_mul_lt_iff₀ hposR]
    linarith
  linarith

/-! ### Part 4: Modular lifting lemmas for Akbas-Sra Lemma 2.5 -/

private def sliceSet {E : Type*} [Add E] [SMul ℝ E] (K : Set E) (u₀ : E) (y : E) : Set ℝ :=
  {s : ℝ | s ∈ Ioo (-3 : ℝ) 3 ∧ y + s • u₀ ∈ K}

private noncomputable def sliceLen {E : Type*} [Add E] [SMul ℝ E] (K : Set E) (u₀ : E) (y : E) : ℝ :=
  (volume (sliceSet K u₀ y)).toReal

private def liftedSet {E : Type*} [Add E] [SMul ℝ E] (K : Set E) (u₀ : E) : Set (E × ℝ) :=
  {p | 0 < p.2 ∧ p.2 < sliceLen K u₀ p.1}

private lemma sliceSet_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hopen : IsOpen K) (hconv : Convex ℝ K) (u₀ y : E) :
    sliceSet K u₀ y ⊆ Ioo (-3 : ℝ) 3 ∧
      IsOpen (sliceSet K u₀ y) ∧
      Convex ℝ (sliceSet K u₀ y) ∧
      volume (sliceSet K u₀ y) ≠ ⊤ ∧
      0 ≤ sliceLen K u₀ y ∧ sliceLen K u₀ y ≤ 6 := by
  have hsub : sliceSet K u₀ y ⊆ Ioo (-3 : ℝ) 3 := fun _ hs => hs.1
  have ho : IsOpen (sliceSet K u₀ y) :=
    isOpen_Ioo.inter (hopen.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  have hc : Convex ℝ (sliceSet K u₀ y) := by
    refine (convex_Ioo (-3 : ℝ) 3).inter ?_
    intro s₁ hs₁ s₂ hs₂ a b ha hb hab
    change y + (a * s₁ + b * s₂) • u₀ ∈ K
    have heq : y + (a * s₁ + b * s₂) • u₀ = a • (y + s₁ • u₀) + b • (y + s₂ • u₀) := by
      calc y + (a * s₁ + b * s₂) • u₀
          = (a + b) • y + (a * s₁ + b * s₂) • u₀ := by rw [hab, one_smul]
        _ = a • (y + s₁ • u₀) + b • (y + s₂ • u₀) := by
            rw [add_smul, add_smul, smul_add, smul_add, mul_smul, mul_smul]; abel
    rw [heq]
    exact hconv hs₁ hs₂ ha hb hab
  have hfin : volume (sliceSet K u₀ y) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
  have hle6 : sliceLen K u₀ y ≤ 6 := by
    have h1 : volume (sliceSet K u₀ y) ≤ volume (Ioo (-3 : ℝ) 3) := measure_mono hsub
    have h2 := ENNReal.toReal_mono (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) h1
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)] at h2
    unfold sliceLen
    linarith
  exact ⟨hsub, ho, hc, hfin, ENNReal.toReal_nonneg, hle6⟩

private lemma liftedSet_open_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hopen : IsOpen K) (hconv : Convex ℝ K) (u₀ : E) :
    IsOpen (liftedSet K u₀) ∧ Convex ℝ (liftedSet K u₀) := by
  constructor
  · rw [isOpen_iff_mem_nhds]
    rintro ⟨y₀, h₀⟩ ⟨hh0, hlt⟩
    obtain ⟨hsub, ho, hc, hfin, -, -⟩ := sliceSet_props hopen hconv u₀ y₀
    have hne : (sliceSet K u₀ y₀).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have : sliceLen K u₀ y₀ = 0 := by simp [sliceLen, h]
      linarith
    obtain ⟨heq, -, -, -⟩ := open_convex_subset_Ioo_eq ho hc hsub hne
    have hlen : sSup (sliceSet K u₀ y₀) - sInf (sliceSet K u₀ y₀) = sliceLen K u₀ y₀ :=
      (volume_real_open_convex_subset_Ioo ho hc hsub hne).symm
    set a := sInf (sliceSet K u₀ y₀) with ha_def
    set b := sSup (sliceSet K u₀ y₀) with hb_def
    have hlen' : b - a = sliceLen K u₀ y₀ := by rw [ha_def, hb_def]; exact hlen
    set δ := (b - a - h₀) / 4 with hδ_def
    have hδ : 0 < δ := by linarith
    have hIcc_sub : Icc (a + δ) (b - δ) ⊆ sliceSet K u₀ y₀ := by
      intro s hs
      rw [heq]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmap_open : IsOpen {p : E × ℝ | p.1 + p.2 • u₀ ∈ K} :=
      hopen.preimage (continuous_fst.add (continuous_snd.smul continuous_const))
    have hprod_sub : ({y₀} : Set E) ×ˢ Icc (a + δ) (b - δ) ⊆ {p : E × ℝ | p.1 + p.2 • u₀ ∈ K} := by
      rintro ⟨y, s⟩ ⟨hy, hs⟩
      simp only [mem_singleton_iff] at hy
      subst hy
      exact (hIcc_sub hs).2
    obtain ⟨U, V, hUo, -, hy₀U, hIccV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hmap_open hprod_sub
    have hnhds : U ×ˢ Ioo 0 (h₀ + δ) ∈ 𝓝 (y₀, h₀) :=
      IsOpen.mem_nhds (hUo.prod isOpen_Ioo) ⟨hy₀U rfl, hh0, by linarith⟩
    refine Filter.mem_of_superset hnhds ?_
    rintro ⟨y, h⟩ ⟨hyU, hh1, hh2⟩
    refine ⟨hh1, ?_⟩
    obtain ⟨-, -, -, hfin_y, -, -⟩ := sliceSet_props hopen hconv u₀ y
    have hIoo_sub : Ioo (a + δ) (b - δ) ⊆ sliceSet K u₀ y := by
      intro s hs
      have hs' : s ∈ Icc (a + δ) (b - δ) := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      exact ⟨hsub (hIcc_sub hs'), hUV (Set.mk_mem_prod hyU (hIccV hs'))⟩
    have hvol_le : ENNReal.ofReal ((b - δ) - (a + δ)) ≤ volume (sliceSet K u₀ y) := by
      rw [← Real.volume_Ioo]; exact measure_mono hIoo_sub
    have hreal_le : (b - δ) - (a + δ) ≤ sliceLen K u₀ y := by
      have := ENNReal.toReal_mono hfin_y hvol_le
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    linarith
  · rintro ⟨y₁, h₁⟩ ⟨hh1, hlt1⟩ ⟨y₂, h₂⟩ ⟨hh2, hlt2⟩ c₁ c₂ hc₁ hc₂ hsum
    obtain ⟨hsub1, ho1, hc1, -, -, -⟩ := sliceSet_props hopen hconv u₀ y₁
    obtain ⟨hsub2, ho2, hc2, -, -, -⟩ := sliceSet_props hopen hconv u₀ y₂
    obtain ⟨-, -, -, hfin_c, -, -⟩ := sliceSet_props hopen hconv u₀ (c₁ • y₁ + c₂ • y₂)
    have hne1 : (sliceSet K u₀ y₁).Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
      have : sliceLen K u₀ y₁ = 0 := by simp [sliceLen, h]
      linarith
    have hne2 : (sliceSet K u₀ y₂).Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
      have : sliceLen K u₀ y₂ = 0 := by simp [sliceLen, h]
      linarith
    obtain ⟨heq1, -, -, hab1⟩ := open_convex_subset_Ioo_eq ho1 hc1 hsub1 hne1
    obtain ⟨heq2, -, -, hab2⟩ := open_convex_subset_Ioo_eq ho2 hc2 hsub2 hne2
    set a₁ := sInf (sliceSet K u₀ y₁) with ha1
    set b₁ := sSup (sliceSet K u₀ y₁) with hb1
    set a₂ := sInf (sliceSet K u₀ y₂) with ha2
    set b₂ := sSup (sliceSet K u₀ y₂) with hb2
    have hl1 : b₁ - a₁ = sliceLen K u₀ y₁ := by
      rw [ha1, hb1]; exact (volume_real_open_convex_subset_Ioo ho1 hc1 hsub1 hne1).symm
    have hl2 : b₂ - a₂ = sliceLen K u₀ y₂ := by
      rw [ha2, hb2]; exact (volume_real_open_convex_subset_Ioo ho2 hc2 hsub2 hne2).symm
    set A := c₁ * a₁ + c₂ * a₂ with hA_def
    set B := c₁ * b₁ + c₂ * b₂ with hB_def
    have hBA_eq : B - A = c₁ * (b₁ - a₁) + c₂ * (b₂ - a₂) := by rw [hA_def, hB_def]; ring
    have hBA : 0 < B - A := by
      rw [hBA_eq]
      rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
      · have : c₂ = 1 := by linarith
        subst this; linarith
      · rcases eq_or_lt_of_le hc₂ with rfl | hc₂'
        · have : c₁ = 1 := by linarith
          subst this; linarith
        · exact add_pos (mul_pos hc₁' (sub_pos.mpr hab1)) (mul_pos hc₂' (sub_pos.mpr hab2))
    have hsubI : Ioo A B ⊆ sliceSet K u₀ (c₁ • y₁ + c₂ • y₂) := by
      intro s hs
      set θ := (s - A) / (B - A) with hθ_def
      have hθ0 : 0 < θ := div_pos (sub_pos.mpr hs.1) hBA
      have hθ1 : θ < 1 := (div_lt_one hBA).mpr (by linarith [hs.2])
      set s₁ := a₁ + θ * (b₁ - a₁) with hs1_def
      set s₂ := a₂ + θ * (b₂ - a₂) with hs2_def
      have hs₁ : s₁ ∈ sliceSet K u₀ y₁ := by rw [heq1]; exact ⟨by nlinarith, by nlinarith⟩
      have hs₂ : s₂ ∈ sliceSet K u₀ y₂ := by rw [heq2]; exact ⟨by nlinarith, by nlinarith⟩
      have hs_eq : c₁ * s₁ + c₂ * s₂ = s := by
        have h1 : c₁ * s₁ + c₂ * s₂ = A + θ * (B - A) := by
          rw [hs1_def, hs2_def, hA_def, hB_def]; ring
        rw [h1, hθ_def, div_mul_cancel₀ _ (ne_of_gt hBA)]; ring
      refine ⟨?_, ?_⟩
      · rw [← hs_eq]
        exact convex_Ioo (-3 : ℝ) 3 hs₁.1 hs₂.1 hc₁ hc₂ hsum
      · rw [← hs_eq]
        have hpt : c₁ • y₁ + c₂ • y₂ + (c₁ * s₁ + c₂ * s₂) • u₀ =
            c₁ • (y₁ + s₁ • u₀) + c₂ • (y₂ + s₂ • u₀) := by
          rw [smul_add, smul_add, add_smul, mul_smul, mul_smul]; abel
        rw [hpt]
        exact hconv hs₁.2 hs₂.2 hc₁ hc₂ hsum
    have hvol : ENNReal.ofReal (B - A) ≤ volume (sliceSet K u₀ (c₁ • y₁ + c₂ • y₂)) := by
      rw [← Real.volume_Ioo]; exact measure_mono hsubI
    have hreal : B - A ≤ sliceLen K u₀ (c₁ • y₁ + c₂ • y₂) := by
      have := ENNReal.toReal_mono hfin_c hvol
      rwa [ENNReal.toReal_ofReal (le_of_lt hBA)] at this
    change 0 < c₁ * h₁ + c₂ * h₂ ∧ c₁ * h₁ + c₂ * h₂ < sliceLen K u₀ (c₁ • y₁ + c₂ • y₂)
    have hBA_ℓ : B - A = c₁ * sliceLen K u₀ y₁ + c₂ * sliceLen K u₀ y₂ := by rw [hBA_eq, hl1, hl2]
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
    · have : c₂ = 1 := by linarith
      subst this; exact ⟨by linarith, by linarith⟩
    · rcases eq_or_lt_of_le hc₂ with rfl | hc₂'
      · have : c₁ = 1 := by linarith
        subst this; exact ⟨by linarith, by linarith⟩
      · exact ⟨add_pos (mul_pos hc₁' hh1) (mul_pos hc₂' hh2),
          lt_of_lt_of_le (by rw [hBA_ℓ]; exact add_lt_add (mul_lt_mul_of_pos_left hlt1 hc₁') (mul_lt_mul_of_pos_left hlt2 hc₂')) hreal⟩

private lemma liftedSet_measure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [SigmaFinite ν] {K : Set E} (hopen : IsOpen K) (hconv : Convex ℝ K)
    (u₀ : E) (hinv₀ : ∀ t : ℝ, Measure.map (· + t • u₀) ν = ν) :
    (ν.prod volume) (liftedSet K u₀) = 6 * ν K := by
  have hT_open : IsOpen (liftedSet K u₀) := (liftedSet_open_convex hopen hconv u₀).1
  let S : Set (E × ℝ) := {p | p.2 ∈ Ioo (-3 : ℝ) 3 ∧ p.1 + p.2 • u₀ ∈ K}
  have hS_open : IsOpen S :=
    (isOpen_Ioo.preimage continuous_snd).inter
      (hopen.preimage (continuous_fst.add (continuous_snd.smul continuous_const)))
  rw [Measure.prod_apply hT_open.measurableSet]
  have hfib : ∀ y, volume (Prod.mk y ⁻¹' liftedSet K u₀) = volume (sliceSet K u₀ y) := by
    intro y
    have hfin := (sliceSet_props hopen hconv u₀ y).2.2.2.1
    have : Prod.mk y ⁻¹' liftedSet K u₀ = Ioo 0 (sliceLen K u₀ y) := rfl
    rw [this, Real.volume_Ioo, sub_zero, sliceLen, ENNReal.ofReal_toReal hfin]
  simp_rw [hfib]
  have hJ_lint : ∀ y, volume (sliceSet K u₀ y) =
      ∫⁻ s, S.indicator (fun _ => (1 : ℝ≥0∞)) (y, s) ∂volume := by
    intro y
    have ho := (sliceSet_props hopen hconv u₀ y).2.1
    have : (fun s => S.indicator (fun _ => (1 : ℝ≥0∞)) (y, s)) = (sliceSet K u₀ y).indicator (fun _ => 1) := by
      ext s; by_cases hs : s ∈ sliceSet K u₀ y
      · simp [Set.indicator_of_mem hs, Set.indicator_of_mem (show (y, s) ∈ S from hs)]
      · simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (y, s) ∉ S from hs)]
    rw [this, lintegral_indicator ho.measurableSet, setLIntegral_one]
  simp_rw [hJ_lint]
  have hmS1 : AEMeasurable (Function.uncurry fun y s => S.indicator (fun _ => (1 : ℝ≥0∞)) (y, s)) (ν.prod volume) :=
    (measurable_const.indicator hS_open.measurableSet).aemeasurable
  rw [lintegral_lintegral_swap hmS1]
  have hinner : ∀ s : ℝ, ∫⁻ y, S.indicator (fun _ => (1 : ℝ≥0∞)) (y, s) ∂ν =
      (Ioo (-3 : ℝ) 3).indicator (fun _ => ν K) s := by
    intro s
    by_cases hs : s ∈ Ioo (-3 : ℝ) 3
    · simp only [Set.indicator_of_mem hs]
      have : (fun y => S.indicator (fun _ => (1 : ℝ≥0∞)) (y, s)) =
          ((· + s • u₀) ⁻¹' K).indicator (fun _ => 1) := by
        ext y; by_cases h : y + s • u₀ ∈ K
        · simp [Set.indicator_of_mem (show (y, s) ∈ S from ⟨hs, h⟩),
            Set.indicator_of_mem (show y ∈ (· + s • u₀) ⁻¹' K from h)]
        · simp [Set.indicator_of_notMem (show (y, s) ∉ S from fun hm => h hm.2),
            Set.indicator_of_notMem (show y ∉ (· + s • u₀) ⁻¹' K from h)]
      rw [this, lintegral_indicator (hopen.measurableSet.preimage (measurable_add_const _)),
        setLIntegral_one, map_add_const_measure_eq (hinv₀ s) hopen.measurableSet]
    · simp only [Set.indicator_of_notMem hs]
      have : (fun y => S.indicator (fun _ => (1 : ℝ≥0∞)) (y, s)) = fun _ => 0 := by
        ext y; exact Set.indicator_of_notMem (fun hm => hs hm.1) _
      rw [this, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator isOpen_Ioo.measurableSet, setLIntegral_const, Real.volume_Ioo]
  norm_num; ring

private lemma liftedSet_integrable_and_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [SigmaFinite ν] {K : Set E} (hopen : IsOpen K) (hconv : Convex ℝ K)
    (hfin : ν K ≠ ⊤) (hint : IntegrableOn id K ν)
    (u₀ : E) (hinv₀ : ∀ t : ℝ, Measure.map (· + t • u₀) ν = ν) :
    IntegrableOn id (liftedSet K u₀) (ν.prod volume) ∧
      ∫ p in liftedSet K u₀, p.1 ∂(ν.prod volume) = (6 : ℝ) • ∫ x in K, x ∂ν := by
  have hT_open : IsOpen (liftedSet K u₀) := (liftedSet_open_convex hopen hconv u₀).1
  have hν'T_eq : (ν.prod volume) (liftedSet K u₀) = 6 * ν K :=
    liftedSet_measure_eq ν hopen hconv u₀ hinv₀
  have hν'T_fin : (ν.prod volume) (liftedSet K u₀) ≠ ⊤ := by
    rw [hν'T_eq]; exact ENNReal.mul_ne_top (by norm_num) hfin
  let S : Set (E × ℝ) := {p | p.2 ∈ Ioo (-3 : ℝ) 3 ∧ p.1 + p.2 • u₀ ∈ K}
  have hS_open : IsOpen S :=
    (isOpen_Ioo.preimage continuous_snd).inter
      (hopen.preimage (continuous_fst.add (continuous_snd.smul continuous_const)))
  have hint_S_fst : Integrable (S.indicator (fun p : E × ℝ => p.1)) (ν.prod volume) := by
    refine ⟨(continuous_fst.aestronglyMeasurable).indicator hS_open.measurableSet, ?_⟩
    change ∫⁻ p, ‖S.indicator (fun p : E × ℝ => p.1) p‖ₑ ∂(ν.prod volume) < ⊤
    have hnorm : (fun p : E × ℝ => ‖S.indicator (fun p : E × ℝ => p.1) p‖ₑ) =
        S.indicator (fun p => ‖p.1‖ₑ) := by
      ext p; by_cases hp : p ∈ S <;> simp [hp]
    rw [hnorm]
    have hmS : Measurable (S.indicator (fun p : E × ℝ => ‖p.1‖ₑ)) :=
      (continuous_fst.enorm.measurable).indicator hS_open.measurableSet
    have hmSu : AEMeasurable (Function.uncurry fun y s => S.indicator (fun p : E × ℝ => ‖p.1‖ₑ) (y, s))
        (ν.prod volume) := hmS.aemeasurable
    rw [lintegral_prod _ hmS.aemeasurable, lintegral_lintegral_swap hmSu]
    have hbound : ∀ s, ∫⁻ y, S.indicator (fun p => ‖p.1‖ₑ) (y, s) ∂ν ≤
        (Ioo (-3 : ℝ) 3).indicator (fun _ => (∫⁻ x in K, ‖x‖ₑ ∂ν) + (3 * ‖u₀‖ₑ) * ν K) s := by
      intro s
      by_cases hs : s ∈ Ioo (-3 : ℝ) 3
      · simp only [Set.indicator_of_mem hs]
        have hfib : (fun y => S.indicator (fun p => ‖p.1‖ₑ) (y, s)) =
            ((· + s • u₀) ⁻¹' K).indicator (fun y => ‖y‖ₑ) := by
          ext y; by_cases hy : y + s • u₀ ∈ K
          · simp [Set.indicator_of_mem (show (y, s) ∈ S from ⟨hs, hy⟩),
              Set.indicator_of_mem (show y ∈ (· + s • u₀) ⁻¹' K from hy)]
          · simp [Set.indicator_of_notMem (show (y, s) ∉ S from fun hm => hy hm.2),
              Set.indicator_of_notMem (show y ∉ (· + s • u₀) ⁻¹' K from hy)]
        rw [hfib, lintegral_indicator (hopen.measurableSet.preimage (measurable_add_const _))]
        have hchg : ∫⁻ y in (· + s • u₀) ⁻¹' K, ‖y‖ₑ ∂ν = ∫⁻ x in K, ‖x - s • u₀‖ₑ ∂ν := by
          have h1 : ∫⁻ x in K, ‖x - s • u₀‖ₑ ∂ν =
              ∫⁻ x, K.indicator (fun x => ‖x - s • u₀‖ₑ) x ∂(Measure.map (· + s • u₀) ν) := by
            rw [hinv₀ s, lintegral_indicator hopen.measurableSet]
          rw [h1, lintegral_map ((continuous_sub_right (s • u₀)).enorm.measurable.indicator hopen.measurableSet)
            (measurable_add_const _)]
          rw [← lintegral_indicator (hopen.measurableSet.preimage (measurable_add_const _))]
          congr 1; ext y; by_cases hy : y + s • u₀ ∈ K <;> simp [hy]
        rw [hchg]
        have htri : ∀ x, ‖x - s • u₀‖ₑ ≤ ‖x‖ₑ + 3 * ‖u₀‖ₑ := by
          intro x
          have h1 : ‖x - s • u₀‖ ≤ ‖x‖ + 3 * ‖u₀‖ := by
            have habs : |s| ≤ 3 := abs_le.mpr ⟨le_of_lt hs.1, le_of_lt hs.2⟩
            calc ‖x - s • u₀‖ ≤ ‖x‖ + ‖s • u₀‖ := norm_sub_le _ _
              _ = ‖x‖ + |s| * ‖u₀‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ ‖x‖ + 3 * ‖u₀‖ := by gcongr
          calc ‖x - s • u₀‖ₑ = ENNReal.ofReal ‖x - s • u₀‖ := (ofReal_norm_eq_enorm _).symm
            _ ≤ ENNReal.ofReal (‖x‖ + 3 * ‖u₀‖) := ENNReal.ofReal_le_ofReal h1
            _ = ‖x‖ₑ + 3 * ‖u₀‖ₑ := by
              rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity),
                ENNReal.ofReal_mul (by norm_num), ofReal_norm_eq_enorm, ofReal_norm_eq_enorm]
              norm_num
        calc ∫⁻ x in K, ‖x - s • u₀‖ₑ ∂ν
            ≤ ∫⁻ x in K, (‖x‖ₑ + 3 * ‖u₀‖ₑ) ∂ν := lintegral_mono htri
          _ = (∫⁻ x in K, ‖x‖ₑ ∂ν) + (3 * ‖u₀‖ₑ) * ν K := by
              rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      · simp only [Set.indicator_of_notMem hs]
        have : (fun y => S.indicator (fun p => ‖p.1‖ₑ) (y, s)) = fun _ => 0 := by
          ext y; exact Set.indicator_of_notMem (fun hm => hs hm.1) _
        rw [this, lintegral_zero]
    calc ∫⁻ s, ∫⁻ y, S.indicator (fun p => ‖p.1‖ₑ) (y, s) ∂ν ∂volume
        ≤ ∫⁻ s, (Ioo (-3 : ℝ) 3).indicator (fun _ => (∫⁻ x in K, ‖x‖ₑ ∂ν) + (3 * ‖u₀‖ₑ) * ν K) s ∂volume :=
          lintegral_mono hbound
      _ = 6 * ((∫⁻ x in K, ‖x‖ₑ ∂ν) + (3 * ‖u₀‖ₑ) * ν K) := by
          rw [lintegral_indicator isOpen_Ioo.measurableSet, setLIntegral_const, Real.volume_Ioo]
          norm_num; ring
      _ < ⊤ := by
          refine ENNReal.mul_lt_top (by norm_num) ?_
          have hu₀_lt : ‖u₀‖ₑ < ⊤ := by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_top
          exact ENNReal.add_lt_top.mpr ⟨hint.2, ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hu₀_lt) hfin.lt_top⟩
  have hint_T_fst : IntegrableOn Prod.fst (liftedSet K u₀) (ν.prod volume) := by
    refine ⟨(continuous_fst.aestronglyMeasurable).restrict, ?_⟩
    change ∫⁻ p in liftedSet K u₀, ‖p.1‖ₑ ∂(ν.prod volume) < ⊤
    have heq1 : ∫⁻ p in liftedSet K u₀, ‖p.1‖ₑ ∂(ν.prod volume) =
        ∫⁻ p, S.indicator (fun p => ‖p.1‖ₑ) p ∂(ν.prod volume) := by
      rw [← lintegral_indicator hT_open.measurableSet]
      have hmT : Measurable ((liftedSet K u₀).indicator (fun p : E × ℝ => ‖p.1‖ₑ)) :=
        (continuous_fst.enorm.measurable).indicator hT_open.measurableSet
      have hmS : Measurable (S.indicator (fun p : E × ℝ => ‖p.1‖ₑ)) :=
        (continuous_fst.enorm.measurable).indicator hS_open.measurableSet
      rw [lintegral_prod _ hmT.aemeasurable, lintegral_prod _ hmS.aemeasurable]
      congr 1; ext y
      obtain ⟨-, ho, -, hfin_y, -, -⟩ := sliceSet_props hopen hconv u₀ y
      have h1 : (fun h => (liftedSet K u₀).indicator (fun p : E × ℝ => ‖p.1‖ₑ) (y, h)) =
          (Ioo 0 (sliceLen K u₀ y)).indicator (fun _ => ‖y‖ₑ) := by
        ext h; by_cases hh : h ∈ Ioo 0 (sliceLen K u₀ y)
        · simp [Set.indicator_of_mem (show (y, h) ∈ liftedSet K u₀ from hh), Set.indicator_of_mem hh]
        · simp [Set.indicator_of_notMem (show (y, h) ∉ liftedSet K u₀ from hh), Set.indicator_of_notMem hh]
      have h2 : (fun s => S.indicator (fun p : E × ℝ => ‖p.1‖ₑ) (y, s)) =
          (sliceSet K u₀ y).indicator (fun _ => ‖y‖ₑ) := by
        ext s; by_cases hs : s ∈ sliceSet K u₀ y
        · simp [Set.indicator_of_mem (show (y, s) ∈ S from hs), Set.indicator_of_mem hs]
        · simp [Set.indicator_of_notMem (show (y, s) ∉ S from hs), Set.indicator_of_notMem hs]
      rw [h1, h2, lintegral_indicator isOpen_Ioo.measurableSet,
        lintegral_indicator ho.measurableSet, setLIntegral_const, setLIntegral_const,
        Real.volume_Ioo, sub_zero, sliceLen, ENNReal.ofReal_toReal hfin_y]
    rw [heq1]
    have hnorm : S.indicator (fun p : E × ℝ => ‖p.1‖ₑ) = fun p => ‖S.indicator (fun p : E × ℝ => p.1) p‖ₑ := by
      ext p; by_cases hp : p ∈ S <;> simp [hp]
    rw [hnorm]
    exact hint_S_fst.2
  have hint_T_snd : IntegrableOn Prod.snd (liftedSet K u₀) (ν.prod volume) := by
    refine Integrable.mono' (integrableOn_const (C := (6 : ℝ)) (hs := hν'T_fin))
      (continuous_snd.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem hT_open.measurableSet] with p hp
    rw [Real.norm_eq_abs, abs_of_pos hp.1]
    exact le_trans (le_of_lt hp.2) (sliceSet_props hopen hconv u₀ p.1).2.2.2.2.2
  refine ⟨hint_T_fst.prodMk hint_T_snd, ?_⟩
  rw [← integral_indicator hT_open.measurableSet]
  have hintT_ind : Integrable ((liftedSet K u₀).indicator (fun p : E × ℝ => p.1)) (ν.prod volume) :=
    (integrable_indicator_iff hT_open.measurableSet).mpr hint_T_fst
  rw [integral_prod _ hintT_ind]
  have hinner1 : ∀ y, ∫ h, (liftedSet K u₀).indicator (fun p : E × ℝ => p.1) (y, h) ∂volume =
      ∫ s, S.indicator (fun p : E × ℝ => p.1) (y, s) ∂volume := by
    intro y
    obtain ⟨-, ho, -, -, hnn, -⟩ := sliceSet_props hopen hconv u₀ y
    have h1 : (fun h => (liftedSet K u₀).indicator (fun p : E × ℝ => p.1) (y, h)) =
        (Ioo 0 (sliceLen K u₀ y)).indicator (fun _ => y) := by
      ext h; by_cases hh : h ∈ Ioo 0 (sliceLen K u₀ y)
      · simp [Set.indicator_of_mem (show (y, h) ∈ liftedSet K u₀ from hh), Set.indicator_of_mem hh]
      · simp [Set.indicator_of_notMem (show (y, h) ∉ liftedSet K u₀ from hh), Set.indicator_of_notMem hh]
    have h2 : (fun s => S.indicator (fun p : E × ℝ => p.1) (y, s)) =
        (sliceSet K u₀ y).indicator (fun _ => y) := by
      ext s; by_cases hs : s ∈ sliceSet K u₀ y
      · simp [Set.indicator_of_mem (show (y, s) ∈ S from hs), Set.indicator_of_mem hs]
      · simp [Set.indicator_of_notMem (show (y, s) ∉ S from hs), Set.indicator_of_notMem hs]
    rw [h1, h2, integral_indicator isOpen_Ioo.measurableSet,
      integral_indicator ho.measurableSet, setIntegral_const, setIntegral_const,
      Measure.real_def, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hnn, sliceLen]
  simp_rw [hinner1]
  have hint_Su : Integrable (Function.uncurry fun y s => S.indicator (fun p : E × ℝ => p.1) (y, s)) (ν.prod volume) :=
    hint_S_fst
  rw [integral_integral_swap hint_Su]
  have hinner2 : ∀ s, ∫ y, S.indicator (fun p : E × ℝ => p.1) (y, s) ∂ν =
      (Ioo (-3 : ℝ) 3).indicator (fun s => (∫ x in K, x ∂ν) - s • ((ν K).toReal • u₀)) s := by
    intro s
    by_cases hs : s ∈ Ioo (-3 : ℝ) 3
    · simp only [Set.indicator_of_mem hs]
      have hfib : (fun y => S.indicator (fun p : E × ℝ => p.1) (y, s)) =
          ((· + s • u₀) ⁻¹' K).indicator (fun y => y) := by
        ext y; by_cases hy : y + s • u₀ ∈ K
        · simp [Set.indicator_of_mem (show (y, s) ∈ S from ⟨hs, hy⟩),
            Set.indicator_of_mem (show y ∈ (· + s • u₀) ⁻¹' K from hy)]
        · simp [Set.indicator_of_notMem (show (y, s) ∉ S from fun hm => hy hm.2),
            Set.indicator_of_notMem (show y ∉ (· + s • u₀) ⁻¹' K from hy)]
      rw [hfib, integral_indicator (hopen.measurableSet.preimage (measurable_add_const _))]
      have hchg : ∫ y in (· + s • u₀) ⁻¹' K, y ∂ν = ∫ x in K, (x - s • u₀) ∂ν := by
        have h1 : ∫ x in K, (x - s • u₀) ∂ν =
            ∫ x, K.indicator (fun x => x - s • u₀) x ∂(Measure.map (· + s • u₀) ν) := by
          rw [hinv₀ s, integral_indicator hopen.measurableSet]
        rw [h1, integral_map (measurable_add_const _).aemeasurable
          (((continuous_sub_right (s • u₀)).aestronglyMeasurable).indicator hopen.measurableSet)]
        rw [← integral_indicator (hopen.measurableSet.preimage (measurable_add_const _))]
        congr 1; ext y; by_cases hy : y + s • u₀ ∈ K <;> simp [hy]
      have hint' : IntegrableOn (fun x : E => x) K ν := hint
      rw [hchg, integral_sub hint' (integrableOn_const (C := s • u₀) (hs := hfin)),
        setIntegral_const, Measure.real_def, smul_comm]
    · simp only [Set.indicator_of_notMem hs]
      have : (fun y => S.indicator (fun p : E × ℝ => p.1) (y, s)) = fun _ => 0 := by
        ext y; exact Set.indicator_of_notMem (fun hm => hs hm.1) _
      rw [this, integral_zero]
  simp_rw [hinner2]
  rw [integral_indicator isOpen_Ioo.measurableSet]
  have hint_c1 : IntegrableOn (fun _ : ℝ => ∫ x in K, x ∂ν) (Ioo (-3 : ℝ) 3) volume :=
    integrableOn_const (C := ∫ x in K, x ∂ν) (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hint_c2 : IntegrableOn (fun s : ℝ => s • ((ν K).toReal • u₀)) (Ioo (-3 : ℝ) 3) volume :=
    (continuous_id.smul continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_sub hint_c1 hint_c2, setIntegral_const, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by norm_num)]
  have hzero : ∫ s in Ioo (-3 : ℝ) 3, s • ((ν K).toReal • u₀) ∂volume = 0 := by
    rw [integral_smul_const, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3), integral_id]
    norm_num
  rw [hzero, sub_zero]
  norm_num

private lemma liftedSet_contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [SigmaFinite ν] {K : Set E} (hopen : IsOpen K) (hconv : Convex ℝ K)
    (hfin : ν K ≠ ⊤) (u₀ : E) (hinv₀ : ∀ t : ℝ, Measure.map (· + t • u₀) ν = ν)
    (w : E) (hinvw_sub : Measure.map (· - w) ν = ν) :
    ((ν.prod volume) (symmDiff (liftedSet K u₀) ((· - (w, (0 : ℝ))) ⁻¹' liftedSet K u₀))).toReal ≤
      6 * (ν (symmDiff K ((· - w) ⁻¹' K))).toReal := by
  have hT_open : IsOpen (liftedSet K u₀) := (liftedSet_open_convex hopen hconv u₀).1
  have hTw_open : IsOpen ((· - (w, (0 : ℝ))) ⁻¹' liftedSet K u₀) :=
    hT_open.preimage (continuous_id.sub continuous_const)
  have hKw_open : IsOpen ((· - w) ⁻¹' K) := hopen.preimage (continuous_id.sub continuous_const)
  let S : Set (E × ℝ) := {p | p.2 ∈ Ioo (-3 : ℝ) 3 ∧ p.1 + p.2 • u₀ ∈ K}
  have hS_open : IsOpen S :=
    (isOpen_Ioo.preimage continuous_snd).inter
      (hopen.preimage (continuous_fst.add (continuous_snd.smul continuous_const)))
  let Sw : Set (E × ℝ) := (· - (w, (0 : ℝ))) ⁻¹' S
  have hSw_open : IsOpen Sw := hS_open.preimage (continuous_id.sub continuous_const)
  have hsd_T : (ν.prod volume) (symmDiff (liftedSet K u₀) ((· - (w, (0 : ℝ))) ⁻¹' liftedSet K u₀)) ≤
      6 * ν (symmDiff K ((· - w) ⁻¹' K)) := by
    rw [Measure.prod_apply (hT_open.measurableSet.symmDiff hTw_open.measurableSet)]
    have hfib_le : ∀ y : E,
        volume (Prod.mk y ⁻¹' symmDiff (liftedSet K u₀) ((· - (w, (0 : ℝ))) ⁻¹' liftedSet K u₀)) ≤
          volume (symmDiff (sliceSet K u₀ y) (sliceSet K u₀ (y - w))) := by
      intro y
      obtain ⟨hsub_y, -, -, hfin_y, hnn_y, -⟩ := sliceSet_props hopen hconv u₀ y
      obtain ⟨hsub_yw, -, -, hfin_yw, hnn_yw, -⟩ := sliceSet_props hopen hconv u₀ (y - w)
      have hfib_eq : Prod.mk y ⁻¹' symmDiff (liftedSet K u₀) ((· - (w, (0 : ℝ))) ⁻¹' liftedSet K u₀) =
          symmDiff (Ioo 0 (sliceLen K u₀ y)) (Ioo 0 (sliceLen K u₀ (y - w))) := by
        ext h; simp [liftedSet, Set.mem_symmDiff]
      rw [hfib_eq]
      have hvol_sd : volume (symmDiff (Ioo 0 (sliceLen K u₀ y)) (Ioo 0 (sliceLen K u₀ (y - w)))) =
          ENNReal.ofReal |sliceLen K u₀ y - sliceLen K u₀ (y - w)| := by
        rcases le_total (sliceLen K u₀ y) (sliceLen K u₀ (y - w)) with hle | hle
        · rw [symmDiff_of_le (Ioo_subset_Ioo_right hle), abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          by_cases h0 : sliceLen K u₀ y = 0
          · simp [h0, Real.volume_Ioo]
          · have hpos_y : 0 < sliceLen K u₀ y := lt_of_le_of_ne hnn_y (Ne.symm h0)
            have hdiff' : Ioo 0 (sliceLen K u₀ (y - w)) \ Ioo 0 (sliceLen K u₀ y) =
                Ico (sliceLen K u₀ y) (sliceLen K u₀ (y - w)) := by
              ext h; simp only [mem_diff, mem_Ioo, mem_Ico, not_and, not_lt]
              constructor
              · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3 h1, h2⟩
              · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le hpos_y h1, h2⟩, fun _ => h1⟩
            rw [hdiff', Real.volume_Ico]
        · rw [symmDiff_comm, symmDiff_of_le (Ioo_subset_Ioo_right hle), abs_of_nonneg (sub_nonneg.mpr hle)]
          by_cases h0 : sliceLen K u₀ (y - w) = 0
          · simp [h0, Real.volume_Ioo]
          · have hpos_yw : 0 < sliceLen K u₀ (y - w) := lt_of_le_of_ne hnn_yw (Ne.symm h0)
            have hdiff' : Ioo 0 (sliceLen K u₀ y) \ Ioo 0 (sliceLen K u₀ (y - w)) =
                Ico (sliceLen K u₀ (y - w)) (sliceLen K u₀ y) := by
              ext h; simp only [mem_diff, mem_Ioo, mem_Ico, not_and, not_lt]
              constructor
              · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3 h1, h2⟩
              · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le hpos_yw h1, h2⟩, fun _ => h1⟩
            rw [hdiff', Real.volume_Ico]
      rw [hvol_sd]
      have hfin_sd : volume (symmDiff (sliceSet K u₀ y) (sliceSet K u₀ (y - w))) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          (measure_mono (Set.symmDiff_subset_union.trans (union_subset hsub_y hsub_yw)))
      rw [← ENNReal.ofReal_toReal hfin_sd]
      apply ENNReal.ofReal_le_ofReal
      have hle1 : volume (sliceSet K u₀ y) ≤
          volume (sliceSet K u₀ (y - w)) + volume (symmDiff (sliceSet K u₀ y) (sliceSet K u₀ (y - w))) := by
        calc volume (sliceSet K u₀ y)
            ≤ volume (sliceSet K u₀ (y - w) ∪ (sliceSet K u₀ y \ sliceSet K u₀ (y - w))) :=
              measure_mono (fun s hs => by by_cases h : s ∈ sliceSet K u₀ (y - w) <;> simp [h, hs])
          _ ≤ volume (sliceSet K u₀ (y - w)) + volume (sliceSet K u₀ y \ sliceSet K u₀ (y - w)) :=
              measure_union_le _ _
          _ ≤ volume (sliceSet K u₀ (y - w)) + volume (symmDiff (sliceSet K u₀ y) (sliceSet K u₀ (y - w))) := by
              gcongr; exact subset_union_left
      have hle2 : volume (sliceSet K u₀ (y - w)) ≤
          volume (sliceSet K u₀ y) + volume (symmDiff (sliceSet K u₀ y) (sliceSet K u₀ (y - w))) := by
        calc volume (sliceSet K u₀ (y - w))
            ≤ volume (sliceSet K u₀ y ∪ (sliceSet K u₀ (y - w) \ sliceSet K u₀ y)) :=
              measure_mono (fun s hs => by by_cases h : s ∈ sliceSet K u₀ y <;> simp [h, hs])
          _ ≤ volume (sliceSet K u₀ y) + volume (sliceSet K u₀ (y - w) \ sliceSet K u₀ y) :=
              measure_union_le _ _
          _ ≤ volume (sliceSet K u₀ y) + volume (symmDiff (sliceSet K u₀ y) (sliceSet K u₀ (y - w))) := by
              gcongr; exact subset_union_right
      have hr1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_yw, hfin_sd⟩) hle1
      have hr2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_y, hfin_sd⟩) hle2
      rw [ENNReal.toReal_add hfin_yw hfin_sd] at hr1
      rw [ENNReal.toReal_add hfin_y hfin_sd] at hr2
      unfold sliceLen
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc ∫⁻ y, volume (Prod.mk y ⁻¹' symmDiff (liftedSet K u₀) ((· - (w, (0 : ℝ))) ⁻¹' liftedSet K u₀)) ∂ν
        ≤ ∫⁻ y, volume (symmDiff (sliceSet K u₀ y) (sliceSet K u₀ (y - w))) ∂ν := lintegral_mono hfib_le
      _ = ∫⁻ y, ∫⁻ s, (symmDiff S Sw).indicator (fun _ => (1 : ℝ≥0∞)) (y, s) ∂volume ∂ν := by
          congr 1; ext y
          have ho1 := (sliceSet_props hopen hconv u₀ y).2.1
          have ho2 := (sliceSet_props hopen hconv u₀ (y - w)).2.1
          have hfib : (fun s => (symmDiff S Sw).indicator (fun _ => (1 : ℝ≥0∞)) (y, s)) =
              (symmDiff (sliceSet K u₀ y) (sliceSet K u₀ (y - w))).indicator (fun _ => 1) := by
            ext s
            have hiff : (y, s) ∈ symmDiff S Sw ↔ s ∈ symmDiff (sliceSet K u₀ y) (sliceSet K u₀ (y - w)) := by
              simp [Sw, S, sliceSet, Set.mem_symmDiff]
            by_cases h : s ∈ symmDiff (sliceSet K u₀ y) (sliceSet K u₀ (y - w))
            · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
            · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
          rw [hfib, lintegral_indicator (ho1.measurableSet.symmDiff ho2.measurableSet), setLIntegral_one]
      _ = ∫⁻ s, ∫⁻ y, (symmDiff S Sw).indicator (fun _ => (1 : ℝ≥0∞)) (y, s) ∂ν ∂volume := by
          have hm : AEMeasurable (Function.uncurry fun y s =>
              (symmDiff S Sw).indicator (fun _ => (1 : ℝ≥0∞)) (y, s)) (ν.prod volume) :=
            (measurable_const.indicator (hS_open.measurableSet.symmDiff hSw_open.measurableSet)).aemeasurable
          exact lintegral_lintegral_swap hm
      _ = 6 * ν (symmDiff K ((· - w) ⁻¹' K)) := by
          have hinner : ∀ s, ∫⁻ y, (symmDiff S Sw).indicator (fun _ => (1 : ℝ≥0∞)) (y, s) ∂ν =
              (Ioo (-3 : ℝ) 3).indicator (fun _ => ν (symmDiff K ((· - w) ⁻¹' K))) s := by
            intro s
            by_cases hs : s ∈ Ioo (-3 : ℝ) 3
            · simp only [Set.indicator_of_mem hs]
              have hfib : (fun y => (symmDiff S Sw).indicator (fun _ => (1 : ℝ≥0∞)) (y, s)) =
                  ((· + s • u₀) ⁻¹' symmDiff K ((· - w) ⁻¹' K)).indicator (fun _ => 1) := by
                ext y
                have hsub : y + s • u₀ - w = y - w + s • u₀ := by abel
                have hiff : (y, s) ∈ symmDiff S Sw ↔ y ∈ (· + s • u₀) ⁻¹' symmDiff K ((· - w) ⁻¹' K) := by
                  simp only [Sw, S, Set.mem_symmDiff, mem_preimage, mem_setOf_eq, Prod.mk_sub_mk,
                    sub_zero, hs, true_and, hsub]
                by_cases h : y ∈ (· + s • u₀) ⁻¹' symmDiff K ((· - w) ⁻¹' K)
                · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
                · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
              rw [hfib,
                lintegral_indicator ((hopen.measurableSet.symmDiff hKw_open.measurableSet).preimage (measurable_add_const _)),
                setLIntegral_one,
                map_add_const_measure_eq (hinv₀ s) (hopen.measurableSet.symmDiff hKw_open.measurableSet)]
            · simp only [Set.indicator_of_notMem hs]
              have hzero : (fun y => (symmDiff S Sw).indicator (fun _ => (1 : ℝ≥0∞)) (y, s)) = fun _ => 0 := by
                ext y
                refine Set.indicator_of_notMem ?_ _
                simp only [Sw, S, Set.mem_symmDiff, mem_preimage, mem_setOf_eq, Prod.mk_sub_mk, sub_zero]
                rintro (⟨⟨h1, _⟩, _⟩ | ⟨⟨h1, _⟩, _⟩) <;> exact hs h1
              rw [hzero, lintegral_zero]
          simp_rw [hinner]
          rw [lintegral_indicator isOpen_Ioo.measurableSet, setLIntegral_const, Real.volume_Ioo]
          norm_num; ring
  have hKw_eq : ν ((· - w) ⁻¹' K) = ν K := map_sub_const_measure_eq hinvw_sub hopen.measurableSet
  have hfin_Kw : ν (symmDiff K ((· - w) ⁻¹' K)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩)
      ((measure_mono Set.symmDiff_subset_union).trans ((measure_union_le _ _).trans (by rw [hKw_eq])))
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hfin_Kw) hsd_T
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal

private lemma liftedSet_snd_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [SigmaFinite ν] {K : Set E} (hopen : IsOpen K) (hconv : Convex ℝ K)
    (hpos : 0 < ν K) (hfin : ν K ≠ ⊤) (hint : IntegrableOn id K ν)
    (u₀ : E) (hinv₀ : ∀ t : ℝ, Measure.map (· + t • u₀) ν = ν)
    (hD0 : (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) *
      (ν (symmDiff K ((· - t • u₀) ⁻¹' K))).toReal ≤ (ν K).toReal) :
    (2 : ℝ) ≤ (((ν.prod volume) (liftedSet K u₀)).toReal⁻¹ * ∫ p in liftedSet K u₀, p.2 ∂(ν.prod volume)) := by
  have hT_open : IsOpen (liftedSet K u₀) := (liftedSet_open_convex hopen hconv u₀).1
  have hν'T_eq : (ν.prod volume) (liftedSet K u₀) = 6 * ν K :=
    liftedSet_measure_eq ν hopen hconv u₀ hinv₀
  have hν'T_fin : (ν.prod volume) (liftedSet K u₀) ≠ ⊤ := by
    rw [hν'T_eq]; exact ENNReal.mul_ne_top (by norm_num) hfin
  have hν'T_real : ((ν.prod volume) (liftedSet K u₀)).toReal = 6 * (ν K).toReal := by
    rw [hν'T_eq, ENNReal.toReal_mul]; norm_num
  have hinv₀_sub : ∀ t : ℝ, Measure.map (· - t • u₀) ν = ν := map_sub_const_of_map_add hinv₀
  let S : Set (E × ℝ) := {p | p.2 ∈ Ioo (-3 : ℝ) 3 ∧ p.1 + p.2 • u₀ ∈ K}
  have hS_open : IsOpen S :=
    (isOpen_Ioo.preimage continuous_snd).inter
      (hopen.preimage (continuous_fst.add (continuous_snd.smul continuous_const)))
  have hℓ_meas : Measurable (sliceLen K u₀) :=
    (measurable_measure_prodMk_left' volume hS_open.measurableSet).ennreal_toReal
  have hint_T_snd : IntegrableOn Prod.snd (liftedSet K u₀) (ν.prod volume) := by
    refine Integrable.mono' (integrableOn_const (C := (6 : ℝ)) (hs := hν'T_fin))
      (continuous_snd.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem hT_open.measurableSet] with p hp
    rw [Real.norm_eq_abs, abs_of_pos hp.1]
    exact le_trans (le_of_lt hp.2) (sliceSet_props hopen hconv u₀ p.1).2.2.2.2.2
  have hI2 : ∫ p in liftedSet K u₀, p.2 ∂(ν.prod volume) = (1 / 2 : ℝ) * ∫ y, sliceLen K u₀ y ^ 2 ∂ν := by
    rw [← integral_indicator hT_open.measurableSet]
    rw [integral_prod _ ((integrable_indicator_iff hT_open.measurableSet).mpr hint_T_snd)]
    have hinner : ∀ y, ∫ h, (liftedSet K u₀).indicator (fun p : E × ℝ => p.2) (y, h) ∂volume =
        (1 / 2 : ℝ) * sliceLen K u₀ y ^ 2 := by
      intro y
      have hnn := (sliceSet_props hopen hconv u₀ y).2.2.2.2.1
      have h1 : (fun h => (liftedSet K u₀).indicator (fun p : E × ℝ => p.2) (y, h)) =
          (Ioo 0 (sliceLen K u₀ y)).indicator (fun h => h) := by
        ext h; by_cases hh : h ∈ Ioo 0 (sliceLen K u₀ y)
        · rw [Set.indicator_of_mem (show (y, h) ∈ liftedSet K u₀ from hh), Set.indicator_of_mem hh]
        · rw [Set.indicator_of_notMem (show (y, h) ∉ liftedSet K u₀ from hh), Set.indicator_of_notMem hh]
      rw [h1, integral_indicator isOpen_Ioo.measurableSet,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hnn, integral_id]
      ring
    simp_rw [hinner]
    rw [integral_const_mul]
  let g : ℝ → ℝ≥0∞ := fun t => ν (K ∩ (· - t • u₀) ⁻¹' K)
  have hg_meas : Measurable g := measurable_measure_inter_shift ν hopen u₀
  have hℓ2_lint : ∫⁻ y, ENNReal.ofReal (sliceLen K u₀ y ^ 2) ∂ν =
      2 * ∫⁻ t in Ioo (0 : ℝ) 6, ENNReal.ofReal (6 - t) * g t ∂volume := by
    have hsq : ∀ y, ENNReal.ofReal (sliceLen K u₀ y ^ 2) =
        ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ s₂ in Ioo (-3 : ℝ) 3,
          (if y + s₁ • u₀ ∈ K ∧ y + s₂ • u₀ ∈ K then (1 : ℝ≥0∞) else 0) ∂volume ∂volume := by
      intro y
      obtain ⟨-, ho, -, hfin_y, hnn, -⟩ := sliceSet_props hopen hconv u₀ y
      rw [sq, ENNReal.ofReal_mul hnn, sliceLen, ENNReal.ofReal_toReal hfin_y]
      have hJ_l : volume (sliceSet K u₀ y) =
          ∫⁻ s in Ioo (-3 : ℝ) 3, (if y + s • u₀ ∈ K then (1 : ℝ≥0∞) else 0) ∂volume := by
        rw [← lintegral_indicator isOpen_Ioo.measurableSet]
        have heq : (fun s => (Ioo (-3 : ℝ) 3).indicator (fun s => if y + s • u₀ ∈ K then (1 : ℝ≥0∞) else 0) s) =
            (sliceSet K u₀ y).indicator (fun _ => 1) := by
          ext s
          by_cases h1 : s ∈ Ioo (-3 : ℝ) 3
          · by_cases h2 : y + s • u₀ ∈ K
            · rw [Set.indicator_of_mem h1, if_pos h2, Set.indicator_of_mem (show s ∈ sliceSet K u₀ y from ⟨h1, h2⟩)]
            · rw [Set.indicator_of_mem h1, if_neg h2, Set.indicator_of_notMem (show s ∉ sliceSet K u₀ y from fun hm => h2 hm.2)]
          · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show s ∉ sliceSet K u₀ y from fun hm => h1 hm.1)]
        rw [heq, lintegral_indicator ho.measurableSet, setLIntegral_one]
      conv_lhs => rw [hJ_l]
      have hm_ite : Measurable (fun s : ℝ => if y + s • u₀ ∈ K then (1 : ℝ≥0∞) else 0) :=
        Measurable.ite (hopen.preimage (by fun_prop : Continuous fun s : ℝ => y + s • u₀)).measurableSet
          measurable_const measurable_const
      rw [← lintegral_mul_const _ hm_ite]
      congr 1; ext s₁
      by_cases h1 : y + s₁ • u₀ ∈ K
      · simp [h1]
      · simp [h1]
    simp_rw [hsq]
    have hm3 : Measurable (fun p : E × ℝ × ℝ =>
        (if p.2.1 ∈ Ioo (-3 : ℝ) 3 ∧ p.2.2 ∈ Ioo (-3 : ℝ) 3 ∧
          p.1 + p.2.1 • u₀ ∈ K ∧ p.1 + p.2.2 • u₀ ∈ K then (1 : ℝ≥0∞) else 0)) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      have h1 : IsOpen {p : E × ℝ × ℝ | p.2.1 ∈ Ioo (-3 : ℝ) 3} :=
        isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)
      have h2 : IsOpen {p : E × ℝ × ℝ | p.2.2 ∈ Ioo (-3 : ℝ) 3} :=
        isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
      have h3 : IsOpen {p : E × ℝ × ℝ | p.1 + p.2.1 • u₀ ∈ K} :=
        hopen.preimage (continuous_fst.add ((continuous_fst.comp continuous_snd).smul continuous_const))
      have h4 : IsOpen {p : E × ℝ × ℝ | p.1 + p.2.2 • u₀ ∈ K} :=
        hopen.preimage (continuous_fst.add ((continuous_snd.comp continuous_snd).smul continuous_const))
      exact (h1.inter (h2.inter (h3.inter h4))).measurableSet
    have hstep1 : ∫⁻ y, ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ s₂ in Ioo (-3 : ℝ) 3,
          (if y + s₁ • u₀ ∈ K ∧ y + s₂ • u₀ ∈ K then (1 : ℝ≥0∞) else 0) ∂volume ∂volume ∂ν =
        ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ s₂ in Ioo (-3 : ℝ) 3,
          ∫⁻ y, (if y + s₁ • u₀ ∈ K ∧ y + s₂ • u₀ ∈ K then (1 : ℝ≥0∞) else 0) ∂ν ∂volume ∂volume := by
      have hL : ∀ y, ∫⁻ s₁ in Ioo (-3 : ℝ) 3, ∫⁻ s₂ in Ioo (-3 : ℝ) 3,
            (if y + s₁ • u₀ ∈ K ∧ y + s₂ • u₀ ∈ K then (1 : ℝ≥0∞) else 0) ∂volume ∂volume =
          ∫⁻ q : ℝ × ℝ, (if q.1 ∈ Ioo (-3 : ℝ) 3 ∧ q.2 ∈ Ioo (-3 : ℝ) 3 ∧
            y + q.1 • u₀ ∈ K ∧ y + q.2 • u₀ ∈ K then (1 : ℝ≥0∞) else 0) ∂(volume.prod volume) := by
        intro y
        have hm3y : AEMeasurable (fun q : ℝ × ℝ => if q.1 ∈ Ioo (-3 : ℝ) 3 ∧ q.2 ∈ Ioo (-3 : ℝ) 3 ∧
            y + q.1 • u₀ ∈ K ∧ y + q.2 • u₀ ∈ K then (1 : ℝ≥0∞) else 0) (volume.prod volume) :=
          (hm3.comp measurable_prodMk_left).aemeasurable
        rw [lintegral_prod _ hm3y]
        rw [← lintegral_indicator isOpen_Ioo.measurableSet]
        congr 1; ext s₁
        by_cases hs1 : s₁ ∈ Ioo (-3 : ℝ) 3
        · simp only [Set.indicator_of_mem hs1, ← lintegral_indicator isOpen_Ioo.measurableSet]
          congr 1; ext s₂
          by_cases hs2 : s₂ ∈ Ioo (-3 : ℝ) 3 <;> simp [hs1, hs2]
        · simp [hs1]
      simp_rw [hL]
      have hm3u : AEMeasurable (Function.uncurry fun (y : E) (q : ℝ × ℝ) =>
          if q.1 ∈ Ioo (-3 : ℝ) 3 ∧ q.2 ∈ Ioo (-3 : ℝ) 3 ∧
            y + q.1 • u₀ ∈ K ∧ y + q.2 • u₀ ∈ K then (1 : ℝ≥0∞) else 0) (ν.prod (volume.prod volume)) :=
        hm3.aemeasurable
      rw [lintegral_lintegral_swap hm3u]
      have hm_y : Measurable (fun q : ℝ × ℝ => ∫⁻ y, (if q.1 ∈ Ioo (-3 : ℝ) 3 ∧ q.2 ∈ Ioo (-3 : ℝ) 3 ∧
          y + q.1 • u₀ ∈ K ∧ y + q.2 • u₀ ∈ K then (1 : ℝ≥0∞) else 0) ∂ν) :=
        Measurable.lintegral_prod_left' hm3
      rw [lintegral_prod _ hm_y.aemeasurable]
      rw [← lintegral_indicator isOpen_Ioo.measurableSet]
      congr 1; ext s₁
      by_cases hs1 : s₁ ∈ Ioo (-3 : ℝ) 3
      · simp only [Set.indicator_of_mem hs1, ← lintegral_indicator isOpen_Ioo.measurableSet]
        congr 1; ext s₂
        by_cases hs2 : s₂ ∈ Ioo (-3 : ℝ) 3 <;> simp [hs1, hs2]
      · simp [hs1]
    rw [hstep1]
    have hinner_g : ∀ s₁ s₂ : ℝ,
        ∫⁻ y, (if y + s₁ • u₀ ∈ K ∧ y + s₂ • u₀ ∈ K then (1 : ℝ≥0∞) else 0) ∂ν = g |s₁ - s₂| := by
      intro s₁ s₂
      let A12 : Set E := {y | y + s₁ • u₀ ∈ K ∧ y + s₂ • u₀ ∈ K}
      have h1 : (fun y => if y + s₁ • u₀ ∈ K ∧ y + s₂ • u₀ ∈ K then (1 : ℝ≥0∞) else 0) =
          A12.indicator (fun _ => 1) := by
        ext y; by_cases h : y + s₁ • u₀ ∈ K ∧ y + s₂ • u₀ ∈ K
        · rw [if_pos h, Set.indicator_of_mem (show y ∈ A12 from h)]
        · rw [if_neg h, Set.indicator_of_notMem (show y ∉ A12 from h)]
      have hopen12 : IsOpen A12 :=
        (hopen.preimage (continuous_id.add continuous_const)).inter
          (hopen.preimage (continuous_id.add continuous_const))
      rw [h1, lintegral_indicator hopen12.measurableSet, setLIntegral_one]
      rcases le_total s₂ s₁ with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have hpre : A12 = (· + s₁ • u₀) ⁻¹' (K ∩ (· - (s₁ - s₂) • u₀) ⁻¹' K) := by
          ext y; simp only [A12, mem_setOf_eq, mem_preimage, mem_inter_iff]
          have : y + s₁ • u₀ - (s₁ - s₂) • u₀ = y + s₂ • u₀ := by rw [sub_smul]; abel
          rw [this]
        rw [hpre, map_add_const_measure_eq (hinv₀ s₁)
          (hopen.measurableSet.inter (hopen.measurableSet.preimage (measurable_sub_const _)))]
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        have hpre : A12 = (· + s₂ • u₀) ⁻¹' (K ∩ (· - (s₂ - s₁) • u₀) ⁻¹' K) := by
          ext y; simp only [A12, mem_setOf_eq, mem_preimage, mem_inter_iff]
          have : y + s₂ • u₀ - (s₂ - s₁) • u₀ = y + s₁ • u₀ := by rw [sub_smul]; abel
          rw [this, and_comm]
        rw [hpre, map_add_const_measure_eq (hinv₀ s₂)
          (hopen.measurableSet.inter (hopen.measurableSet.preimage (measurable_sub_const _)))]
    simp_rw [hinner_g]
    exact lintegral_Ioo_sq_abs_sub hg_meas
  have hℓ2_real : ∫ y, sliceLen K u₀ y ^ 2 ∂ν = 2 * ∫ t in (0 : ℝ)..6, (6 - t) * (g t).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => sq_nonneg _)
      (hℓ_meas.pow_const 2).aestronglyMeasurable, hℓ2_lint,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    congr 1
    have hm_rhs : Measurable (fun t : ℝ => (6 - t) * (g t).toReal) :=
      (measurable_const.sub measurable_id).mul hg_meas.ennreal_toReal
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem isOpen_Ioo.measurableSet fun t ht =>
          mul_nonneg (by linarith [ht.2]) ENNReal.toReal_nonneg)
        hm_rhs.aestronglyMeasurable]
    congr 1
    refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => ?_
    have hgt_fin : g t ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
    rw [ENNReal.ofReal_mul (by linarith [ht.2]), ENNReal.ofReal_toReal hgt_fin]
  have hsub_g : ∫ t in (0 : ℝ)..6, (6 - t) * (g t).toReal =
      18 * (ν K).toReal - (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) *
        (ν (symmDiff K ((· - t • u₀) ⁻¹' K))).toReal := by
    have heq_fn : ∀ t : ℝ, (6 - t) * (g t).toReal =
        (6 - t) * (ν K).toReal - (1 / 2 : ℝ) * ((6 - t) * (ν (symmDiff K ((· - t • u₀) ⁻¹' K))).toReal) := by
      intro t
      have hKt : ν ((· - t • u₀) ⁻¹' K) = ν K :=
        map_sub_const_measure_eq (hinv₀_sub t) hopen.measurableSet
      have hrel := symmDiff_measure_add_two_inter ν hopen.measurableSet
        (hopen.measurableSet.preimage (measurable_sub_const _)) hKt hfin
      have hg_eq : (g t).toReal = (ν K).toReal - (1 / 2 : ℝ) * (ν (symmDiff K ((· - t • u₀) ⁻¹' K))).toReal := by
        change (ν (K ∩ (· - t • u₀) ⁻¹' K)).toReal = _; linarith
      rw [hg_eq]; ring
    simp_rw [heq_fn]
    have hint_a : IntervalIntegrable (fun t : ℝ => (6 - t) * (ν K).toReal) volume 0 6 :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 6
    have hint_b : IntervalIntegrable
        (fun t : ℝ => (1 / 2 : ℝ) * ((6 - t) * (ν (symmDiff K ((· - t • u₀) ⁻¹' K))).toReal)) volume 0 6 := by
      apply IntegrableOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
      refine Integrable.mono'
        (integrableOn_const (C := (1 / 2 : ℝ) * (6 * (2 * (ν K).toReal))) (hs := ne_of_lt isCompact_Icc.measure_lt_top))
        (measurable_const.mul ((measurable_const.sub measurable_id).mul
          (measurable_measure_symmDiff_shift ν hopen u₀).ennreal_toReal)).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hKt : ν ((· - t • u₀) ⁻¹' K) = ν K :=
        map_sub_const_measure_eq (hinv₀_sub t) hopen.measurableSet
      have hsd_le : (ν (symmDiff K ((· - t • u₀) ⁻¹' K))).toReal ≤ 2 * (ν K).toReal := by
        have hle : ν (symmDiff K ((· - t • u₀) ⁻¹' K)) ≤ ν K + ν K :=
          (measure_mono Set.symmDiff_subset_union).trans ((measure_union_le _ _).trans (by rw [hKt]))
        have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩) hle
        rw [ENNReal.toReal_add hfin hfin] at hr; linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [ht.2, ENNReal.toReal_nonneg (a := ν (symmDiff K ((· - t • u₀) ⁻¹' K)))])]
      nlinarith [ht.1, ht.2, ENNReal.toReal_nonneg (a := ν (symmDiff K ((· - t • u₀) ⁻¹' K)))]
    rw [intervalIntegral.integral_sub hint_a hint_b, intervalIntegral.integral_const_mul]
    have h18 : ∫ t in (0 : ℝ)..6, (6 - t) * (ν K).toReal = 18 * (ν K).toReal := by
      have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 6 :=
        (by fun_prop : Continuous fun t : ℝ => t).intervalIntegrable 0 6
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub intervalIntegrable_const hid,
        intervalIntegral.integral_const, integral_id]
      norm_num
    rw [h18]
  have hposR : 0 < (ν K).toReal := ENNReal.toReal_pos (ne_of_gt hpos) hfin
  rw [hI2, hℓ2_real, hsub_g, hν'T_real]
  have hpos6 : 0 < 6 * (ν K).toReal := by linarith
  rw [le_inv_mul_iff₀ hpos6]
  linarith

private lemma exists_signing_of_convex :
    ∀ (m : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E]
      (ν : Measure E) [SigmaFinite ν]
      (K : Set E) (u : Fin m → E),
      IsOpen K → Convex ℝ K →
      0 < ν K → ν K ≠ ⊤ →
      IntegrableOn id K ν →
      (∀ j (t : ℝ), Measure.map (· + t • u j) ν = ν) →
      (∀ j, (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) *
        (ν (symmDiff K ((· - t • u j) ⁻¹' K))).toReal ≤ (ν K).toReal) →
      ∃ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
        ((ν K).toReal⁻¹ • ∫ y in K, y ∂ν) + ∑ j, ε j • u j ∈ K := by
  intro m
  induction m with
  | zero =>
    intro E _ _ _ _ _ ν _ K u hopen hconv hpos hfin hint _ _
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact barycenter_mem_open_convex hopen hconv hpos hfin hint
  | succ m ih =>
    intro E _ _ _ _ _ ν _ K u hopen hconv hpos hfin hint hinv hD
    let u₀ : E := u (Fin.last m)
    let u' : Fin m → E × ℝ := fun j => (u j.castSucc, 0)
    have hinv₀ : ∀ t : ℝ, Measure.map (· + t • u₀) ν = ν := hinv (Fin.last m)
    let T := liftedSet K u₀
    let ν' := ν.prod (volume : Measure ℝ)
    obtain ⟨hT_open, hT_conv⟩ := liftedSet_open_convex hopen hconv u₀
    have hν'T_eq : ν' T = 6 * ν K := liftedSet_measure_eq ν hopen hconv u₀ hinv₀
    have hν'T_pos : 0 < ν' T := by rw [hν'T_eq]; exact ENNReal.mul_pos (by norm_num) (ne_of_gt hpos)
    have hν'T_fin : ν' T ≠ ⊤ := by rw [hν'T_eq]; exact ENNReal.mul_ne_top (by norm_num) hfin
    have hν'T_real : (ν' T).toReal = 6 * (ν K).toReal := by rw [hν'T_eq, ENNReal.toReal_mul]; norm_num
    obtain ⟨hint_T, hI1⟩ := liftedSet_integrable_and_fst ν hopen hconv hfin hint u₀ hinv₀
    have hinv' : ∀ j (t : ℝ), Measure.map (· + t • u' j) ν' = ν' := by
      intro j t
      have heq : (fun p : E × ℝ => p + t • u' j) = Prod.map (· + t • u j.castSucc) id := by
        ext ⟨y, h⟩ <;> simp [u']
      rw [heq, ← Measure.map_prod_map _ _ (measurable_add_const _) measurable_id,
        hinv j.castSucc t, Measure.map_id]
    have hD' : ∀ j : Fin m, (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) *
        (ν' (symmDiff T ((· - t • u' j) ⁻¹' T))).toReal ≤ (ν' T).toReal := by
      intro j
      have hm1 : Measurable (fun t : ℝ => (6 - t) * (ν' (symmDiff T ((· - t • u' j) ⁻¹' T))).toReal) :=
        (measurable_const.sub measurable_id).mul
          ((measurable_measure_symmDiff_shift ν' hT_open (u' j)).ennreal_toReal)
      have hm2 : Measurable (fun t : ℝ => (6 - t) * (6 * (ν (symmDiff K ((· - t • u j.castSucc) ⁻¹' K))).toReal)) :=
        (measurable_const.sub measurable_id).mul
          (measurable_const.mul ((measurable_measure_symmDiff_shift ν hopen (u j.castSucc)).ennreal_toReal))
      have hint1 : IntervalIntegrable
          (fun t : ℝ => (6 - t) * (ν' (symmDiff T ((· - t • u' j) ⁻¹' T))).toReal) volume 0 6 := by
        apply IntegrableOn.intervalIntegrable
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
        refine Integrable.mono' (integrableOn_const (C := 6 * (2 * (ν' T).toReal)) (hs := ne_of_lt isCompact_Icc.measure_lt_top))
          hm1.aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ENNReal.toReal_nonneg]
        have hsd_le : (ν' (symmDiff T ((· - t • u' j) ⁻¹' T))).toReal ≤ 2 * (ν' T).toReal := by
          have hTw : ν' ((· - t • u' j) ⁻¹' T) = ν' T :=
            map_sub_const_measure_eq (map_sub_const_of_map_add (hinv' j) t) hT_open.measurableSet
          have hle : ν' (symmDiff T ((· - t • u' j) ⁻¹' T)) ≤ ν' T + ν' T :=
            (measure_mono Set.symmDiff_subset_union).trans ((measure_union_le _ _).trans (by rw [hTw]))
          have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hν'T_fin, hν'T_fin⟩) hle
          rw [ENNReal.toReal_add hν'T_fin hν'T_fin] at hr; linarith
        nlinarith [ht.1, ht.2, ENNReal.toReal_nonneg (a := ν' (symmDiff T ((· - t • u' j) ⁻¹' T)))]
      have hint2 : IntervalIntegrable
          (fun t : ℝ => (6 - t) * (6 * (ν (symmDiff K ((· - t • u j.castSucc) ⁻¹' K))).toReal)) volume 0 6 := by
        apply IntegrableOn.intervalIntegrable
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
        refine Integrable.mono' (integrableOn_const (C := 6 * (6 * (2 * (ν K).toReal))) (hs := ne_of_lt isCompact_Icc.measure_lt_top))
          hm2.aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg (by positivity)]
        have hsd_le : (ν (symmDiff K ((· - t • u j.castSucc) ⁻¹' K))).toReal ≤ 2 * (ν K).toReal := by
          have hKw : ν ((· - t • u j.castSucc) ⁻¹' K) = ν K :=
            map_sub_const_measure_eq (map_sub_const_of_map_add (hinv j.castSucc) t) hopen.measurableSet
          have hle : ν (symmDiff K ((· - t • u j.castSucc) ⁻¹' K)) ≤ ν K + ν K :=
            (measure_mono Set.symmDiff_subset_union).trans ((measure_union_le _ _).trans (by rw [hKw]))
          have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩) hle
          rw [ENNReal.toReal_add hfin hfin] at hr; linarith
        nlinarith [ht.1, ht.2, ENNReal.toReal_nonneg (a := ν (symmDiff K ((· - t • u j.castSucc) ⁻¹' K)))]
      have hmono : ∫ t in (0 : ℝ)..6, (6 - t) * (ν' (symmDiff T ((· - t • u' j) ⁻¹' T))).toReal ≤
          ∫ t in (0 : ℝ)..6, (6 - t) * (6 * (ν (symmDiff K ((· - t • u j.castSucc) ⁻¹' K))).toReal) := by
        refine intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 ?_
        intro t ht
        have hpt : (t • u' j) = (t • u j.castSucc, (0 : ℝ)) := by simp [u']
        rw [hpt]
        exact mul_le_mul_of_nonneg_left
          (liftedSet_contract ν hopen hconv hfin u₀ hinv₀ (t • u j.castSucc)
            (map_sub_const_of_map_add (hinv j.castSucc) t))
          (by linarith [ht.2])
      have hpull : ∫ t in (0 : ℝ)..6, (6 - t) * (6 * (ν (symmDiff K ((· - t • u j.castSucc) ⁻¹' K))).toReal) =
          6 * ∫ t in (0 : ℝ)..6, (6 - t) * (ν (symmDiff K ((· - t • u j.castSucc) ⁻¹' K))).toReal := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext t; ring
      rw [hν'T_real]
      have hDj := hD j.castSucc
      linarith
    obtain ⟨ε', hε'_sign, hε'_mem⟩ := ih ν' T u' hT_open hT_conv hν'T_pos hν'T_fin hint_T hinv' hD'
    have hbT_fst : (((ν' T).toReal⁻¹ • ∫ p in T, p ∂ν') : E × ℝ).1 =
        (ν K).toReal⁻¹ • ∫ y in K, y ∂ν := by
      have hint_eq : (∫ p in T, p ∂ν').1 = ∫ p in T, p.1 ∂ν' :=
        ((ContinuousLinearMap.fst ℝ E ℝ).integral_comp_comm hint_T).symm
      rw [Prod.smul_fst, hint_eq, hI1, hν'T_real, smul_smul]
      have h6 : (6 * (ν K).toReal)⁻¹ * 6 = (ν K).toReal⁻¹ := by rw [mul_inv_rev]; ring
      rw [h6]
    have hbT_snd : (2 : ℝ) ≤ (((ν' T).toReal⁻¹ • ∫ p in T, p ∂ν') : E × ℝ).2 := by
      have hint_eq : (∫ p in T, p ∂ν').2 = ∫ p in T, p.2 ∂ν' :=
        ((ContinuousLinearMap.snd ℝ E ℝ).integral_comp_comm hint_T).symm
      rw [Prod.smul_snd, hint_eq, smul_eq_mul]
      exact liftedSet_snd_ge ν hopen hconv hpos hfin hint u₀ hinv₀ (hD (Fin.last m))
    have hy_mem : 2 < sliceLen K u₀ (((ν K).toReal⁻¹ • ∫ y in K, y ∂ν) + ∑ j : Fin m, ε' j • u j.castSucc) := by
      have hfst : (((ν' T).toReal⁻¹ • ∫ p in T, p ∂ν') + ∑ j : Fin m, ε' j • u' j).1 =
          ((ν K).toReal⁻¹ • ∫ y in K, y ∂ν) + ∑ j : Fin m, ε' j • u j.castSucc := by
        simp only [Prod.fst_add, hbT_fst, Prod.fst_sum, Prod.smul_fst, u']
      have hsnd : (((ν' T).toReal⁻¹ • ∫ p in T, p ∂ν') + ∑ j : Fin m, ε' j • u' j).2 =
          (((ν' T).toReal⁻¹ • ∫ p in T, p ∂ν') : E × ℝ).2 := by
        simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, u', smul_zero, Finset.sum_const_zero, add_zero]
      have hlt : (((ν' T).toReal⁻¹ • ∫ p in T, p ∂ν') + ∑ j : Fin m, ε' j • u' j).2 <
          sliceLen K u₀ (((ν' T).toReal⁻¹ • ∫ p in T, p ∂ν') + ∑ j : Fin m, ε' j • u' j).1 := hε'_mem.2
      rw [hfst, hsnd] at hlt
      exact lt_of_le_of_lt hbT_snd hlt
    set y := ((ν K).toReal⁻¹ • ∫ y in K, y ∂ν) + ∑ j : Fin m, ε' j • u j.castSucc
    obtain ⟨hsub_y, ho_y, hc_y, -, -, -⟩ := sliceSet_props hopen hconv u₀ y
    have hor := mem_neg_one_or_one_of_volume_gt_two ho_y hc_y hsub_y hy_mem
    rcases hor with hneg | hpos1
    · refine ⟨Fin.snoc ε' (-1), ?_, ?_⟩
      · intro j; refine Fin.lastCases ?_ ?_ j
        · simp
        · intro i; simp [hε'_sign i]
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [← add_assoc]
        exact hneg.2
    · refine ⟨Fin.snoc ε' 1, ?_, ?_⟩
      · intro j; refine Fin.lastCases ?_ ?_ j
        · simp
        · intro i; simp [hε'_sign i]
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [← add_assoc]
        exact hpos1.2

/-! ### Part 5: Product-cosine density and exponential epigraph setup -/

private noncomputable def q (C : ℝ) (t : ℝ) : ℝ :=
  if |t| < C then Real.cos (Real.pi * t / (2 * C)) ^ 2 / C else 0

private noncomputable def p (C : ℝ) {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, q C (x k)

private lemma q_pos {C t : ℝ} (hC : 0 < C) (ht : |t| < C) : 0 < q C t := by
  simp only [q, ht, ↓reduceIte]
  have h1 : -(Real.pi / 2) < Real.pi * t / (2 * C) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)]
    have := (abs_lt.mp ht).1
    nlinarith [Real.pi_pos]
  have h2 : Real.pi * t / (2 * C) < Real.pi / 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * C)]
    have := (abs_lt.mp ht).2
    nlinarith [Real.pi_pos]
  have hcos : 0 < Real.cos (Real.pi * t / (2 * C)) := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  positivity

private lemma q_nonneg {C t : ℝ} (hC : 0 < C) : 0 ≤ q C t := by
  unfold q; split_ifs <;> positivity

private lemma q_le {C t : ℝ} (hC : 0 < C) : q C t ≤ 1 / C := by
  unfold q
  split_ifs
  · refine div_le_div_of_nonneg_right ?_ (le_of_lt hC)
    nlinarith [Real.cos_sq_le_one (Real.pi * t / (2 * C))]
  · positivity

private lemma q_neg (C t : ℝ) : q C (-t) = q C t := by
  simp only [q, abs_neg, mul_neg, neg_div, Real.cos_neg]

private lemma p_pos {C : ℝ} {d : ℕ} {x : Fin d → ℝ} (hC : 0 < C) (hx : ∀ k, |x k| < C) :
    0 < p C x :=
  Finset.prod_pos fun k _ => q_pos hC (hx k)

private lemma p_nonneg {C : ℝ} {d : ℕ} (hC : 0 < C) (x : Fin d → ℝ) : 0 ≤ p C x :=
  Finset.prod_nonneg fun k _ => q_nonneg hC

private lemma p_eq_zero_of_not_mem {C : ℝ} {d : ℕ} {x : Fin d → ℝ} (hx : ¬ ∀ k, |x k| < C) :
    p C x = 0 := by
  push Not at hx
  obtain ⟨k, hk⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  simp [q, not_lt.mpr hk]

private lemma p_neg {C : ℝ} {d : ℕ} (x : Fin d → ℝ) : p C (-x) = p C x := by
  simp only [p, Pi.neg_apply, q_neg]

private lemma continuousOn_q {C : ℝ} (hC : 0 < C) : ContinuousOn (q C) (Ioo (-C) C) := by
  have hcont : ContinuousOn (fun t : ℝ => Real.cos (Real.pi * t / (2 * C)) ^ 2 / C) (Ioo (-C) C) := by
    fun_prop
  refine hcont.congr fun t ht => ?_
  have : |t| < C := abs_lt.mpr ht
  simp [q, this]

private lemma measurable_q {C : ℝ} : Measurable (q C) := by
  unfold q
  exact Measurable.ite (isOpen_lt continuous_abs continuous_const).measurableSet
    (by fun_prop) measurable_const

private lemma integral_q {C : ℝ} (hC : 0 < C) : ∫ t : ℝ, q C t ∂volume = 1 := by
  have hsupp : q C = (Ioo (-C) C).indicator (fun t => Real.cos (Real.pi * t / (2 * C)) ^ 2 / C) := by
    ext t; by_cases ht : |t| < C
    · have ht' : t ∈ Ioo (-C) C := abs_lt.mp ht
      simp [q, ht, ht']
    · have ht' : t ∉ Ioo (-C) C := fun h => ht (abs_lt.mpr h)
      simp [q, ht, ht']
  rw [hsupp, integral_indicator isOpen_Ioo.measurableSet,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -C ≤ C)]
  let F : ℝ → ℝ := fun t => t / (2 * C) + Real.sin (Real.pi * t / C) / (2 * Real.pi)
  have hderiv : ∀ t ∈ Set.uIcc (-C) C, HasDerivAt F (Real.cos (Real.pi * t / (2 * C)) ^ 2 / C) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => t / (2 * C)) (1 / (2 * C)) t :=
      (hasDerivAt_id t).div_const (2 * C)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t / C) / (2 * Real.pi))
        (Real.cos (Real.pi * t / C) * (Real.pi / C) / (2 * Real.pi)) t := by
      have ha : HasDerivAt (fun t : ℝ => Real.pi * t / C) (Real.pi / C) t := by
        simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul Real.pi).div_const C
      exact (ha.sin).div_const (2 * Real.pi)
    have hsum := h1.add h2
    have hval : 1 / (2 * C) + Real.cos (Real.pi * t / C) * (Real.pi / C) / (2 * Real.pi) =
        Real.cos (Real.pi * t / (2 * C)) ^ 2 / C := by
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hC0 : C ≠ 0 := ne_of_gt hC
      have h2t : Real.pi * t / C = 2 * (Real.pi * t / (2 * C)) := by field_simp
      rw [h2t, Real.cos_two_mul]
      field_simp
      ring
    rwa [hval] at hsum
  have hint_cos : IntervalIntegrable (fun t : ℝ => Real.cos (Real.pi * t / (2 * C)) ^ 2 / C) volume (-C) C :=
    (by fun_prop : Continuous fun t : ℝ => Real.cos (Real.pi * t / (2 * C)) ^ 2 / C).intervalIntegrable (-C) C
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cos]
  have hC0 : C ≠ 0 := ne_of_gt hC
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hs1 : Real.sin (Real.pi * C / C) = 0 := by rw [mul_div_cancel_right₀ _ hC0, Real.sin_pi]
  have hs2 : Real.sin (Real.pi * (-C) / C) = 0 := by
    rw [mul_neg, neg_div, mul_div_cancel_right₀ _ hC0, Real.sin_neg, Real.sin_pi, neg_zero]
  simp only [F, hs1, hs2, zero_div, add_zero]
  field_simp
  ring

private lemma integrable_q {C : ℝ} (hC : 0 < C) : Integrable (q C) volume := by
  have hsupp : q C = (Icc (-C) C).indicator (q C) := by
    ext t; by_cases ht : |t| < C
    · have : t ∈ Icc (-C) C := ⟨le_of_lt (abs_lt.mp ht).1, le_of_lt (abs_lt.mp ht).2⟩
      simp [this]
    · by_cases hcc : t ∈ Icc (-C) C <;> simp [q, ht, hcc]
  rw [hsupp, integrable_indicator_iff measurableSet_Icc]
  refine Integrable.mono' (integrableOn_const (C := 1 / C) (hs := ne_of_lt isCompact_Icc.measure_lt_top))
    measurable_q.aestronglyMeasurable.restrict ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (q_nonneg hC)]
  exact q_le hC

private lemma convexOn_neg_log_q {C : ℝ} (hC : 0 < C) :
    ConvexOn ℝ (Ioo (-C) C) (fun t => -Real.log (q C t)) := by
  have hderiv : ∀ t ∈ Ioo (-C) C,
      HasDerivAt (fun t : ℝ => Real.log C - 2 * Real.log (Real.cos (Real.pi * t / (2 * C))))
        ((Real.pi / C) * Real.tan (Real.pi * t / (2 * C))) t := by
    intro t ht
    have h1 : -(Real.pi / 2) < Real.pi * t / (2 * C) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)]; nlinarith [ht.1, Real.pi_pos]
    have h2 : Real.pi * t / (2 * C) < Real.pi / 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * C)]; nlinarith [ht.2, Real.pi_pos]
    have hcos : Real.cos (Real.pi * t / (2 * C)) ≠ 0 :=
      ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩)
    have ha : HasDerivAt (fun t : ℝ => Real.pi * t / (2 * C)) (Real.pi / (2 * C)) t := by
      simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const (2 * C)
    have hlog := (ha.cos.log hcos).const_mul 2
    have hsub := (hasDerivAt_const t (Real.log C)).sub hlog
    have hval : 0 - 2 * (-Real.sin (Real.pi * t / (2 * C)) * (Real.pi / (2 * C)) /
        Real.cos (Real.pi * t / (2 * C))) = (Real.pi / C) * Real.tan (Real.pi * t / (2 * C)) := by
      rw [Real.tan_eq_sin_div_cos]
      have hC0 : C ≠ 0 := ne_of_gt hC
      field_simp
      ring
    rwa [hval] at hsub
  have hmono : MonotoneOn (fun t : ℝ => (Real.pi / C) * Real.tan (Real.pi * t / (2 * C))) (Ioo (-C) C) := by
    intro x hx y hy hxy
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hx' : Real.pi * x / (2 * C) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)]; nlinarith [hx.1, Real.pi_pos],
       by rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * C)]; nlinarith [hx.2, Real.pi_pos]⟩
    have hy' : Real.pi * y / (2 * C) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)]; nlinarith [hy.1, Real.pi_pos],
       by rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * C)]; nlinarith [hy.2, Real.pi_pos]⟩
    have hle : Real.pi * x / (2 * C) ≤ Real.pi * y / (2 * C) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [Real.pi_pos]
    exact Real.strictMonoOn_tan.monotoneOn hx' hy' hle
  have hconv0 : ConvexOn ℝ (Ioo (-C) C)
      (fun t => Real.log C - 2 * Real.log (Real.cos (Real.pi * t / (2 * C)))) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ioo (-C) C)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro x hx y hy hxy
    have hx' : x ∈ Ioo (-C) C := interior_subset hx
    have hy' : y ∈ Ioo (-C) C := interior_subset hy
    rw [(hderiv x hx').deriv, (hderiv y hy').deriv]
    exact hmono hx' hy' hxy
  refine hconv0.congr fun t ht => ?_
  have habs : |t| < C := abs_lt.mpr ht
  simp only [q, habs, ↓reduceIte]
  have h1 : -(Real.pi / 2) < Real.pi * t / (2 * C) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)]; nlinarith [ht.1, Real.pi_pos]
  have h2 : Real.pi * t / (2 * C) < Real.pi / 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * C)]; nlinarith [ht.2, Real.pi_pos]
  have hcos : 0 < Real.cos (Real.pi * t / (2 * C)) := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  rw [Real.log_div (ne_of_gt (pow_pos hcos 2)) (ne_of_gt hC), Real.log_pow]
  ring

private noncomputable def μExp : Measure ℝ :=
  volume.withDensity (fun z : ℝ => ENNReal.ofReal (Real.exp (-z)))

private instance : SigmaFinite μExp := by
  unfold μExp
  have : IsLocallyFiniteMeasure (volume.withDensity (fun z : ℝ => ENNReal.ofReal (Real.exp (-z)))) := by
    refine ⟨fun x => ⟨Ioo (x - 1) (x + 1), IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩, ?_⟩⟩
    rw [withDensity_apply _ isOpen_Ioo.measurableSet]
    refine lt_of_le_of_lt (setLIntegral_mono' isOpen_Ioo.measurableSet
      (g := fun _ => ENNReal.ofReal (Real.exp (-(x - 1)))) (fun z hz =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hz.1])))) ?_
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  infer_instance

private lemma μExp_Ioi (a : ℝ) : μExp (Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  rw [μExp, withDensity_apply _ measurableSet_Ioi]
  have hint : IntegrableOn (fun z : ℝ => Real.exp (-z)) (Ioi a) volume := by
    have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) a
    simpa using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z => le_of_lt (Real.exp_pos _))]
  have hval : ∫ z in Ioi a, Real.exp (-z) ∂volume = Real.exp (-a) := by
    have h := integral_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) a
    simpa using h
  rw [hval]

private lemma μExp_Ioc {a b : ℝ} (hab : a ≤ b) :
    μExp (Ioc a b) = ENNReal.ofReal (Real.exp (-a) - Real.exp (-b)) := by
  have hunion : Ioc a b ∪ Ioi b = Ioi a := Set.Ioc_union_Ioi_eq_Ioi hab
  have hdisj : Disjoint (Ioc a b) (Ioi b) := Set.Ioc_disjoint_Ioi_same
  have hadd : μExp (Ioc a b) + μExp (Ioi b) = μExp (Ioi a) := by
    rw [← measure_union hdisj measurableSet_Ioi, hunion]
  rw [μExp_Ioi a, μExp_Ioi b] at hadd
  have hle : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have hsub : ENNReal.ofReal (Real.exp (-a) - Real.exp (-b)) + ENNReal.ofReal (Real.exp (-b)) =
      ENNReal.ofReal (Real.exp (-a)) := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hle) (le_of_lt (Real.exp_pos _)), sub_add_cancel]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hadd.trans hsub.symm)

private lemma μExp_symmDiff_Ioi (a b : ℝ) :
    μExp (symmDiff (Ioi a) (Ioi b)) = ENNReal.ofReal |Real.exp (-a) - Real.exp (-b)| := by
  rcases le_total a b with hab | hba
  · have hsub : Ioi b ⊆ Ioi a := Ioi_subset_Ioi hab
    rw [symmDiff_comm, symmDiff_of_le hsub, Set.Ioi_diff_Ioi, μExp_Ioc hab,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
  · have hsub : Ioi a ⊆ Ioi b := Ioi_subset_Ioi hba
    rw [symmDiff_of_le hsub, Set.Ioi_diff_Ioi, μExp_Ioc hba,
      abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))), neg_sub]

private lemma μExp_lintegral_enorm_Ioi (a : ℝ) :
    ∫⁻ z in Ioi a, ‖z‖ₑ ∂μExp ≤ ENNReal.ofReal ((|a| + 1) * Real.exp (-a)) := by
  rw [μExp, setLIntegral_withDensity_eq_setLIntegral_mul _
    (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (-z)))
    continuous_enorm.measurable measurableSet_Ioi]
  have hpt : ∀ z ∈ Ioi a, ((fun z : ℝ => ENNReal.ofReal (Real.exp (-z))) * (fun z : ℝ => ‖z‖ₑ)) z ≤
      ENNReal.ofReal ((|a| + (z - a)) * Real.exp (-z)) := by
    intro z hz
    change ENNReal.ofReal (Real.exp (-z)) * ‖z‖ₑ ≤ _
    rw [mul_comm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (norm_nonneg z)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _)))
    rw [Real.norm_eq_abs]
    have h1 : z = a + (z - a) := by ring
    calc |z| = |a + (z - a)| := by conv_lhs => rw [h1]
      _ ≤ |a| + |z - a| := abs_add_le _ _
      _ = |a| + (z - a) := by rw [abs_of_pos (sub_pos.mpr hz)]
  refine (setLIntegral_mono' measurableSet_Ioi fun z hz => hpt z hz).trans ?_
  have hint_exp : IntegrableOn (fun z : ℝ => Real.exp (-z)) (Ioi a) volume := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) a
  have hint_shift : IntegrableOn (fun z : ℝ => (z - a) * Real.exp (-z)) (Ioi a) volume := by
    have hdom : IntegrableOn (fun z : ℝ => (2 * Real.exp (-a / 2)) * Real.exp (-(1 / 2 : ℝ) * z)) (Ioi a) volume :=
      (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) a).const_mul _
    refine Integrable.mono' hdom
      (by fun_prop : Continuous fun z : ℝ => (z - a) * Real.exp (-z)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hza : 0 ≤ z - a := le_of_lt (sub_pos.mpr hz)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hza (le_of_lt (Real.exp_pos _)))]
    have hexp_le : (z - a) / 2 ≤ Real.exp ((z - a) / 2) :=
      le_trans (by linarith) (Real.add_one_le_exp ((z - a) / 2))
    have hmul : (z - a) * Real.exp (-z) ≤ (2 * Real.exp ((z - a) / 2)) * Real.exp (-z) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hint_tot : IntegrableOn (fun z : ℝ => (|a| + (z - a)) * Real.exp (-z)) (Ioi a) volume := by
    have : (fun z : ℝ => (|a| + (z - a)) * Real.exp (-z)) =
        fun z => |a| * Real.exp (-z) + (z - a) * Real.exp (-z) := by ext z; ring
    rw [this]
    exact (hint_exp.const_mul |a|).add hint_shift
  rw [← ofReal_integral_eq_lintegral_ofReal hint_tot
    (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz => by
      have : 0 ≤ |a| + (z - a) := by linarith [abs_nonneg a, hz.out]
      positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsplit : (fun z : ℝ => (|a| + (z - a)) * Real.exp (-z)) =
      fun z => |a| * Real.exp (-z) + (z - a) * Real.exp (-z) := by ext z; ring
  rw [hsplit, integral_add (hint_exp.const_mul |a|) hint_shift, integral_const_mul]
  have hI1 : ∫ z in Ioi a, Real.exp (-z) ∂volume = Real.exp (-a) := by
    simpa using integral_exp_mul_Ioi (a := -1) (by norm_num : (-1 : ℝ) < 0) a
  have hI2 : ∫ z in Ioi a, (z - a) * Real.exp (-z) ∂volume = Real.exp (-a) := by
    have hderiv : ∀ z ∈ Ici a, HasDerivAt (fun z : ℝ => -((z - a + 1) * Real.exp (-z)))
        ((z - a) * Real.exp (-z)) z := by
      intro z _
      have h1 : HasDerivAt (fun z : ℝ => z - a + 1) 1 z := by
        simpa using ((hasDerivAt_id z).sub_const a).add_const 1
      have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
        simpa using (hasDerivAt_id z).neg.exp
      have h3 := (h1.mul h2).neg
      have hval : -(1 * Real.exp (-z) + (z - a + 1) * -Real.exp (-z)) = (z - a) * Real.exp (-z) := by ring
      rwa [hval] at h3
    have htend : Tendsto (fun z : ℝ => -((z - a + 1) * Real.exp (-z))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun z : ℝ => (z * Real.exp (-z)) + ((1 - a) * Real.exp (-z))) atTop (𝓝 (0 + (1 - a) * 0)) := by
        refine Tendsto.add ?_ (Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero))
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simp only [mul_zero, add_zero] at h0
      have h1 := h0.neg
      simp only [neg_zero] at h1
      refine h1.congr fun z => by ring
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_shift htend
    simpa using hres
  rw [hI1, hI2]
  linarith

private lemma abs_log_mul_le {u : ℝ} (hu : 0 < u) : u * |Real.log u| ≤ u ^ 2 + 1 := by
  have h1 : Real.log u ≤ u := le_trans (Real.log_le_sub_one_of_pos hu) (by linarith)
  have h2 : -Real.log u ≤ u⁻¹ := by
    rw [← Real.log_inv]
    exact le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hu)) (by linarith)
  have habs : |Real.log u| ≤ u + u⁻¹ := abs_le.mpr ⟨by linarith [inv_pos.mpr hu], by linarith [inv_pos.mpr hu]⟩
  calc u * |Real.log u| ≤ u * (u + u⁻¹) := mul_le_mul_of_nonneg_left habs (le_of_lt hu)
    _ = u ^ 2 + 1 := by rw [mul_add, sq, mul_inv_cancel₀ (ne_of_gt hu)]

/-! ### Part 6: Proof of OMA.R_aist_optimal_komlos_constant_R1.H1 -/

private theorem proof_H1 : OMA.R_aist_optimal_komlos_constant_R1.H1 := by
  intro C hC d n v hv
  let ν₀ : Measure ((Fin d → ℝ) × ℝ) := volume.prod μExp
  let cube : Set (Fin d → ℝ) := {x | ∀ k, |x k| < C}
  let K₀ : Set ((Fin d → ℝ) × ℝ) := {pt | pt.1 ∈ cube ∧ -Real.log (p C pt.1) < pt.2}
  have hcube_open : IsOpen cube := by
    have heq : cube = ⋂ k : Fin d, (fun x : Fin d → ℝ => x k) ⁻¹' {t : ℝ | |t| < C} := by
      ext x; simp [cube]
    rw [heq]
    exact isOpen_iInter_of_finite fun k =>
      (isOpen_lt continuous_abs continuous_const).preimage (continuous_apply k)
  have hcube_conv : Convex ℝ cube := by
    intro x hx y hy a b ha hb hab k
    change |a * x k + b * y k| < C
    have hxk : |x k| < C := hx k
    have hyk : |y k| < C := hy k
    calc |a * x k + b * y k| ≤ |a * x k| + |b * y k| := abs_add_le _ _
      _ = a * |x k| + b * |y k| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * C + b * C := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have : b = 1 := by linarith
          subst this; linarith
        · rcases eq_or_lt_of_le hb with rfl | hb'
          · have : a = 1 := by linarith
            subst this; linarith
          · exact add_lt_add (mul_lt_mul_of_pos_left hxk ha') (mul_lt_mul_of_pos_left hyk hb')
      _ = C := by rw [← add_mul, hab, one_mul]
  have hp_cont : ContinuousOn (p C (d := d)) cube := by
    refine continuousOn_finset_prod _ fun k _ => ?_
    exact (continuousOn_q hC).comp (continuous_apply k).continuousOn
      fun x hx => abs_lt.mp (hx k)
  have hK₀_open : IsOpen K₀ := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x₀, z₀⟩ ⟨hx₀, hz₀⟩
    have hcont_at : ContinuousAt (fun x : Fin d → ℝ => -Real.log (p C x)) x₀ :=
      ((hp_cont.continuousAt (hcube_open.mem_nhds hx₀)).log (ne_of_gt (p_pos hC hx₀))).neg
    have hopen_lt : {pt : (Fin d → ℝ) × ℝ | -Real.log (p C pt.1) < pt.2} ∈ 𝓝 (x₀, z₀) := by
      have hcont_fst : ContinuousAt (fun pt : (Fin d → ℝ) × ℝ => -Real.log (p C pt.1)) (x₀, z₀) := by
        change ContinuousAt ((fun x : Fin d → ℝ => -Real.log (p C x)) ∘ Prod.fst) (x₀, z₀)
        exact hcont_at.comp continuous_fst.continuousAt
      have hcont_pair : ContinuousAt (fun pt : (Fin d → ℝ) × ℝ => (-Real.log (p C pt.1), pt.2)) (x₀, z₀) :=
        hcont_fst.prodMk continuous_snd.continuousAt
      exact hcont_pair.preimage_mem_nhds (isOpen_lt continuous_fst continuous_snd |>.mem_nhds hz₀)
    have hcube_nhds : {pt : (Fin d → ℝ) × ℝ | pt.1 ∈ cube} ∈ 𝓝 (x₀, z₀) :=
      (hcube_open.preimage continuous_fst).mem_nhds hx₀
    exact Filter.inter_mem hcube_nhds hopen_lt
  have hK₀_conv : Convex ℝ K₀ := by
    rintro ⟨x₁, z₁⟩ ⟨hx₁, hz₁⟩ ⟨x₂, z₂⟩ ⟨hx₂, hz₂⟩ a b ha hb hab
    have hx_comb : a • x₁ + b • x₂ ∈ cube := hcube_conv hx₁ hx₂ ha hb hab
    refine ⟨hx_comb, ?_⟩
    change -Real.log (p C (a • x₁ + b • x₂)) < a * z₁ + b * z₂
    have hlog_sum : ∀ x ∈ cube, -Real.log (p C x) = ∑ k : Fin d, -Real.log (q C (x k)) := by
      intro x hx
      rw [p, Real.log_prod fun k _ => ne_of_gt (q_pos hC (hx k)), Finset.sum_neg_distrib]
    rw [hlog_sum _ hx_comb]
    rw [hlog_sum _ hx₁] at hz₁
    rw [hlog_sum _ hx₂] at hz₂
    have hle : ∑ k : Fin d, -Real.log (q C ((a • x₁ + b • x₂) k)) ≤
        a * (∑ k : Fin d, -Real.log (q C (x₁ k))) + b * (∑ k : Fin d, -Real.log (q C (x₂ k))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      exact (convexOn_neg_log_q hC).2 (abs_lt.mp (hx₁ k)) (abs_lt.mp (hx₂ k)) ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have : b = 1 := by linarith
      subst this; linarith
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · have : a = 1 := by linarith
        subst this; linarith
      · exact lt_of_le_of_lt hle (add_lt_add (mul_lt_mul_of_pos_left hz₁ ha') (mul_lt_mul_of_pos_left hz₂ hb'))
  -- Integral of p C is 1
  have hint_p : Integrable (p C (d := d)) volume :=
    Integrable.fintype_prod (f := fun (_ : Fin d) => q C) (fun _ => integrable_q hC)
  have hIp : ∫ x : Fin d → ℝ, p C x ∂volume = 1 := by
    have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun (_ : Fin d) => q C)
    simp only [integral_q hC, Finset.prod_const_one] at h
    exact h
  -- Fibers of K₀
  have hpre_in : ∀ x, x ∈ cube → Prod.mk x ⁻¹' K₀ = Ioi (-Real.log (p C x)) := by
    intro x hx; ext z
    change x ∈ cube ∧ -Real.log (p C x) < z ↔ -Real.log (p C x) < z
    exact and_iff_right hx
  have hpre_out : ∀ x, x ∉ cube → Prod.mk x ⁻¹' K₀ = ∅ := by
    intro x hx; ext z
    change x ∈ cube ∧ -Real.log (p C x) < z ↔ False
    exact ⟨fun h => hx h.1, False.elim⟩
  have hfib_K₀ : ∀ x : Fin d → ℝ, μExp (Prod.mk x ⁻¹' K₀) = ENNReal.ofReal (p C x) := by
    intro x
    by_cases hx : x ∈ cube
    · rw [hpre_in x hx, μExp_Ioi, neg_neg, Real.exp_log (p_pos hC hx)]
    · rw [hpre_out x hx, measure_empty, p_eq_zero_of_not_mem hx, ENNReal.ofReal_zero]
  have hν₀K₀ : ν₀ K₀ = 1 := by
    rw [Measure.prod_apply hK₀_open.measurableSet]
    simp_rw [hfib_K₀]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_p (Eventually.of_forall (p_nonneg hC)),
      hIp, ENNReal.ofReal_one]
  -- Symmetric difference of K₀ with horizontal shift equals L1 norm
  have hsd_K₀ : ∀ w : Fin d → ℝ,
      (ν₀ (symmDiff K₀ ((· - (w, (0 : ℝ))) ⁻¹' K₀))).toReal =
        ∫ x : Fin d → ℝ, |p C x - p C (x - w)| ∂volume := by
    intro w
    have hKw_open : IsOpen ((· - (w, (0 : ℝ))) ⁻¹' K₀) :=
      hK₀_open.preimage (continuous_id.sub continuous_const)
    rw [Measure.prod_apply (hK₀_open.measurableSet.symmDiff hKw_open.measurableSet)]
    have hfib : ∀ x : Fin d → ℝ,
        μExp (Prod.mk x ⁻¹' symmDiff K₀ ((· - (w, (0 : ℝ))) ⁻¹' K₀)) =
          ENNReal.ofReal |p C x - p C (x - w)| := by
      intro x
      have hpre : Prod.mk x ⁻¹' symmDiff K₀ ((· - (w, (0 : ℝ))) ⁻¹' K₀) =
          symmDiff (Prod.mk x ⁻¹' K₀) (Prod.mk (x - w) ⁻¹' K₀) := by
        ext z; simp [Set.mem_symmDiff]
      rw [hpre]
      by_cases hx : x ∈ cube <;> by_cases hxw : x - w ∈ cube
      · rw [hpre_in x hx, hpre_in (x - w) hxw, μExp_symmDiff_Ioi, neg_neg, neg_neg,
          Real.exp_log (p_pos hC hx), Real.exp_log (p_pos hC hxw)]
      · rw [hpre_in x hx, hpre_out (x - w) hxw, ← Set.bot_eq_empty, symmDiff_bot, μExp_Ioi, neg_neg,
          Real.exp_log (p_pos hC hx), p_eq_zero_of_not_mem hxw, sub_zero, abs_of_pos (p_pos hC hx)]
      · rw [hpre_out x hx, hpre_in (x - w) hxw, ← Set.bot_eq_empty, bot_symmDiff, μExp_Ioi, neg_neg,
          Real.exp_log (p_pos hC hxw), p_eq_zero_of_not_mem hx, zero_sub, abs_neg, abs_of_pos (p_pos hC hxw)]
      · rw [hpre_out x hx, hpre_out (x - w) hxw, ← Set.bot_eq_empty, symmDiff_bot, Set.bot_eq_empty,
          measure_empty, p_eq_zero_of_not_mem hx, p_eq_zero_of_not_mem hxw, sub_self, abs_zero,
          ENNReal.ofReal_zero]
    simp_rw [hfib]
    have hint_diff : Integrable (fun x : Fin d → ℝ => |p C x - p C (x - w)|) volume :=
      (hint_p.sub (hint_p.comp_sub_right w)).abs
    rw [← ofReal_integral_eq_lintegral_ofReal hint_diff (Eventually.of_forall fun x => abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun x => abs_nonneg _)]
  -- Integrability of id on K₀
  have hint_K₀_fst : IntegrableOn Prod.fst K₀ ν₀ := by
    refine Integrable.mono' (integrableOn_const (C := C) (hs := by rw [hν₀K₀]; exact ENNReal.one_ne_top))
      continuous_fst.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hK₀_open.measurableSet] with pt hpt
    rw [pi_norm_le_iff_of_nonneg (le_of_lt hC)]
    intro k
    rw [Real.norm_eq_abs]
    exact le_of_lt (hpt.1 k)
  have hint_K₀_snd : IntegrableOn Prod.snd K₀ ν₀ := by
    refine ⟨continuous_snd.aestronglyMeasurable.restrict, ?_⟩
    change ∫⁻ pt in K₀, ‖pt.2‖ₑ ∂ν₀ < ⊤
    rw [← lintegral_indicator hK₀_open.measurableSet,
      lintegral_prod _ (continuous_snd.enorm.measurable.indicator hK₀_open.measurableSet).aemeasurable]
    have hinner : ∀ x : Fin d → ℝ, ∫⁻ z, K₀.indicator (fun pt : (Fin d → ℝ) × ℝ => ‖pt.2‖ₑ) (x, z) ∂μExp ≤
        ENNReal.ofReal (p C x + ∑ k : Fin d, ((1 / C) ^ 2 + 1) *
          (cube.indicator (fun _ => (1 : ℝ)) x) * ∏ j ∈ Finset.univ.erase k, q C (x j)) := by
      intro x
      by_cases hx : x ∈ cube
      · have hfib : (fun z => K₀.indicator (fun pt : (Fin d → ℝ) × ℝ => ‖pt.2‖ₑ) (x, z)) =
            (Ioi (-Real.log (p C x))).indicator (fun z => ‖z‖ₑ) := by
          ext z; by_cases hz : -Real.log (p C x) < z
          · rw [Set.indicator_of_mem (show (x, z) ∈ K₀ from ⟨hx, hz⟩),
              Set.indicator_of_mem (show z ∈ Ioi (-Real.log (p C x)) from hz)]
          · rw [Set.indicator_of_notMem (show (x, z) ∉ K₀ from fun hm => hz hm.2),
              Set.indicator_of_notMem (show z ∉ Ioi (-Real.log (p C x)) from hz)]
        rw [hfib, lintegral_indicator measurableSet_Ioi]
        refine (μExp_lintegral_enorm_Ioi (-Real.log (p C x))).trans ?_
        rw [neg_neg, Real.exp_log (p_pos hC hx), abs_neg]
        apply ENNReal.ofReal_le_ofReal
        have hlog_bd : |Real.log (p C x)| * p C x ≤
            ∑ k : Fin d, ((1 / C) ^ 2 + 1) * (cube.indicator (fun _ => (1 : ℝ)) x) *
              ∏ j ∈ Finset.univ.erase k, q C (x j) := by
          rw [p, Real.log_prod fun k _ => ne_of_gt (q_pos hC (hx k))]
          calc |∑ k : Fin d, Real.log (q C (x k))| * ∏ k : Fin d, q C (x k)
              ≤ (∑ k : Fin d, |Real.log (q C (x k))|) * ∏ k : Fin d, q C (x k) :=
                mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
                  (Finset.prod_nonneg fun k _ => q_nonneg hC)
            _ = ∑ k : Fin d, |Real.log (q C (x k))| * ∏ j : Fin d, q C (x j) :=
                Finset.sum_mul _ _ _
            _ ≤ ∑ k : Fin d, ((1 / C) ^ 2 + 1) * (cube.indicator (fun _ => (1 : ℝ)) x) *
                  ∏ j ∈ Finset.univ.erase k, q C (x j) := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [Set.indicator_of_mem hx, mul_one,
                  ← Finset.mul_prod_erase Finset.univ (fun j => q C (x j)) (Finset.mem_univ k),
                  ← mul_assoc, mul_comm |Real.log (q C (x k))|]
                refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => q_nonneg hC)
                have hle1 := abs_log_mul_le (q_pos hC (hx k))
                have hle2 : q C (x k) ^ 2 ≤ (1 / C) ^ 2 :=
                  pow_le_pow_left₀ (q_nonneg hC) (q_le hC) 2
                linarith
        linarith
      · have hfib : (fun z => K₀.indicator (fun pt : (Fin d → ℝ) × ℝ => ‖pt.2‖ₑ) (x, z)) = fun _ => 0 := by
          ext z; exact Set.indicator_of_notMem (fun hm => hx hm.1) _
        rw [hfib, lintegral_zero]
        exact bot_le
    refine lt_of_le_of_lt (lintegral_mono hinner) ?_
    have hint_rhs : Integrable (fun x : Fin d → ℝ => p C x + ∑ k : Fin d, ((1 / C) ^ 2 + 1) *
        (cube.indicator (fun _ => (1 : ℝ)) x) * ∏ j ∈ Finset.univ.erase k, q C (x j)) volume := by
      refine hint_p.add (integrable_finsetSum _ fun k _ => ?_)
      let f_k : Fin d → ℝ → ℝ := fun j t =>
        if j = k then (Ioo (-C) C).indicator (fun _ => (1 : ℝ)) t
        else (Ioo (-C) C).indicator (fun s => q C s) t
      have hterm : (fun x : Fin d → ℝ => ((1 / C) ^ 2 + 1) * (cube.indicator (fun _ => (1 : ℝ)) x) *
          ∏ j ∈ Finset.univ.erase k, q C (x j)) =
          fun x => ((1 / C) ^ 2 + 1) * ∏ j : Fin d, f_k j (x j) := by
        ext x
        by_cases hx : x ∈ cube
        · simp only [Set.indicator_of_mem hx, mul_one]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ (fun j => f_k j (x j)) (Finset.mem_univ k)]
          have hfk : f_k k (x k) = 1 := by
            have hxk : x k ∈ Ioo (-C) C := abs_lt.mp (hx k)
            dsimp only [f_k]
            rw [if_pos rfl, Set.indicator_of_mem hxk]
          rw [hfk, one_mul]
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          have hxj : x j ∈ Ioo (-C) C := abs_lt.mp (hx j)
          dsimp only [f_k]
          rw [if_neg hjk, Set.indicator_of_mem hxj]
        · simp only [Set.indicator_of_notMem hx, mul_zero, zero_mul]
          simp only [cube, Set.mem_setOf_eq, not_forall, not_lt] at hx
          obtain ⟨j₀, hj₀⟩ := hx
          symm; refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j₀) ?_)
          have hnot : x j₀ ∉ Ioo (-C) C := fun h => not_lt.mpr hj₀ (abs_lt.mpr h)
          simp only [f_k]; split_ifs <;> simp [hnot]
      rw [hterm]
      refine Integrable.const_mul ?_ _
      have hprod : Integrable (fun x : Fin d → ℝ => ∏ j : Fin d, f_k j (x j))
          (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) := by
        refine Integrable.fintype_prod fun j => ?_
        dsimp only [f_k]
        split_ifs
        · exact (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator isOpen_Ioo.measurableSet
        · exact (integrable_q hC).integrableOn.integrable_indicator isOpen_Ioo.measurableSet
      exact hprod
    have hnn_rhs : ∀ x : Fin d → ℝ, 0 ≤ p C x + ∑ k : Fin d, ((1 / C) ^ 2 + 1) *
        (cube.indicator (fun _ => (1 : ℝ)) x) * ∏ j ∈ Finset.univ.erase k, q C (x j) := by
      intro x
      refine add_nonneg (p_nonneg hC x) (Finset.sum_nonneg fun k _ => ?_)
      refine mul_nonneg (mul_nonneg (by positivity) ?_) (Finset.prod_nonneg fun j _ => q_nonneg hC)
      by_cases hx : x ∈ cube <;> simp [hx]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs (Eventually.of_forall hnn_rhs)]
    exact ENNReal.ofReal_lt_top
  have hint_K₀ : IntegrableOn id K₀ ν₀ := hint_K₀_fst.prodMk hint_K₀_snd
  -- Zero x-barycenter of K₀
  have hbary_x : (∫ pt in K₀, pt ∂ν₀).1 = 0 := by
    have h1 : (∫ pt in K₀, pt ∂ν₀).1 = ∫ pt in K₀, pt.1 ∂ν₀ :=
      ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ).integral_comp_comm hint_K₀).symm
    rw [h1, ← integral_indicator hK₀_open.measurableSet,
      integral_prod _ ((integrable_indicator_iff hK₀_open.measurableSet).mpr hint_K₀_fst)]
    have hinner : ∀ x : Fin d → ℝ, ∫ z, K₀.indicator (fun pt : (Fin d → ℝ) × ℝ => pt.1) (x, z) ∂μExp =
        p C x • x := by
      intro x
      have hfib : (fun z => K₀.indicator (fun pt : (Fin d → ℝ) × ℝ => pt.1) (x, z)) =
          (Prod.mk x ⁻¹' K₀).indicator (fun _ => x) := by
        ext z; by_cases hz : (x, z) ∈ K₀
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ Prod.mk x ⁻¹' K₀ from hz)]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ Prod.mk x ⁻¹' K₀ from hz)]
      rw [hfib, integral_indicator (hK₀_open.measurableSet.preimage measurable_prodMk_left),
        setIntegral_const, Measure.real_def, hfib_K₀ x, ENNReal.toReal_ofReal (p_nonneg hC x)]
    simp_rw [hinner]
    have hneg : ∫ x : Fin d → ℝ, p C x • x ∂volume = -(∫ x : Fin d → ℝ, p C x • x ∂volume) := by
      calc ∫ x : Fin d → ℝ, p C x • x ∂volume
          = ∫ x : Fin d → ℝ, p C (-x) • (-x) ∂volume :=
              (integral_neg_eq_self (fun x : Fin d → ℝ => p C x • x) volume).symm
        _ = ∫ x : Fin d → ℝ, -(p C x • x) ∂volume := by congr 1; ext x; rw [p_neg, smul_neg]
        _ = -(∫ x : Fin d → ℝ, p C x • x ∂volume) := integral_neg _
    ext k
    simp only [Pi.zero_apply]
    have hk : (∫ x : Fin d → ℝ, p C x • x ∂volume) k = -((∫ x : Fin d → ℝ, p C x • x ∂volume) k) := by
      simpa [Pi.neg_apply] using congrFun hneg k
    linarith
  -- Apply exists_signing_of_convex to ν₀, K₀, u j = (v j, 0)
  let u : Fin n → (Fin d → ℝ) × ℝ := fun j => (v j, 0)
  have hinv_u : ∀ j (t : ℝ), Measure.map (· + t • u j) ν₀ = ν₀ := by
    intro j t
    have heq : (fun pt : (Fin d → ℝ) × ℝ => pt + t • u j) = Prod.map (· + t • v j) id := by
      ext ⟨x, z⟩
      · simp [u]
      · simp [u]
    rw [heq, ← Measure.map_prod_map _ _ (measurable_add_const _) measurable_id,
      MeasureTheory.map_add_right_eq_self, Measure.map_id]
  have hD_u : ∀ j : Fin n, (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) *
      (ν₀ (symmDiff K₀ ((· - t • u j) ⁻¹' K₀))).toReal ≤ (ν₀ K₀).toReal := by
    intro j
    rw [hν₀K₀, ENNReal.toReal_one]
    have heq : ∀ t : ℝ, (ν₀ (symmDiff K₀ ((· - t • u j) ⁻¹' K₀))).toReal =
        ∫ x : Fin d → ℝ, |p C x - p C (x - t • v j)| ∂volume := by
      intro t
      have hpt : t • u j = (t • v j, (0 : ℝ)) := by simp [u]
      rw [hpt, hsd_K₀ (t • v j)]
    simp_rw [heq]
    exact hv j
  obtain ⟨ε, hε_sign, hε_mem⟩ := exists_signing_of_convex n ν₀ K₀ u hK₀_open hK₀_conv
    (by rw [hν₀K₀]; exact zero_lt_one) (by rw [hν₀K₀]; exact ENNReal.one_ne_top)
    hint_K₀ hinv_u hD_u
  refine ⟨ε, hε_sign, ?_⟩
  intro i
  have hmem_cube : (((ν₀ K₀).toReal⁻¹ • ∫ pt in K₀, pt ∂ν₀) + ∑ j : Fin n, ε j • u j).1 ∈ cube :=
    hε_mem.1
  have hfst_eq : (((ν₀ K₀).toReal⁻¹ • ∫ pt in K₀, pt ∂ν₀) + ∑ j : Fin n, ε j • u j).1 =
      ∑ j : Fin n, ε j • v j := by
    rw [Prod.fst_add, Prod.smul_fst, hbary_x, smul_zero, zero_add, Prod.fst_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [u]
  rw [hfst_eq] at hmem_cube
  have hi := hmem_cube i
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi

end OMA.P_aist_optimal_komlos_constant_R1_H1

theorem OMA.solution : OMA.R_aist_optimal_komlos_constant_R1.H1 :=
  OMA.P_aist_optimal_komlos_constant_R1_H1.proof_H1
