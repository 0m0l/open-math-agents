import OMAStatements.S_mo_499037

open OMA.S_mo_499037
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace OMA.P_mo_499037

noncomputable def G : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure G := ⟨by simp [G, Real.volume_Ioc]⟩

noncomputable def Q : PMF ℕ := geometricPMF (p := 1/2) (by norm_num) (by norm_num)
noncomputable def d (n : ℕ) : ℝ := (1/2)^n
noncomputable def p (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (d n) * Q n
noncomputable def eps (n : ℕ) : ℝ≥0∞ := (2⁻¹)^ (n+2)
lemma d_pos (n : ℕ) : 0 < d n := by unfold d; positivity
lemma d_le (n : ℕ) : d n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma p_pos (n : ℕ) : 0 < p n := by
  unfold p Q geometricPMF
  change 0 < ENNReal.ofReal (d n) * ENNReal.ofReal (geometricPMFReal (1/2) n)
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (d_pos n), ENNReal.ofReal_pos.mpr (geometricPMFReal_pos (by norm_num) (by norm_num))⟩

lemma cap_exists (n m : ℕ) : ∃ k : ℕ, (m : ℝ≥0∞) * (1 - p (n+1)) ^ k < eps n := by
  have h : 1 - p (n+1) < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (p_pos _).ne'
  have ht := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h) (Or.inr (ENNReal.natCast_ne_top m))
  have ht' : Tendsto (fun k : ℕ => (m : ℝ≥0∞) * (1 - p (n+1)) ^ k) atTop (𝓝 0) := by
    simpa using ht
  exact (ht'.eventually (gt_mem_nhds (show 0 < eps n by unfold eps; exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _))).exists

noncomputable def cap (n m : ℕ) : ℕ := Classical.choose (cap_exists n m)
noncomputable def D : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => (D n).biUnion (fun u => (Finset.range (cap n (D n).card)).image (fun k => k :: u))
noncomputable def K (n : ℕ) : ℕ := cap n (D n).card
noncomputable def L : PMF ℕ := Q.map (fun n => max (K 0) (K n))
noncomputable def good (n : ℕ) : Set (ℝ × ℕ) := Ioc 0 (d n) ×ˢ Ici (K n)
noncomputable def M : Measure (List ℕ → ℝ × ℕ) := treeMeasure G L
instance : IsProbabilityMeasure M := by unfold M treeMeasure; infer_instance

lemma good_meas (n : ℕ) : MeasurableSet (good n) := measurableSet_Ioc.prod measurableSet_Ici
lemma G_apply (n : ℕ) : G (Ioc 0 (d n)) = ENNReal.ofReal (d n) := by
  rw [G, Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left, Real.volume_Ioc, sub_zero]
  exact Ioc_subset_Ioc_right (d_le n)
lemma good_lower (n : ℕ) : p n ≤ (G.prod L.toMeasure) (good n) := by
  rw [good, Measure.prod_prod, G_apply, p]
  apply mul_le_mul_right
  rw [L, PMF.toMeasure_map_apply _ _ _ (Measurable.of_discrete) measurableSet_Ici]
  rw [← Q.toMeasure_apply_singleton n (measurableSet_singleton n)]
  apply measure_mono
  simp [Set.singleton_subset_iff]
lemma good_root : (G.prod L.toMeasure) (good 0) = 1 := by
  rw [good, Measure.prod_prod, G_apply]
  have h : L.toMeasure (Ici (K 0)) = 1 := by
    rw [L, PMF.toMeasure_map_apply _ _ _ (Measurable.of_discrete) measurableSet_Ici]
    have e : (fun n => max (K 0) (K n)) ⁻¹' Ici (K 0) = univ := by ext n; simp
    rw [e, measure_univ]
  simp [d, h]

noncomputable def children (n : ℕ) (u : List ℕ) : Finset (List ℕ) :=
  (Finset.range (K n)).image (fun k => k :: u)
noncomputable def bad (n : ℕ) (u : List ℕ) : Set (List ℕ → ℝ × ℕ) :=
  Set.pi (children n u : Set (List ℕ)) (fun _ => (good (n+1))ᶜ)
noncomputable def fails (n : ℕ) : Set (List ℕ → ℝ × ℕ) := ⋃ u ∈ D n, bad n u
noncomputable def rootBad : Set (List ℕ → ℝ × ℕ) := (fun ω => ω []) ⁻¹' (good 0)ᶜ

lemma bad_bound (n : ℕ) (u : List ℕ) : M (bad n u) ≤ (1 - p (n+1)) ^ K n := by
  unfold M treeMeasure bad
  rw [Measure.infinitePi_pi _ (fun _ _ => (good_meas _).compl), Finset.prod_const]
  have hc : (children n u).card = K n := by
    unfold children
    rw [Finset.card_image_of_injective _ (by intro a b h; simpa using h), Finset.card_range]
  rw [hc]
  exact pow_le_pow_left' (prob_compl_le_one_sub_of_le_prob (good_lower _) (good_meas _)) _
lemma fails_bound (n : ℕ) : M (fails n) ≤ eps n := by
  calc
    _ ≤ ∑ u ∈ D n, M (bad n u) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _u ∈ D n, (1 - p (n+1)) ^ K n := Finset.sum_le_sum (fun u _ => bad_bound n u)
    _ = ((D n).card : ℝ≥0∞) * (1 - p (n+1)) ^ K n := by simp [nsmul_eq_mul]
    _ ≤ eps n := (Classical.choose_spec (cap_exists n (D n).card)).le
lemma rootBad_zero : M rootBad = 0 := by
  unfold M treeMeasure rootBad
  rw [← Measure.map_apply (measurable_pi_apply []) (good_meas 0).compl, Measure.infinitePi_map_eval,
    prob_compl_eq_one_sub (good_meas 0), good_root, tsub_self]
lemma allBad_bound : M (rootBad ∪ ⋃ n, fails n) ≤ 1/2 := by
  refine (measure_union_le _ _).trans ?_
  rw [rootBad_zero, zero_add]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fails_bound).trans ?_)
  unfold eps
  simp only [pow_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  rw [pow_two, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul, div_eq_mul_inv, one_mul]

lemma many (ω : List ℕ → ℝ × ℕ) (h : ω ∉ rootBad ∪ ⋃ n, fails n) :
    {u : List ℕ | isBorn ω u ∧ birthTime ω u < 2}.Infinite := by
  have step (n : ℕ) : ∃ u ∈ D n, u.length = n ∧ isBorn ω u ∧
      birthTime ω u ≤ 2 - 2 * d n ∧ ω u ∈ good n := by
    induction n with
    | zero =>
      refine ⟨[], by simp [D], rfl, trivial, by norm_num [birthTime, d], ?_⟩
      exact not_not.mp (fun hn => h (Or.inl hn))
    | succ n ih =>
      obtain ⟨u, hu, hlen, hb, ht, hg⟩ := ih
      have hn : ω ∉ bad n u := by
        intro hb'
        exact h (Or.inr (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨hu, hb'⟩⟩⟩))
      have hx : ∃ k < K n, ω (k :: u) ∈ good (n+1) := by
        by_contra! hc
        apply hn
        intro v hv
        simp [children] at hv
        obtain ⟨k, hk, rfl⟩ := hv
        exact hc k hk
      obtain ⟨k, hk, hk'⟩ := hx
      refine ⟨k::u, ?_, by simp [hlen], ⟨hb, lt_of_lt_of_le hk hg.2⟩, ?_, hk'⟩
      · simp [D, K] at hu ⊢
        exact ⟨hu, hk⟩
      · change birthTime ω u + (ω u).1 ≤ _
        have hwait := hg.1.2
        have hd : d (n+1) = d n / 2 := by simp [d, pow_succ, div_eq_mul_inv]
        rw [hd]
        linarith
  choose f hf hlen hb ht hg using step
  have hinj : Function.Injective f := by
    intro a b hab
    simpa [hlen] using congrArg List.length hab
  exact Set.infinite_of_injective_forall_mem hinj (fun n => ⟨hb n, by linarith [ht n, d_pos n]⟩)

lemma offspring_tight : Tendsto (tailProbL L) atTop (𝓝 0) := by
  have he : (⋂ n : ℕ, Ioi n) = (∅ : Set ℕ) := by ext x; simp [not_forall]; exact ⟨x, le_rfl⟩
  have ht := tendsto_measure_iInter_atTop (μ := L.toMeasure)
    (fun n : ℕ => measurableSet_Ioi.nullMeasurableSet) (fun i j hij => Ioi_subset_Ioi hij)
    ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  exact (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).2 ht

end OMA.P_mo_499037

open OMA.P_mo_499037

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499037.main) := by
  intro H
  have hg : HasDensityOnPos G := by
    refine ⟨(Ioc (0 : ℝ) 1).indicator 1, measurable_one.indicator measurableSet_Ioc, ?_, ?_⟩
    · intro x hx
      simp [Set.indicator_of_notMem (show x ∉ Ioc (0 : ℝ) 1 from fun h => (not_lt_of_ge hx) h.1)]
    · exact (withDensity_indicator_one measurableSet_Ioc).symm
  have he := H G hg (fun _ => L) (by simpa [limsup_const] using offspring_tight) 2 (by norm_num)
  have he' : Tendsto (tailProbZ G L 2) atTop (𝓝 0) := by simpa [limsup_const] using he
  have hl (j : ℕ) : (1/2 : ℝ) ≤ tailProbZ G L 2 j := by
    have hm : MeasurableSet (rootBad ∪ ⋃ n, fails n) := by
      refine (measurable_pi_apply [] (good_meas 0).compl) |>.union ?_
      refine MeasurableSet.iUnion (fun n => ?_)
      exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun u _ => MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => (good_meas _).compl))
    have hmass : 1/2 ≤ M (rootBad ∪ ⋃ n, fails n)ᶜ := by
      rw [prob_compl_eq_one_sub hm]
      exact le_trans (by norm_num : (1/2 : ℝ≥0∞) ≤ 1 - 1/2) (tsub_le_tsub_left allBad_bound 1)
    unfold tailProbZ
    change (1/2 : ℝ) ≤ (M _).toReal
    have hs : (rootBad ∪ ⋃ n, fails n)ᶜ ⊆ {ω | (j : ℕ∞) < ({u : List ℕ | isBorn ω u ∧ birthTime ω u < 2}).encard} := by
      intro ω hw
      simp [(many ω hw).encard_eq]
    have hh := hmass.trans (measure_mono hs)
    exact (by norm_num : (1/2 : ℝ) = (1/2 : ℝ≥0∞).toReal) ▸ ENNReal.toReal_mono (measure_ne_top _ _) hh
  have := le_of_tendsto_of_tendsto' (f := fun _ : ℕ => (1/2 : ℝ)) tendsto_const_nhds he' hl
  norm_num at this
