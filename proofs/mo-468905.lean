import OMAStatements.S_mo_468905

open OMA.S_mo_468905
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Metric ENNReal
open scoped ENNReal

namespace OMA.P_mo_468905

lemma budget_pos {a : ℝ≥0∞} (ha : 0 < a) (k : ℕ) : 0 < a * (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
  exact ENNReal.mul_pos_iff.mpr ⟨ha, ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _⟩

lemma budget_sum (a : ℝ≥0∞) : ∑' k : ℕ, a * (2⁻¹ : ℝ≥0∞) ^ (k + 1) = a := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  rw [ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]

end OMA.P_mo_468905

open OMA.P_mo_468905

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_468905.main := by
  classical
  intro Ω X mΩ mX cX sX bX bB μ hμ P hP hE ε hε
  letI : MeasurableSpace (NonemptyCompacts X) := borel _
  let Q (ω : Ω) : Set (ProbabilityMeasure X) := range fun n : ℕ =>
    (⟨P n ω, inferInstance⟩ : ProbabilityMeasure X)
  let E : Set Ω := {ω | IsClosed (Q ω) ∧ IsSeqCompact (Q ω)}
  change MeasurableSet E ∧ μ E = 1 at hE
  letI : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  letI : Nonempty X := nonempty_of_isProbabilityMeasure (P 0 (Classical.choice inferInstance))
  let x₀ : X := Classical.choice inferInstance
  obtain ⟨D, hD⟩ := exists_dense_seq X
  obtain ⟨r, hranti, hrpos, hr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let B (k m : ℕ) : Set X := ⋃ i ≤ m, closedBall (D i) (r k)
  have hBc (k m : ℕ) : IsClosed (B k m) := by
    simp_rw [B, ← Set.mem_Iic]
    exact (finite_Iic _).isClosed_biUnion fun _ _ => isClosed_closedBall
  have hBm (k : ℕ) : Monotone (B k) := by
    intro a b hab
    exact iUnion₂_mono' fun i hi => ⟨i, hi.trans hab, subset_rfl⟩
  let G (k m : ℕ) : Set Ω := {ω | ∀ n, P n ω (B k m)ᶜ ≤ (ENNReal.ofReal ε * (2⁻¹ : ℝ≥0∞) ^ (k + 1))}
  have hGm (k m : ℕ) : MeasurableSet (G k m) := by
    change MeasurableSet {ω | ∀ n, P n ω (B k m)ᶜ ≤ (ENNReal.ofReal ε * (2⁻¹ : ℝ≥0∞) ^ (k + 1))}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_le ((P n).measurable_coe (hBc k m).measurableSet.compl) measurable_const
  have hGmono (k : ℕ) : Monotone (G k) := by
    intro a b hab ω hω n
    exact (measure_mono (compl_subset_compl.mpr (hBm k hab))).trans (hω n)
  have hcover (k : ℕ) : E ⊆ ⋃ m, G k m := by
    intro ω hω
    have hqc : IsCompact (closure (Q ω)) := by
      rw [hω.1.closure_eq]
      exact hω.2.isCompact
    obtain ⟨L, hLc, hL⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_of_isCompact_closure hqc) _ (budget_pos (ENNReal.ofReal_pos.mpr hε) k)
    have hu : (⋃ i, ball (D i) (r k)) = univ := by
      rw [Metric.denseRange_iff] at hD
      exact eq_univ_of_forall fun x => mem_iUnion.mpr (hD x (r k) (hrpos k))
    obtain ⟨F, hF⟩ := hLc.elim_finite_subcover (fun i => ball (D i) (r k))
      (fun _ => isOpen_ball) (by rw [hu]; exact subset_univ _)
    let m := F.sup id
    have hLB : L ⊆ B k m := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hF hx)
      exact mem_iUnion₂.mpr ⟨i, Finset.le_sup (f := id) hi, ball_subset_closedBall hxi⟩
    refine mem_iUnion.mpr ⟨m, fun n => (measure_mono (compl_subset_compl.mpr hLB)).trans ?_⟩
    exact hL (P n ω) ⟨⟨P n ω, inferInstance⟩, mem_range_self n, rfl⟩
  have hlarge (k : ℕ) : μ (⋃ m, G k m) = 1 :=
    le_antisymm (prob_le_one) (hE.2 ▸ measure_mono (hcover k))
  have hpick (k : ℕ) (d : ℝ≥0∞) (hd : 0 < d) : ∃ m, μ (G k m)ᶜ < d := by
    have hi : μ (⋂ m, (G k m)ᶜ) = 0 := by
      rw [← compl_iUnion]
      exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion (hGm k))).mpr (hlarge k)
    have hanti : Antitone (fun m => (G k m)ᶜ) :=
      fun a b hab => compl_subset_compl.mpr (hGmono k hab)
    rw [hanti.measure_iInter
      (fun m => (hGm k m).compl.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩] at hi
    by_contra! hn
    exact hd.not_ge (hi ▸ le_iInf hn)
  have hdet (d : ℝ≥0∞) (hd : 0 < d) :
      ∃ C : NonemptyCompacts X, μ {ω | ¬ ∀ n, 1 - ENNReal.ofReal ε ≤ P n ω (C : Set X)} ≤ d := by
    choose f hf using fun k => hpick k ((d * (2⁻¹ : ℝ≥0∞) ^ (k + 1))) (budget_pos hd k)
    let L : Set X := ⋂ k, B k (f k)
    have hLc : IsCompact L := by
      refine TotallyBounded.isCompact_of_isClosed ?_ (isClosed_iInter fun k => hBc k (f k))
      refine Metric.totallyBounded_iff.mpr fun δ hδ => ?_
      obtain ⟨k, hk⟩ := (Tendsto.eventually_lt_const hδ hr).exists
      refine ⟨D '' Iic (f k), (finite_Iic _).image _, ?_⟩
      simp only [mem_image, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right]
      exact (iInter_subset (fun k => B k (f k)) k).trans
        (iUnion₂_mono fun i hi => closedBall_subset_ball hk)
    let C : NonemptyCompacts X := ⟨⟨L ∪ {x₀}, hLc.union isCompact_singleton⟩,
      ⟨x₀, Or.inr rfl⟩⟩
    refine ⟨C, ?_⟩
    have hgood : ∀ ω ∈ ⋂ k, G k (f k), ∀ n, 1 - ENNReal.ofReal ε ≤ P n ω (C : Set X) := by
      intro ω hω n
      have hmass : P n ω Lᶜ ≤ ENNReal.ofReal ε := calc
        P n ω Lᶜ = P n ω (⋃ k, (B k (f k))ᶜ) := by simp [L]
        _ ≤ ∑' k, P n ω (B k (f k))ᶜ := measure_iUnion_le _
        _ ≤ ∑' k, (ENNReal.ofReal ε * (2⁻¹ : ℝ≥0∞) ^ (k + 1)) :=
          ENNReal.tsum_le_tsum fun k => (mem_iInter.mp hω k) n
        _ = ENNReal.ofReal ε := budget_sum _
      rw [prob_compl_eq_one_sub hLc.isClosed.measurableSet] at hmass
      exact (tsub_le_iff_tsub_le.mp hmass).trans (measure_mono subset_union_left)
    calc
      μ {ω | ¬ ∀ n, 1 - ENNReal.ofReal ε ≤ P n ω (C : Set X)} ≤ μ (⋃ k, (G k (f k))ᶜ) := by
        apply measure_mono
        rw [← compl_iInter]
        exact fun ω hω hc => hω (hgood ω hc)
      _ ≤ ∑' k, μ (G k (f k))ᶜ := measure_iUnion_le _
      _ ≤ ∑' k, (d * (2⁻¹ : ℝ≥0∞) ^ (k + 1)) := ENNReal.tsum_le_tsum fun k => (hf k).le
      _ = d := budget_sum _
  choose C hC using fun j : ℕ => hdet ((2⁻¹ : ℝ≥0∞) ^ j) (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) j)
  let A (j : ℕ) : Set Ω := {ω | ∀ n, 1 - ENNReal.ofReal ε ≤ P n ω (C j : Set X)}
  have hAm (j : ℕ) : MeasurableSet (A j) := by
    change MeasurableSet {ω | ∀ n, 1 - ENNReal.ofReal ε ≤ P n ω (C j : Set X)}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_le measurable_const ((P n).measurable_coe (C j).isCompact.isClosed.measurableSet)
  have hz : μ (⋃ j, A j)ᶜ = 0 := by
    by_contra hn
    obtain ⟨j, hj⟩ := ENNReal.exists_inv_two_pow_lt hn
    exact hj.not_ge ((measure_mono (compl_subset_compl.mpr (subset_iUnion A j))).trans (hC j))
  let p (ω : Ω) (j : ℕ) := ω ∈ A j ∨ ω ∉ ⋃ j, A j
  have hp (ω : Ω) : ∃ j, p ω j := by
    by_cases h : ω ∈ ⋃ j, A j
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact ⟨j, Or.inl hj⟩
    · exact ⟨0, Or.inr h⟩
  let z (ω : Ω) := Nat.find (hp ω)
  refine ⟨fun ω => C (z ω), (measurable_of_countable C).comp (measurable_find hp ?_), ?_⟩
  · exact fun j => (hAm j).union (MeasurableSet.iUnion hAm).compl
  have ha : ∀ᵐ ω ∂μ, ω ∈ ⋃ j, A j := mem_ae_iff.mpr hz
  filter_upwards [ha] with ω hω
  exact (Nat.find_spec (hp ω)).resolve_right (not_not_intro hω)
