import OMAStatements.S_mo_184964

open OMA.S_mo_184964
open MeasureTheory Set Filter Topology RealZeros ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

variable {n k : ℕ}

lemma eval_x (S : Supports n) (c : Coeff S) :
    Continuous (fun x : Fin k → Point n => fun i => system S c (x i)) := by
  unfold system
  fun_prop

lemma eval_c (S : Supports n) (x : Fin k → Point n) :
    Continuous (fun c : Coeff S => fun i => system S c (x i)) := by
  unfold system
  fun_prop

lemma eps_zero : Tendsto eps atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma eps_anti : Antitone eps := by
  intro a b h
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma eps_pos (t : ℕ) : 0 < eps t := by unfold eps; positivity

lemma tuple_card {α : Type} (s : Set α) (k : ℕ) :
    (k : ℕ∞) ≤ s.encard ↔ ∃ x : Fin k → α, Function.Injective x ∧ ∀ i, x i ∈ s := by
  constructor
  · intro h
    obtain ⟨t, hts, ht⟩ := Set.exists_subset_encard_eq h
    let : Fintype t := (Set.finite_of_encard_eq_coe ht).fintype
    have hc : Fintype.card t = k := by
      rw [Set.encard, ENat.card_eq_coe_fintype_card] at ht
      exact_mod_cast ht
    let e : Fin k ≃ t := (Fintype.equivFinOfCardEq hc).symm
    exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => hts (e i).property⟩
  · rintro ⟨x, hx, hxs⟩
    have h : Set.range x ⊆ s := Set.range_subset_iff.mpr hxs
    simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using
      hx.encard_range.trans (Set.encard_mono h)

lemma mass_limits {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (A : ℕ → ℕ → ℕ → Set α) (ho : ∀ m t j, MeasurableSet (A m t j))
    (hm : ∀ m n, m ≤ n → ∀ t j, A m t j ⊆ A n t j)
    (ht : ∀ t u, t ≤ u → ∀ m j, A m u j ⊆ A m t j) :
    μ (⋃ m, ⋂ t, ⋃ j, A m t j) = ⨆ m, ⨅ t, ⨆ l : ℕ, μ (⋃ j ≤ l, A m t j) := by
  have hM : Monotone (fun m => ⋂ t, ⋃ j, A m t j) :=
    fun m n h => iInter_mono fun t => iUnion_mono (hm m n h t)
  refine (hM.measure_iUnion (μ := μ)).trans (iSup_congr fun m => ?_)
  have hT : Antitone (fun t => ⋃ j, A m t j) :=
    fun t u h => iUnion_mono (ht t u h m)
  refine (hT.measure_iInter (μ := μ)
    (fun t => (MeasurableSet.iUnion (ho m t)).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩).trans (iInf_congr fun t => ?_)
  exact measure_iUnion_eq_iSup_accumulate (μ := μ) (f := A m t)


lemma scan_event (S : Supports n) (q : ℕ → Fin k → Point n) (hq : DenseRange q) :
    {c | (k : ℕ∞) ≤ RealZeros.count S c} =
      ⋃ m, ⋂ t, ⋃ j, test S (q j) m t := by
  ext c
  simp only [mem_ofPred_eq, RealZeros.count, tuple_card, mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨x, hx, hz⟩
    have sep : ∀ᶠ m in atTop, ∀ i j, i ≠ j → eps m < dist (x i) (x j) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : i = j
      · exact Eventually.of_forall fun _ hne => (hne h).elim
      exact (eps_zero.eventually (gt_mem_nhds (dist_pos.mpr (hx.ne h)))).mono
        fun _ he _ => he
    obtain ⟨m, hm, hs⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
      (eventually_gt_atTop ‖x‖)).and sep).exists
    refine ⟨m, fun t => ?_⟩
    apply hq.mem_nhds (s := {y | c ∈ test S y m t}) (x := x)
    have hn : ∀ᶠ y in 𝓝 x, ‖y‖ < (m : ℝ) :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds hm)
    have hd : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → eps m < dist (y i) (y j) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : i = j
      · exact Eventually.of_forall fun _ hne => (hne h).elim
      exact (((continuous_apply i).dist (continuous_apply j)).continuousAt.eventually
        (lt_mem_nhds (hs i j h))).mono fun _ he _ => he
    have hz' : (fun i => system S c (x i)) = 0 := funext hz
    have hr : ∀ᶠ y in 𝓝 x, ‖fun i => system S c (y i)‖ < eps t :=
      (eval_x S c).norm.continuousAt.eventually (gt_mem_nhds (by
        change ‖fun i => system S c (x i)‖ < eps t
        rw [hz', norm_zero]
        exact eps_pos t))
    exact hn.and (hd.and hr)
  · rintro ⟨m, h⟩
    choose j hj using h
    have hb : ∀ t, q (j t) ∈ Metric.closedBall (0 : Fin k → Point n) (m : ℝ) := by
      intro t
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hj t).1.le
    obtain ⟨x, _, φ, hφ, hx⟩ := (isCompact_closedBall _ _).tendsto_subseq
      (x := fun t => q (j t)) hb
    refine ⟨x, ?_, ?_⟩
    · intro a b hab
      by_contra hne
      have hd : eps m ≤ dist (x a) (x b) :=
        le_of_tendsto_of_tendsto tendsto_const_nhds
          (((continuous_apply a).dist (continuous_apply b)).continuousAt.tendsto.comp hx)
          (Eventually.of_forall fun t => ((hj (φ t)).2.1 a b hne).le)
      rw [hab, dist_self] at hd
      exact (eps_pos m).not_ge hd
    · have hr : ‖fun i => system S c (x i)‖ ≤ 0 :=
        le_of_tendsto_of_tendsto ((eval_x S c).norm.continuousAt.tendsto.comp hx)
          (eps_zero.comp hφ.tendsto_atTop)
          (Eventually.of_forall fun t => (hj (φ t)).2.2.le)
      exact fun i => congrFun (norm_le_zero_iff.mp hr) i

theorem OMA.solution : type_of% @OMA.S_mo_184964.main := by
  intro n S v k q hq
  rw [scan_event S q hq]
  let : IsProbabilityMeasure (law S v) := by unfold law; infer_instance
  have ho : ∀ m t j, MeasurableSet (test S (q j) m t) := by
    intro m t j
    apply IsOpen.measurableSet
    simp only [test, ofPred_and]
    exact (isOpen_const).inter ((isOpen_const).inter
      (isOpen_lt (eval_c S (q j)).norm continuous_const))
  refine ⟨MeasurableSet.iUnion fun m => MeasurableSet.iInter fun t =>
    MeasurableSet.iUnion (ho m t), ?_⟩
  refine mass_limits (law S v) (fun m t j => test S (q j) m t) ho ?_ ?_
  · intro a b hab t j c hc
    exact ⟨hc.1.trans_le (Nat.cast_le.mpr hab),
      fun i r h => (eps_anti hab).trans_lt (hc.2.1 i r h), hc.2.2⟩
  · intro a b hab m j c hc
    exact ⟨hc.1, hc.2.1, hc.2.2.trans_le (eps_anti hab)⟩
