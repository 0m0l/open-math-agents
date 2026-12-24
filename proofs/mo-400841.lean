import OMAStatements.S_mo_400841
import Mathlib

open MeasureTheory Set

namespace MO400841Aux

abbrev I : Type := OMA.S_mo_400841.I

lemma not_countable_baire : ¬ Countable (ℕ → ℕ) := by
  intro h
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → ℕ)
  obtain ⟨m, hm⟩ := hg (fun n => g n n + 1)
  have := congrFun hm m
  simp at this

lemma not_countable_I : ¬ Countable I := by
  intro h
  have h2 := Set.countable_coe_iff.1 h
  rw [Cardinal.Real.Icc_countable_iff] at h2
  norm_num at h2

lemma keyL (f : (ℕ → ℕ) → I) (hf : Continuous f) (w : ℕ → ℕ) :
    (⋂ k : ℕ, closure (f '' {z | ∀ i < k, z i ≤ w i})) ⊆ f '' Set.Iic w := by
  intro x hx
  rw [Set.mem_iInter] at hx
  have h1 : ∀ k : ℕ, ∃ z : ℕ → ℕ, (∀ i < k, z i ≤ w i) ∧ dist x (f z) < 1 / ((k:ℝ) + 1) := by
    intro k
    have := Metric.mem_closure_iff.1 (hx k) (1 / ((k:ℝ)+1)) (by positivity)
    obtain ⟨b, ⟨z, hz, rfl⟩, hb⟩ := this
    exact ⟨z, hz, hb⟩
  choose z hz hd using h1
  have hlim : Filter.Tendsto (fun k => f (z k)) Filter.atTop (nhds x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]; exact (hd k).le
  let W : ℕ → ℕ := fun i => max (w i) ((Finset.range (i+1)).sup (fun k => z k i))
  have hW : ∀ k, z k ∈ Set.Iic W := by
    intro k i
    by_cases h : i < k
    · exact le_max_of_le_left (hz k i h)
    · exact le_max_of_le_right (Finset.le_sup (f := fun k => z k i) (Finset.mem_range.2 (by omega)))
  have hcpt : IsCompact (Set.Iic W) := by
    rw [← Set.pi_univ_Iic]
    exact isCompact_univ_pi (fun i => (Set.finite_Iic (W i)).isCompact)
  obtain ⟨z0, hz0, φ, hφ, hlimz⟩ := hcpt.tendsto_subseq hW
  refine ⟨z0, ?_, ?_⟩
  · intro i
    have : Filter.Tendsto (fun n => z (φ n) i) Filter.atTop (nhds (z0 i)) :=
      ((continuous_apply i).tendsto z0).comp hlimz
    refine le_of_tendsto this ?_
    filter_upwards [Filter.eventually_gt_atTop i] with n hn
    exact hz (φ n) i (lt_of_lt_of_le hn (hφ.id_le n))
  · have h1 : Filter.Tendsto (fun n => f (z (φ n))) Filter.atTop (nhds (f z0)) :=
      (hf.tendsto z0).comp hlimz
    have h2 : Filter.Tendsto (fun n => f (z (φ n))) Filter.atTop (nhds x) :=
      hlim.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2

lemma image_Iic_eq (f : (ℕ → ℕ) → I) (hf : Continuous f) (w : ℕ → ℕ) :
    f '' Set.Iic w = ⋂ k : ℕ, closure (f '' {z | ∀ i < k, z i ≤ w i}) := by
  refine Set.Subset.antisymm ?_ (keyL f hf w)
  refine Set.subset_iInter fun k => ?_
  refine Set.Subset.trans (Set.image_mono ?_) subset_closure
  intro z hz i _
  exact hz i

lemma box_fin (k : ℕ) (v : ℕ → ℕ) :
    {z : ℕ → ℕ | ∀ i : Fin k, z i ≤ v i} = {z | ∀ i < k, z i ≤ v i} := by
  ext z
  exact Fin.forall_iff

lemma measB (f : (ℕ → ℕ) → I) (hf : Continuous f) (e : I → (ℕ → ℕ)) (he : Measurable e) :
    MeasurableSet {p : I × I | p.1 ∈ f '' Set.Iic (e p.2)} := by
  have hEq : {p : I × I | p.1 ∈ f '' Set.Iic (e p.2)} =
      ⋂ k : ℕ, ⋃ s : Fin k → ℕ,
        (closure (f '' {z | ∀ i : Fin k, z i ≤ s i})) ×ˢ
          ((fun y : I => fun i : Fin k => e y i) ⁻¹' {s}) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, image_Iic_eq f hf, Set.mem_iInter, Set.mem_iUnion, Set.mem_prod,
      Set.mem_preimage, Set.mem_singleton_iff]
    refine forall_congr' fun k => ?_
    rw [← box_fin k (e y)]
    exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨s, hs, rfl⟩; exact hs⟩
  rw [hEq]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun s => ?_
  refine (isClosed_closure.measurableSet).prod ?_
  have hr : Measurable (fun y : I => fun i : Fin k => e y i) :=
    measurable_pi_lambda _ (fun i => (measurable_pi_apply _).comp he)
  exact hr (measurableSet_singleton s)

lemma measure_step (f : (ℕ → ℕ) → I) (hf : Continuous f) (μ : Measure I) [IsProbabilityMeasure μ]
    (h : μ (Set.range f) = 1) : ∃ w : ℕ → ℕ, 0 < μ (f '' Set.Iic w) := by
  classical
  let Bx : ℕ → (ℕ → ℕ) → Set (ℕ → ℕ) := fun k v => {z | ∀ i < k, z i ≤ v i}
  let P : ℕ → (ℕ → ℕ) → Prop := fun k v => (2⁻¹ : ENNReal) < μ (f '' Bx k v)
  have h0 : P 0 0 := by
    have : Bx 0 0 = Set.univ := by ext z; simp [Bx]
    simp only [P, this, Set.image_univ, h]
    exact ENNReal.one_half_lt_one
  have hstep : ∀ k v, P k v → ∃ m, P (k+1) (Function.update v k m) := by
    intro k v hP
    have hU : f '' Bx k v = ⋃ m : ℕ, f '' Bx (k+1) (Function.update v k m) := by
      rw [← Set.image_iUnion]
      congr 1
      ext z
      simp only [Bx, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hz
        refine ⟨z k, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [Function.update_of_ne (Nat.ne_of_lt h)]; exact hz i h
        · simp
      · rintro ⟨m, hm⟩ i hi
        have := hm i (Nat.lt_succ_of_lt hi)
        rwa [Function.update_of_ne (Nat.ne_of_lt hi)] at this
    have hmono : Monotone (fun m : ℕ => f '' Bx (k+1) (Function.update v k m)) := by
      intro m m' hmm
      refine Set.image_mono ?_
      intro z hz i hi
      refine (hz i hi).trans ?_
      by_cases hik : i = k
      · subst hik; simpa using hmm
      · simp [Function.update_of_ne hik]
    have : (2⁻¹ : ENNReal) < ⨆ m, μ (f '' Bx (k+1) (Function.update v k m)) := by
      rw [← (directed_of_isDirected_le hmono).measure_iUnion, ← hU]; exact hP
    exact lt_iSup_iff.1 this
  choose g hg using hstep
  let V : (k : ℕ) → {v : ℕ → ℕ // P k v} := fun k =>
    Nat.rec ⟨0, h0⟩ (fun k v => ⟨Function.update v.1 k (g k v.1 v.2), hg k v.1 v.2⟩) k
  have hV : ∀ k, (V (k+1)).1 = Function.update (V k).1 k (g k (V k).1 (V k).2) := fun k => rfl
  have hstab : ∀ j k i, i < k → (V (k + j)).1 i = (V k).1 i := by
    intro j
    induction j with
    | zero => intros; rfl
    | succ j ih =>
      intro k i hi
      rw [← Nat.add_assoc, hV, Function.update_of_ne (by omega), ih k i hi]
  let w : ℕ → ℕ := fun i => (V (i+1)).1 i
  have hw : ∀ k i, i < k → w i = (V k).1 i := by
    intro k i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
    exact (hstab j (i+1) i (Nat.lt_succ_self i)).symm
  have hBw : ∀ k, Bx k w = Bx k (V k).1 := by
    intro k; ext z
    simp only [Bx, Set.mem_ofPred_eq]
    exact forall₂_congr fun i hi => by rw [hw k i hi]
  have hPw : ∀ k, (2⁻¹ : ENNReal) < μ (f '' Bx k w) := by
    intro k; rw [hBw]; exact (V k).2
  refine ⟨w, ?_⟩
  rw [image_Iic_eq f hf w]
  have hanti : Antitone (fun k : ℕ => closure (f '' Bx k w)) := by
    intro k k' hkk
    refine closure_mono (Set.image_mono ?_)
    intro z hz i hi
    exact hz i (lt_of_lt_of_le hi hkk)
  have hinf := hanti.measure_iInter (μ := μ)
    (fun k => isClosed_closure.measurableSet.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  have h12 : (2⁻¹ : ENNReal) ≤ μ (⋂ k : ℕ, closure (f '' Bx k w)) := by
    rw [hinf]
    exact le_iInf fun k => (hPw k).le.trans (measure_mono subset_closure)
  exact lt_of_lt_of_le (by simp) h12

end MO400841Aux

theorem OMA.solution : type_of% @OMA.S_mo_400841.main := by
  intro A hA
  rw [MeasureTheory.AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
    intro μ _ _ h
    simp at h
  · obtain ⟨e⟩ : Nonempty (OMA.S_mo_400841.I ≃ᵐ (ℕ → ℕ)) :=
      ⟨PolishSpace.measurableEquivOfNotCountable MO400841Aux.not_countable_I MO400841Aux.not_countable_baire⟩
    refine ⟨{p | p.1 ∈ f '' Set.Iic (e p.2)}, MO400841Aux.measB f hf e e.measurable, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨⟨x', y⟩, ⟨z, -, hz⟩, rfl⟩
        exact ⟨z, hz⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(f z, e.symm z), ⟨z, by simp, rfl⟩, rfl⟩
    · intro μ _ _ hμ
      obtain ⟨w, hw⟩ := MO400841Aux.measure_step f hf μ hμ
      refine ⟨e.symm w, ?_⟩
      have hcl : MeasurableSet (f '' Set.Iic w) := by
        rw [MO400841Aux.image_Iic_eq f hf w]
        exact MeasurableSet.iInter fun k => isClosed_closure.measurableSet
      have hfun : (fun x => ({p : OMA.S_mo_400841.I × OMA.S_mo_400841.I |
            p.1 ∈ f '' Set.Iic (e p.2)}).indicator (fun _ => (1:ℝ)) (x, e.symm w)) =
          (f '' Set.Iic w).indicator (fun _ => (1:ℝ)) := by
        funext x
        have hsec : ((x, e.symm w) ∈ {p : OMA.S_mo_400841.I × OMA.S_mo_400841.I |
            p.1 ∈ f '' Set.Iic (e p.2)}) ↔ x ∈ f '' Set.Iic w := by
          show x ∈ f '' Set.Iic (e (e.symm w)) ↔ _
          rw [e.apply_symm_apply]
        by_cases hx : x ∈ f '' Set.Iic w
        · rw [Set.indicator_of_mem (hsec.2 hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (fun h => hx (hsec.1 h)), Set.indicator_of_notMem hx]
      rw [hfun, integral_indicator_const _ hcl]
      simp only [smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos hw.ne' (measure_ne_top _ _)
