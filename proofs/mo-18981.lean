import OMAStatements.S_mo_18981
import Mathlib
-- Credit: @pankajarm

namespace OMA.X242w2E

open MeasureTheory Set Function OMA.S_mo_18981

theorem fine_exists {G : Type} [TopologicalSpace G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] (K : Set G) (hK : IsCompact K) (d : G → Set G)
    (hd : ∀ x, IsOpen (d x) ∧ x ∈ d x) :
    ∃ (n : ℕ) (x : Fin n → G) (B : Fin n → Set G), Fine K d x B := by
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover d (fun x _ => (hd x).1.mem_nhds (hd x).2)
  set n := t.card
  let e : Fin n ≃ t := t.equivFin.symm
  let x : Fin n → G := fun i => (e i : G)
  have xinj : Injective x := fun i j h => e.injective (Subtype.ext h)
  let B : Fin n → Set G := fun i => {x i} ∪ (K ∩ d (x i) ∩
    (⋂ j : Fin n, ⋂ (_ : j < i), (d (x j))ᶜ) ∩ (⋂ j : Fin n, ({x j} : Set G)ᶜ))
  refine ⟨n, x, B, ?_, ?_, ?_, ?_⟩
  · intro i
    refine (MeasurableSet.singleton _).union ?_
    refine ((hK.isClosed.measurableSet.inter (hd _).1.measurableSet).inter ?_).inter ?_
    · exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (hd _).1.measurableSet.compl
    · exact MeasurableSet.iInter fun j => (MeasurableSet.singleton _).compl
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hi hj
    simp only [B, mem_union, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff] at hi hj
    rcases hi with hi | ⟨⟨⟨_, hi1⟩, hi2⟩, hi3⟩ <;> rcases hj with hj | ⟨⟨⟨_, hj1⟩, hj2⟩, hj3⟩
    · exact hij (xinj (hi.symm.trans hj))
    · exact hj3 i hi
    · exact hi3 j hj
    · rcases lt_or_gt_of_ne hij with h | h
      · exact hj2 i h hi1
      · exact hi2 j h hj1
  · apply Subset.antisymm
    · refine iUnion_subset fun i => union_subset ?_ ?_
      · rw [singleton_subset_iff]
        exact htK _ (e i).2
      · intro y hy
        exact hy.1.1.1
    · intro y hy
      by_cases hx : ∃ j, y = x j
      · obtain ⟨j, rfl⟩ := hx
        exact mem_iUnion.2 ⟨j, Or.inl rfl⟩
      · push Not at hx
        have hy' := hcov hy
        simp only [mem_iUnion] at hy'
        obtain ⟨a, ha, hya⟩ := hy'
        have hex : ∃ j : Fin n, y ∈ d (x j) := ⟨e.symm ⟨a, ha⟩, by simp [x, hya]⟩
        obtain ⟨j, hj, hmin⟩ := WellFounded.has_min wellFounded_lt {j | y ∈ d (x j)} hex
        refine mem_iUnion.2 ⟨j, Or.inr ?_⟩
        simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_singleton_iff]
        refine ⟨⟨⟨hy, hj⟩, fun k hk hyk => hmin k hyk hk⟩, fun k => hx k⟩
  · intro i
    refine ⟨Or.inl rfl, union_subset ?_ ?_⟩
    · rw [singleton_subset_iff]; exact (hd _).2
    · intro y hy; exact hy.1.1.2

theorem riemann {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsAddHaarMeasure μ] (K : Set G) (hK : IsCompact K)
    (F : G → ℂ) (hF : Continuous F) (hFK : ∀ y, y ∉ K → F y = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : G → Set G, (∀ y, IsOpen (d y) ∧ y ∈ d y) ∧
      ∀ (n : ℕ) (x : Fin n → G) (B : Fin n → Set G), Fine K d x B →
        ‖(∑ i, μ.real (B i) • F (x i)) - ∫ y, F y ∂μ‖ < ε := by
  set M := μ.real K with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  set η := ε / (M + 1) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  refine ⟨fun y => F ⁻¹' Metric.ball (F y) η, fun y => ⟨Metric.isOpen_ball.preimage hF,
    Metric.mem_ball_self hη0⟩, ?_⟩
  rintro n x B ⟨hBm, hBd, hBU, hBx⟩
  have hKfin : μ K < ⊤ := hK.measure_lt_top
  have hBfin : ∀ i, μ (B i) < ⊤ := fun i =>
    (measure_mono (hBU ▸ subset_iUnion B i)).trans_lt hKfin
  have hint : IntegrableOn F K μ := hF.continuousOn.integrableOn_compact hK
  have hintB : ∀ i, IntegrableOn F (B i) μ := fun i => hint.mono_set (hBU ▸ subset_iUnion B i)
  have h1 : ∫ y, F y ∂μ = ∑ i, ∫ y in B i, F y ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFK, ← hBU]
    exact integral_iUnion_fintype hBm hBd hintB
  have h2 : ∀ i, μ.real (B i) • F (x i) - ∫ y in B i, F y ∂μ = ∫ y in B i, (F (x i) - F y) ∂μ := by
    intro i
    rw [integral_sub _ (hintB i), setIntegral_const]
    exact integrableOn_const (hBfin i).ne
  have h3 : ∀ i, ‖∫ y in B i, (F (x i) - F y) ∂μ‖ ≤ η * μ.real (B i) := by
    intro i
    apply norm_setIntegral_le_of_norm_le_const (hBfin i)
    intro y hy
    have := (hBx i).2 hy
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm] at this
    rw [norm_sub_rev]
    exact this.le
  have hsumB : ∑ i, μ.real (B i) = M := by
    rw [hM, ← hBU, measureReal_iUnion_fintype hBd hBm (fun i => (hBfin i).ne)]
  rw [h1, ← Finset.sum_sub_distrib]
  simp_rw [h2]
  calc ‖∑ i, ∫ y in B i, (F (x i) - F y) ∂μ‖ ≤ ∑ i, ‖∫ y in B i, (F (x i) - F y) ∂μ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i, η * μ.real (B i) := Finset.sum_le_sum fun i _ => h3 i
    _ = η * M := by rw [← Finset.mul_sum, hsumB]
    _ < ε := by
        rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

end OMA.X242w2E

theorem OMA.solution : type_of% @OMA.S_mo_18981.main := by
  intro G _ _ _ _ _ _ _ μ _ K hK
  refine ⟨fun d hd => OMA.X242w2E.fine_exists K hK d hd, ?_⟩
  intro f χ hf hfK hχ _ _ _ ε hε
  exact OMA.X242w2E.riemann μ K hK (fun y => f y * star (χ y))
    (hf.mul (continuous_star.comp hχ)) (fun y hy => by simp [hfK y hy]) ε hε
