import OMAStatements.S_mo_357981

namespace OMA_mo_357981

open OMA.S_mo_357981 MeasureTheory
open scoped ENNReal NNReal

private lemma measure_singleton_eq {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
      (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A → μ (Λ '' A) = μ A)
    (x : EuclideanSpace ℝ (Fin n)) :
    μ {x} = μ {0} := by
  have h := hμ (IsometryEquiv.addLeft x) {0} (measurableSet_singleton 0)
  simpa using h

private lemma case_top {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
      (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A → μ (Λ '' A) = μ A)
    (htop : μ {0} = ⊤) :
    ∃ (φ : ℝ≥0 → ℝ≥0∞) (𝒞 : Set (Set (EuclideanSpace ℝ (Fin n)))),
      (∀ C ∈ 𝒞, MeasurableSet C) ∧
      (∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
        (C : Set (EuclideanSpace ℝ (Fin n))), C ∈ 𝒞 → Λ '' C ∈ 𝒞) ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
        μ A = hausdorffGauge φ 𝒞 A := by
  refine ⟨fun _ => 0, ∅, ?_, ?_, ?_⟩
  · intro C hC; exact hC.elim
  · intro _ C hC; exact hC.elim
  · intro A _
    by_cases hA : A = ∅
    · subst hA
      rw [measure_empty]
      symm
      apply le_antisymm _ zero_le
      refine iSup₂_le (fun δ _ => ?_)
      refine iInf_le_of_le (∅ : Set (Set (EuclideanSpace ℝ (Fin n)))) ?_
      refine iInf_le_of_le Set.countable_empty ?_
      refine iInf_le_of_le (Set.empty_subset _) ?_
      refine iInf_le_of_le (fun _ h => h.elim) ?_
      refine iInf_le_of_le (by simp) ?_
      simp
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hA
      have hμA : μ A = ⊤ := by
        apply top_unique
        calc ⊤ = μ {0} := htop.symm
          _ = μ {x} := (measure_singleton_eq μ hμ x).symm
          _ ≤ μ A := measure_mono (Set.singleton_subset_iff.mpr hx)
      rw [hμA]
      symm
      apply top_unique
      refine le_iSup₂_of_le (1 : ℝ) zero_lt_one ?_
      refine le_iInf (fun s => le_iInf (fun _ => le_iInf (fun hs => le_iInf (fun _ =>
        le_iInf (fun hcov => ?_)))))
      have hs0 : s = ∅ := Set.subset_empty_iff.mp hs
      subst hs0
      have hx' := hcov hx
      simp at hx'

private lemma case_pos_finite {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
      (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A → μ (Λ '' A) = μ A)
    (hpos : 0 < μ {0}) :
    ∃ (φ : ℝ≥0 → ℝ≥0∞) (𝒞 : Set (Set (EuclideanSpace ℝ (Fin n)))),
      (∀ C ∈ 𝒞, MeasurableSet C) ∧
      (∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
        (C : Set (EuclideanSpace ℝ (Fin n))), C ∈ 𝒞 → Λ '' C ∈ 𝒞) ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
        μ A = hausdorffGauge φ 𝒞 A := by
  let a := μ {0}
  let 𝒞 : Set (Set (EuclideanSpace ℝ (Fin n))) := Set.range (fun x => ({x} : Set _))
  refine ⟨fun _ => a, 𝒞, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact measurableSet_singleton x
  · rintro Λ _ ⟨x, rfl⟩; exact ⟨Λ x, by simp⟩
  · intro A _
    by_cases hAc : A.Countable
    · have hA_eq : A = ⋃ x : A, ({x.1} : Set _) := by
        ext y; simp
      have : Countable A := hAc.to_subtype
      have hμA : μ A = ∑' _x : A, a := by
        conv_lhs => rw [hA_eq]
        rw [measure_iUnion]
        · refine tsum_congr (fun x => measure_singleton_eq μ hμ x.1)
        · intro x y hxy
          exact Set.disjoint_singleton.mpr (fun h => hxy (Subtype.ext h))
        · intro x; exact measurableSet_singleton x.1
      rw [hμA]
      apply le_antisymm
      · refine le_iSup₂_of_le (1 : ℝ) zero_lt_one ?_
        refine le_iInf (fun s => le_iInf (fun _ => le_iInf (fun hs => le_iInf (fun _ =>
          le_iInf (fun hcov => ?_)))))
        have hmem : ∀ x : A, ({x.1} : Set _) ∈ s := by
          intro x
          obtain ⟨C, hCs, hxC⟩ := Set.mem_iUnion₂.mp (hcov x.2)
          obtain ⟨y, rfl⟩ := hs hCs
          have hxy : x.1 = y := Set.mem_singleton_iff.mp hxC
          rw [hxy]
          exact hCs
        let f : A → s := fun x => ⟨{x.1}, hmem x⟩
        have hf : Function.Injective f := by
          intro x y hxy
          have h1 : ({x.1} : Set _) = {y.1} := congr_arg Subtype.val hxy
          exact Subtype.ext (Set.singleton_eq_singleton_iff.mp h1)
        exact ENNReal.tsum_comp_le_tsum_of_injective hf (fun _ => a)
      · refine iSup₂_le (fun δ hδ => ?_)
        let s : Set (Set (EuclideanSpace ℝ (Fin n))) := (fun x => ({x} : Set _)) '' A
        refine iInf_le_of_le s ?_
        refine iInf_le_of_le (hAc.image _) ?_
        refine iInf_le_of_le (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩) ?_
        refine iInf_le_of_le (by
          rintro _ ⟨x, _, rfl⟩
          rw [Metric.ediam_singleton]
          exact ENNReal.ofReal_pos.mpr hδ) ?_
        refine iInf_le_of_le (by
          intro x hx
          exact Set.mem_iUnion₂.mpr ⟨{x}, ⟨x, hx, rfl⟩, Set.mem_singleton x⟩) ?_
        let e : A ≃ s :=
          { toFun := fun x => ⟨{x.1}, x.1, x.2, rfl⟩
            invFun := fun C => ⟨Classical.choose C.2, (Classical.choose_spec C.2).1⟩
            left_inv := fun x => by
              apply Subtype.ext
              have h := (Classical.choose_spec (show ({x.1} : Set _) ∈ s from ⟨x.1, x.2, rfl⟩)).2
              exact Set.singleton_eq_singleton_iff.mp h
            right_inv := fun C => by
              apply Subtype.ext
              exact (Classical.choose_spec C.2).2 }
        rw [← Equiv.tsum_eq e (fun _ => a)]
    · have hμA : μ A = ⊤ := by
        have hinf : A.Infinite := fun hfinA => hAc hfinA.countable
        have : Infinite A := hinf.to_subtype
        let emb : ℕ ↪ A := Infinite.natEmbedding A
        let B : Set (EuclideanSpace ℝ (Fin n)) := ⋃ k : ℕ, {(emb k).1}
        have hBA : B ⊆ A := Set.iUnion_subset (fun k => Set.singleton_subset_iff.mpr (emb k).2)
        have hμB : μ B = ⊤ := by
          rw [measure_iUnion]
          · have hcongr : (∑' k : ℕ, μ {(emb k).1}) = ∑' _k : ℕ, a :=
              tsum_congr (fun k => measure_singleton_eq μ hμ (emb k).1)
            rw [hcongr, ENNReal.tsum_const_eq_top_of_ne_zero (ne_of_gt hpos)]
          · intro i j hij
            exact Set.disjoint_singleton.mpr (fun h => hij (emb.injective (Subtype.ext h)))
          · intro k; exact measurableSet_singleton _
        exact top_unique (hμB ▸ measure_mono hBA)
      rw [hμA]
      symm
      apply top_unique
      refine le_iSup₂_of_le (1 : ℝ) zero_lt_one ?_
      refine le_iInf (fun s => le_iInf (fun hsc => le_iInf (fun hs => le_iInf (fun _ =>
        le_iInf (fun hcov => ?_)))))
      exfalso
      apply hAc
      have hUc : (⋃ C ∈ s, C).Countable := by
        refine hsc.biUnion (fun C hCs => ?_)
        obtain ⟨x, rfl⟩ := hs hCs
        exact Set.countable_singleton x
      exact hUc.mono hcov

private lemma exists_subset_measure_eq :
    ∀ {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν],
      (∀ x, ν {x} = 0) →
      ∀ (B : Set (Fin d → ℝ)), MeasurableSet B →
        ∀ c : ℝ≥0∞, c ≤ ν B →
          ∃ E ⊆ B, MeasurableSet E ∧ ν E = c
  | 0, ν, _, hν0, B, _, c, hc => by
    have hB0 : ν B = 0 := by
      have hsub : B ⊆ ({0} : Set (Fin 0 → ℝ)) := fun x _ => Subsingleton.elim x 0
      exact le_antisymm ((measure_mono hsub).trans (le_of_eq (hν0 0))) zero_le
    have hc0 : c = 0 := le_antisymm (hc.trans (le_of_eq hB0)) zero_le
    exact ⟨∅, Set.empty_subset B, MeasurableSet.empty, by simp [hc0]⟩
  | d + 1, ν, _, hν0, B, hB, c, hc => by
    by_cases hc0 : c = 0
    · exact ⟨∅, Set.empty_subset B, MeasurableSet.empty, by simp [hc0]⟩
    by_cases hcB : c = ν B
    · exact ⟨B, Set.Subset.rfl, hB, hcB.symm⟩
    have hc_pos : 0 < c := pos_iff_ne_zero.mpr hc0
    have hc_lt : c < ν B := lt_of_le_of_ne hc hcB
    have hBfin : ν B ≠ ⊤ := measure_ne_top ν B
    let f : ℝ → ℝ≥0∞ := fun t => ν (B ∩ {x : Fin (d + 1) → ℝ | x 0 ≤ t})
    have hf_mono : Monotone f := by
      intro s t hst
      exact measure_mono (Set.inter_subset_inter_right B (fun x hx => le_trans hx hst))
    have hmeas_le : ∀ t : ℝ, MeasurableSet {x : Fin (d + 1) → ℝ | x 0 ≤ t} := fun t =>
      measurableSet_le (measurable_pi_apply 0) measurable_const
    have hmeas_lt : ∀ t : ℝ, MeasurableSet {x : Fin (d + 1) → ℝ | x 0 < t} := fun t =>
      measurableSet_lt (measurable_pi_apply 0) measurable_const
    have hmeas_eq : ∀ t : ℝ, MeasurableSet {x : Fin (d + 1) → ℝ | x 0 = t} := fun t =>
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    let S : Set ℝ := {t : ℝ | c ≤ f t}
    have hS_ne : S.Nonempty := by
      have hU : (⋃ m : ℕ, (B ∩ {x : Fin (d + 1) → ℝ | x 0 ≤ (m : ℝ)})) = B := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, hx, _⟩; exact hx
        · intro hx
          obtain ⟨m, hm⟩ := exists_nat_ge (x 0)
          exact ⟨m, hx, hm⟩
      have hsup : ⨆ m : ℕ, f m = ν B := by
        have hmono : Monotone (fun m : ℕ => B ∩ {x : Fin (d + 1) → ℝ | x 0 ≤ (m : ℝ)}) := by
          intro m n hmn
          refine Set.inter_subset_inter_right B (fun x hx => ?_)
          have hx' : x 0 ≤ (m : ℝ) := hx
          show x 0 ≤ (n : ℝ)
          exact le_trans hx' (Nat.cast_le.mpr hmn)
        rw [← hmono.measure_iUnion, hU]
      have hlt_sup : c < ⨆ m : ℕ, f m := hsup ▸ hc_lt
      obtain ⟨m, hm⟩ := lt_iSup_iff.mp hlt_sup
      exact ⟨(m : ℝ), le_of_lt hm⟩
    have hS_bdd : BddBelow S := by
      have hI : (⋂ m : ℕ, (B ∩ {x : Fin (d + 1) → ℝ | x 0 ≤ -(m : ℝ)})) = ∅ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_forall, not_and, not_le]
        obtain ⟨m, hm⟩ := exists_nat_gt (-(x 0))
        exact ⟨m, fun _ => by linarith⟩
      have hinf : ⨅ m : ℕ, f (-(m : ℝ)) = 0 := by
        have hanti : Antitone (fun m : ℕ => B ∩ {x : Fin (d + 1) → ℝ | x 0 ≤ -(m : ℝ)}) := by
          intro m n hmn
          exact Set.inter_subset_inter_right B (fun x hx => by
            have : -(n : ℝ) ≤ -(m : ℝ) := neg_le_neg (Nat.cast_le.mpr hmn)
            exact le_trans hx this)
        rw [← hanti.measure_iInter (fun m => (hB.inter (hmeas_le _)).nullMeasurableSet)
          ⟨0, measure_ne_top ν _⟩, hI, measure_empty]
      have hinf_lt : ⨅ m : ℕ, f (-(m : ℝ)) < c := hinf ▸ hc_pos
      obtain ⟨m, hm⟩ := iInf_lt_iff.mp hinf_lt
      refine ⟨-(m : ℝ), fun t ht => ?_⟩
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge ht (lt_of_le_of_lt (hf_mono (le_of_lt hlt)) hm)
    let t0 : ℝ := sInf S
    have ht0_ge : c ≤ f t0 := by
      have hI : (⋂ k : ℕ, (B ∩ {x : Fin (d + 1) → ℝ | x 0 ≤ t0 + 1 / ((k : ℝ) + 1)})) =
          B ∩ {x : Fin (d + 1) → ℝ | x 0 ≤ t0} := by
        ext x
        simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro hx
          refine ⟨(hx 0).1, le_of_forall_pos_le_add (fun ε hε => ?_)⟩
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          exact le_trans (hx k).2 (by linarith)
        · rintro ⟨hxB, hx0⟩ k
          refine ⟨hxB, le_trans hx0 ?_⟩
          have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
          linarith
      have hinf : f t0 = ⨅ k : ℕ, f (t0 + 1 / ((k : ℝ) + 1)) := by
        have hanti : Antitone (fun k : ℕ =>
            B ∩ {x : Fin (d + 1) → ℝ | x 0 ≤ t0 + 1 / ((k : ℝ) + 1)}) := by
          intro k l hkl
          refine Set.inter_subset_inter_right B (fun x hx => ?_)
          have hx' : x 0 ≤ t0 + 1 / ((l : ℝ) + 1) := hx
          have h1 : (1 : ℝ) / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by gcongr)
          show x 0 ≤ t0 + 1 / ((k : ℝ) + 1)
          linarith
        change ν (B ∩ {x : Fin (d + 1) → ℝ | x 0 ≤ t0}) = _
        rw [← hI, hanti.measure_iInter (fun k => (hB.inter (hmeas_le _)).nullMeasurableSet)
          ⟨0, measure_ne_top ν _⟩]
      rw [hinf]
      refine le_iInf (fun k => ?_)
      have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨t, htS, htt⟩ := Real.lt_sInf_add_pos hS_ne hpos_k
      exact le_trans htS (hf_mono (le_of_lt htt))
    let L : Set (Fin (d + 1) → ℝ) := B ∩ {x | x 0 < t0}
    let H : Set (Fin (d + 1) → ℝ) := B ∩ {x | x 0 = t0}
    have hL_meas : MeasurableSet L := hB.inter (hmeas_lt t0)
    have hH_meas : MeasurableSet H := hB.inter (hmeas_eq t0)
    have hL_le : ν L ≤ c := by
      have hU : (⋃ k : ℕ, (B ∩ {x : Fin (d + 1) → ℝ | x 0 ≤ t0 - 1 / ((k : ℝ) + 1)})) = L := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, L]
        constructor
        · rintro ⟨k, hxB, hx0⟩
          have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          exact ⟨hxB, by linarith⟩
        · rintro ⟨hxB, hx0⟩
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx0)
          exact ⟨k, hxB, by linarith⟩
      have hmono : Monotone (fun k : ℕ =>
          B ∩ {x : Fin (d + 1) → ℝ | x 0 ≤ t0 - 1 / ((k : ℝ) + 1)}) := by
        intro k l hkl
        refine Set.inter_subset_inter_right B (fun x hx => ?_)
        have hx' : x 0 ≤ t0 - 1 / ((k : ℝ) + 1) := hx
        have h1 : (1 : ℝ) / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        show x 0 ≤ t0 - 1 / ((l : ℝ) + 1)
        linarith
      rw [← hU, hmono.measure_iUnion]
      refine iSup_le (fun k => ?_)
      have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hnotS : t0 - 1 / ((k : ℝ) + 1) ∉ S := fun hm =>
        not_lt_of_ge (csInf_le hS_bdd hm) (by linarith)
      exact le_of_lt (lt_of_not_ge hnotS)
    have hLH_disj : Disjoint L H := by
      rw [Set.disjoint_left]
      intro x hxL hxH
      exact ne_of_lt hxL.2 hxH.2
    have hLH_union : L ∪ H = B ∩ {x | x 0 ≤ t0} := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, L, H]
      constructor
      · rintro (⟨hxB, h⟩ | ⟨hxB, h⟩)
        · exact ⟨hxB, le_of_lt h⟩
        · exact ⟨hxB, le_of_eq h⟩
      · rintro ⟨hxB, h⟩
        rcases lt_or_eq_of_le h with hlt | heq
        · exact Or.inl ⟨hxB, hlt⟩
        · exact Or.inr ⟨hxB, heq⟩
    have hLH_sum : ν L + ν H = f t0 := by
      rw [← measure_union hLH_disj hH_meas, hLH_union]
    let c' : ℝ≥0∞ := c - ν L
    have hc'_add : ν L + c' = c := add_tsub_cancel_of_le hL_le
    have hc'_le : c' ≤ ν H := by
      have h1 : ν L + c' ≤ ν L + ν H := by rw [hc'_add, hLH_sum]; exact ht0_ge
      exact (ENNReal.add_le_add_iff_left (measure_ne_top ν L)).mp h1
    let tailMeas : Measurable (Fin.tail : (Fin (d + 1) → ℝ) → (Fin d → ℝ)) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply i.succ)
    let ν' : Measure (Fin d → ℝ) := (ν.restrict H).map Fin.tail
    have : IsFiniteMeasure ν' := by
      constructor
      rw [Measure.map_apply tailMeas MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_lt_top ν H
    have hν'0 : ∀ y : Fin d → ℝ, ν' {y} = 0 := by
      intro y
      rw [Measure.map_apply tailMeas (measurableSet_singleton y),
        Measure.restrict_apply (tailMeas (measurableSet_singleton y))]
      have hsub : (Fin.tail ⁻¹' ({y} : Set (Fin d → ℝ))) ∩ H ⊆ {Fin.cons t0 y} := by
        intro x ⟨hxt, hxH⟩
        rw [Set.mem_singleton_iff]
        ext i
        refine Fin.cases ?_ ?_ i
        · exact hxH.2
        · intro j
          have h1 : Fin.tail x = y := Set.mem_singleton_iff.mp hxt
          simpa [Fin.tail] using congr_fun h1 j
      exact le_antisymm ((measure_mono hsub).trans (le_of_eq (hν0 (Fin.cons t0 y)))) zero_le
    have hν'univ : ν' Set.univ = ν H := by
      rw [Measure.map_apply tailMeas MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    obtain ⟨E0, _, hE0_meas, hE0_val⟩ :=
      exists_subset_measure_eq ν' hν'0 Set.univ MeasurableSet.univ c' (hν'univ ▸ hc'_le)
    let E' : Set (Fin (d + 1) → ℝ) := Fin.tail ⁻¹' E0 ∩ H
    have hE'_meas : MeasurableSet E' := (tailMeas hE0_meas).inter hH_meas
    have hE'_val : ν E' = c' := by
      rw [← hE0_val, Measure.map_apply tailMeas hE0_meas, Measure.restrict_apply (tailMeas hE0_meas)]
    refine ⟨L ∪ E', Set.union_subset Set.inter_subset_left
      (Set.inter_subset_right.trans Set.inter_subset_left), hL_meas.union hE'_meas, ?_⟩
    rw [measure_union (hLH_disj.mono_right Set.inter_subset_right) hE'_meas, hE'_val, hc'_add]

private lemma exists_subset_measure_eq_euc {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ0 : ∀ x, μ {x} = 0)
    (B : Set (EuclideanSpace ℝ (Fin n))) (hB : MeasurableSet B) (hBfin : μ B ≠ ⊤)
    (c : ℝ≥0∞) (hc : c ≤ μ B) :
    ∃ E ⊆ B, MeasurableSet E ∧ μ E = c := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toMeasurableEquiv
  let ν : Measure (Fin n → ℝ) := (μ.restrict B).map e
  have : IsFiniteMeasure ν := by
    constructor
    rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact lt_top_iff_ne_top.mpr hBfin
  have hν0 : ∀ y, ν {y} = 0 := by
    intro y
    rw [Measure.map_apply e.measurable (measurableSet_singleton y),
      Measure.restrict_apply (e.measurable (measurableSet_singleton y))]
    have hsub : e ⁻¹' {y} ∩ B ⊆ {e.symm y} := by
      intro x ⟨hx, _⟩
      have h1 : e x = y := Set.mem_singleton_iff.mp hx
      exact Set.mem_singleton_iff.mpr (by rw [← h1, e.symm_apply_apply])
    exact le_antisymm ((measure_mono hsub).trans (le_of_eq (hμ0 (e.symm y)))) zero_le
  have hνuniv : ν Set.univ = μ B := by
    rw [Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  obtain ⟨E0, _, hE0_meas, hE0_val⟩ :=
    exists_subset_measure_eq ν hν0 Set.univ MeasurableSet.univ c (hνuniv ▸ hc)
  refine ⟨e ⁻¹' E0 ∩ B, Set.inter_subset_right, (e.measurable hE0_meas).inter hB, ?_⟩
  rw [← hE0_val, Measure.map_apply e.measurable hE0_meas,
    Measure.restrict_apply (e.measurable hE0_meas)]

private lemma exists_partition_of_le_succ {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ0 : ∀ x, μ {x} = 0) (c : ℝ≥0∞) (hcfin : c ≠ ⊤) :
    ∀ (k : ℕ) (B : Set (EuclideanSpace ℝ (Fin n))),
      MeasurableSet B → μ B ≤ ((k + 1 : ℕ) : ℝ≥0∞) * c →
      ∃ P : Fin (k + 1) → Set (EuclideanSpace ℝ (Fin n)),
        (∀ i, P i ⊆ B ∧ MeasurableSet (P i) ∧ μ (P i) ≤ c) ∧
        B ⊆ ⋃ i, P i
  | 0, B, hB, hle => by
    refine ⟨fun _ => B, ?_, ?_⟩
    · intro _; exact ⟨Set.Subset.rfl, hB, by simpa using hle⟩
    · intro x hx; exact Set.mem_iUnion.mpr ⟨0, hx⟩
  | k + 1, B, hB, hle => by
    have hBfin : μ B ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hcfin) hle
    by_cases hsmall : μ B ≤ c
    · refine ⟨fun i => if i = 0 then B else ∅, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs
        · exact ⟨Set.Subset.rfl, hB, hsmall⟩
        · exact ⟨Set.empty_subset B, MeasurableSet.empty, by simp⟩
      · intro x hx
        exact Set.mem_iUnion.mpr ⟨0, by simp [hx]⟩
    · have hc_le : c ≤ μ B := le_of_lt (lt_of_not_ge hsmall)
      obtain ⟨E, hEB, hEm, hEμ⟩ := exists_subset_measure_eq_euc μ hμ0 B hB hBfin c hc_le
      have hdiff_le : μ (B \ E) ≤ ((k + 1 : ℕ) : ℝ≥0∞) * c := by
        rw [measure_sdiff hEB hEm.nullMeasurableSet (ne_top_of_le_ne_top hBfin (measure_mono hEB)),
          hEμ]
        have h1 : ((k + 2 : ℕ) : ℝ≥0∞) * c = ((k + 1 : ℕ) : ℝ≥0∞) * c + c := by
          push_cast; ring
        have h2 : μ B ≤ ((k + 1 : ℕ) : ℝ≥0∞) * c + c := h1 ▸ hle
        exact tsub_le_iff_right.mpr h2
      obtain ⟨P', hP', hcov'⟩ := exists_partition_of_le_succ μ hμ0 c hcfin k (B \ E)
        (hB.diff hEm) hdiff_le
      refine ⟨Fin.cons E P', ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact ⟨hEB, hEm, le_of_eq hEμ⟩
        · intro j
          exact ⟨(hP' j).1.trans Set.sdiff_subset, (hP' j).2.1, (hP' j).2.2⟩
      · intro x hx
        by_cases hxE : x ∈ E
        · exact Set.mem_iUnion.mpr ⟨0, hxE⟩
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov' ⟨hx, hxE⟩)
          exact Set.mem_iUnion.mpr ⟨j.succ, hj⟩

private lemma exists_partition_bound {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ0 : ∀ x, μ {x} = 0)
    (B : Set (EuclideanSpace ℝ (Fin n))) (hB : MeasurableSet B) (hBfin : μ B ≠ ⊤)
    (c : ℝ≥0∞) (hc0 : 0 < c) (hcfin : c ≠ ⊤) :
    ∃ (k : ℕ) (P : Fin (k + 1) → Set (EuclideanSpace ℝ (Fin n))),
      (∀ i, P i ⊆ B ∧ MeasurableSet (P i) ∧ μ (P i) ≤ c) ∧
      (B ⊆ ⋃ i, P i) ∧
      ((k + 1 : ℕ) : ℝ≥0∞) * c ≤ μ B + c := by
  have hc_real_pos : 0 < c.toReal := ENNReal.toReal_pos (ne_of_gt hc0) hcfin
  let k : ℕ := Nat.floor ((μ B).toReal / c.toReal)
  have hk_le_real : (k : ℝ) * c.toReal ≤ (μ B).toReal := by
    have h1 : (k : ℝ) ≤ (μ B).toReal / c.toReal :=
      Nat.floor_le (div_nonneg ENNReal.toReal_nonneg (le_of_lt hc_real_pos))
    exact (le_div_iff₀ hc_real_pos).mp h1
  have hlt_succ_real : (μ B).toReal < ((k + 1 : ℕ) : ℝ) * c.toReal := by
    have h1 : (μ B).toReal / c.toReal < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (μ B).toReal < ((k : ℝ) + 1) * c.toReal := (div_lt_iff₀ hc_real_pos).mp h1
    simpa [Nat.cast_add, Nat.cast_one] using h2
  have hk_le : (k : ℝ≥0∞) * c ≤ μ B := by
    rw [← ENNReal.ofReal_toReal hBfin, ← ENNReal.ofReal_toReal hcfin,
      ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    exact ENNReal.ofReal_le_ofReal hk_le_real
  have hB_le : μ B ≤ ((k + 1 : ℕ) : ℝ≥0∞) * c := by
    rw [← ENNReal.ofReal_toReal hBfin, ← ENNReal.ofReal_toReal hcfin,
      ← ENNReal.ofReal_natCast (k + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg (k + 1))]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hlt_succ_real)
  obtain ⟨P, hP, hcov⟩ := exists_partition_of_le_succ μ hμ0 c hcfin k B hB hB_le
  refine ⟨k, P, hP, hcov, ?_⟩
  have h1 : ((k + 1 : ℕ) : ℝ≥0∞) * c = (k : ℝ≥0∞) * c + c := by push_cast; ring
  rw [h1]
  exact add_le_add hk_le (le_refl c)

private def subcube {n : ℕ} (m : Fin n → ℤ) (M : ℕ) (j : Fin n → Fin M) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, (m i : ℝ) + (j i : ℝ) / (M : ℝ) ≤ x i ∧
                    x i < (m i : ℝ) + ((j i : ℝ) + 1) / (M : ℝ)}

private noncomputable def cornerLo {n : ℕ} (m : Fin n → ℤ) (M : ℕ) (j : Fin n → Fin M) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => (m i : ℝ) + (j i : ℝ) / (M : ℝ))

private noncomputable def cornerHi {n : ℕ} (m : Fin n → ℤ) (M : ℕ) (j : Fin n → Fin M) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i => (m i : ℝ) + ((j i : ℝ) + 1) / (M : ℝ))

private lemma measurableSet_subcube {n : ℕ} (m : Fin n → ℤ) (M : ℕ) (j : Fin n → Fin M) :
    MeasurableSet (subcube m M j) := by
  have heq : subcube m M j = ⋂ i : Fin n,
      ({x : EuclideanSpace ℝ (Fin n) | (m i : ℝ) + (j i : ℝ) / (M : ℝ) ≤ x i} ∩
       {x : EuclideanSpace ℝ (Fin n) | x i < (m i : ℝ) + ((j i : ℝ) + 1) / (M : ℝ)}) := by
    ext x; simp [subcube]
  rw [heq]
  refine MeasurableSet.iInter (fun i => ?_)
  have hci : Measurable (fun x : EuclideanSpace ℝ (Fin n) => x i) :=
    (EuclideanSpace.proj i).continuous.measurable
  exact (measurableSet_le measurable_const hci).inter (measurableSet_lt hci measurable_const)

private lemma ediam_union_corners {n : ℕ} (m : Fin n → ℤ) {M : ℕ} (hM : 0 < M)
    (j : Fin n → Fin M) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : C ⊆ subcube m M j) :
    Metric.ediam (C ∪ {cornerLo m M j, cornerHi m M j}) =
      ENNReal.ofReal (Real.sqrt (n : ℝ) / (M : ℝ)) := by
  let p := cornerLo m M j
  let q := cornerHi m M j
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdist_pq : dist p q = Real.sqrt (n : ℝ) / (M : ℝ) := by
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin n, dist (p i) (q i) ^ 2 = (n : ℝ) / ((M : ℝ) ^ 2) := by
      have hterm : ∀ i : Fin n, dist (p i) (q i) ^ 2 = (1 / (M : ℝ)) ^ 2 := by
        intro i
        rw [Real.dist_eq]
        have hp : p i = (m i : ℝ) + (j i : ℝ) / (M : ℝ) := rfl
        have hq : q i = (m i : ℝ) + ((j i : ℝ) + 1) / (M : ℝ) := rfl
        rw [hp, hq]
        have hsub : ((m i : ℝ) + (j i : ℝ) / (M : ℝ)) -
            ((m i : ℝ) + ((j i : ℝ) + 1) / (M : ℝ)) = -(1 / (M : ℝ)) := by ring
        rw [hsub, abs_neg, abs_of_pos (one_div_pos.mpr hMpos)]
      simp [hterm]; ring
    rw [hsum, Real.sqrt_div (Nat.cast_nonneg n), Real.sqrt_sq (le_of_lt hMpos)]
  have hbound : ∀ x ∈ C ∪ {p, q}, ∀ i : Fin n,
      (m i : ℝ) + (j i : ℝ) / (M : ℝ) ≤ x i ∧
      x i ≤ (m i : ℝ) + ((j i : ℝ) + 1) / (M : ℝ) := by
    intro x hx i
    rcases hx with hxC | (rfl | rfl)
    · exact ⟨(hC hxC i).1, le_of_lt (hC hxC i).2⟩
    · refine ⟨le_refl _, ?_⟩
      change (m i : ℝ) + (j i : ℝ) / (M : ℝ) ≤ (m i : ℝ) + ((j i : ℝ) + 1) / (M : ℝ)
      have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith [add_div (j i : ℝ) 1 (M : ℝ)]
    · refine ⟨?_, le_refl _⟩
      change (m i : ℝ) + (j i : ℝ) / (M : ℝ) ≤ (m i : ℝ) + ((j i : ℝ) + 1) / (M : ℝ)
      have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith [add_div (j i : ℝ) 1 (M : ℝ)]
  apply le_antisymm
  · refine Metric.ediam_le (fun x hx y hy => ?_)
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin n, dist (x i) (y i) ^ 2 ≤ (n : ℝ) / ((M : ℝ) ^ 2) := by
      calc ∑ i : Fin n, dist (x i) (y i) ^ 2
          ≤ ∑ _i : Fin n, (1 / (M : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have hxi := hbound x hx i
            have hyi := hbound y hy i
            have habs : |x i - y i| ≤ 1 / (M : ℝ) := by
              rw [abs_le]
              constructor <;> linarith [add_div (j i : ℝ) 1 (M : ℝ)]
            rw [Real.dist_eq]
            exact sq_le_sq' (by linarith [abs_nonneg (x i - y i)]) habs
        _ = (n : ℝ) / ((M : ℝ) ^ 2) := by simp; ring
    calc Real.sqrt (∑ i : Fin n, dist (x i) (y i) ^ 2)
        ≤ Real.sqrt ((n : ℝ) / ((M : ℝ) ^ 2)) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (n : ℝ) / (M : ℝ) := by
          rw [Real.sqrt_div (Nat.cast_nonneg n), Real.sqrt_sq (le_of_lt hMpos)]
  · calc ENNReal.ofReal (Real.sqrt (n : ℝ) / (M : ℝ))
        = edist p q := by rw [edist_dist, hdist_pq]
      _ ≤ Metric.ediam (C ∪ {p, q}) := Metric.edist_le_ediam_of_mem
          (Or.inr (Set.mem_insert p {q}))
          (Or.inr (Set.mem_insert_of_mem p (Set.mem_singleton q)))

private lemma case_zero_pos_dim {n : ℕ} (hn : 0 < n) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
      (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A → μ (Λ '' A) = μ A)
    (hzero : μ {0} = 0) :
    ∃ (φ : ℝ≥0 → ℝ≥0∞) (𝒞 : Set (Set (EuclideanSpace ℝ (Fin n)))),
      (∀ C ∈ 𝒞, MeasurableSet C) ∧
      (∀ (Λ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
        (C : Set (EuclideanSpace ℝ (Fin n))), C ∈ 𝒞 → Λ '' C ∈ 𝒞) ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
        μ A = hausdorffGauge φ 𝒞 A := by
  have hμ0 : ∀ x : EuclideanSpace ℝ (Fin n), μ {x} = 0 := fun x =>
    (measure_singleton_eq μ hμ x).trans hzero
  let φ : ℝ≥0 → ℝ≥0∞ := fun r => (r : ℝ≥0∞) ^ (n + 1)
  let 𝒞 : Set (Set (EuclideanSpace ℝ (Fin n))) :=
    {C | C.Nonempty ∧ Bornology.IsBounded C ∧ MeasurableSet C ∧
         μ C ≤ (Metric.ediam C) ^ (n + 1)}
  refine ⟨φ, 𝒞, ?_, ?_, ?_⟩
  · intro C hC; exact hC.2.2.1
  · intro Λ C hC
    refine ⟨hC.1.image Λ, ?_, ?_, ?_⟩
    · rw [Metric.isBounded_iff_ediam_ne_top, Λ.isometry.ediam_image]
      exact Metric.isBounded_iff_ediam_ne_top.mp hC.2.1
    · exact Λ.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hC.2.2.1
    · rw [hμ Λ C hC.2.2.1, Λ.isometry.ediam_image]
      exact hC.2.2.2
  · intro A hA
    apply le_antisymm
    · -- Lower bound: μ A ≤ hausdorffGauge φ 𝒞 A
      refine le_iSup₂_of_le (1 : ℝ) zero_lt_one ?_
      refine le_iInf (fun s => le_iInf (fun hsc => le_iInf (fun hs => le_iInf (fun hdiam =>
        le_iInf (fun hcov => ?_)))))
      have : Countable s := hsc.to_subtype
      calc μ A ≤ μ (⋃ C ∈ s, C) := measure_mono hcov
        _ = μ (⋃ C : s, C.1) := by rw [Set.biUnion_eq_iUnion]
        _ ≤ ∑' C : s, μ C.1 := measure_iUnion_le _
        _ ≤ ∑' C : s, φ (Metric.ediam C.1).toNNReal := by
            refine ENNReal.tsum_le_tsum (fun C => ?_)
            have hlt : Metric.ediam C.1 < ⊤ :=
              lt_of_lt_of_le (hdiam C.1 C.2) (le_of_lt ENNReal.ofReal_lt_top)
            have hcoe : ((Metric.ediam C.1).toNNReal : ℝ≥0∞) = Metric.ediam C.1 :=
              ENNReal.coe_toNNReal (ne_of_lt hlt)
            change μ C.1 ≤ ((Metric.ediam C.1).toNNReal : ℝ≥0∞) ^ (n + 1)
            rw [hcoe]
            exact (hs C.2).2.2.2
    · -- Upper bound: hausdorffGauge φ 𝒞 A ≤ μ A
      by_cases hAtop : μ A = ⊤
      · rw [hAtop]; exact le_top
      refine iSup₂_le (fun δ hδ => ?_)
      refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hsqrtn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      let eZ : (Fin n → ℤ) → ℕ := Classical.choose (Countable.exists_injective_nat (Fin n → ℤ))
      have heZ_inj : Function.Injective eZ :=
        Classical.choose_spec (Countable.exists_injective_nat (Fin n → ℤ))
      have hM_exists : ∀ m : Fin n → ℤ, ∃ M : ℕ, 0 < M ∧
          Real.sqrt (n : ℝ) / (M : ℝ) < δ ∧
          Real.sqrt (n : ℝ) ^ (n + 1) / (M : ℝ) ≤ (ε : ℝ) / (2 : ℝ) ^ (eZ m + 1) := by
        intro m
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (eZ m + 1) := by positivity
        obtain ⟨M1, hM1⟩ := exists_nat_gt (Real.sqrt (n : ℝ) / δ)
        obtain ⟨M2, hM2⟩ := exists_nat_gt
          (Real.sqrt (n : ℝ) ^ (n + 1) / ((ε : ℝ) / (2 : ℝ) ^ (eZ m + 1)))
        let M := max (max M1 M2) 1
        refine ⟨M, by positivity, ?_, ?_⟩
        · have hM1' : Real.sqrt (n : ℝ) / δ < (M : ℝ) :=
            lt_of_lt_of_le hM1 (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_left _ _)))
          exact (div_lt_iff₀ (Nat.cast_pos.mpr (by positivity))).mpr
            (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hM1')
        · have hM2' : Real.sqrt (n : ℝ) ^ (n + 1) / ((ε : ℝ) / (2 : ℝ) ^ (eZ m + 1)) < (M : ℝ) :=
            lt_of_lt_of_le hM2 (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_left _ _)))
          have hεk : (0 : ℝ) < (ε : ℝ) / (2 : ℝ) ^ (eZ m + 1) := div_pos hε_pos h2pos
          exact le_of_lt ((div_lt_iff₀ (Nat.cast_pos.mpr (by positivity))).mpr
            (by rw [mul_comm]; exact (div_lt_iff₀ hεk).mp hM2'))
      choose M hM_pos hM_lt hM_eps using hM_exists
      have hpart : ∀ (m : Fin n → ℤ) (j : Fin n → Fin (M m)),
          ∃ (q : ℕ) (P : Fin (q + 1) → Set (EuclideanSpace ℝ (Fin n))),
            (∀ i, P i ⊆ A ∩ subcube m (M m) j ∧ MeasurableSet (P i) ∧
              μ (P i) ≤ ENNReal.ofReal (Real.sqrt (n : ℝ) / (M m : ℝ)) ^ (n + 1)) ∧
            (A ∩ subcube m (M m) j ⊆ ⋃ i, P i) ∧
            ((q + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (n : ℝ) / (M m : ℝ)) ^ (n + 1) ≤
              μ (A ∩ subcube m (M m) j) +
              ENNReal.ofReal (Real.sqrt (n : ℝ) / (M m : ℝ)) ^ (n + 1) := by
        intro m j
        let c : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (n : ℝ) / (M m : ℝ)) ^ (n + 1)
        have hr_pos : (0 : ℝ) < Real.sqrt (n : ℝ) / (M m : ℝ) :=
          div_pos hsqrtn_pos (Nat.cast_pos.mpr (hM_pos m))
        have hc0 : 0 < c := by
          simp only [c]
          exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hr_pos) _
        have hcfin : c ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
        have hBfin : μ (A ∩ subcube m (M m) j) ≠ ⊤ :=
          ne_top_of_le_ne_top hAtop (measure_mono Set.inter_subset_left)
        exact exists_partition_bound μ hμ0 _ (hA.inter (measurableSet_subcube _ _ _)) hBfin c hc0 hcfin
      choose q P hP_props hP_cov hP_bound using hpart
      let I := Σ m : Fin n → ℤ, Σ j : Fin n → Fin (M m), Fin (q m j + 1)
      let F : I → Set (EuclideanSpace ℝ (Fin n)) := fun idx =>
        P idx.1 idx.2.1 idx.2.2 ∪
          {cornerLo idx.1 (M idx.1) idx.2.1, cornerHi idx.1 (M idx.1) idx.2.1}
      let s : Set (Set (EuclideanSpace ℝ (Fin n))) := Set.range F
      have hF_ediam : ∀ idx : I, Metric.ediam (F idx) =
          ENNReal.ofReal (Real.sqrt (n : ℝ) / (M idx.1 : ℝ)) := fun idx =>
        ediam_union_corners idx.1 (hM_pos idx.1) idx.2.1
          ((hP_props idx.1 idx.2.1 idx.2.2).1.trans Set.inter_subset_right)
      have hF_mem : ∀ idx : I, F idx ∈ 𝒞 := by
        intro idx
        refine ⟨⟨cornerLo idx.1 (M idx.1) idx.2.1, Or.inr (Set.mem_insert _ _)⟩, ?_, ?_, ?_⟩
        · rw [Metric.isBounded_iff_ediam_ne_top, hF_ediam idx]
          exact ENNReal.ofReal_ne_top
        · exact (hP_props idx.1 idx.2.1 idx.2.2).2.1.union
            ((measurableSet_singleton _).union (measurableSet_singleton _))
        · have hpair0 : μ {cornerLo idx.1 (M idx.1) idx.2.1,
              cornerHi idx.1 (M idx.1) idx.2.1} = 0 := by
            have hle : μ ({cornerLo idx.1 (M idx.1) idx.2.1} ∪
                {cornerHi idx.1 (M idx.1) idx.2.1}) ≤
                μ {cornerLo idx.1 (M idx.1) idx.2.1} +
                μ {cornerHi idx.1 (M idx.1) idx.2.1} := measure_union_le _ _
            rw [hμ0, hμ0, add_zero] at hle
            exact le_antisymm hle zero_le
          calc μ (F idx) ≤ μ (P idx.1 idx.2.1 idx.2.2) +
                μ {cornerLo idx.1 (M idx.1) idx.2.1,
                   cornerHi idx.1 (M idx.1) idx.2.1} := measure_union_le _ _
            _ = μ (P idx.1 idx.2.1 idx.2.2) := by rw [hpair0, add_zero]
            _ ≤ (Metric.ediam (F idx)) ^ (n + 1) := by
                rw [hF_ediam idx]
                exact (hP_props idx.1 idx.2.1 idx.2.2).2.2
      have hcov : A ⊆ ⋃ C ∈ s, C := by
        intro x hxA
        let m : Fin n → ℤ := fun i => Int.floor (x i)
        let j : Fin n → Fin (M m) := fun i =>
          ⟨Nat.floor ((x i - (m i : ℝ)) * (M m : ℝ)), by
            have h0 : 0 ≤ x i - (m i : ℝ) := sub_nonneg.mpr (Int.floor_le (x i))
            have h1 : x i - (m i : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))
            have hMpos : (0 : ℝ) < (M m : ℝ) := Nat.cast_pos.mpr (hM_pos m)
            have hlt : (x i - (m i : ℝ)) * (M m : ℝ) < (M m : ℝ) := by nlinarith
            exact (Nat.floor_lt (mul_nonneg h0 (le_of_lt hMpos))).mpr hlt⟩
        have hxQ : x ∈ subcube m (M m) j := by
          intro i
          have hMpos : (0 : ℝ) < (M m : ℝ) := Nat.cast_pos.mpr (hM_pos m)
          have h0 : 0 ≤ (x i - (m i : ℝ)) * (M m : ℝ) :=
            mul_nonneg (sub_nonneg.mpr (Int.floor_le (x i))) (le_of_lt hMpos)
          have hlo : (j i : ℝ) ≤ (x i - (m i : ℝ)) * (M m : ℝ) := Nat.floor_le h0
          have hhi : (x i - (m i : ℝ)) * (M m : ℝ) < (j i : ℝ) + 1 := Nat.lt_floor_add_one _
          constructor
          · have h1 : (j i : ℝ) / (M m : ℝ) ≤ x i - (m i : ℝ) := (div_le_iff₀ hMpos).mpr hlo
            linarith
          · have h1 : x i - (m i : ℝ) < ((j i : ℝ) + 1) / (M m : ℝ) := (lt_div_iff₀ hMpos).mpr hhi
            linarith
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP_cov m j ⟨hxA, hxQ⟩)
        exact Set.mem_iUnion₂.mpr ⟨F ⟨m, j, i⟩, ⟨⟨m, j, i⟩, rfl⟩, Or.inl hi⟩
      refine iInf_le_of_le s ?_
      refine iInf_le_of_le (Set.countable_range F) ?_
      refine iInf_le_of_le (by rintro _ ⟨idx, rfl⟩; exact hF_mem idx) ?_
      refine iInf_le_of_le (by
        rintro _ ⟨idx, rfl⟩
        rw [hF_ediam idx]
        exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (hM_lt idx.1)) ?_
      refine iInf_le_of_le hcov ?_
      have htsum_range : (∑' C : s, φ (Metric.ediam C.1).toNNReal) ≤
          ∑' idx : I, φ (Metric.ediam (F idx)).toNNReal := by
        let g : s → I := fun C => Classical.choose C.2
        have hg_spec : ∀ C : s, F (g C) = C.1 := fun C => Classical.choose_spec C.2
        have hg_inj : Function.Injective g := by
          intro C1 C2 h12
          apply Subtype.ext
          rw [← hg_spec C1, ← hg_spec C2, h12]
        have hg_eq : ∀ C : s, φ (Metric.ediam C.1).toNNReal =
            φ (Metric.ediam (F (g C))).toNNReal := fun C => by
          rw [hg_spec C]
        calc ∑' C : s, φ (Metric.ediam C.1).toNNReal
            = ∑' C : s, φ (Metric.ediam (F (g C))).toNNReal := tsum_congr hg_eq
          _ ≤ ∑' idx : I, φ (Metric.ediam (F idx)).toNNReal :=
              ENNReal.tsum_comp_le_tsum_of_injective hg_inj _
      have htsum_I : (∑' idx : I, φ (Metric.ediam (F idx)).toNNReal) ≤ μ A + (ε : ℝ≥0∞) := by
        change (∑' idx : (Σ m : Fin n → ℤ, Σ j : Fin n → Fin (M m), Fin (q m j + 1)),
          φ (Metric.ediam (F idx)).toNNReal) ≤ μ A + (ε : ℝ≥0∞)
        rw [ENNReal.tsum_sigma']
        simp_rw [ENNReal.tsum_sigma']
        have hstep_m : ∀ m : Fin n → ℤ,
            (∑' j : Fin n → Fin (M m), ∑' i : Fin (q m j + 1),
              φ (Metric.ediam (F ⟨m, j, i⟩)).toNNReal) ≤
            μ (A ∩ {x : EuclideanSpace ℝ (Fin n) |
              ∀ i : Fin n, (m i : ℝ) ≤ x i ∧ x i < (m i : ℝ) + 1}) +
            ENNReal.ofReal ((ε : ℝ) / (2 : ℝ) ^ (eZ m + 1)) := by
          intro m
          have hterm : ∀ j : Fin n → Fin (M m),
              (∑' i : Fin (q m j + 1), φ (Metric.ediam (F ⟨m, j, i⟩)).toNNReal) =
              ((q m j + 1 : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal (Real.sqrt (n : ℝ) / (M m : ℝ)) ^ (n + 1) := by
            intro j
            rw [tsum_fintype]
            have hconst : ∀ i : Fin (q m j + 1),
                φ (Metric.ediam (F ⟨m, j, i⟩)).toNNReal =
                ENNReal.ofReal (Real.sqrt (n : ℝ) / (M m : ℝ)) ^ (n + 1) := by
              intro i
              simp only [φ, hF_ediam ⟨m, j, i⟩, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
            simp [hconst]
          simp_rw [hterm, tsum_fintype]
          calc ∑ j : Fin n → Fin (M m),
                ((q m j + 1 : ℕ) : ℝ≥0∞) *
                  ENNReal.ofReal (Real.sqrt (n : ℝ) / (M m : ℝ)) ^ (n + 1)
              ≤ ∑ j : Fin n → Fin (M m),
                  (μ (A ∩ subcube m (M m) j) +
                    ENNReal.ofReal (Real.sqrt (n : ℝ) / (M m : ℝ)) ^ (n + 1)) :=
                Finset.sum_le_sum (fun j _ => hP_bound m j)
            _ = (∑ j : Fin n → Fin (M m), μ (A ∩ subcube m (M m) j)) +
                (∑ _j : Fin n → Fin (M m),
                  ENNReal.ofReal (Real.sqrt (n : ℝ) / (M m : ℝ)) ^ (n + 1)) :=
                Finset.sum_add_distrib
            _ ≤ μ (A ∩ {x : EuclideanSpace ℝ (Fin n) |
                  ∀ i : Fin n, (m i : ℝ) ≤ x i ∧ x i < (m i : ℝ) + 1}) +
                ENNReal.ofReal ((ε : ℝ) / (2 : ℝ) ^ (eZ m + 1)) := by
                refine add_le_add ?_ ?_
                · rw [← measure_biUnion_finset]
                  · refine measure_mono ?_
                    rintro x hx
                    obtain ⟨j, _, hxA, hxQ⟩ := Set.mem_iUnion₂.mp hx
                    refine ⟨hxA, fun i => ?_⟩
                    have hMpos : (0 : ℝ) < (M m : ℝ) := Nat.cast_pos.mpr (hM_pos m)
                    have h1 : (0 : ℝ) ≤ (j i : ℝ) / (M m : ℝ) := by positivity
                    have h2 : ((j i : ℝ) + 1) / (M m : ℝ) ≤ 1 := by
                      rw [div_le_one hMpos]
                      exact_mod_cast (j i).isLt
                    exact ⟨by linarith [(hxQ i).1], by linarith [(hxQ i).2]⟩
                  · intro j1 _ j2 _ h12
                    change Disjoint _ _
                    rw [Set.disjoint_left]
                    intro x hx1 hx2
                    apply h12
                    ext i
                    have hMpos : (0 : ℝ) < (M m : ℝ) := Nat.cast_pos.mpr (hM_pos m)
                    have h1 := hx1.2 i
                    have h2 := hx2.2 i
                    have hlt1 : (j1 i : ℝ) < (j2 i : ℝ) + 1 := by
                      have : (j1 i : ℝ) / (M m : ℝ) < ((j2 i : ℝ) + 1) / (M m : ℝ) := by linarith
                      exact (div_lt_div_iff_of_pos_right hMpos).mp this
                    have hlt2 : (j2 i : ℝ) < (j1 i : ℝ) + 1 := by
                      have : (j2 i : ℝ) / (M m : ℝ) < ((j1 i : ℝ) + 1) / (M m : ℝ) := by linarith
                      exact (div_lt_div_iff_of_pos_right hMpos).mp this
                    have hn1 : (j1 i).val < (j2 i).val + 1 := by exact_mod_cast hlt1
                    have hn2 : (j2 i).val < (j1 i).val + 1 := by exact_mod_cast hlt2
                    omega
                  · intro j _; exact hA.inter (measurableSet_subcube _ _ _)
                · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi,
                    Fintype.card_fin, Finset.prod_const, nsmul_eq_mul]
                  have hMpos : (0 : ℝ) < (M m : ℝ) := Nat.cast_pos.mpr (hM_pos m)
                  have hr_nn : 0 ≤ Real.sqrt (n : ℝ) / (M m : ℝ) := by positivity
                  rw [← ENNReal.ofReal_pow hr_nn, ← ENNReal.ofReal_natCast,
                    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hcalc : ((M m ^ n : ℕ) : ℝ) * (Real.sqrt (n : ℝ) / (M m : ℝ)) ^ (n + 1) =
                      Real.sqrt (n : ℝ) ^ (n + 1) / (M m : ℝ) := by
                    push_cast
                    rw [div_pow, pow_succ]
                    field_simp
                    ring
                  rw [hcalc]
                  exact hM_eps m
        have hstep_sum :
            (∑' m : Fin n → ℤ, ∑' j : Fin n → Fin (M m), ∑' i : Fin (q m j + 1),
              φ (Metric.ediam (F ⟨m, j, i⟩)).toNNReal) ≤
            (∑' m : Fin n → ℤ, μ (A ∩ {x : EuclideanSpace ℝ (Fin n) |
              ∀ i : Fin n, (m i : ℝ) ≤ x i ∧ x i < (m i : ℝ) + 1})) +
            (∑' m : Fin n → ℤ, ENNReal.ofReal ((ε : ℝ) / (2 : ℝ) ^ (eZ m + 1))) := by
          rw [← ENNReal.tsum_add]
          exact ENNReal.tsum_le_tsum hstep_m
        have hU_eq : (∑' m : Fin n → ℤ, μ (A ∩ {x : EuclideanSpace ℝ (Fin n) |
              ∀ i : Fin n, (m i : ℝ) ≤ x i ∧ x i < (m i : ℝ) + 1})) = μ A := by
          rw [← measure_iUnion]
          · congr 1
            ext x
            simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨_, hxA, _⟩; exact hxA
            · intro hxA
              let m : Fin n → ℤ := fun i => Int.floor (x i)
              refine ⟨m, hxA, fun i => ?_⟩
              exact ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩
          · intro m1 m2 h12
            change Disjoint _ _
            rw [Set.disjoint_left]
            intro x hx1 hx2
            apply h12
            ext i
            have h1 := hx1.2 i
            have h2 := hx2.2 i
            have hi1 : m1 i < m2 i + 1 := by exact_mod_cast (show (m1 i : ℝ) < (m2 i : ℝ) + 1 by linarith)
            have hi2 : m2 i < m1 i + 1 := by exact_mod_cast (show (m2 i : ℝ) < (m1 i : ℝ) + 1 by linarith)
            omega
          · intro m
            have hUc : {x : EuclideanSpace ℝ (Fin n) |
                ∀ i : Fin n, (m i : ℝ) ≤ x i ∧ x i < (m i : ℝ) + 1} =
                subcube m 1 (fun _ => 0) := by
              ext x; simp [subcube]
            rw [hUc]
            exact hA.inter (measurableSet_subcube _ _ _)
        have hgeom_le : (∑' m : Fin n → ℤ, ENNReal.ofReal ((ε : ℝ) / (2 : ℝ) ^ (eZ m + 1))) ≤
            (ε : ℝ≥0∞) := by
          have hle_nat : (∑' m : Fin n → ℤ, ENNReal.ofReal ((ε : ℝ) / (2 : ℝ) ^ (eZ m + 1))) ≤
              ∑' k : ℕ, ENNReal.ofReal ((ε : ℝ) / (2 : ℝ) ^ (k + 1)) :=
            ENNReal.tsum_comp_le_tsum_of_injective heZ_inj
              (fun k => ENNReal.ofReal ((ε : ℝ) / (2 : ℝ) ^ (k + 1)))
          have hgeom : (∑' k : ℕ, ENNReal.ofReal ((ε : ℝ) / (2 : ℝ) ^ (k + 1))) = (ε : ℝ≥0∞) := by
            have hterm : ∀ k : ℕ, ENNReal.ofReal ((ε : ℝ) / (2 : ℝ) ^ (k + 1)) =
                (ε : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ k := by
              intro k
              have h1 : (ε : ℝ) / (2 : ℝ) ^ (k + 1) = (ε : ℝ) * (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ k := by
                rw [pow_succ, div_eq_mul_inv, mul_inv, inv_pow]; ring
              rw [h1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (NNReal.coe_nonneg ε),
                ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow (by positivity),
                ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
            simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
            have h2inv : (1 - (2⁻¹ : ℝ≥0∞))⁻¹ = 2 := by
              have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
                rw [ENNReal.sub_eq_of_eq_add (by simp)]
                exact ENNReal.inv_two_add_inv_two.symm
              rw [hsub, inv_inv]
            rw [h2inv, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
          exact hle_nat.trans (le_of_eq hgeom)
        calc ∑' m : Fin n → ℤ, ∑' j : (Fin n → Fin (M m)), ∑' i : Fin (q m j + 1),
              φ (Metric.ediam (F ⟨m, j, i⟩)).toNNReal
            ≤ _ := hstep_sum
          _ ≤ μ A + (ε : ℝ≥0∞) := by rw [hU_eq]; exact add_le_add le_rfl hgeom_le
      exact htsum_range.trans htsum_I

private theorem main_proof : type_of% @OMA.S_mo_357981.main := by
  intro n μ hμ
  by_cases htop : μ {0} = ⊤
  · exact case_top μ hμ htop
  · by_cases hzero : μ {0} = 0
    · by_cases hn : n = 0
      · subst hn
        refine ⟨fun _ => 0, Set.univ, ?_, ?_, ?_⟩
        · intro C _
          by_cases hC : C.Nonempty
          · have hCu : C = Set.univ := by
              ext x; simp only [Set.mem_univ, iff_true]
              obtain ⟨y, hy⟩ := hC
              rwa [Subsingleton.elim x y]
            rw [hCu]; exact MeasurableSet.univ
          · rw [Set.not_nonempty_iff_eq_empty.mp hC]; exact MeasurableSet.empty
        · intro _ _ _; exact Set.mem_univ _
        · intro A _
          have hμA : μ A = 0 := by
            have hsub : A ⊆ ({0} : Set (EuclideanSpace ℝ (Fin 0))) := fun x _ => Subsingleton.elim x 0
            exact le_antisymm ((measure_mono hsub).trans (le_of_eq hzero)) zero_le
          rw [hμA]
          symm
          apply le_antisymm _ zero_le
          refine iSup₂_le (fun δ hδ => ?_)
          refine iInf_le_of_le ({A} : Set (Set (EuclideanSpace ℝ (Fin 0)))) ?_
          refine iInf_le_of_le (Set.countable_singleton A) ?_
          refine iInf_le_of_le (Set.subset_univ _) ?_
          refine iInf_le_of_le (by
            rintro C hC
            have hsub : Metric.ediam C = 0 := by
              apply le_antisymm _ zero_le
              refine Metric.ediam_le (fun x _ y _ => ?_)
              rw [Subsingleton.elim x y, edist_self]
            rw [hsub]
            exact ENNReal.ofReal_pos.mpr hδ) ?_
          refine iInf_le_of_le (by simp) ?_
          simp
      · exact case_zero_pos_dim (Nat.pos_of_ne_zero hn) μ hμ hzero
    · exact case_pos_finite μ hμ (pos_iff_ne_zero.mpr hzero)

end OMA_mo_357981

theorem OMA.solution : type_of% @OMA.S_mo_357981.main := OMA_mo_357981.main_proof
