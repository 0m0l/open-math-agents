import OMAStatements.S_mo_262941

open OMA.S_mo_262941
open Set Metric Filter MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal NNReal MeasureTheory Topology

namespace OMA.P_mo_262941

lemma openCover {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Nonempty X] {S : Set X} (hS : μH[2] S = 0) (r : ℝ≥0∞) (hr : 0 < r)
    (hr1 : r ≤ 1) :
    ∃ u : ℕ → Set X, (∀ i, IsOpen (u i)) ∧ S ⊆ ⋃ i, u i ∧
      (∀ i, ediam (u i) ≤ 4*r) ∧ (∑' i, ediam (u i)^2) ≤ 32*r := by
  classical
  have hsmall : (⨅ (t : ℕ → Set X) (_ : S ⊆ ⋃ n, t n)
    (_ : ∀ n, ediam (t n) ≤ r), ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (2:ℝ)) < r := by
    refine lt_of_le_of_lt ?_ (show μH[2] S < r from hS ▸ hr)
    rw [hausdorffMeasure_apply]
    exact le_iSup₂ (f := fun (q : ℝ≥0∞) (_ : 0 < q) =>
      ⨅ (t : ℕ → Set X) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ q),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (2:ℝ)) r hr
  simp only [iInf_lt_iff] at hsmall
  obtain ⟨t, ht, hd, hc⟩ := hsmall
  have hc' : (∑' i, ediam (t i)^2) < r := by
    convert hc using 1
    congr 1
    funext i
    by_cases hi : (t i).Nonempty
    · simp [hi, ENNReal.rpow_natCast]
    · simp [Set.not_nonempty_iff_eq_empty.mp hi]
  obtain ⟨δ, hδ, hsδ⟩ := ENNReal.exists_pos_sum_of_countable' hr.ne' ℕ
  have hδr (i : ℕ) : δ i ≤ r := (ENNReal.le_tsum i).trans hsδ.le
  let R (i : ℕ) := if ediam (t i) = 0 then δ i else 2*ediam (t i)
  have hR (i : ℕ) : ediam (t i) < R i := by
    dsimp [R]
    split_ifs with he
    · simpa [he] using hδ i
    · simpa using ENNReal.mul_lt_mul_left he (ne_top_of_le_ne_top (by simp) ((hd i).trans hr1)) (by norm_num : (1:ℝ≥0∞) < 2)
  have H (i : ℕ) : ∃ x : X, t i ⊆ eball x (R i) := by
    by_cases hi : (t i).Nonempty
    · obtain ⟨x,hx⟩ := hi
      exact ⟨x, fun y hy => (edist_le_ediam_of_mem hy hx).trans_lt (hR i)⟩
    · exact ⟨Classical.choice inferInstance, by simp [Set.not_nonempty_iff_eq_empty.mp hi]⟩
  choose x hx using H
  let u (i : ℕ) := eball (x i) (R i)
  have hu (i : ℕ) : ediam (u i) ≤ 2 * R i := ediam_eball_le
  refine ⟨u, fun i => isOpen_eball, ht.trans (iUnion_mono hx), ?_, ?_⟩
  · intro i
    apply (hu i).trans
    dsimp [R]
    split_ifs
    · calc
        2 * δ i ≤ 2*r := by gcongr; exact hδr i
        _ ≤ 4*r := by gcongr <;> norm_num
    · calc
        2 * (2 * ediam (t i)) ≤ 2 * (2*r) := by gcongr; exact hd i
        _ = 4*r := by ring
  · have hb (i : ℕ) : ediam (u i)^2 ≤ 16*ediam (t i)^2 + 16*δ i := by
      calc
        _ ≤ (2*R i)^2 := by gcongr; exact hu i
        _ ≤ _ := by
          dsimp [R]
          split_ifs with he
          · have hle : δ i ≤ 1 := (hδr i).trans hr1
            calc
              (2*δ i)^2 = 4*(δ i*δ i) := by ring
              _ ≤ 4*(δ i*1) := by gcongr
              _ ≤ 16*δ i := by simp only [mul_one]; gcongr <;> norm_num
              _ ≤ _ := le_add_left le_rfl
          · calc
              (2*(2*ediam (t i)))^2 = 16*ediam (t i)^2 := by ring
              _ ≤ _ := le_add_right le_rfl
    calc
      _ ≤ ∑' i, (16*ediam (t i)^2 + 16*δ i) := ENNReal.tsum_le_tsum hb
      _ = 16*(∑' i, ediam (t i)^2) + 16*(∑' i, δ i) := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ 16*r + 16*r := by gcongr <;> exact le_of_lt (by assumption)
      _ = 32*r := by ring

lemma notRect {E : Set (Coord 3)} (he : ¬ IsMeagre E) : ¬ CountablyRect 2 E := by
  rintro ⟨s,f,c,h,rfl⟩
  apply he
  apply isMeagre_iUnion
  intro i
  obtain ⟨g,hg,heq⟩ := (h i).2.extend_pi
  have hcompact : IsCompact (g '' closure (s i)) :=
    (h i).1.isCompact_closure.image hg.continuous
  have hdim : dimH (g '' closure (s i)) ≤ 2 := by
    calc
      _ ≤ dimH (closure (s i)) := hg.dimH_image_le _
      _ ≤ dimH (univ : Set (Coord 2)) := dimH_mono (subset_univ _)
      _ = 2 := by rw [Real.dimH_univ_pi_fin]; norm_num
  have hempty : interior (g '' closure (s i)) = ∅ := by
    by_contra hne
    have hdim' := Real.dimH_of_nonempty_interior (Set.nonempty_iff_ne_empty.mpr hne)
    rw [Module.finrank_fin_fun] at hdim'
    simp at hdim'
    rw [hdim'] at hdim
    norm_num at hdim
  apply ((hcompact.isClosed.isNowhereDense_iff.mpr hempty).isMeagre).mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,subset_closure hx,(heq hx).symm⟩

end OMA.P_mo_262941

open OMA.P_mo_262941

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262941.main) := by
  classical
  intro h
  let a := denseSeq (Coord 3)
  let S : Set (Coord 3 × Coord 1) := ⋃ i, Set.range (fun y : Coord 1 => (a i,y))
  have hS : μH[2] S = 0 := by
    apply measure_iUnion_null
    intro i
    apply hausdorffMeasure_of_dimH_lt (d := 2)
    calc
      _ ≤ dimH (univ : Set (Coord 1)) := (LipschitzWith.prodMk_left (a i)).dimH_range_le
      _ = 1 := by rw [Real.dimH_univ_pi_fin]; norm_num
      _ < 2 := by norm_num
  let r (n : ℕ) : ℝ≥0∞ := ((n+1 : ℕ) : ℝ≥0∞)⁻¹
  have hr (n : ℕ) : 0 < r n := by simp [r, ENNReal.inv_pos]
  have hr1 (n : ℕ) : r n ≤ 1 := by simp [r, ENNReal.inv_le_one]
  have hrt : Tendsto r atTop (𝓝 0) := by
    exact ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  choose u huo hus hud huc using fun n => openCover hS (r n) (hr n) (hr1 n)
  let U (n : ℕ) := ⋃ i, u n i
  let K (j : ℕ) := closedBall (0 : Coord 1) j
  let V (p : ℕ × ℕ) : Set (Coord 3) := {x | {x} ×ˢ K p.2 ⊆ U p.1}
  have hVo (p) : IsOpen (V p) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨v,w,hvo,hwo,hxv,hkw,hvw⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) (isOpen_iUnion (huo p.1)) hx
    apply Filter.mem_of_superset (hvo.mem_nhds (hxv (mem_singleton x)))
    intro z hz q hq
    have hqz : q.1 = z := hq.1
    exact hvw ⟨hqz.symm ▸ hz, hkw hq.2⟩
  have hVd (p) : Dense (V p) := by
    apply (denseRange_denseSeq (Coord 3)).mono
    rintro x ⟨i,rfl⟩ y hy
    apply hus p.1
    apply mem_iUnion.mpr
    have hya : y.1 = a i := hy.1
    exact ⟨i,y.2,Prod.ext hya.symm rfl⟩
  let E := ⋂ p, V p
  have hE : ¬ IsMeagre E := not_isMeagre_of_isGδ_of_dense (IsGδ.iInter_of_isOpen hVo) (dense_iInter_of_isOpen hVo hVd)
  have hP : μH[2] (E ×ˢ (univ : Set (Coord 1))) = 0 := by
    apply le_antisymm _ bot_le
    have hsub (n : ℕ) : E ×ˢ (univ : Set (Coord 1)) ⊆ U n := by
      intro z hz
      have hy : z.2 ∈ ⋃ j, K j := by rw [Metric.iUnion_closedBall_nat]; trivial
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      exact (mem_iInter.mp hz.1 (n,j)) ⟨by simp, hj⟩
    have hbound := hausdorffMeasure_le_liminf_tsum 2 (E ×ˢ (univ : Set (Coord 1))) (fun n => 4*r n)
      (by simpa using ENNReal.Tendsto.const_mul (a := 4) hrt (by simp)) u
      (Eventually.of_forall hud) (Eventually.of_forall hsub)
    have hlim : liminf (fun n => ∑' i, ediam (u n i) ^ (2:ℝ)) atTop ≤ 0 := by
      have ht : Tendsto (fun n => 32*r n) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul (a := 32) hrt (by simp)
      rw [← ht.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall (fun n => by simpa [ENNReal.rpow_natCast] using huc n))
    exact hbound.trans hlim
  have hEN : μH[2] E = 0 := by
    have hh := LipschitzWith.prod_fst.hausdorffMeasure_image_le (d := 2) (by norm_num)
      (E ×ˢ (univ : Set (Coord 1)))
    rw [fst_image_prod _ univ_nonempty, hP, mul_zero] at hh
    exact le_antisymm hh bot_le
  have hempty {X : Type} [MetricSpace X] [Nonempty X] (k : ℕ) : CountablyRect k (∅ : Set X) :=
    ⟨fun _ => ∅, fun _ _ => Classical.choice inferInstance, fun _ => 0, by simp, by simp⟩
  apply notRect hE
  apply h 2 3 1 1 (by decide) (by decide) (by decide) (by decide) E
    (IsGδ.iInter_of_isOpen hVo).measurableSet
  · exact ⟨by simpa using (show μH[2] E < ∞ from hEN ▸ ENNReal.zero_lt_top), ∅, hempty 2, by simpa using hEN⟩
  · intro F _ _
    have hn : μH[3] (E ×ˢ F) = 0 := by
      apply le_antisymm _ bot_le
      calc
        _ ≤ μH[2] (E ×ˢ F) := hausdorffMeasure_mono (by norm_num) _
        _ ≤ μH[2] (E ×ˢ (univ : Set (Coord 1))) := measure_mono (prod_mono_right (subset_univ _))
        _ = 0 := hP
    exact ⟨by simpa using (show μH[3] (E ×ˢ F) < ∞ from hn ▸ ENNReal.zero_lt_top), ∅, hempty 3, by simpa using hn⟩
