import OMAStatements.S_mo_169124

open MeasureTheory Measure Set Filter
open scoped Pointwise ENNReal Topology

namespace OMA_Helpers

variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [T2Space G]
  [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsAddHaarMeasure μ] [μ.Regular]

private theorem levelCover {s : Set G} (hs : NullMeasurableSet s μ) (hfin : μ s ≠ ∞) :
    ∃ a : ℕ → G → ℝ, (∀ n, Continuous (a n) ∧ HasCompactSupport (a n)) ∧
      (⋃ n, a n ⁻¹' ({1} : Set ℝ)) ⊆ s ∧ μ (s \ ⋃ n, a n ⁻¹' ({1} : Set ℝ)) = 0 := by
  obtain ⟨t, hts, ht, hte⟩ := hs.exists_measurable_subset_ae_eq
  have hmt : μ t = μ s := measure_congr hte
  have ha (n : ℕ) : ∃ a : G → ℝ, Continuous a ∧ HasCompactSupport a ∧
      a ⁻¹' ({1} : Set ℝ) ⊆ s ∧ μ s < μ (a ⁻¹' ({1} : Set ℝ)) + (2⁻¹ : ℝ≥0∞) ^ n := by
    obtain ⟨K, hKt, ⟨a, hac, hak, rfl⟩, hK⟩ :=
      (innerRegularWRT_preimage_one_hasCompactSupport_measure_ne_top_of_addGroup
        (μ := μ)).exists_subset_lt_add
        (U := t) (ε := (2⁻¹ : ℝ≥0∞) ^ n)
        ⟨fun _ => 0, continuous_const, by
          change IsCompact (closure (Function.support (fun _ : G => (0 : ℝ))))
          simp, by ext x; simp⟩
        ⟨ht, hmt.trans_ne hfin⟩ (hmt.trans_ne hfin) (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
    exact ⟨a, hac, hak, hKt.trans hts, hmt ▸ hK⟩
  choose a hac hak has hma using ha
  let V : Set G := ⋃ n, a n ⁻¹' ({1} : Set ℝ)
  have hVs : V ⊆ s := iUnion_subset has
  have hVm : MeasurableSet V := MeasurableSet.iUnion fun n =>
    (hac n).measurable (measurableSet_singleton 1)
  have hVfin : μ V ≠ ∞ := ((measure_mono hVs).trans_lt hfin.lt_top).ne
  have heq : μ s = μ V := by
    apply le_antisymm _ (measure_mono hVs)
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt
      (show (ε : ℝ≥0∞) ≠ 0 by exact_mod_cast hε.ne')
    exact (hma n).le.trans (add_le_add (measure_mono (show a n ⁻¹' ({1} : Set ℝ) ⊆ V from
      subset_iUnion (fun j => a j ⁻¹' ({1} : Set ℝ)) n)) hn.le)
  refine ⟨a, fun n => ⟨hac n, hak n⟩, hVs, ?_⟩
  rw [measure_sdiff hVs hVm.nullMeasurableSet hVfin, heq, tsub_self]

omit [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [IsAddHaarMeasure μ] in
private theorem supportOpenCover {f : G → ℂ} (hf : Integrable f μ) :
    ∃ U : ℕ → Set G, (∀ n, IsOpen (U n) ∧ μ (U n) < ∞) ∧
      Function.support f ⊆ ⋃ n, U n := by
  have hx (n : ℕ) : ∃ U : Set G, {x | ((n : ℝ) + 1)⁻¹ ≤ ‖f x‖} ⊆ U ∧
      IsOpen U ∧ μ U < ∞ :=
    Set.exists_isOpen_lt_of_lt _ ∞ (hf.measure_norm_ge_lt_top (by positivity))
  choose U hU hUo hUm using hx
  refine ⟨U, fun n => ⟨hUo n, hUm n⟩, ?_⟩
  intro x hx'
  have hp : 0 < ‖f x‖ := norm_pos_iff.mpr hx'
  obtain ⟨n, hn⟩ := exists_nat_gt (‖f x‖)⁻¹
  have hn' : (‖f x‖)⁻¹ ≤ (n : ℝ) + 1 := by linarith
  have hle : ((n : ℝ) + 1)⁻¹ ≤ ‖f x‖ := by
    simpa using (inv_anti₀ (by positivity : 0 < (‖f x‖)⁻¹) hn')
  exact mem_iUnion.mpr ⟨n, hU n hle⟩

private def compactStage (C : ℕ → Set G) : ℕ → Set G
  | 0 => {0}
  | n + 1 => compactStage C n + compactStage C n ∪ (C n ∪ -C n)

omit [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem compactStage_compact {C : ℕ → Set G} (hC : ∀ n, IsCompact (C n)) :
    ∀ n, IsCompact (compactStage C n) := by
  intro n
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih => exact (ih.add ih).union ((hC n).union (hC n).neg)

omit [TopologicalSpace G] [T2Space G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem compactStage_zero (C : ℕ → Set G) : ∀ n, (0 : G) ∈ compactStage C n := by
  intro n
  induction n with
  | zero => exact mem_singleton 0
  | succ n ih =>
    exact Or.inl (by simpa only [zero_add] using add_mem_add ih ih)

omit [TopologicalSpace G] [T2Space G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem compactStage_neg (C : ℕ → Set G) :
    ∀ n x, x ∈ compactStage C n → -x ∈ compactStage C n := by
  intro n
  induction n with
  | zero => simp [compactStage]
  | succ n ih =>
    intro x hx
    change x ∈ compactStage C n + compactStage C n ∪ (C n ∪ -C n) at hx
    change -x ∈ compactStage C n + compactStage C n ∪ (C n ∪ -C n)
    rcases hx with hx | hx
    · obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx
      exact Or.inl (by simpa only [neg_add] using add_mem_add (ih a ha) (ih b hb))
    · rcases hx with hx | hx
      · exact Or.inr (Or.inr (by simpa using hx))
      · exact Or.inr (Or.inl (by simpa using hx))

omit [TopologicalSpace G] [T2Space G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
private def compactlyGenerated (C : ℕ → Set G) : AddSubgroup G where
  carrier := ⋃ n, compactStage C n
  zero_mem' := mem_iUnion.mpr ⟨0, compactStage_zero C 0⟩
  neg_mem' := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n, compactStage_neg C n x hn⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    have hmono : Monotone (compactStage C) := monotone_nat_of_le_succ fun i z hz =>
      Or.inl (by simpa only [add_zero] using add_mem_add hz (compactStage_zero C i))
    exact mem_iUnion.mpr ⟨max m n + 1, Or.inl
      (add_mem_add (hmono (le_max_left m n) hm) (hmono (le_max_right m n) hn))⟩

private theorem openSubgroupCover {f g : G → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∃ (H : AddSubgroup G) (K : ℕ → Set G), IsOpen (H : Set G) ∧
      (∀ n, IsCompact (K n)) ∧ (⋃ n, K n) = (H : Set G) ∧
      (∀ x ∉ H, f x = 0 ∧ g x = 0) := by
  obtain ⟨Uf, hUf, hfU⟩ := supportOpenCover μ hf
  obtain ⟨Ug, hUg, hgU⟩ := supportOpenCover μ hg
  let U : ℕ → Set G := fun n => Uf n ∪ Ug n
  have hUo (n : ℕ) : IsOpen (U n) := (hUf n).1.union (hUg n).1
  have hUm (n : ℕ) : μ (U n) < ∞ :=
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨(hUf n).2, (hUg n).2⟩)
  choose a ha hsub hnull using fun n =>
    levelCover μ (hUo n).measurableSet.nullMeasurableSet (hUm n).ne
  obtain ⟨L, hLc, hLn⟩ := exists_compact_mem_nhds (0 : G)
  let C : ℕ → Set G := fun n => L ∪ (a (Nat.unpair n).1 (Nat.unpair n).2) ⁻¹' ({1} : Set ℝ)
  have hC (n : ℕ) : IsCompact (C n) := by
    apply hLc.union
    exact (ha _ _).2.isCompact_preimage (ha _ _).1 isClosed_singleton (by simp)
  let H := compactlyGenerated C
  have hCH (n : ℕ) : C n ⊆ (H : Set G) := fun x hx =>
    mem_iUnion.mpr ⟨n + 1, Or.inr (Or.inl hx)⟩
  have hHo : IsOpen (H : Set G) := H.isOpen_of_mem_nhds
    (Filter.mem_of_superset hLn (fun _ hx => hCH 0 (Or.inl hx)))
  have hUc (n : ℕ) : U n ⊆ (H : Set G) := by
    have hVH : (⋃ j, a n j ⁻¹' ({1} : Set ℝ)) ⊆ (H : Set G) := by
      refine iUnion_subset fun j x hx => hCH (Nat.pair n j) (Or.inr ?_)
      simpa only [Nat.unpair_pair] using hx
    by_contra hn
    obtain ⟨x, hx, hxH⟩ := not_subset.mp hn
    have hO : IsOpen (U n \ (H : Set G)) := (hUo n).sdiff (H.isClosed_of_isOpen hHo)
    have hpos := hO.measure_pos μ ⟨x, hx, hxH⟩
    have hle : U n \ (H : Set G) ⊆ U n \ ⋃ j, a n j ⁻¹' ({1} : Set ℝ) :=
      fun _ hy => ⟨hy.1, fun hj => hy.2 (hVH hj)⟩
    exact hpos.ne' (le_antisymm ((measure_mono hle).trans_eq (hnull n)) bot_le)
  refine ⟨H, compactStage C, hHo, compactStage_compact hC, rfl, fun x hx => ⟨?_, ?_⟩⟩
  · by_contra hn
    obtain ⟨n, hn'⟩ := mem_iUnion.mp (hfU hn)
    exact hx (hUc n (Or.inl hn'))
  · by_contra hn
    obtain ⟨n, hn'⟩ := mem_iUnion.mp (hgU hn)
    exact hx (hUc n (Or.inr hn'))

private theorem measurableLevelInBox {K L : Set G} (hK : IsCompact K) (hL : IsCompact L)
    {a : G → ℝ} (ha : Continuous a) :
    MeasurableSet ((K ×ˢ L) ∩ (fun p : G × G => a (p.1 - p.2)) ⁻¹' ({1} : Set ℝ)) := by
  obtain ⟨c, hc, _, hcs, _⟩ :=
    exists_continuous_one_zero_of_isCompact (hK.prod hL) isClosed_empty (disjoint_empty _)
  let b : G × G → ℝ := fun p => c p * a (p.1 - p.2)
  have hbc : Continuous b := c.continuous.mul (ha.comp (continuous_fst.sub continuous_snd))
  have hbk : HasCompactSupport b := hcs.mul_right
  have hbm : Measurable b := HasCompactSupport.measurable_of_prod hbc hbk
  have he : (K ×ˢ L) ∩ (fun p : G × G => a (p.1 - p.2)) ⁻¹' ({1} : Set ℝ) =
      (K ×ˢ L) ∩ b ⁻¹' ({1} : Set ℝ) := by
    ext p
    change (p ∈ K ×ˢ L ∧ a (p.1 - p.2) = 1) ↔ (p ∈ K ×ˢ L ∧ b p = 1)
    constructor
    · rintro ⟨hp, ha'⟩
      exact ⟨hp, by simp [b, hc hp, ha']⟩
    · rintro ⟨hp, hb'⟩
      exact ⟨hp, by simpa [b, hc hp] using hb'⟩
  rw [he]
  exact (hK.isClosed.measurableSet.prod hL.isClosed.measurableSet).inter
    (hbm (measurableSet_singleton 1))

private theorem nullMeasurableSubInBox {ν : Measure G} [SigmaFinite ν] (hν : ν ≤ μ)
    {K L : Set G} (hK : IsCompact K) (hL : IsCompact L)
    {s : Set G} (hs : NullMeasurableSet s μ) :
    NullMeasurableSet ((K ×ˢ L) ∩ (fun p : G × G => p.1 - p.2) ⁻¹' s) (ν.prod ν) := by
  let T : Set G := K - L
  have hT : IsCompact T := by
    change IsCompact (K - L)
    rw [sub_eq_add_neg]
    exact hK.add hL.neg
  have hmT : MeasurableSet T := hT.isClosed.measurableSet
  have hfin₁ : μ (s ∩ T) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt hT.measure_lt_top).ne
  have hfin₂ : μ (T \ s) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt hT.measure_lt_top).ne
  obtain ⟨a, ha, has, hma⟩ := levelCover μ (hs.inter hmT.nullMeasurableSet) hfin₁
  obtain ⟨b, hb, hbs, hmb⟩ := levelCover μ (hmT.nullMeasurableSet.diff hs) hfin₂
  let d : G × G → G := fun p => p.1 - p.2
  let P : Set (G × G) := K ×ˢ L
  let A : Set (G × G) := ⋃ n, P ∩ d ⁻¹' (a n ⁻¹' ({1} : Set ℝ))
  let B : Set (G × G) := ⋃ n, P ∩ d ⁻¹' (b n ⁻¹' ({1} : Set ℝ))
  let R : Set (G × G) := P \ (A ∪ B)
  let N : Set G := ((s ∩ T) \ ⋃ n, a n ⁻¹' ({1} : Set ℝ)) ∪
    ((T \ s) \ ⋃ n, b n ⁻¹' ({1} : Set ℝ))
  have hN : μ N = 0 := measure_union_null hma hmb
  have hA : MeasurableSet A := MeasurableSet.iUnion fun n =>
    measurableLevelInBox hK hL (ha n).1
  have hB : MeasurableSet B := MeasurableSet.iUnion fun n =>
    measurableLevelInBox hK hL (hb n).1
  have hP : MeasurableSet P := hK.isClosed.measurableSet.prod hL.isClosed.measurableSet
  have hR : MeasurableSet R := hP.diff (hA.union hB)
  have hRN : R ⊆ d ⁻¹' N := by
    intro p hp
    have hpT : d p ∈ T := sub_mem_sub hp.1.1 hp.1.2
    by_cases hps : d p ∈ s
    · refine Or.inl ⟨⟨hps, hpT⟩, ?_⟩
      rintro hd
      obtain ⟨n, hn⟩ := mem_iUnion.mp hd
      exact hp.2 (Or.inl (mem_iUnion.mpr ⟨n, hp.1, hn⟩))
    · refine Or.inr ⟨⟨hpT, hps⟩, ?_⟩
      rintro hd
      obtain ⟨n, hn⟩ := mem_iUnion.mp hd
      exact hp.2 (Or.inr (mem_iUnion.mpr ⟨n, hp.1, hn⟩))
  have hRm : (ν.prod ν) R = 0 := by
    rw [Measure.prod_apply_symm hR]
    have hsec (y : G) : ν ((fun x : G => (x, y)) ⁻¹' R) = 0 := by
      have hle : (fun x : G => (x, y)) ⁻¹' R ⊆ (fun x : G => -y + x) ⁻¹' N := by
        intro x hx
        have hh : x - y ∈ N := hRN hx
        simpa [sub_eq_add_neg, add_comm] using hh
      apply le_antisymm _ bot_le
      calc
        ν ((fun x : G => (x, y)) ⁻¹' R) ≤ μ ((fun x : G => -y + x) ⁻¹' N) :=
          (hν _).trans (measure_mono hle)
        _ = 0 := (measure_preimage_add μ (-y) N).trans hN
    simp [hsec]
  have hAs : A ⊆ P ∩ d ⁻¹' s := by
    intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    exact ⟨hn.1, (has (mem_iUnion.mpr ⟨n, hn.2⟩)).1⟩
  have hsR : (P ∩ d ⁻¹' s) \ A ⊆ R := by
    intro p hp
    refine ⟨hp.1.1, ?_⟩
    rintro (hpA | hpB)
    · exact hp.2 hpA
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hpB
      exact (hbs (mem_iUnion.mpr ⟨n, hn.2⟩)).2 hp.1.2
  have hx : (ν.prod ν) ((P ∩ d ⁻¹' s) \ A) = 0 :=
    le_antisymm ((measure_mono hsR).trans_eq hRm) bot_le
  change NullMeasurableSet (P ∩ d ⁻¹' s) (ν.prod ν)
  rw [← union_sdiff_cancel hAs]
  exact hA.nullMeasurableSet.union (NullMeasurableSet.of_null hx)

omit [AddCommGroup G] [T2Space G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [BorelSpace G] [IsAddHaarMeasure μ] [μ.Regular] in
private theorem sigmaFiniteRestrictCover {H : Set G} (hH : MeasurableSet H)
    {K : ℕ → Set G} (hK : ∀ n, IsCompact (K n)) (hKH : (⋃ n, K n) = H)
    [IsFiniteMeasureOnCompacts μ] :
    SigmaFinite (μ.restrict H) := by
  let V : ℕ → Set G := fun n => K n ∪ Hᶜ
  apply Measure.sigmaFinite_of_countable (countable_range V)
  · rintro _ ⟨n, rfl⟩
    rw [restrict_apply' hH]
    apply (measure_mono ?_).trans_lt (hK n).measure_lt_top
    rintro x ⟨hx | hx, hxH⟩
    · exact hx
    · exact (hx hxH).elim
  · rw [sUnion_range]
    apply iUnion_eq_univ_iff.mpr
    intro x
    by_cases hx : x ∈ H
    · rw [← hKH] at hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr hx⟩

private theorem nullMeasurableSub {H : Set G} (hH : MeasurableSet H)
    {K : ℕ → Set G} (hK : ∀ n, IsCompact (K n)) (hKH : (⋃ n, K n) = H)
    [SigmaFinite (μ.restrict H)] {s : Set G} (hs : NullMeasurableSet s μ) :
    NullMeasurableSet ((fun p : G × G => p.1 - p.2) ⁻¹' s)
      ((μ.restrict H).prod (μ.restrict H)) := by
  let ν := μ.restrict H
  let D := (fun p : G × G => p.1 - p.2) ⁻¹' s
  have hbox : NullMeasurableSet ((H ×ˢ H) ∩ D) (ν.prod ν) := by
    rw [← hKH, ← Set.iUnion_prod, Set.iUnion_inter]
    exact NullMeasurableSet.iUnion fun mn : ℕ × ℕ =>
      nullMeasurableSubInBox μ restrict_le_self (hK mn.1) (hK mn.2) hs
  have hc : ν Hᶜ = 0 := by
    rw [restrict_apply' hH, compl_inter_self, measure_empty]
  have hnull : (ν.prod ν) (D \ (H ×ˢ H)) = 0 := le_antisymm
    ((measure_mono (fun _ hx => hx.2)).trans_eq (measure_prod_compl_eq_zero hc hc)) bot_le
  change NullMeasurableSet D (ν.prod ν)
  rw [← inter_union_sdiff D (H ×ˢ H), inter_comm D]
  exact hbox.union (NullMeasurableSet.of_null hnull)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_169124.main := by
  intro G _ _ _ _ _ _ _ μ _ _ f g hf hg
  obtain ⟨H, K, hHo, hK, hKH, hout⟩ := OMA_Helpers.openSubgroupCover μ hf hg
  have hHm : MeasurableSet (H : Set G) := hHo.measurableSet
  refine ⟨H, hHo, OMA_Helpers.sigmaFiniteRestrictCover μ hHm hK hKH, hout, ?_⟩
  intro hσ
  let ν := μ.restrict (H : Set G)
  have hfd : NullMeasurable (fun p : G × G => f (p.1 - p.2)) (ν.prod ν) := by
    intro s hs
    exact OMA_Helpers.nullMeasurableSub μ hHm hK hKH (hf.aemeasurable.nullMeasurable hs)
  have hgd : AEMeasurable (fun p : G × G => g p.2) (ν.prod ν) :=
    hg.aemeasurable.restrict.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
  exact (hfd.aemeasurable.mul hgd).nullMeasurable
