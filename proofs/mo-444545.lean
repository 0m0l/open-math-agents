import OMAStatements.S_mo_444545

namespace OMA.S_mo_444545

open MeasureTheory Set Filter
open scoped ENNReal NNReal ComplexConjugate

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [m : MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.Regular]

private def Good (μ : Measure X) (K : Set X) : Prop :=
  IsCompact K ∧ 0 < μ K ∧ K ⊆ (μ.restrict K).support

private theorem exists_good_subset {A : Set X} (hA : MeasurableSet A)
    (hfin : μ A ≠ ∞) (hpos : 0 < μ A) :
    ∃ K ⊆ A, Good μ K := by
  obtain ⟨L, hLA, hLc, hLp⟩ := hA.exists_lt_isCompact_of_ne_top hfin hpos
  let ν := μ.restrict L
  have hLm := hLc.isClosed.measurableSet
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hLc.measure_lt_top (μ := μ)⟩
  have hsub : ν.support ⊆ L :=
    Measure.support_subset_of_isClosed hLc.isClosed (ae_restrict_mem hLm)
  have hfull : ν.support ∈ ae ν := Measure.support_mem_ae_of_innerRegular
  have hres : μ.restrict ν.support = ν := by
    rw [← Measure.restrict_restrict_of_subset hsub]
    exact Measure.restrict_eq_self_of_ae_mem (s := ν.support) hfull
  refine ⟨ν.support, hsub.trans hLA,
    hLc.of_isClosed_subset Measure.isClosed_support hsub, ?_, ?_⟩
  · rw [← Measure.restrict_apply_univ, hres]
    simpa [ν] using hLp
  · rw [hres]

-- Using supports of compact restrictions ensures that even a single point of
-- intersection with an open set forces a positive-measure intersection.
omit [T2Space X] [BorelSpace X] in
private theorem maximal_family (μ : Measure X) :
    ∃ D : Set (Set X), Maximal (fun D => (∀ K ∈ D, Good μ K) ∧ D.Pairwise Disjoint) D := by
  apply zorn_subset
  intro c hc hchain
  refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun d hd => subset_sUnion_of_mem hd⟩
  · intro K hK
    obtain ⟨d, hd, hKd⟩ := mem_sUnion.mp hK
    exact (hc hd).1 K hKd
  · intro K hK L hL hne
    obtain ⟨d, hd, hKd⟩ := mem_sUnion.mp hK
    obtain ⟨e, he, hLe⟩ := mem_sUnion.mp hL
    rcases hchain.total hd he with h | h
    · exact (hc he).2 (h hKd) hLe hne
    · exact (hc hd).2 hKd (h hLe) hne

omit [μ.Regular] in
private theorem countable_meets {D : Set (Set X)} (hg : ∀ K ∈ D, Good μ K)
    (hd : D.Pairwise Disjoint) {U : Set X} (ho : IsOpen U) (hf : μ U ≠ ∞) :
    {K ∈ D | (U ∩ K).Nonempty}.Countable := by
  let A : D → Set X := fun K => U ∩ K.1
  have hc := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ (As := A)
    (fun K => ho.measurableSet.inter (hg K K.2).1.isClosed.measurableSet)
    (fun K L h => (hd K.2 L.2 (fun e => h (Subtype.ext e))).mono inter_subset_right
      inter_subset_right)
    (ne_top_of_le_ne_top hf (measure_mono (iUnion_subset fun _ => inter_subset_left)))
  apply (hc.image Subtype.val).mono
  rintro K ⟨hK, x, hxU, hxK⟩
  refine ⟨⟨K, hK⟩, ?_, rfl⟩
  have hp := (Measure.mem_support_iff_forall x).mp ((hg K hK).2.2 hxK) U (ho.mem_nhds hxU)
  simpa [A, Measure.restrict_apply ho.measurableSet] using hp

private theorem null_residue {D : Set (Set X)}
    (hD : Maximal (fun D => (∀ K ∈ D, Good μ K) ∧ D.Pairwise Disjoint) D)
    {F : Set X} (hFm : MeasurableSet F) (hFf : μ F ≠ ∞)
    {U : Set X} (hFU : F ⊆ U) (hU : IsOpen U) (hUf : μ U ≠ ∞) :
    μ (F \ ⋃₀ D) = 0 := by
  let E := {K ∈ D | (U ∩ K).Nonempty}
  have hEc : E.Countable := countable_meets hD.prop.1 hD.prop.2 hU hUf
  have hEm : MeasurableSet (⋃₀ E) :=
    MeasurableSet.sUnion hEc fun K hK => (hD.prop.1 K hK.1).1.isClosed.measurableSet
  have heq : F \ ⋃₀ D = F \ ⋃₀ E := by
    ext x
    simp only [Set.mem_sdiff, mem_sUnion]
    exact and_congr_right fun hx => not_congr ⟨
      fun ⟨K, hK, hxK⟩ => ⟨K, ⟨hK, x, hFU hx, hxK⟩, hxK⟩,
      fun ⟨K, hK, hxK⟩ => ⟨K, hK.1, hxK⟩⟩
  by_contra hn
  obtain ⟨K, hKsub, hK⟩ := exists_good_subset (heq ▸ hFm.diff hEm)
    (ne_top_of_le_ne_top hFf (measure_mono sdiff_subset)) (pos_iff_ne_zero.mpr hn)
  have hdis (L : Set X) (hL : L ∈ D) : Disjoint K L :=
    Set.disjoint_left.mpr fun _ hxK hxL => (hKsub hxK).2 (mem_sUnion.mpr ⟨L, hL, hxL⟩)
  have hinsert : (∀ L ∈ insert K D, Good μ L) ∧ (insert K D).Pairwise Disjoint := by
    refine ⟨?_, ?_⟩
    · intro L hL
      rcases mem_insert_iff.mp hL with rfl | hL
      · exact hK
      · exact hD.prop.1 L hL
    · intro L hL M hM hne
      have hL' := mem_insert_iff.mp hL
      have hM' := mem_insert_iff.mp hM
      rcases hL' with rfl | hL'
      · exact hdis _ (hM'.resolve_left (Ne.symm hne))
      · rcases hM' with rfl | hM'
        · exact (hdis _ hL').symm
        · exact hD.prop.2 hL' hM' hne
  have hkD := hD.mem_of_prop_insert hinsert
  have hk0 : K = ∅ := by simpa using hdis K hkD
  exact hK.2.1.ne' (by simp [hk0])

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [μ.Regular] in
private theorem null_measurable_of_caratheodory {A : Set X}
    (hA : MeasurableSet[μ.toOuterMeasure.caratheodory] A) (hfin : μ A ≠ ∞) :
    NullMeasurableSet A μ := by
  let T := toMeasurable μ A
  have hsub : A ⊆ T := subset_toMeasurable μ A
  have hadd := (OuterMeasure.isCaratheodory_iff μ.toOuterMeasure).mp hA T
  change μ T = μ (T ∩ A) + μ (T \ A) at hadd
  rw [inter_eq_right.mpr hsub, measure_toMeasurable] at hadd
  have hzero : μ (T \ A) = 0 := by
    exact (ENNReal.add_right_inj hfin).mp (hadd.symm.trans (add_zero _).symm)
  exact (measurableSet_toMeasurable μ A).nullMeasurableSet.congr
    (ae_eq_set.mpr ⟨hzero, by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩)

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [μ.Regular] in
private theorem ae_measurable_on_finite {f : X → ℂ}
    (hf : LocallyMeasurable μ μ.toOuterMeasure.caratheodory f)
    {K : Set X} (hK : MeasurableSet K) (hfin : μ K ≠ ∞) :
    AEMeasurable f (μ.restrict K) := by
  apply NullMeasurable.aemeasurable
  intro B hB
  have h := null_measurable_of_caratheodory
    (hf K (le_toOuterMeasure_caratheodory μ K hK) hfin B hB)
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  exact (h.mono (Measure.restrict_le_self)).congr <| by
    filter_upwards [ae_restrict_mem hK] with x hx
    apply propext
    change x ∈ K ∩ f ⁻¹' B ↔ x ∈ f ⁻¹' B
    exact and_iff_right hx

private theorem local_representative (f : X → ℂ)
    (hf : LocallyMeasurable μ μ.toOuterMeasure.caratheodory f) :
    ∃ g, LocallyMeasurable μ m g ∧
      ∀ F : Set X, μ F ≠ ∞ → f =ᵐ[μ.restrict F] g := by
  classical
  obtain ⟨D, hD⟩ := maximal_family μ
  have hcomp (K : D) := (hD.prop.1 K K.2).1
  have hm (K : D) := (hcomp K).isClosed.measurableSet
  have ha (K : D) := ae_measurable_on_finite hf (hm K) (hcomp K).measure_lt_top.ne
  let r (K : D) := (ha K).mk f
  let g (x : X) := if hx : ∃ K : D, x ∈ K.1 then r hx.choose x else 0
  have hct {U : Set X} (ho : IsOpen U) (hf : μ U ≠ ∞) :
      {K : D | (U ∩ K.1).Nonempty}.Countable := by
    have hc := (countable_meets hD.prop.1 hD.prop.2 ho hf).preimage
      (f := (Subtype.val : D → Set X)) Subtype.val_injective
    apply hc.mono
    intro K hK
    change K.1 ∈ {L ∈ D | (U ∩ L).Nonempty}
    exact ⟨K.2, hK⟩
  have hgr (K : D) : EqOn g (r K) K.1 := by
    intro x hx
    have he : ∃ L : D, x ∈ L.1 := ⟨K, hx⟩
    have hchoose : he.choose = K := by
      by_contra hn
      exact Set.disjoint_left.mp (hD.prop.2 he.choose.2 K.2
        (fun e => hn (Subtype.ext e))) he.choose_spec hx
    change (if hx : ∃ L : D, x ∈ L.1 then r hx.choose x else 0) = r K x
    rw [dif_pos he, hchoose]
  have hae (F : Set X) (hFm : MeasurableSet F) (hFf : μ F ≠ ∞) :
      f =ᵐ[μ.restrict F] g := by
    obtain ⟨U, hFU, hU, hUf⟩ := F.exists_isOpen_lt_of_lt ∞ (lt_top_iff_ne_top.mpr hFf)
    let E : Set D := {K | (U ∩ K.1).Nonempty}
    have hc : E.Countable := hct hU hUf.ne
    have hcov : F ∩ ⋃₀ D = ⋃ K ∈ E, F ∩ K.1 := by
      ext x
      constructor
      · rintro ⟨hx, hxD⟩
        obtain ⟨K, hK, hxK⟩ := mem_sUnion.mp hxD
        exact mem_iUnion.mpr ⟨⟨K, hK⟩, mem_iUnion.mpr ⟨⟨x, hFU hx, hxK⟩, hx, hxK⟩⟩
      · intro hx
        obtain ⟨K, hx⟩ := mem_iUnion.mp hx
        obtain ⟨_, hxF, hxK⟩ := mem_iUnion.mp hx
        exact ⟨hxF, mem_sUnion.mpr ⟨K, K.2, hxK⟩⟩
    have hsplit : F = (F ∩ ⋃₀ D) ∪ (F \ ⋃₀ D) := (inter_union_sdiff _ _).symm
    change ∀ᵐ x ∂μ.restrict F, f x = g x
    rw [hsplit, ae_restrict_union_iff, hcov, ae_restrict_biUnion_iff _ hc]
    refine ⟨?_, ?_⟩
    · intro K _
      exact ae_restrict_of_ae_restrict_of_subset inter_subset_right
        ((ha K).ae_eq_mk.trans ((hgr K).symm.aeEq_restrict (hm K)))
    · rw [Measure.restrict_eq_zero.mpr (null_residue hD hFm hFf hFU hU hUf.ne)]
      simp
  refine ⟨g, ?_, fun F hF => ?_⟩
  · intro F hFm hFf B hB
    obtain ⟨U, hFU, hU, hUf⟩ := F.exists_isOpen_lt_of_lt ∞ (lt_top_iff_ne_top.mpr hFf)
    let E : Set D := {K | (U ∩ K.1).Nonempty}
    have hc : E.Countable := hct hU hUf.ne
    let V := ⋃ K ∈ E, F ∩ K.1
    have hV : MeasurableSet V := MeasurableSet.biUnion hc fun K _ => hFm.inter (hm K)
    have hcovered {x : X} (hx : x ∈ F) (hxD : ∃ K : D, x ∈ K.1) : x ∈ V := by
      obtain ⟨K, hxK⟩ := hxD
      exact mem_iUnion.mpr ⟨K, mem_iUnion.mpr ⟨⟨x, hFU hx, hxK⟩, hx, hxK⟩⟩
    have heq : F ∩ g ⁻¹' B = (⋃ K ∈ E, (F ∩ K.1) ∩ r K ⁻¹' B) ∪
        (if (0 : ℂ) ∈ B then F \ V else ∅) := by
      ext x
      by_cases hx : ∃ K : D, x ∈ K.1
      · obtain ⟨K, hxK⟩ := hx
        have hgx := hgr K hxK
        constructor
        · rintro ⟨hxF, hxB⟩
          exact Or.inl (mem_iUnion.mpr ⟨K, mem_iUnion.mpr
            ⟨⟨x, hFU hxF, hxK⟩, ⟨hxF, hxK⟩, by
              change r K x ∈ B
              rw [← hgx]
              exact hxB⟩⟩)
        · rintro (hx' | hx')
          · obtain ⟨L, hx'⟩ := mem_iUnion.mp hx'
            obtain ⟨_, ⟨hxF, hxL⟩, hxB⟩ := mem_iUnion.mp hx'
            refine ⟨hxF, ?_⟩
            change g x ∈ B
            rw [hgr L hxL]
            exact hxB
          · split at hx'
            · exact (hx'.2 (hcovered hx'.1 ⟨K, hxK⟩)).elim
            · exact hx'.elim
      · have hgx : g x = 0 := dif_neg hx
        have hxB : x ∉ ⋃ K ∈ E, (F ∩ K.1) ∩ r K ⁻¹' B := by
          intro hx'
          obtain ⟨K, hx'⟩ := mem_iUnion.mp hx'
          obtain ⟨_, ⟨_, hxK⟩, _⟩ := mem_iUnion.mp hx'
          exact hx ⟨K, hxK⟩
        have hxV : x ∉ V := by
          intro hx'
          obtain ⟨K, hx'⟩ := mem_iUnion.mp hx'
          obtain ⟨_, _, hxK⟩ := mem_iUnion.mp hx'
          exact hx ⟨K, hxK⟩
        by_cases h0 : (0 : ℂ) ∈ B <;>
          simp only [mem_inter_iff, mem_preimage, hgx, mem_union, hxB, false_or, h0,
            if_true, if_false, Set.mem_sdiff, hxV, not_false_eq_true, and_true, and_false,
            mem_empty_iff_false]
    rw [heq]
    apply MeasurableSet.union (MeasurableSet.biUnion hc fun K _ =>
      (hFm.inter (hm K)).inter ((ha K).measurable_mk hB))
    split
    · exact hFm.diff hV
    · exact MeasurableSet.empty
  · obtain ⟨U, hFU, hU, hUf⟩ := F.exists_isOpen_lt_of_lt ∞ (lt_top_iff_ne_top.mpr hF)
    exact ae_restrict_of_ae_restrict_of_subset hFU (hae U hU.measurableSet hUf.ne)

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [μ.Regular] in
private theorem test_support {v : X → ℂ} (hvm : Measurable v) (hvi : Integrable v μ) :
    ∃ F : ℕ → Set X, (∀ n, MeasurableSet (F n)) ∧ (∀ n, μ (F n) ≠ ∞) ∧
      (⋃ n, F n) = Function.support v := by
  obtain ⟨ε, _, hε, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ≥0) < 1)
  let F (n : ℕ) := {x : X | ε n ≤ ‖v x‖₊}
  have hF (n : ℕ) : MeasurableSet (F n) := measurableSet_le measurable_const hvm.nnnorm
  have hFf (n : ℕ) : μ (F n) ≠ ∞ :=
    ((memLp_one_iff_integrable.mpr hvi).meas_ge_lt_top one_ne_zero ENNReal.one_ne_top
      (hε n).1.ne').ne
  refine ⟨F, hF, hFf, ?_⟩
  show (⋃ n, F n) = Function.support v
  change (⋃ n, (fun x => ‖v x‖₊) ⁻¹' Ici (ε n)) = Function.support v
  rw [← preimage_iUnion, iUnion_Ici_eq_Ioi_of_lt_of_tendsto (fun n => (hε n).1) hlim]
  ext x
  simp [Function.mem_support, pos_iff_ne_zero]

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [μ.Regular] in
private theorem measurable_indicator {g : X → ℂ} {s : Set X} (hs : MeasurableSet s)
    (hpart : ∀ B : Set ℂ, MeasurableSet B → MeasurableSet (s ∩ g ⁻¹' B)) :
    Measurable (s.indicator g) := by
  classical
  intro B hB
  have hpre : s.indicator g ⁻¹' B =
      (s ∩ g ⁻¹' B) ∪ (if (0 : ℂ) ∈ B then sᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ s <;> by_cases h0 : (0 : ℂ) ∈ B <;>
      simp [hx, h0, indicator_of_mem, indicator_of_notMem]
  rw [hpre]
  exact (hpart B hB).union (by split <;> first | exact hs.compl | exact MeasurableSet.empty)

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [μ.Regular] in
private theorem local_product {g v : X → ℂ} {C : ℝ} (hg : LocallyMeasurable μ m g)
    (hC : LocallyBoundedBy μ g C) (hvm : Measurable v) (hvi : Integrable v μ) :
    Measurable (fun x => g x * v x) ∧ Integrable (fun x => g x * v x) μ ∧
      ‖∫ x, g x * v x ∂μ‖ ≤ C * ‖hvi.toL1 v‖ := by
  obtain ⟨F, hF, hFf, hsupport⟩ := test_support hvm hvi
  have hs : MeasurableSet (Function.support v) := hsupport ▸ MeasurableSet.iUnion hF
  have hgm : Measurable ((Function.support v).indicator g) := by
    apply measurable_indicator hs
    intro B hB
    rw [← hsupport, inter_comm, inter_iUnion]
    exact MeasurableSet.iUnion fun n => by
      rw [inter_comm]
      exact hg (F n) (hF n) (hFf n) B hB
  have hmul : Measurable (fun x => g x * v x) := by
    convert hgm.mul hvm using 1
    ext x
    by_cases hx : x ∈ Function.support v
    · simp [indicator_of_mem hx]
    · simp [show v x = 0 from not_not.mp hx]
  have hdom : ∀ᵐ x ∂μ, ‖g x * v x‖ ≤ C * ‖v x‖ := by
    apply ae_of_ae_restrict_of_ae_restrict_compl (Function.support v)
    · rw [← hsupport, ae_restrict_iUnion_iff]
      intro n
      filter_upwards [hC (F n) (hFf n)] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    · apply ae_restrict_of_forall_mem hs.compl
      intro x hx
      simp [show v x = 0 from not_not.mp hx]
  have hi := hvi.norm.const_mul C
  refine ⟨hmul, hi.mono' hmul.aestronglyMeasurable hdom, ?_⟩
  calc
    ‖∫ x, g x * v x ∂μ‖ ≤ ∫ x, C * ‖v x‖ ∂μ := norm_integral_le_of_norm_le hi hdom
    _ = C * ‖hvi.toL1 v‖ := by rw [integral_const_mul, L1.norm_of_fun_eq_integral_norm]

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [μ.Regular] in
private theorem local_mul_ae {f g v : X → ℂ} (heq : LocallyAEq μ f g)
    (hvm : Measurable v) (hvi : Integrable v μ) :
    (fun x => f x * v x) =ᵐ[μ] fun x => g x * v x := by
  obtain ⟨F, hF, hFf, hsupport⟩ := test_support hvm hvi
  have hs : MeasurableSet (Function.support v) := hsupport ▸ MeasurableSet.iUnion hF
  apply ae_of_ae_restrict_of_ae_restrict_compl (Function.support v)
  · rw [← hsupport, ae_restrict_iUnion_iff]
    intro n
    filter_upwards [heq (F n) (hFf n)] with x hx
    rw [hx]
  · apply ae_restrict_of_forall_mem hs.compl
    intro x hx
    simp [show v x = 0 from not_not.mp hx]

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [μ.Regular] in
private theorem pairing {f g v : X → ℂ} {C : ℝ} (hg : LocallyMeasurable μ m g)
    (heq : LocallyAEq μ f g) (hC : LocallyBoundedBy μ g C)
    (hvm : Measurable v) (hvi : Integrable v μ) :
    (∫ x, f x * v x ∂(extension μ)) = ∫ x, g x * v x ∂μ := by
  have hp := local_mul_ae heq hvm hvi
  have hle := le_toOuterMeasure_caratheodory μ
  have htrim : (extension μ).trim hle = μ := by
    ext s hs
    rw [trim_measurableSet_eq hle hs]
    exact @toMeasure_apply X μ.toOuterMeasure.caratheodory _ le_rfl s (hle s hs)
  have hpa : (fun x => f x * v x) =ᵐ[extension μ] fun x => g x * v x :=
    ae_eq_of_ae_eq_trim (hm := hle) (htrim.symm ▸ hp)
  have hgm := (local_product hg hC hvm hvi).1.stronglyMeasurable
  rw [integral_congr_ae hpa, integral_trim hle hgm, htrim]

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [μ.Regular] in
private theorem exists_functional {g : X → ℂ} (hg : ModifiedRep μ g) :
    ∃ ω, Represents μ g ω := by
  obtain ⟨hgm, C, _, hC⟩ := hg
  have htest (v : X →₁[μ] ℂ) :=
    local_product hgm hC (Lp.stronglyMeasurable v).measurable (L1.integrable_coeFn v)
  let L : (X →₁[μ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∫ x, g x * v x ∂μ
      map_add' := by
        intro v w
        calc
          (∫ x, g x * (v + w) x ∂μ) =
              ∫ x, (g x * v x + g x * w x) ∂μ := by
                apply integral_congr_ae
                filter_upwards [Lp.coeFn_add v w] with x hx
                simpa only [Pi.add_apply, mul_add] using congrArg (g x * ·) hx
          _ = _ := integral_add (htest v).2.1 (htest w).2.1
      map_smul' := by
        intro a v
        calc
          (∫ x, g x * (a • v) x ∂μ) = ∫ x, a * (g x * v x) ∂μ := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_smul a v] with x hx
            change (a • v) x = a * v x at hx
            rw [hx, mul_left_comm]
          _ = _ := integral_const_mul a _ }
  refine ⟨L.mkContinuous C (fun v => ?_), fun v _ hv => ?_⟩
  · change ‖∫ x, g x * v x ∂μ‖ ≤ C * ‖v‖
    simpa only [Integrable.toL1_coeFn] using (htest v).2.2
  · change (∫ x, g x * (hv.toL1 v) x ∂μ) = _
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toL1] with x hx
    rw [hx]

-- Testing on the conjugate restricted to a finite superlevel set detects
-- every local violation of the proposed operator bound.
private theorem bound_from_tests {g : X → ℂ} {C : ℝ} (hg : ModifiedRep μ g)
    (hC : 0 ≤ C) (htest : ∀ v : X → ℂ, Measurable v → ∀ hv : Integrable v μ,
      ‖∫ x, g x * v x ∂μ‖ ≤ C * ‖hv.toL1 v‖) : LocallyBoundedBy μ g C := by
  classical
  obtain ⟨hgm, D, _, hD⟩ := hg
  intro F hF
  obtain ⟨U, hFU, hU, hUf⟩ :=
    F.exists_isOpen_lt_of_lt (μ := μ) ∞ (lt_top_iff_ne_top.mpr hF)
  apply ae_restrict_of_ae_restrict_of_subset hFU
  have hUm := hU.measurableSet
  let A : Set X := {x | x ∈ U ∧ C < ‖g x‖}
  have hAU : A ⊆ U := fun _ hx => hx.1
  have hgU := measurable_indicator hUm (hgm U hUm hUf.ne)
  have hAm : MeasurableSet A := by
    change MeasurableSet (U ∩ g ⁻¹' {z : ℂ | C < ‖z‖})
    exact hgm U hUm hUf.ne _ (measurableSet_lt measurable_const continuous_norm.measurable)
  let v : X → ℂ := A.indicator (fun x => conj (U.indicator g x))
  have hvm : Measurable v := (Complex.continuous_conj.measurable.comp hgU).indicator hAm
  have hvA {x : X} (hx : x ∈ A) : v x = conj (g x) := by
    simp [v, indicator_of_mem hx, indicator_of_mem (hAU hx)]
  have hvAc {x : X} (hx : x ∉ A) : v x = 0 := indicator_of_notMem hx _
  have hvi : Integrable v μ := by
    apply (integrable_indicator_iff hAm).mpr
    have hi : IntegrableOn (fun _ : X => D) A μ :=
      integrableOn_const (ne_top_of_le_ne_top hUf.ne (measure_mono hAU))
    apply hi.mono' (Complex.continuous_conj.measurable.comp hgU).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hAm,
      ae_restrict_of_ae_restrict_of_subset hAU (hD U hUf.ne)] with x hx hb
    simpa [indicator_of_mem (hAU hx)] using hb
  have hprod := (local_product hgm hD hvm hvi).2.1
  let q : X → ℝ := fun x => (g x * v x).re
  let d : X → ℝ := fun x => q x - C * ‖v x‖
  have hqi : Integrable q μ := Complex.reCLM.integrable_comp hprod
  have hdi : Integrable d μ := hqi.sub (hvi.norm.const_mul C)
  have hdpos {x : X} (hx : x ∈ A) : 0 < d x := by
    have hxlt : C < ‖g x‖ := hx.2
    have hxpos := hC.trans_lt hxlt
    change 0 < (g x * v x).re - C * ‖v x‖
    rw [hvA hx, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simpa [pow_two, sub_mul] using mul_pos (sub_pos.mpr hxlt) hxpos
  have hdz {x : X} (hx : x ∉ A) : d x = 0 := by simp [d, q, hvAc hx]
  have hdnonneg : 0 ≤ d := fun x => by
    by_cases hx : x ∈ A
    · exact (hdpos hx).le
    · rw [Pi.zero_apply, hdz hx]
  have hsupp : Function.support d = A := by
    ext x
    exact ⟨fun hx => by by_contra hxA; exact hx (hdz hxA), fun hx => (hdpos hx).ne'⟩
  have hdi0 : (∫ x, d x ∂μ) ≤ 0 := by
    have hineq := htest v hvm hvi
    rw [L1.norm_of_fun_eq_integral_norm] at hineq
    have hre : (∫ x, q x ∂μ) = (∫ x, g x * v x ∂μ).re :=
      Complex.reCLM.integral_comp_comm hprod
    have hle := (Complex.re_le_norm (∫ x, g x * v x ∂μ)).trans hineq
    change (∫ x, q x - C * ‖v x‖ ∂μ) ≤ 0
    rw [integral_sub hqi (hvi.norm.const_mul C), integral_const_mul, hre]
    exact sub_nonpos.mpr hle
  have hAz : μ A = 0 := by
    by_contra hn
    have hd := (integral_pos_iff_support_of_nonneg hdnonneg hdi).mpr
      (hsupp.symm ▸ pos_iff_ne_zero.mpr hn)
    exact hd.not_ge hdi0
  rw [ae_restrict_iff' hUm]
  have hnot : ∀ᵐ x ∂μ, x ∉ A := by
    rw [ae_iff]
    simpa using hAz
  filter_upwards [hnot] with x hx hxU
  exact le_of_not_gt fun hxlt => hx ⟨hxU, hxlt⟩

private theorem norm_least {g : X → ℂ} {ω : DualL1 μ}
    (hg : ModifiedRep μ g) (hω : Represents μ g ω) :
    IsLeast {C : ℝ | 0 ≤ C ∧ LocallyBoundedBy μ g C} ‖ω‖ := by
  refine ⟨⟨norm_nonneg _, bound_from_tests hg (norm_nonneg _) ?_⟩, ?_⟩
  · intro v hvm hv
    rw [← hω v hvm hv]
    exact ω.le_opNorm _
  · rintro C ⟨hC0, hC⟩
    apply ω.opNorm_le_bound hC0
    intro v
    have hvm := (Lp.stronglyMeasurable v).measurable
    have hv := L1.integrable_coeFn v
    simpa only [← hω _ hvm hv, Integrable.toL1_coeFn] using
      (local_product hg.1 hC hvm hv).2.2

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [μ.Regular] in
private theorem linear_rep {g h : X → ℂ} {ω τ : DualL1 μ} (a : ℂ)
    (hg : ModifiedRep μ g) (hh : ModifiedRep μ h)
    (hω : Represents μ g ω) (hτ : Represents μ h τ) :
    ModifiedRep μ (fun x => a * g x + h x) ∧
      Represents μ (fun x => a * g x + h x) (a • ω + τ) := by
  obtain ⟨hgm, C, hC0, hC⟩ := hg
  obtain ⟨hhm, D, hD0, hD⟩ := hh
  refine ⟨⟨?_, ‖a‖ * C + D, add_nonneg (mul_nonneg (norm_nonneg _) hC0) hD0, ?_⟩, ?_⟩
  · intro F hF hFf B hB
    have hgm' := measurable_indicator hF (hgm F hF hFf)
    have hhm' := measurable_indicator hF (hhm F hF hFf)
    have heq : F ∩ (fun x => a * g x + h x) ⁻¹' B =
        F ∩ (fun x => a * F.indicator g x + F.indicator h x) ⁻¹' B := by
      ext x
      by_cases hx : x ∈ F <;> simp [hx, indicator_of_mem]
    rw [heq]
    exact hF.inter (((measurable_const.mul hgm').add hhm') hB)
  · intro F hF
    filter_upwards [hC F hF, hD F hF] with x hx hy
    calc
      ‖a * g x + h x‖ ≤ ‖a‖ * ‖g x‖ + ‖h x‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) hy
  · intro v hvm hv
    have hi := (local_product hgm hC hvm hv).2.1
    have hj := (local_product hhm hD hvm hv).2.1
    change a * ω (hv.toL1 v) + τ (hv.toL1 v) = _
    simp only [hω v hvm hv, hτ v hvm hv, add_mul, mul_assoc]
    rw [integral_add (hi.const_mul a) hj, integral_const_mul]

private theorem same_functional {g h : X → ℂ} {ω τ : DualL1 μ}
    (hg : ModifiedRep μ g) (hh : ModifiedRep μ h)
    (hω : Represents μ g ω) (hτ : Represents μ h τ) :
    ω = τ ↔ LocallyAEq μ g h := by
  constructor
  · intro he
    have hzero : (-1 : ℂ) • τ + ω = 0 := by
      ext v
      change (-1 : ℂ) * τ v + ω v = 0
      rw [he, neg_mul, one_mul, neg_add_cancel]
    obtain ⟨hrep, hfun⟩ := linear_rep (-1) hh hg hτ hω
    rw [hzero] at hfun
    have hz := (norm_least hrep hfun).1.2
    intro F hF
    filter_upwards [hz F hF] with x hx
    have hx0 := norm_le_zero_iff.mp (by simpa only [norm_zero] using hx :
      ‖(-1 : ℂ) * h x + g x‖ ≤ 0)
    exact sub_eq_zero.mp (by simpa only [neg_mul, one_mul, add_comm (-h x), sub_eq_add_neg] using hx0)
  · intro he
    ext v
    have hvm := (Lp.stronglyMeasurable v).measurable
    have hv := L1.integrable_coeFn v
    simpa only [← hω _ hvm hv, ← hτ _ hvm hv, Integrable.toL1_coeFn] using
      integral_congr_ae (local_mul_ae he hvm hv)

end OMA.S_mo_444545

open MeasureTheory Set Filter
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_444545.main := by
  intro X _ _ _ m _ μ _ e he hExt
  open OMA.S_mo_444545 in
  refine ⟨fun _ => exists_functional, ?_, fun _ _ => norm_least, fun _ _ _ _ => same_functional,
    fun _ _ _ _ a => linear_rep a⟩
  intro ω
  let ω' : @DualL1 X μ.toOuterMeasure.caratheodory (extension μ) :=
    ω.comp e.symm.toLinearIsometry.toContinuousLinearMap
  obtain ⟨f, hf, ⟨C, hC0, hC⟩, hfω⟩ := hExt ω'
  obtain ⟨g, hg, heq⟩ := local_representative f hf
  have hCg : LocallyBoundedBy μ g C := by
    intro F hF
    filter_upwards [hC F hF, heq F hF] with x hx hfg
    simpa only [← hfg] using hx
  refine ⟨g, ⟨hg, C, hC0, hCg⟩, fun v hvm hvi => ?_⟩
  obtain ⟨hvi', hI⟩ := he v hvm hvi
  have hvm' : Measurable[μ.toOuterMeasure.caratheodory] v :=
    hvm.mono (le_toOuterMeasure_caratheodory μ) le_rfl
  calc
    ω (hvi.toL1 v) = ω' (hvi'.toL1 v) := by
      rw [← hI]
      change ω (hvi.toL1 v) = ω (e.symm (e (hvi.toL1 v)))
      rw [e.symm_apply_apply]
    _ = ∫ x, f x * v x ∂(extension μ) := hfω v hvm' hvi'
    _ = ∫ x, g x * v x ∂μ := pairing hg heq hCg hvm hvi
