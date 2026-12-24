import OMAStatements.S_mo_229334
import Mathlib

namespace OMA_H_C
open Set Filter MeasureTheory
open scoped Topology ENNReal

lemma weight {Γ X : Type} [Group Γ] [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    [ProperlyDiscontinuousSMul Γ X] {K : Set X} (hk : IsCompact K)
    (hc : ∀ x : X, ∃ g : Γ, g • x ∈ K) :
    ∃ w : C(X, ℝ), HasCompactSupport w ∧ (∀ x, w x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x : X, (∑' g : Γ, ENNReal.ofReal (w (g • x))) = 1 := by
  classical
  obtain ⟨b, hb, _, hbc, hb01⟩ :=
    exists_continuous_one_zero_of_isCompact hk isClosed_empty (disjoint_empty K)
  let S (x : X) := ∑' g : Γ, b (g • x)
  have localSum (U : Set X) (hu : IsCompact U) :
      ∃ s : Finset Γ, ∀ x ∈ U, ∀ g ∉ s, b (g • x) = 0 := by
    have h := finite_disjoint_inter_image (Γ := Γ) hu hbc
    refine ⟨h.toFinset, fun x hx g hg => ?_⟩
    by_contra hn
    exact hg (h.mem_toFinset.mpr ⟨g • x, ⟨x, hx, rfl⟩, subset_tsupport _ hn⟩)
  have eqSum {s : Finset Γ} {x : X} (hs : ∀ g ∉ s, b (g • x) = 0) :
      S x = ∑ g ∈ s, b (g • x) := tsum_eq_sum hs
  have hS : Continuous S := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨U, hU, hx⟩ := exists_compact_mem_nhds x
    obtain ⟨s, hs⟩ := localSum U hU
    have hh : Continuous (fun y : X => ∑ g ∈ s, b (g • y)) :=
      continuous_finsetSum _ fun g _ => b.continuous.comp (continuous_const_smul g)
    exact hh.continuousAt.congr (eventuallyEq_iff_exists_mem.mpr
      ⟨U, hx, fun y hy => (eqSum (hs y hy)).symm⟩)
  have hS1 (x : X) : 1 ≤ S x := by
    obtain ⟨s, hs⟩ := localSum {x} isCompact_singleton
    obtain ⟨g, hg⟩ := hc x
    have he : b (g • x) = 1 := hb hg
    have hmem : g ∈ s := by
      by_contra hn
      simpa [he] using hs x (mem_singleton x) g hn
    rw [eqSum (hs x (mem_singleton x)), ← he]
    exact Finset.single_le_sum (fun i _ => (hb01 (i • x)).1) hmem
  have hinv (g : Γ) (x : X) : S (g • x) = S x := by
    simpa [S, mul_smul] using (Equiv.mulRight g).tsum_eq (fun k : Γ => b (k • x))
  let w : C(X, ℝ) := ⟨fun x => b x / S x,
    b.continuous.div hS (fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (hS1 x)))⟩
  have hw0 (x : X) : 0 ≤ w x := div_nonneg (hb01 x).1 (zero_le_one.trans (hS1 x))
  refine ⟨w, hbc.mono ?_, fun x => ⟨hw0 x, ?_⟩, fun x => ?_⟩
  · intro x hx
    exact fun hz => hx (show w x = 0 by simp [w, hz])
  · exact (div_le_one (zero_lt_one.trans_le (hS1 x))).2 ((hb01 x).2.trans (hS1 x))
  · obtain ⟨s, hs⟩ := localSum {x} isCompact_singleton
    rw [tsum_eq_sum (s := s) (fun g hg => by simp [w, hs x (mem_singleton x) g hg]),
      ← ENNReal.ofReal_sum_of_nonneg (fun g _ => hw0 (g • x))]
    change ENNReal.ofReal (∑ g ∈ s, b (g • x) / S (g • x)) = 1
    simp_rw [hinv, ← Finset.sum_div, ← eqSum (hs x (mem_singleton x)),
      div_self (zero_lt_one.trans_le (hS1 x)).ne', ENNReal.ofReal_one]

lemma boundedSupport {Y : Type} [MeasurableSpace Y] {m : Measure Y} {T : Set Y}
    (ht : MeasurableSet T) (hf : m T ≠ ∞) {f : Y → ℝ} (hm : Measurable f)
    (hb : ∀ y, f y ∈ Icc (0 : ℝ) 1) (hz : ∀ y ∉ T, f y = 0) :
    Integrable f m := by
  refine Integrable.mono (IntegrableOn.integrable_indicator (integrableOn_const (C := (1 : ℝ)) hf) ht)
    hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ T
  · simpa [hy, Real.norm_eq_abs, abs_of_nonneg (hb y).1] using (hb y).2
  · simp [hz y hy]
end OMA_H_C

open Set Filter MeasureTheory OMA.S_mo_229334.Bonahon OMA_H_C
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_229334.main := by
  classical
  intro Γ X G A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P L _ _ hL μ _ hμ
  obtain ⟨K, hK, hc⟩ := P.cocompact
  obtain ⟨w, hw, hw01, hsum⟩ := weight hK hc
  obtain ⟨B, hB, hinc, hcross⟩ := P.incidence (tsupport w) hw
  let F : G × G → ℝ := P.C.indicator (fun p => w (P.meet p))
  have hFc : ContinuousOn (fun p => w (P.meet p)) P.C :=
    w.continuous.comp_continuousOn P.cont
  have hFm : Measurable F := hFc.measurable_piecewise continuousOn_const P.opened.measurableSet
  have hF01 (p : G × G) : F p ∈ Icc (0 : ℝ) 1 := by
    by_cases h : p ∈ P.C <;> simp [F, h, hw01]
  have hFz (p : G × G) (hp : p ∉ B) : F p = 0 := by
    by_cases h : p ∈ P.C
    · rw [show F p = w (P.meet p) from indicator_of_mem h _]
      by_contra hn
      exact hp (hinc p h (subset_tsupport _ hn))
    · exact indicator_of_notMem h _
  have hcont (p : G × G) (hp : p.1 ≠ p.2) : ContinuousAt F p := by
    by_cases hc : p ∈ P.C
    · refine (hFc.continuousAt (P.opened.mem_nhds hc)).congr ?_
      filter_upwards [P.opened.mem_nhds hc] with q hq
      exact (show F q = w (P.meet q) from indicator_of_mem hq _).symm
    · have hn : p ∈ Bᶜ := fun h => hc (hcross p h hp)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hB.isClosed.isOpen_compl.mem_nhds hn] with q hq
      exact (hFz q hq).symm
  let J (y : G) := ∫ x, F (x,y) ∂L
  have hJ : Continuous J := by
    rw [continuous_iff_continuousAt]
    intro y
    let T := Prod.fst '' B
    have ht : IsCompact T := hB.image continuous_fst
    refine continuousAt_of_dominated (F := fun z x => F (x,z))
      (Eventually.of_forall fun z => (hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (bound := T.indicator (fun _ => (1 : ℝ))) (Eventually.of_forall fun z =>
        ae_of_all _ fun x => ?_) (IntegrableOn.integrable_indicator (integrableOn_const ht.measure_ne_top)
          ht.isClosed.measurableSet) ?_
    · by_cases hx : x ∈ T
      · simpa [hx, Real.norm_eq_abs, abs_of_nonneg (hF01 (x,z)).1] using (hF01 (x,z)).2
      · simp [hx, hFz (x,z) (fun h => hx ⟨(x,z), h, rfl⟩)]
    · have ha : ∀ᵐ x ∂L, x ∉ ({y} : Set G) := ae_iff.mpr (by simp)
      filter_upwards [ha] with x hx
      exact (hcont (x,y) (by simpa using hx)).comp (continuousAt_const.prodMk continuousAt_id)
  have hJs : HasCompactSupport J := by
    refine HasCompactSupport.intro' (hB.image continuous_snd) (hB.image continuous_snd).isClosed ?_
    intro y hy
    have he : (fun x => F (x,y)) = 0 := funext fun x => hFz (x,y) (fun h => hy ⟨(x,y), h, rfl⟩)
    simp [J, he]
  let j : CompactlySupportedContinuousMap G ℝ := ⟨⟨J, hJ⟩, hJs⟩
  have hr (a : A) : ∫ y, j y ∂μ a = (L.prod (μ a)).real P.D := by
    let m := L.prod (μ a)
    have hi : Integrable F m := boundedSupport hB.isClosed.measurableSet hB.measure_ne_top hFm hF01 hFz
    change (∫ y, ∫ x, F (x,y) ∂L ∂μ a) = _
    rw [← integral_prod_symm F hi]
    let f (p : G × G) := ENNReal.ofReal (F p)
    have hf : Measurable f := hFm.ennreal_ofReal
    let d : G × G → ℝ≥0∞ := P.D.indicator (fun _ => 1)
    let Q (g : Γ) (p : G × G) := P.D.indicator (fun q => f (g • q)) p
    have hp (g : Γ) : MeasurePreserving (fun p : G × G => g • p) m m :=
      (hL g).prod (hμ a g)
    have hQ (g : Γ) : Measurable (Q g) :=
      (hf.comp (hp g).measurable).indicator P.measurable
    have eq1 (p : G × G) : (∑' g : Γ, Q g p) = d p := by
      by_cases hd : p ∈ P.D
      · have h := P.sub hd
        simpa [Q, d, f, F, hd, fun g => (P.stable g p).2 h, fun g => P.equiv g p h] using hsum (P.meet p)
      · simp [Q, d, hd]
    have eq2 (p : G × G) : (∑' g : Γ, Q g (g⁻¹ • p)) = f p := by
      by_cases hc : p ∈ P.C
      · obtain ⟨g, hg, hu⟩ := P.tile p hc
        rw [tsum_eq_single g⁻¹]
        · simp [Q, hg, smul_smul]
        · intro k hk
          have hh : k⁻¹ • p ∉ P.D := fun hh => hk (by simpa using congrArg Inv.inv (hu k⁻¹ hh))
          simp [Q, hh]
      · have hh (g : Γ) : g⁻¹ • p ∉ P.D := fun h => hc ((P.stable _ _).1 (P.sub h))
        simp [Q, hh, f, F, hc]
    have he : (∫⁻ p, f p ∂m) = m P.D := calc
      _ = ∫⁻ p, ∑' g : Γ, Q g (g⁻¹ • p) ∂m := by simp_rw [eq2]
      _ = ∑' g : Γ, ∫⁻ p, Q g (g⁻¹ • p) ∂m :=
        lintegral_tsum fun g => ((hQ g).comp (hp g⁻¹).measurable).aemeasurable
      _ = ∑' g : Γ, ∫⁻ p, Q g p ∂m := by simp_rw [fun g => (hp g⁻¹).lintegral_comp (hQ g)]
      _ = ∫⁻ p, ∑' g : Γ, Q g p ∂m := (lintegral_tsum fun g => (hQ g).aemeasurable).symm
      _ = m P.D := by simp_rw [eq1]; simp [d, lintegral_indicator_const P.measurable]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p => (hF01 p).1)] at he
    exact (ENNReal.toReal_ofReal (integral_nonneg fun p => (hF01 p).1)).symm.trans (congrArg ENNReal.toReal he)
  simp_rw [← hr]
  letI : UniformSpace A := weakStar μ
  have hu : UniformContinuous (fun a (t : CompactlySupportedContinuousMap G ℝ) =>
    ∫ y, t y ∂μ a) := uniformContinuous_comap
  exact (uniformContinuous_pi.mp hu) j
