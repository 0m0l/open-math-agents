import OMAStatements.S_mo_196711

-- Credit: @skycreeper233
namespace OMA.R_mo_196711_R1

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_196711
open scoped NNReal ENNReal Topology

/-- The upper half of the sharp Brownian modulus, simultaneously at every base point. -/
def H1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), ratio B ω t h ≤ 1 + ε

/-- At the deterministic origin a downward excursion of half the fast scale has
arbitrarily small probability on a sufficiently short initial time interval. -/
def H2 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ η : ℝ≥0, 0 < η →
    ∃ r ∈ Ioo (0 : ℝ≥0) 1,
      P {ω | ∃ h ∈ Ioo 0 r, ratio B ω 0 h < -(1 / 2 : ℝ)} ≤ (η : ℝ≥0∞)

/-- A finite-dimensional selection estimate. For any finite list of downward tests,
the cost of also imposing the upward tests is bounded by a single search error.
Both probabilities involve only finitely many deterministic evaluations of the process. -/
def H3 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ), IsPreBrownianReal B P → ∀ η : ℝ≥0, 0 < η →
    ∃ d : ℕ → ℝ≥0, Tendsto d atTop (𝓝[>] 0) ∧
      ∀ (n : ℕ) (F : Finset ℝ≥0), ∃ G : Finset ℝ≥0,
        P {ω | ¬ ∃ t ∈ G, t ≤ 1 ∧
          (∀ i ≤ n, 1 - 1 / ((i : ℝ) + 1) ≤ ratio B ω t (d i)) ∧
          ∀ h ∈ F, -(1 / 2 : ℝ) ≤ ratio B ω t h} ≤
          (η : ℝ≥0∞) + P {ω | ∃ h ∈ F, ratio B ω 0 h < -(1 / 2 : ℝ)}

lemma continuous_ratio_base {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t => B t ω)) (h : ℝ≥0) :
    Continuous (fun t => ratio B ω t h) :=
  ((hc.comp (continuous_id.add continuous_const)).sub hc).div_const _

lemma continuous_ratio_step {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : Continuous (fun t => B t ω)) (t : ℝ≥0) {r : ℝ≥0} (hr : r < 1) :
    Continuous (fun h : Ioo (0 : ℝ≥0) r => ratio B ω t h) := by
  have hpos (h : Ioo (0 : ℝ≥0) r) : (0 : ℝ) < (h.val : ℝ) := by exact_mod_cast h.property.1
  have hlt (h : Ioo (0 : ℝ≥0) r) : (h.val : ℝ) < 1 := by
    exact_mod_cast h.property.2.trans hr
  have hlog (h : Ioo (0 : ℝ≥0) r) : 0 < Real.log (1 / (h.val : ℝ)) :=
    Real.log_pos ((one_lt_div (hpos h)).2 (hlt h))
  have idc : Continuous (fun h : Ioo (0 : ℝ≥0) r => (h.val : ℝ)) :=
    NNReal.continuous_coe.comp continuous_subtype_val
  have recip : Continuous (fun h : Ioo (0 : ℝ≥0) r => 1 / (h.val : ℝ)) :=
    continuous_const.div idc (fun h => (hpos h).ne')
  unfold ratio
  apply ((hc.comp (continuous_const.add continuous_subtype_val)).sub continuous_const).div
  · exact ((continuous_const.mul idc).mul
      (recip.log (fun h => (div_pos one_pos (hpos h)).ne'))).sqrt
  · intro h
    exact (Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) (hpos h)) (hlog h))).ne'

lemma frequent_up_of_sequence {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
    {d : ℕ → ℝ≥0} (hd : Tendsto d atTop (𝓝[>] 0))
    (hu : ∀ i : ℕ, 1 - 1 / ((i : ℝ) + 1) ≤ ratio B ω t (d i)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ h in 𝓝[>] (0 : ℝ≥0), 1 - ε ≤ ratio B ω t h := by
  intro ε hε
  have he : ∀ᶠ i : ℕ in atTop, 1 / ((i : ℝ) + 1) < ε :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
  exact hd.frequently (he.mono fun i hi => (sub_le_sub_left hi.le 1).trans (hu i)).frequently

lemma exclude_down_of_dense_tests {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {ω : Ω} {t r : ℝ≥0}
    (hc : Continuous (fun s => B s ω)) (hr : r ∈ Ioo (0 : ℝ≥0) 1)
    {q : ℕ → Ioo (0 : ℝ≥0) r} (hq : DenseRange q)
    (hd : ∀ i, -(1 / 2 : ℝ) ≤ ratio B ω t (q i)) : ¬ FastDown B ω t := by
  have hall (h : Ioo (0 : ℝ≥0) r) : -(1 / 2 : ℝ) ≤ ratio B ω t h :=
    hq.induction_on h (isClosed_le continuous_const (continuous_ratio_step hc t hr.2)) hd
  have low : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), -(1 / 2 : ℝ) ≤ ratio B ω t h :=
    mem_of_superset (Ioo_mem_nhdsGT hr.1) (fun h hh => hall ⟨h, hh⟩)
  intro hdown
  obtain ⟨h, hbad, hgood⟩ := ((hdown.2 (1 / 4) (by norm_num)).and_eventually low).exists
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_196711.main := by
  classical
  intro upper origin grid Ω _ P _ B hB
  let regular : Set Ω := {ω | Continuous (fun t => B t ω) ∧
    ∀ t : ℝ≥0, t ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), ratio B ω t h ≤ 1 + ε}
  have hreg : P regularᶜ = 0 := ae_iff.mp (hB.cont.and (upper P B hB))
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [show (⊥ : ℝ≥0∞) = 0 from rfl, zero_add]
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  obtain ⟨r, hr, horigin⟩ := origin P B hB η hη
  obtain ⟨d, hd, hgrid⟩ := grid P B hB.toIsPreBrownianReal η hη
  obtain ⟨v, hv⟩ := exists_between hr.1
  let : Nonempty (Ioo (0 : ℝ≥0) r) := ⟨⟨v, hv⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (Ioo (0 : ℝ≥0) r)
  let sites (ω : Ω) (n : ℕ) : Set ℝ≥0 := {t | t ≤ 1 ∧ ∀ i ≤ n,
    1 - 1 / ((i : ℝ) + 1) ≤ ratio B ω t (d i) ∧ -(1 / 2 : ℝ) ≤ ratio B ω t (q i)}
  have nest (ω : Ω) {n m : ℕ} (hnm : n ≤ m) : sites ω m ⊆ sites ω n :=
    fun _ ht => ⟨ht.1, fun i hi => ht.2 i (hi.trans hnm)⟩
  let fail (n : ℕ) : Set Ω := {ω | ¬ (sites ω n).Nonempty}
  have increasing : Monotone fail := fun _ _ hnm ω hn hm => hn (hm.mono (nest ω hnm))
  have each (n : ℕ) : P (fail n) ≤ (η : ℝ≥0∞) + η := by
    let F := (Finset.range (n + 1)).image (fun i => (q i : ℝ≥0))
    obtain ⟨G, bound⟩ := hgrid n F
    refine (measure_mono ?_).trans (bound.trans (add_le_add le_rfl ?_))
    · intro ω hf hex
      obtain ⟨t, _, ht, hup, hlo⟩ := hex
      apply hf
      refine ⟨t, ht, fun i hi => ⟨hup i hi, hlo _ ?_⟩⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
    · refine (measure_mono ?_).trans horigin
      rintro ω ⟨h, hh, hb⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
      exact ⟨_, (q i).property, hb⟩
  have probFail : P (⋃ n, fail n) ≤ (η : ℝ≥0∞) + η := by
    rw [increasing.measure_iUnion]
    exact iSup_le each
  have cover : {ω | ¬ ∃ t : ℝ≥0, t ≤ 1 ∧ FastUp B ω t ∧ ¬ FastDown B ω t} ⊆
      regularᶜ ∪ ⋃ n, fail n := by
    intro ω hbad
    by_contra hout
    have hregular : ω ∈ regular := by
      by_contra h
      exact hout (Or.inl h)
    have nonempty (n : ℕ) : (sites ω n).Nonempty := by
      by_contra h
      exact hout (Or.inr (mem_iUnion.mpr ⟨n, h⟩))
    have closed (n : ℕ) : IsClosed (sites ω n) := by
      have hset : sites ω n = Iic 1 ∩ ⋂ i : ℕ, ⋂ _ : i ≤ n,
          {t | 1 - 1 / ((i : ℝ) + 1) ≤ ratio B ω t (d i) ∧
            -(1 / 2 : ℝ) ≤ ratio B ω t (q i)} := by
        ext t
        simp [sites]
      rw [hset]
      apply isClosed_Iic.inter
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        (isClosed_le continuous_const (continuous_ratio_base hregular.1 (d i))).inter
          (isClosed_le continuous_const (continuous_ratio_base hregular.1 (q i)))
    have compact : IsCompact (sites ω 0) :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).of_isClosed_subset (closed 0)
        (fun _ ht => ⟨bot_le, ht.1⟩)
    obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (sites ω) (fun _ => nest ω (Nat.le_succ _)) nonempty compact closed
    have hall := mem_iInter.mp ht
    have ht1 := (hall 0).1
    exact hbad ⟨t, ht1, ⟨hregular.2 t ht1, frequent_up_of_sequence hd
      (fun i => ((hall i).2 i le_rfl).1)⟩,
      exclude_down_of_dense_tests hregular.1 hr hq (fun i => ((hall i).2 i le_rfl).2)⟩
  calc
    _ ≤ P (regularᶜ ∪ ⋃ n, fail n) := measure_mono cover
    _ ≤ P regularᶜ + P (⋃ n, fail n) := measure_union_le _ _
    _ = P (⋃ n, fail n) := by rw [hreg, zero_add]
    _ ≤ (η : ℝ≥0∞) + η := probFail
    _ = ε := by rw [← ENNReal.coe_add, add_halves]

end OMA.R_mo_196711_R1
