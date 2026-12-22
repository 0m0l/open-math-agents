import OMAStatements.S_mo_442858
import Mathlib

namespace OMA.P_mo_442858

open MeasureTheory Set Topology Pointwise

/-- rational difference relation on the reals -/
def ratSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = (q : ℝ)
  iseqv :=
    ⟨fun x => ⟨0, by simp⟩,
     fun {x y} ⟨q, hq⟩ => ⟨-q, by push_cast; linarith⟩,
     fun {x y z} ⟨q, hq⟩ ⟨p, hp⟩ => ⟨q + p, by push_cast; linarith⟩⟩

/-- chosen representative of the class of x -/
noncomputable def rep (x : ℝ) : ℝ := (Quotient.mk ratSetoid x).out

lemma rep_rel (x : ℝ) : ∃ q : ℚ, rep x - x = (q : ℝ) :=
  Quotient.exact (s := ratSetoid) (Quotient.out_eq (Quotient.mk ratSetoid x))

lemma rep_eq_of_rel {x y : ℝ} (h : ∃ q : ℚ, x - y = (q : ℝ)) : rep x = rep y := by
  unfold rep
  rw [Quotient.sound (s := ratSetoid) h]

lemma rep_rep (x : ℝ) : rep (rep x) = rep x := rep_eq_of_rel (rep_rel x)

/-- the Vitali set -/
def V : Set ℝ := range rep

lemma V_not_null : ¬ NullMeasurableSet V (volume : Measure ℝ) := by
  intro hV
  by_cases h0 : volume V = 0
  · have hcov : (univ : Set ℝ) ⊆ ⋃ q : ℚ, (fun v : ℝ => v + (q : ℝ)) ⁻¹' V := by
      intro x _
      obtain ⟨q, hq⟩ := rep_rel x
      refine mem_iUnion.2 ⟨q, ?_⟩
      refine ⟨x, ?_⟩
      show rep x = x + (q : ℝ)
      linarith
    have hnull : volume (⋃ q : ℚ, (fun v : ℝ => v + (q : ℝ)) ⁻¹' V) = 0 := by
      refine measure_iUnion_null fun q => ?_
      rw [measure_preimage_add_right]
      exact h0
    have h1 : volume (univ : Set ℝ) = 0 := measure_mono_null hcov hnull
    simp at h1
  · obtain ⟨t, htV, htm, hte⟩ := hV.exists_measurable_subset_ae_eq
    have htpos : 0 < volume t := by
      rw [measure_congr hte]
      exact pos_iff_ne_zero.2 h0
    have hnhds : t - t ∈ 𝓝 (0 : ℝ) :=
      MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos volume t htm htpos
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hmem : (1 / ((n : ℝ) + 1)) ∈ t - t := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact hn
    obtain ⟨a, ha, b, hb, hab⟩ := hmem
    obtain ⟨x, rfl⟩ := htV ha
    obtain ⟨y, rfl⟩ := htV hb
    have hrel : ∃ q : ℚ, rep x - rep y = (q : ℝ) :=
      ⟨1 / ((n : ℚ) + 1), by push_cast; exact hab⟩
    have heq := rep_eq_of_rel hrel
    rw [rep_rep, rep_rep] at heq
    have hab' : rep x - rep y = 1 / ((n : ℝ) + 1) := hab
    rw [heq, sub_self] at hab'
    linarith

/-- a dense Vitali-type set -/
def W : Set ℝ := V ∪ range ((↑) : ℚ → ℝ)

lemma W_dense : Dense W :=
  Rat.denseRange_cast.mono subset_union_right

lemma W_not_null : ¬ NullMeasurableSet W (volume : Measure ℝ) := by
  intro hW
  apply V_not_null
  have hc : (range ((↑) : ℚ → ℝ) \ V).Countable := (countable_range _).mono diff_subset
  have hV : V = W \ (range ((↑) : ℚ → ℝ) \ V) := by
    ext x
    simp only [W, mem_diff, mem_union]
    tauto
  rw [hV]
  exact hW.diff hc.measurableSet.nullMeasurableSet

/-- the trace of the Lebesgue outer measure on W -/
noncomputable def om : OuterMeasure W :=
  OuterMeasure.comap (Subtype.val : W → ℝ) (volume : Measure ℝ).toOuterMeasure

lemma om_apply (s : Set W) : om s = volume ((Subtype.val : W → ℝ) '' s) := rfl

lemma om_carath : (inferInstance : MeasurableSpace W) ≤ om.caratheodory := by
  intro s hs
  obtain ⟨A, hA, rfl⟩ := hs
  refine (OuterMeasure.isCaratheodory_iff_le' om).2 fun t => ?_
  rw [om_apply, om_apply, om_apply, image_inter_preimage, image_diff_preimage,
    measure_inter_add_diff _ hA]

/-- the trace measure -/
noncomputable def mu : Measure W := om.toMeasure om_carath

lemma mu_apply {s : Set W} (hs : MeasurableSet s) :
    mu s = volume ((Subtype.val : W → ℝ) '' s) := by
  unfold mu
  rw [toMeasure_apply _ _ hs, om_apply]

instance : SigmaFinite mu := by
  refine ⟨⟨⟨fun n => (Subtype.val : W → ℝ) ⁻¹' Icc (-(n : ℝ)) n, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · rw [mu_apply (measurable_subtype_coe measurableSet_Icc)]
    refine lt_of_le_of_lt (measure_mono (image_preimage_subset _ _)) ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  · ext x
    simp only [mem_iUnion, mem_preimage, mem_Icc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |(x : ℝ)|
    exact ⟨n, by linarith [neg_abs_le (x : ℝ)], by linarith [le_abs_self (x : ℝ)]⟩

lemma second_false :
    ¬ ∃ E : Set ℝ, MeasurableSet E ∧ (range (Subtype.val : W → ℝ))ᶜ ⊆ E ∧
      mu ((Subtype.val : W → ℝ) ⁻¹' E) = 0 := by
  rintro ⟨E, hE, hsub, hzero⟩
  apply W_not_null
  rw [mu_apply (measurable_subtype_coe hE), Subtype.image_preimage_coe] at hzero
  rw [Subtype.range_coe] at hsub
  have hW : W = Eᶜ ∪ (W ∩ E) := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_inter_iff]
    constructor
    · intro hx
      by_cases hxE : x ∈ E
      · exact Or.inr ⟨hx, hxE⟩
      · exact Or.inl hxE
    · rintro (hx | hx)
      · by_contra hxW
        exact hx (hsub hxW)
      · exact hx.1
  rw [hW]
  exact hE.compl.nullMeasurableSet.union (NullMeasurableSet.of_null hzero)

end OMA.P_mo_442858

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442858.main) := by
  intro h
  have hd : DenseRange (Subtype.val : OMA.P_mo_442858.W → ℝ) := by
    rw [DenseRange, Subtype.range_coe]
    exact OMA.P_mo_442858.W_dense
  rcases h OMA.P_mo_442858.W OMA.P_mo_442858.mu ℝ Subtype.val isometry_subtype_coe hd with h1 | h2
  · apply OMA.P_mo_442858.second_false
    have hpre : (Subtype.val : OMA.P_mo_442858.W → ℝ) ⁻¹'
        (Set.range (Subtype.val : OMA.P_mo_442858.W → ℝ))ᶜ = ∅ := by
      ext x
      simp
    obtain ⟨E, hE, hsub, hmu⟩ := h1 (Set.range (Subtype.val : OMA.P_mo_442858.W → ℝ))ᶜ
      (by rw [hpre]; exact MeasurableSet.empty)
    refine ⟨E, hE, hsub, ?_⟩
    rw [hmu, hpre, MeasureTheory.measure_empty]
  · exact OMA.P_mo_442858.second_false h2
