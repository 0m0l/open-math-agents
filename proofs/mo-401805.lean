import OMAStatements.S_mo_401805
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401805.main) := by
  rintro ⟨U, hU, h0, s, hprop, hs0⟩
  let e : OMA.S_mo_401805.Dom U → ℝ := fun q => ((q.val : ℚ) : ℝ)
  have he : Topology.IsInducing e :=
    Rat.isEmbedding_coe_real.isInducing.comp Topology.IsInducing.subtypeVal
  have hfib : IsOpen {x | s x = 1} := s.isLocallyConstant.isOpen_fiber 1
  obtain ⟨t, ht, hts⟩ := he.isOpen_iff.1 hfib
  have h0t : (0 : ℝ) ∈ t := by
    have : (⟨0, by simpa using h0⟩ : OMA.S_mo_401805.Dom U) ∈ e ⁻¹' t := by
      rw [hts]; exact hs0
    simpa [e] using this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (ht.inter hU) 0 ⟨h0t, h0⟩
  obtain ⟨r, hr_irr, hr0, hrε⟩ := exists_irrational_btwn hε
  have hrb : r ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrε
  have hrU : r ∈ U := (hball hrb).2
  have hclosed : IsClosed (Set.range (OMA.S_mo_401805.suppMap s)) :=
    hprop.isClosedMap.isClosed_range
  obtain ⟨T, hT, hTS⟩ := isClosed_induced_iff.1 hclosed
  have key : ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < ε → (q : ℝ) ∈ T := by
    intro q hq0 hqε
    have hqb : (q:ℝ) ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq0]; exact hqε
    have hqU : (q:ℝ) ∈ U := (hball hqb).2
    have hqt : (q:ℝ) ∈ t := (hball hqb).1
    let qq : OMA.S_mo_401805.Dom U := ⟨q, hqU⟩
    have hsq : s qq = 1 := by
      have : qq ∈ e ⁻¹' t := hqt
      rw [hts] at this; exact this
    have hmem : (⟨(q:ℝ), hqU⟩ : U) ∈ Set.range (OMA.S_mo_401805.suppMap s) :=
      ⟨⟨qq, by rw [hsq]; norm_num⟩, rfl⟩
    rw [← hTS] at hmem
    exact hmem
  have hrT : r ∈ T := by
    rw [← hT.closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < min (r + η) ε from lt_min (by linarith) hrε)
    refine ⟨q, key q (by linarith) (lt_of_lt_of_le hq2 (min_le_right _ _)), ?_⟩
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [min_le_left (r + η) ε]
  have hmem : (⟨r, hrU⟩ : U) ∈ Set.range (OMA.S_mo_401805.suppMap s) := by
    rw [← hTS]; exact hrT
  obtain ⟨x, hx⟩ := hmem
  exact hr_irr ⟨x.val.val, congrArg Subtype.val hx⟩
