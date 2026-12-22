import OMAStatements.S_mo_251890

open Set
open scoped Manifold ContDiff Topology
open OMA.S_mo_251890

namespace OMA.P_mo_251890

def zeroTest : TestFunction ℝ ℝ :=
  ⟨fun _ => 0, contMDiff_const, HasCompactSupport.zero⟩

noncomputable def zeroField : SmoothField ℝ ℝ where
  field := fun _ => 0
  smooth := Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type)

lemma strongOpen_of_positive (ε : ℝ → ℝ) (hε : ∀ x, 0 < ε x) :
    IsOpen[strongTopology ℝ ℝ] {f | ∀ x, |f.val x| < ε x} := by
  apply TopologicalSpace.GenerateOpen.basic
  refine ⟨zeroTest, ε, fun _ => zeroField, hε, ?_, ?_⟩
  · intro x
    refine ⟨univ, Filter.univ_mem, ?_⟩
    simp [zeroField]
  · ext f
    constructor
    · intro hf x w _
      cases w with
      | nil => simpa [wordDerivative, zeroTest] using hf x
      | cons i w =>
        simp only [wordDerivative, mfderiv_eq_fderiv]
        change |(fderiv ℝ _ x) (0 : ℝ)| < ε x
        simpa only [map_zero, abs_zero] using hε x
    · intro hf x
      simpa [wordDerivative, zeroTest] using hf x [] List.nodup_nil

noncomputable def tolerance (x : ℝ) : ℝ :=
  if x = 0 then 1 else |x|

lemma tolerance_pos (x : ℝ) : 0 < tolerance x := by
  unfold tolerance
  split_ifs with hx
  · norm_num
  · exact abs_pos.mpr hx

def initialTime : UnitInterval := ⟨0, by norm_num⟩

noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def bumpPlot (t : UnitInterval) : TestFunction ℝ ℝ := by
  refine ⟨fun x => t.val * bump x, ?_, ?_⟩
  · exact (contDiff_const.mul bump.contDiff).contMDiff
  · exact bump.hasCompactSupport.mul_left

lemma isPlot_bumpPlot : IsPlot ℝ ℝ bumpPlot := by
  constructor
  · refine ⟨fun z => z.1 * bump z.2, ?_, fun _ _ => rfl⟩
    have h : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun z : ℝ × ℝ => z.1 * bump z.2) :=
      contMDiff_fst.mul (bump.contDiff.contMDiff.comp contMDiff_snd)
    exact h.contMDiffOn
  · refine ⟨tsupport (bump : ℝ → ℝ), bump.hasCompactSupport, ?_⟩
    intro t x hx
    have hz : bump x = 0 := image_eq_zero_of_notMem_tsupport hx
    change t.val * bump x = 0 * bump x
    simp [hz]

lemma bumpPlot_not_mem (t : UnitInterval) (ht : 0 < t.val) :
    bumpPlot t ∉ {f | ∀ x, |f.val x| < tolerance x} := by
  intro h
  have hx : 0 < t.val / 2 := by linarith
  have hb : bump (t.val / 2) = 1 := by
    apply bump.one_of_mem_closedBall
    change dist (t.val / 2) 0 ≤ (1 : ℝ)
    rw [Real.dist_eq, sub_zero, abs_of_pos hx]
    linarith [t.property.2]
  have hc := h (t.val / 2)
  change |t.val * bump (t.val / 2)| < tolerance (t.val / 2) at hc
  rw [hb, mul_one, abs_of_pos ht, tolerance, if_neg hx.ne', abs_of_pos hx] at hc
  linarith

lemma counterexample : ¬ plotTopology ℝ ℝ ≤ strongTopology ℝ ℝ := by
  intro h
  have hopen : IsOpen[plotTopology ℝ ℝ] {f | ∀ x, |f.val x| < tolerance x} :=
    TopologicalSpace.le_def.mp h _ (strongOpen_of_positive tolerance tolerance_pos)
  have hpre : IsOpen (bumpPlot ⁻¹' {f | ∀ x, |f.val x| < tolerance x}) := by
    let p : {p : UnitInterval → TestFunction ℝ ℝ // IsPlot ℝ ℝ p} :=
      ⟨bumpPlot, isPlot_bumpPlot⟩
    unfold plotTopology at hopen
    exact isOpen_coinduced.mp (isOpen_iSup_iff.mp hopen p)
  have hzero : initialTime ∈ bumpPlot ⁻¹' {f | ∀ x, |f.val x| < tolerance x} := by
    intro x
    change |(0 : ℝ) * bump x| < tolerance x
    simpa using tolerance_pos x
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre initialTime hzero
  let t : UnitInterval := ⟨min (δ / 2) (1 / 2), by
    constructor
    · exact le_min (by linarith) (by norm_num)
    · exact (min_le_right _ _).trans (by norm_num)⟩
  have ht : 0 < t.val := lt_min (by linarith) (by norm_num)
  have hdist : t ∈ Metric.ball initialTime δ := by
    change dist t.val 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact (min_le_left _ _).trans_lt (by linarith)
  exact bumpPlot_not_mem t ht (hball hdist)

end OMA.P_mo_251890

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251890.main) := by
  intro h
  exact OMA.P_mo_251890.counterexample (h ℝ ℝ)
