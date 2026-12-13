import OMAStatements.S_mo_491880

/-!
Credit: @bigdegenenergy

For open convex vertical sections, only the constant Dirac kernels at rational points
are needed. Write `E q` for the horizontal section at `q`. The corresponding Dirac
mass detects `E q`, so it is Borel. An open section contains rational points on both
sides of each of its points, and convexity fills the interval between any two such
rational points. Thus the set is a countable union of rectangles
`(E p ∩ E q) × (p, q)`. The remainder is split into convex sections with some nonopen
section, and the case with a nonconvex section.
-/

namespace OMA.R_mo_491880_R2

open Set MeasureTheory ProbabilityTheory

/-- Open convex sections: constant rational Dirac tests suffice. -/
def H1 : Prop :=
  ∀ A : Set (ℝ × ℝ),
    (∀ x : ℝ, IsOpen {y : ℝ | (x, y) ∈ A}) →
    (∀ x : ℝ, Convex ℝ {y : ℝ | (x, y) ∈ A}) →
    (∀ q : ℚ, Measurable fun x : ℝ => Measure.dirac (q : ℝ) {y : ℝ | (x, y) ∈ A}) →
    MeasurableSet A

/-- The convex remainder includes sections with endpoints and singleton sections. -/
def H2 : Prop :=
  ∀ A : Set (ℝ × ℝ),
    (∀ x : ℝ, MeasurableSet {y : ℝ | (x, y) ∈ A}) →
    (∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ → Measurable fun x : ℝ => κ x {y : ℝ | (x, y) ∈ A}) →
    (∀ x : ℝ, Convex ℝ {y : ℝ | (x, y) ∈ A}) →
    (∃ x : ℝ, ¬ IsOpen {y : ℝ | (x, y) ∈ A}) →
    MeasurableSet A

/-- The nonconvex remainder allows gaps in the vertical sections. -/
def H3 : Prop :=
  ∀ A : Set (ℝ × ℝ),
    (∀ x : ℝ, MeasurableSet {y : ℝ | (x, y) ∈ A}) →
    (∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ → Measurable fun x : ℝ => κ x {y : ℝ | (x, y) ∈ A}) →
    (∃ x : ℝ, ¬ Convex ℝ {y : ℝ | (x, y) ∈ A}) →
    MeasurableSet A

theorem open_convex_sections : H1 := by
  intro A hOpen hConv hDirac
  let E (q : ℚ) : Set ℝ := {x : ℝ | (x, (q : ℝ)) ∈ A}
  have hE (q : ℚ) : MeasurableSet (E q) := by
    have heq : E q =
        (fun x : ℝ => Measure.dirac (q : ℝ) {y : ℝ | (x, y) ∈ A}) ⁻¹' {0}ᶜ := by
      ext x
      change (x, (q : ℝ)) ∈ A ↔ ¬ Measure.dirac (q : ℝ) {y : ℝ | (x, y) ∈ A} = 0
      rw [dirac_eq_zero_iff_not_mem (hOpen x).measurableSet]
      exact not_not.symm
    rw [heq]
    exact hDirac q (measurableSet_singleton _).compl
  have hcover : A = ⋃ p : ℚ, ⋃ q : ℚ, (E p ∩ E q) ×ˢ Ioo (p : ℝ) (q : ℝ) := by
    ext z
    rcases z with ⟨x, y⟩
    simp only [mem_iUnion, mem_prod, mem_inter_iff, mem_Ioo]
    constructor
    · intro hxy
      have hy : y ∈ {t : ℝ | (x, t) ∈ A} := hxy
      obtain ⟨l, u, hyI, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp ((hOpen x).mem_nhds hy)
      obtain ⟨p, hlp, hpy⟩ := exists_rat_btwn hyI.1
      obtain ⟨q, hyq, hqu⟩ := exists_rat_btwn hyI.2
      exact ⟨p, q, ⟨hsub ⟨hlp, hpy.trans hyI.2⟩, hsub ⟨hyI.1.trans hyq, hqu⟩⟩, hpy, hyq⟩
    · rintro ⟨p, q, ⟨hp, hq⟩, hpy, hyq⟩
      exact (hConv x).ordConnected.out hp hq ⟨hpy.le, hyq.le⟩
  rw [hcover]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
    ((hE p).inter (hE q)).prod measurableSet_Ioo

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_491880.main := by
  classical
  intro h1 h2 h3 A hBorel hKernel
  by_cases hConv : ∀ x : ℝ, Convex ℝ {y : ℝ | (x, y) ∈ A}
  · by_cases hOpen : ∀ x : ℝ, IsOpen {y : ℝ | (x, y) ∈ A}
    · apply h1 A hOpen hConv
      intro q
      simpa only [Kernel.const_apply] using
        hKernel (Kernel.const ℝ (Measure.dirac (q : ℝ))) inferInstance
    · exact h2 A hBorel hKernel hConv (not_forall.mp hOpen)
  · exact h3 A hBorel hKernel (not_forall.mp hConv)

end OMA.R_mo_491880_R2
