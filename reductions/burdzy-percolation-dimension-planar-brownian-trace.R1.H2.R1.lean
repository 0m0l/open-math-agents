import OMAReductions.R_burdzy_percolation_dimension_planar_brownian_trace_R1

/-!
Reduce the positive outer-measure step to paths in a closed dyadic trace.
The law of the two independent Brownian coordinates is determined by their
finite-dimensional Gaussian laws, so the probability estimate can be stated
under one fixed product measure. A separate deterministic step extracts an arc
from a path without increasing Hausdorff dimension.

Source: Krzysztof Burdzy, My favorite open problems, Problem 3.
https://sites.math.washington.edu/~burdzy/open_mathjax.php
Prior statement and rational-time reduction:
https://github.com/lefttosolve2/open-math-agents/pull/175432
For arc extraction, see Douady and Hubbard, Exploring the Mandelbrot Set,
Proposition 2.1, https://pi.math.cornell.edu/~hubbard/OrsayEnglish.pdf#page=15.
-/

namespace OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1_H2_R1

open OMA.S_burdzy_percolation_dimension_planar_brownian_trace
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private noncomputable def scalarVersion {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (ω : Ω) (t : ℝ≥0) : ℝ :=
  (hX.aemeasurable t).mk (X t) ω

private theorem scalarVersion_measurable {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) :
    Measurable (scalarVersion hX) :=
  measurable_pi_lambda _ (fun t => (hX.aemeasurable t).measurable_mk)

private theorem scalar_projective_law {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) :
    IsProjectiveLimit (P.map (scalarVersion hX)) BrownianReal.projectiveFamily := by
  intro I
  have hI : Measurable (I.restrict : (ℝ≥0 → ℝ) → (I → ℝ)) :=
    measurable_pi_lambda _ (fun t => measurable_pi_apply (t : ℝ≥0))
  have hEq : I.restrict ∘ scalarVersion hX =ᵐ[P] (fun ω (t : I) => X t ω) := by
    refine (ae_all_iff.2 (fun t : I => (hX.aemeasurable t).ae_eq_mk.symm)).mono ?_
    intro ω hω
    funext t
    exact hω t
  change (P.map (scalarVersion hX)).map I.restrict = BrownianReal.projectiveFamily I
  rw [Measure.map_map hI (scalarVersion_measurable hX), Measure.map_congr hEq]
  exact (hX.hasLaw I).map_eq

private theorem planar_law {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P)
    {ν : Measure (ℝ≥0 → ℝ)} (hν : IsProjectiveLimit ν BrownianReal.projectiveFamily) :
    P.map (fun ω (t : Icc (0 : ℚ≥0) 1) => (X (t.1 : ℝ≥0) ω, Y (t.1 : ℝ≥0) ω)) =
      (ν.prod ν).map (fun (w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) (t : Icc (0 : ℚ≥0) 1) =>
        (w.1 (t.1 : ℝ≥0), w.2 (t.1 : ℝ≥0))) := by
  let restrict (w : ℝ≥0 → ℝ) (t : Icc (0 : ℚ≥0) 1) : ℝ := w (t.1 : ℝ≥0)
  have hRestrict : Measurable restrict :=
    measurable_pi_lambda _ (fun t => measurable_pi_apply (t.1 : ℝ≥0))
  let xObs := restrict ∘ fun ω t => X t ω
  let yObs := restrict ∘ fun ω t => Y t ω
  have hXobs : AEMeasurable xObs P :=
    aemeasurable_pi_lambda _ (fun t => hX.aemeasurable (t.1 : ℝ≥0))
  have hYobs : AEMeasurable yObs P :=
    aemeasurable_pi_lambda _ (fun t => hY.aemeasurable (t.1 : ℝ≥0))
  have hIndep : IndepFun xObs yObs P := hXY.comp hRestrict hRestrict
  have hLaw {Z : ℝ≥0 → Ω → ℝ} (hZ : IsBrownianReal Z P) :
      P.map (restrict ∘ fun ω t => Z t ω) = ν.map restrict := by
    have hEq : restrict ∘ scalarVersion hZ =ᵐ[P] (restrict ∘ fun ω t => Z t ω) := by
      refine (ae_all_iff.2 (fun t : Icc (0 : ℚ≥0) 1 =>
        (hZ.aemeasurable (t.1 : ℝ≥0)).ae_eq_mk.symm)).mono ?_
      intro ω hω
      funext t
      exact hω t
    rw [← (scalar_projective_law hZ).unique hν,
      Measure.map_map hRestrict (scalarVersion_measurable hZ), Measure.map_congr hEq]
  haveI : IsProbabilityMeasure ν := by
    rw [← (scalar_projective_law hX).unique hν]
    exact Measure.isProbabilityMeasure_map (scalarVersion_measurable hX).aemeasurable
  let join (w : (Icc (0 : ℚ≥0) 1 → ℝ) × (Icc (0 : ℚ≥0) 1 → ℝ))
      (t : Icc (0 : ℚ≥0) 1) : Plane := (w.1 t, w.2 t)
  have hJoin : Measurable join := by
    refine measurable_pi_lambda _ (fun t => ?_)
    exact ((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply t).comp measurable_snd)
  have hProd := hRestrict.prodMap hRestrict
  change P.map (join ∘ fun ω => (xObs ω, yObs ω)) =
    (ν.prod ν).map (join ∘ Prod.map restrict restrict)
  rw [← AEMeasurable.map_map_of_aemeasurable hJoin.aemeasurable (hXobs.prodMk hYobs),
    hIndep.map_prod_eq_prod_map_map hXobs hYobs,
    show P.map xObs = ν.map restrict from hLaw hX,
    show P.map yObs = ν.map restrict from hLaw hY,
    Measure.map_prod_map ν ν hRestrict hRestrict, Measure.map_map hJoin hProd]

/-- A continuous planar path with distinct endpoints contains a Jordan arc. -/
def H1 : Prop :=
  ∀ γ : Icc (0 : ℝ) 1 → Plane, Continuous γ →
    γ ⟨0, by norm_num⟩ ≠ γ ⟨1, by norm_num⟩ →
    ∃ δ : Icc (0 : ℝ) 1 → Plane, IsJordanArcIn (range γ) δ

/-- The fixed Gaussian observation law gives positive outer measure to the event
that the closed dyadic trace contains a path below the given dimension bound. -/
def H2 : Prop :=
  let dyadic : Set (Icc (0 : ℚ≥0) 1) :=
    {t | ∃ k j : ℕ, j ≤ 2 ^ k ∧ t.1 = (j : ℚ≥0) / (2 : ℚ≥0) ^ k}
  let observe (w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) (t : Icc (0 : ℚ≥0) 1) : Plane :=
    (w.1 (t.1 : ℝ≥0), w.2 (t.1 : ℝ≥0))
  ∀ (ν : Measure (ℝ≥0 → ℝ)), IsProjectiveLimit ν BrownianReal.projectiveFamily →
    ∀ n : ℕ, ((ν.prod ν).map observe)
      {w | ∃ γ : Icc (0 : ℝ) 1 → Plane, Continuous γ ∧
        γ ⟨0, by norm_num⟩ ≠ γ ⟨1, by norm_num⟩ ∧
        range γ ⊆ closure (w '' dyadic) ∧
        dimH (range γ) ≤ 1 + (1/2 : ℝ≥0∞)^n} ≠ 0

theorem main : H1 → H2 → OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1.H2 := by
  intro hArc hDyadic Ω _ P _ X Y hX hY hXY n
  let d : ℝ≥0∞ := 1 + (1/2 : ℝ≥0∞)^n
  let ν : Measure (ℝ≥0 → ℝ) := P.map (scalarVersion hX)
  have hν : IsProjectiveLimit ν BrownianReal.projectiveFamily := scalar_projective_law hX
  let dyadic : Set (Icc (0 : ℚ≥0) 1) :=
    {t | ∃ k j : ℕ, j ≤ 2 ^ k ∧ t.1 = (j : ℚ≥0) / (2 : ℚ≥0) ^ k}
  let observe (w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) (t : Icc (0 : ℚ≥0) 1) : Plane :=
    (w.1 (t.1 : ℝ≥0), w.2 (t.1 : ℝ≥0))
  let μ : Measure (Icc (0 : ℚ≥0) 1 → Plane) := (ν.prod ν).map observe
  let A : Set (Icc (0 : ℚ≥0) 1 → Plane) :=
    {w | ∃ δ : Icc (0 : ℝ) 1 → Plane,
      IsJordanArcIn (closure (range w)) δ ∧ dimH (range δ) ≤ d}
  let B : Set (Icc (0 : ℚ≥0) 1 → Plane) :=
    {w | ∃ γ : Icc (0 : ℝ) 1 → Plane, Continuous γ ∧
      γ ⟨0, by norm_num⟩ ≠ γ ⟨1, by norm_num⟩ ∧
      range γ ⊆ closure (w '' dyadic) ∧ dimH (range γ) ≤ d}
  change (P.map (fun ω (t : Icc (0 : ℚ≥0) 1) => (X (t.1 : ℝ≥0) ω, Y (t.1 : ℝ≥0) ω))) A ≠ 0
  rw [planar_law hX hY hXY hν]
  change μ A ≠ 0
  have hsub : B ⊆ A := by
    rintro w ⟨γ, hγ, hne, hγw, hd⟩
    obtain ⟨δ, hδ⟩ := hArc γ hγ hne
    have htrace : w '' dyadic ⊆ range w := by
      rintro _ ⟨t, _, rfl⟩
      exact mem_range_self t
    exact ⟨δ, ⟨hδ.1, hδ.2.1, hδ.2.2.trans (hγw.trans (closure_mono htrace))⟩,
      (dimH_mono hδ.2.2).trans hd⟩
  intro hzero
  have hle : μ B ≤ μ A := measure_mono hsub
  rw [hzero] at hle
  exact hDyadic ν hν n (nonpos_iff_eq_zero.mp hle)

end OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1_H2_R1
