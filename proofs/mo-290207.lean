import OMAStatements.S_mo_290207
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open OMA.S_mo_290207 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_290207.main := by
  intro d m n f g
  have hclosed : IsClosed (semialgebraicSet f g) := by
    have heq : semialgebraicSet f g =
        (⋂ j : Fin m, {x | MvPolynomial.eval x (f j) = 0}) ∩
        (⋂ k : Fin n, {x | MvPolynomial.eval x (g k) ≤ 0}) := by
      ext x
      simp [semialgebraicSet]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun j => ?_) (isClosed_iInter fun k => ?_)
    · exact isClosed_eq (MvPolynomial.continuous_eval (p := f j)) continuous_const
    · exact isClosed_le (MvPolynomial.continuous_eval (p := g k)) continuous_const
  refine ⟨hclosed, fun hbdd => Metric.isCompact_of_isClosed_isBounded hclosed hbdd, ?_⟩
  intro φ hφ
  have hmeas : MeasurableSet (semialgebraicSet f g) := hclosed.measurableSet
  have hset :
      {p : (Fin d → ℝ) × ℝ | p.1 ∈ semialgebraicSet f g ∧ 0 ≤ p.2 ∧ p.2 ≤ φ p.1} =
      {p : (Fin d → ℝ) × ℝ | p.1 ∈ semialgebraicSet f g ∧ p.2 ∈ Icc (0 : ℝ) (φ p.1)} := rfl
  rw [hset, Measure.prod_apply (measurableSet_region_between_cc measurable_const hφ hmeas)]
  have hslice :
      (fun x : Fin d → ℝ =>
        (volume : Measure ℝ) (Prod.mk x ⁻¹'
          {p : (Fin d → ℝ) × ℝ | p.1 ∈ semialgebraicSet f g ∧ p.2 ∈ Icc (0 : ℝ) (φ p.1)})) =
      (semialgebraicSet f g).indicator (fun x => ENNReal.ofReal (φ x)) := by
    classical
    funext x
    rw [Set.indicator_apply]
    split_ifs with hx
    · have hpre : Prod.mk x ⁻¹'
          {p : (Fin d → ℝ) × ℝ | p.1 ∈ semialgebraicSet f g ∧ p.2 ∈ Icc (0 : ℝ) (φ p.1)} =
          Icc (0 : ℝ) (φ x) := by
        ext y
        simp [hx]
      rw [hpre, Real.volume_Icc, sub_zero]
    · have hpre : Prod.mk x ⁻¹'
          {p : (Fin d → ℝ) × ℝ | p.1 ∈ semialgebraicSet f g ∧ p.2 ∈ Icc (0 : ℝ) (φ p.1)} = ∅ := by
        ext y
        simp [hx]
      rw [hpre, measure_empty]
  rw [hslice, lintegral_indicator hmeas]
