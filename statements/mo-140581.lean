import Mathlib

open MeasureTheory

namespace OMA.S_mo_140581

noncomputable def seg0 : Measure (ℝ × ℝ) :=
  Measure.map (fun s : ℝ => (s, 0)) (volume.restrict (Set.Icc (0 : ℝ) 1))

noncomputable def seg1 : Measure (ℝ × ℝ) :=
  Measure.map (fun t : ℝ => (t, 1)) (volume.restrict (Set.Icc (0 : ℝ) 1))

noncomputable def conv : Measure (ℝ × ℝ) :=
  Measure.map (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2) (seg0.prod seg1)

theorem main : ¬ conv ≪ volume := by
  sorry

end OMA.S_mo_140581
