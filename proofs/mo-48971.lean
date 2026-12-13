import OMAStatements.S_mo_48971

open OMA.S_mo_48971
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_48971.main := by
  intro X _ _ P a b hab hP ha hb
  constructor
  · intro p hp hp1
    constructor
    · constructor
      simp only [boundaryMix, Measure.add_apply, Measure.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add hp (sub_nonneg.mpr hp1)]
      simp
    · ext1 s hs
      rw [Measure.bind_apply hs hP.aemeasurable]
      simp only [boundaryMix, lintegral_add_measure, lintegral_smul_measure,
        lintegral_dirac, ha, hb, Measure.add_apply, Measure.smul_apply]
  · intro p q hp _ hq _ h
    have hmass (r : ℝ) : boundaryMix a b r {a} = ENNReal.ofReal r := by
      have hba : b ∉ ({a} : Set X) := by simpa using hab.symm
      simp only [boundaryMix, Measure.add_apply, Measure.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_singleton a), Measure.dirac_apply b,
        Set.indicator_of_notMem hba, smul_eq_mul, mul_one, mul_zero, add_zero]
    have he := congrArg (fun m : Measure X => m {a}) h
    change boundaryMix a b p {a} = boundaryMix a b q {a} at he
    rw [hmass, hmass] at he
    simpa only [ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq] using
      congrArg ENNReal.toReal he
