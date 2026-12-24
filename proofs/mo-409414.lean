import OMAStatements.S_mo_409414
import Mathlib
open OMA.S_mo_409414 MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_409414.main := by
  intro Ω _ P _ m b σ T hb hσ hT hc ha hr X q hd hcont hm hl
  let E (k n : ℕ) : Set Ω := {ω | ∀ i : Fin (n+1), 1 / ((k:ℝ)+1) ≤ X (q i) ω}
  have meas k n : MeasurableSet (E k n) := by
    have hE : E k n = (obs X q n) ⁻¹' {v : EuclideanSpace ℝ (Fin (n+1)) | ∀ i, 1 / ((k:ℝ)+1) ≤ v i} := by
      ext ω
      rfl
    rw [hE]
    apply MeasurableSet.preimage _ (hm n)
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (by fun_prop)
  have anti k : Antitone (E k) := by
    intro a b hab ω hw i
    exact hw ⟨i, by omega⟩
  have mono : Monotone (fun k => ⋂ n, E k n) := by
    intro a b hab ω hw
    apply mem_iInter.mpr
    intro n i
    exact (by gcongr : 1 / ((b:ℝ)+1) ≤ 1 / ((a:ℝ)+1)).trans (mem_iInter.mp hw n i)
  have he : {ω | 0 < iInf (fun s => X s ω)} = ⋃ k, ⋂ n, E k n := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hp
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt hp
      refine ⟨k, fun n i => hk.le.trans (ciInf_le ?_ _)⟩
      exact isCompact_range (hcont ω) |>.bddBelow
    · rintro ⟨k,hk⟩
      have hall (s : Icc (0:ℝ) T) : 1 / ((k:ℝ)+1) ≤ X s ω := by
        refine hd.induction_on s ?_ ?_
        · exact isClosed_le continuous_const (hcont ω)
        · intro n
          exact hk n ⟨n, by omega⟩
      letI : Nonempty (Icc (0:ℝ) T) := ⟨q 0⟩
      exact lt_of_lt_of_le (by positivity : 0 < 1 / ((k:ℝ)+1)) (le_ciInf hall)
  rw [he, mono.measure_iUnion]
  congr 1
  funext k
  rw [(anti k).measure_iInter]
  · congr 1
    funext n
    rw [← hl, Measure.map_apply (hm n)]
    · rfl
    · simp only [setOf_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (by fun_prop)
  all_goals first | exact fun n => (meas k n).nullMeasurableSet | simp
