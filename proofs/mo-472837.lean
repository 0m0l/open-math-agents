import OMAStatements.S_mo_472837
import Mathlib

/-!
The projection of a Borel set is analytic. If it is Borel, its complement is analytic, hence empty
or the range of a continuous f on Baire space, which is the projection of the closed graph
{(x, n) | f n = x}. Conversely a projection of a closed set of the Polish space X × (ℕ → ℕ) is
analytic, and a set which is analytic with analytic complement is Borel (Suslin).
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_472837.main := by
  intro X Y _ _ _ _ _ _ _ _ B hB
  constructor
  · intro hm
    have hc : AnalyticSet (Prod.fst '' B)ᶜ := hm.compl.analyticSet
    rw [AnalyticSet] at hc
    rcases hc with h | ⟨f, hf, hrange⟩
    · exact ⟨∅, isClosed_empty, by rw [Set.image_empty, h]⟩
    · refine ⟨{p : X × (ℕ → ℕ) | f p.2 = p.1},
        isClosed_eq (hf.comp continuous_snd) continuous_fst, ?_⟩
      rw [← hrange]
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.2, hp⟩
      · rintro ⟨n, rfl⟩
        exact ⟨(f n, n), rfl, rfl⟩
  · rintro ⟨C, hC, hCB⟩
    have hA : AnalyticSet (Prod.fst '' B) := hB.analyticSet.image_of_continuous continuous_fst
    have hc : AnalyticSet (Prod.fst '' B)ᶜ := by
      rw [← hCB]
      exact hC.analyticSet.image_of_continuous continuous_fst
    exact hA.measurableSet_of_compl hc
