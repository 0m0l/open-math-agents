import OMAStatements.S_mo_270268
/- References:
coudy, Ergodicity and dense orbits, MathOverflow, 2017. https://mathoverflow.net/questions/270268
-/

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270268.main) := by
  intro h
  letI : TopologicalSpace Empty := ⊥
  letI : MeasurableSpace Empty := borel Empty
  letI : BorelSpace Empty := ⟨rfl⟩
  have hsupport (U : Set Empty) (_ : IsOpen U) (hU : U.Nonempty) :
      0 < (0 : Measure Empty) U := by
    obtain ⟨x, _⟩ := hU
    exact x.elim
  obtain ⟨x, _⟩ := h Empty (0 : Measure Empty) id hsupport continuous_id
    (Ergodic.zero_measure measurable_id)
  exact x.elim
