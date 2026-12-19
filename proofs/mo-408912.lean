import OMAStatements.S_mo_408912
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_408912.main := by
  intro A _ _
  let m : MeasurableSpace A :=
    { MeasurableSet' := fun s => ∃ c : OMA.S_mo_408912.SumCode A, c.eval = s
      measurableSet_empty := ⟨.openSet ∅ isOpen_empty, rfl⟩
      measurableSet_compl := fun s ⟨c, hc⟩ => ⟨.complement c, by rw [← hc]; rfl⟩
      measurableSet_iUnion := fun f hf => ⟨.union (fun k => (hf k).choose), by
          show (⋃ k, ((hf k).choose).eval) = _
          exact Set.iUnion_congr (fun k => (hf k).choose_spec)⟩ }
  refine ⟨m, fun s => Iff.rfl, ⟨fun s hs => ⟨.openSet s hs, rfl⟩, ?_⟩, ?_⟩
  · rintro s t ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨.add c d, rfl⟩
  · intro n' hn s hs
    obtain ⟨c, rfl⟩ := hs
    induction c with
    | openSet s h => exact hn.1 s h
    | complement c ih => exact ih.compl
    | union c ih => exact MeasurableSet.iUnion ih
    | add c d ihc ihd => exact hn.2 _ _ ihc ihd
