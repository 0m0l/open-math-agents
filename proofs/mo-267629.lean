import OMAStatements.S_mo_267629
import Mathlib

/-! Michael Greinecker's argument in the comments on
https://mathoverflow.net/questions/267629. Use closed balls directly
as neighborhoods when extracting a countable subcover. -/

open Metric TopologicalSpace MeasurableSpace

theorem OMA.P_mo_267629.borel_closedConvex (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SeparableSpace E] :
    borel E = MeasurableSpace.generateFrom {s : Set E | IsClosed s ∧ Convex ℝ s} := by
  apply le_antisymm
  · apply generateFrom_le
    intro U hU
    have local_ball (x : E) (hx : x ∈ U) : ∃ r, 0 < r ∧ closedBall x r ⊆ U :=
      nhds_basis_closedBall.mem_iff.mp ((show IsOpen U from hU).mem_nhds hx)
    choose! r hr hsub using local_ball
    obtain ⟨s, hs, hcount, hcover⟩ := countable_cover_nhdsWithin
      (s := U) (f := fun x => closedBall x (r x))
      (fun x hx => mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (hr x hx)))
    rw [Set.Subset.antisymm hcover (Set.iUnion₂_subset fun x hx => hsub x (hs hx))]
    exact MeasurableSet.biUnion hcount fun x _ =>
      measurableSet_generateFrom ⟨isClosed_closedBall, convex_closedBall _ _⟩
  · rw [borel_eq_generateFrom_isClosed]
    exact generateFrom_mono fun _ h => h.1

theorem OMA.solution : type_of% @OMA.S_mo_267629.main :=
  fun E _ _ _ _ => OMA.P_mo_267629.borel_closedConvex E
