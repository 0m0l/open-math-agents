import OMAStatements.S_mo_491314

open OMA.S_mo_491314

namespace OMA.P_mo_491314

lemma walk_iff {n : ℕ} (w : Wiring n) (s : Fin n → Option Bool) (u v : Port n) :
    shortWalk w s u v = true ↔ (circleGraph w s).Reachable u v := by
  unfold shortWalk
  rw [decide_eq_true_eq, SimpleGraph.reachable_iff_exists_finsetWalkLength_nonempty]

lemma crossing_iff {n : ℕ} (w : Wiring n) (s m : Fin n → Option Bool)
    (c : Fin n) (b : Bool) (h : m c = some b) :
    checkCrossing w s m c = true ↔
      ((circleGraph w s).Reachable (c, 0) (c, otherArc b) ↔ b = false) := by
  cases b <;> simp [checkCrossing, h, walk_iff, Bool.eq_false_iff]

lemma all_iff {n : ℕ} (w : Wiring n) (s m : Fin n → Option Bool) :
    checkAll w s m = true ↔ componentCondition w s m := by
  unfold checkAll componentCondition
  rw [decide_eq_true_eq]
  constructor
  · intro h c b hb
    exact (crossing_iff w s m c b hb).mp (h c)
  · intro h c
    cases hc : m c with
    | none => simp [checkCrossing, hc]
    | some b => exact (crossing_iff w s m c b hc).mpr (h c b hc)

lemma agrees_iff {n : ℕ} (m : Fin n → Option Bool) (f : Fin n → Bool) :
    (∀ c, agrees m f c = true) ↔ respects m f := by
  constructor
  · intro h c b hb
    have hh := h c
    have he : b = f c := by simpa [agrees, hb] using hh
    exact he.symm
  · intro h c
    cases hc : m c with
    | none => simp [agrees, hc]
    | some b => simp [agrees, hc, h c b hc]

def braid : Wiring 5 where
  strand := closedBraidStrand
  involutive := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> decide
  noLoop := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> decide

lemma braid_reach (b : Bool) :
    (circleGraph braid (firstTwo b)).Reachable (0,0) (0,3) := by
  cases b <;>
    (apply SimpleGraph.Reachable.trans (v := (4,2))
     · exact SimpleGraph.Adj.reachable (by decide)
     apply SimpleGraph.Reachable.trans (v := (4,1))
     · exact SimpleGraph.Adj.reachable (by decide)
     apply SimpleGraph.Reachable.trans (v := (3,3))
     · exact SimpleGraph.Adj.reachable (by decide)
     apply SimpleGraph.Reachable.trans (v := (3,0))
     · exact SimpleGraph.Adj.reachable (by decide)
     apply SimpleGraph.Reachable.trans (v := (2,2))
     · exact SimpleGraph.Adj.reachable (by decide)
     apply SimpleGraph.Reachable.trans (v := (2,1))
     · exact SimpleGraph.Adj.reachable (by decide)
     apply SimpleGraph.Reachable.trans (v := (1,3))
     · exact SimpleGraph.Adj.reachable (by decide)
     apply SimpleGraph.Reachable.trans (v := (1,1))
     · exact SimpleGraph.Adj.reachable (by decide)
     exact SimpleGraph.Adj.reachable (by decide))

end OMA.P_mo_491314

open OMA.P_mo_491314

theorem OMA.solution : type_of% @OMA.S_mo_491314.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n w s
    exact all_iff w s s
  · intro n w s f
    simp [satisfyingCompletions, agrees_iff, all_iff]
  · refine ⟨braid, rfl, ?_⟩
    intro b
    apply SimpleGraph.Reachable.trans (braid_reach b)
    cases b <;> exact SimpleGraph.Adj.reachable (by decide)
