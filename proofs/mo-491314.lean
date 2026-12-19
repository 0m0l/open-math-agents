import OMAStatements.S_mo_491314

open OMA.S_mo_491314

private theorem shortWalk_correct {n : ℕ} (wiring : Wiring n) (state : Fin n → Option Bool)
    (u v : Port n) :
    shortWalk wiring state u v = true ↔ (circleGraph wiring state).Reachable u v := by
  rw [shortWalk, decide_eq_true_eq]
  exact (SimpleGraph.reachable_iff_exists_finsetWalkLength_nonempty _ u v).symm

private theorem shortWalk_false {n : ℕ} (wiring : Wiring n) (state : Fin n → Option Bool)
    (u v : Port n) :
    shortWalk wiring state u v = false ↔
      ¬(circleGraph wiring state).Reachable u v := by
  rw [← shortWalk_correct wiring state u v]
  cases shortWalk wiring state u v <;> simp

private theorem checkAll_correct {n : ℕ} (wiring : Wiring n)
    (state marked : Fin n → Option Bool) :
    checkAll wiring state marked = true ↔ componentCondition wiring state marked := by
  rw [checkAll, decide_eq_true_eq]
  constructor
  · intro h crossing vertical hmark
    have hcrossing := h crossing
    cases vertical with
    | false => simpa [checkCrossing, hmark, shortWalk_correct] using hcrossing
    | true => simpa [checkCrossing, hmark, shortWalk_false] using hcrossing
  · intro h crossing
    cases hmark : marked crossing with
    | none => simp [checkCrossing, hmark]
    | some vertical =>
      have hcrossing := h crossing vertical hmark
      cases vertical with
      | false => simpa [checkCrossing, hmark, shortWalk_correct] using hcrossing
      | true => simpa [checkCrossing, hmark, shortWalk_false] using hcrossing

private theorem agrees_correct {n : ℕ} (marked : Fin n → Option Bool) (complete : Fin n → Bool) :
    (∀ crossing, agrees marked complete crossing = true) ↔ respects marked complete := by
  constructor
  · intro h crossing vertical hmark
    have heq : vertical = complete crossing := by simpa [agrees, hmark] using h crossing
    exact heq.symm
  · intro h crossing
    cases hmark : marked crossing with
    | none => simp [agrees, hmark]
    | some vertical => simp [agrees, hmark, h crossing vertical hmark]

private theorem complete_test {n : ℕ} (wiring : Wiring n)
    (marked : Fin n → Option Bool) (complete : Fin n → Bool) :
    complete ∈ satisfyingCompletions wiring marked ↔
      respects marked complete ∧ componentCondition wiring (some ∘ complete) marked := by
  simp only [satisfyingCompletions, Finset.mem_filter, Finset.mem_univ, true_and,
    agrees_correct, checkAll_correct]

private def closedBraid : Wiring 5 where
  strand := closedBraidStrand
  involutive := by
    exact of_decide_eq_true (p := ∀ port : Port 5,
      closedBraidStrand (closedBraidStrand port) = port) (by decide)
  noLoop := by decide

/-- Follow the strand from the first crossing around the braid closure. The three intact
crossings reverse sides an odd number of times. The final step uses the first smoothing. -/
private theorem braid_arcs_join (vertical : Bool) :
    (circleGraph closedBraid (firstTwo vertical)).Reachable (0, 0) (0, otherArc vertical) := by
  let g := circleGraph closedBraid (firstTwo vertical)
  have h₁ : g.Adj (0, 0) (4, 2) := by cases vertical <;> decide
  have h₂ : g.Adj (4, 2) (4, 1) := by cases vertical <;> decide
  have h₃ : g.Adj (4, 1) (3, 3) := by cases vertical <;> decide
  have h₄ : g.Adj (3, 3) (3, 0) := by cases vertical <;> decide
  have h₅ : g.Adj (3, 0) (2, 2) := by cases vertical <;> decide
  have h₆ : g.Adj (2, 2) (2, 1) := by cases vertical <;> decide
  have h₇ : g.Adj (2, 1) (1, 3) := by cases vertical <;> decide
  have h₈ : g.Adj (1, 3) (1, 1) := by cases vertical <;> decide
  have h₉ : g.Adj (1, 1) (0, 3) := by cases vertical <;> decide
  have h₁₀ : g.Adj (0, 3) (0, otherArc vertical) := by cases vertical <;> decide
  exact h₁.reachable.trans <| h₂.reachable.trans <| h₃.reachable.trans <|
    h₄.reachable.trans <| h₅.reachable.trans <| h₆.reachable.trans <|
    h₇.reachable.trans <| h₈.reachable.trans <| h₉.reachable.trans h₁₀.reachable

theorem OMA.solution : type_of% @OMA.S_mo_491314.main := by
  exact ⟨fun _ wiring state => checkAll_correct wiring state state,
    fun _ => complete_test, closedBraid, rfl, braid_arcs_join⟩
