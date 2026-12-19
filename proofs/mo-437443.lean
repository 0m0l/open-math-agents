import OMAStatements.S_mo_437443

open OMA.S_mo_437443

abbrev Board (n : ℕ) := Fin n × Fin n × Fin n

instance knightDec (n : ℕ) : DecidableRel (knightGraph n).Adj := fun p q => by
  unfold knightGraph SimpleGraph.fromRel
  dsimp only
  infer_instance

def cornerLevel (p : Board 4) : ℕ :=
  let x := p.1.val
  let y := p.2.1.val
  let z := p.2.2.val
  let s := x + y + z
  if s = 0 then 0 else if s = 8 then 4 else if s % 2 = 0 then 2
  else if x*x + y*y + z*z = 5 then 1 else 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma cornerPred : ∀ p : Board 4, p = (0,0,0) ∨
    ∃ q : Board 4, cornerLevel q < cornerLevel p ∧ (knightGraph 4).Adj q p := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma cornerStep : ∀ p q : Board 4, (knightGraph 4).Adj p q →
    cornerLevel q ≤ cornerLevel p + 1 := by
  decide

lemma cornerUpper (k : ℕ) (p : Board 4) (hle : cornerLevel p ≤ k) :
    ∃ w : (knightGraph 4).Walk (0,0,0) p, w.length ≤ k := by
  induction k generalizing p with
  | zero =>
    rcases cornerPred p with rfl | ⟨q, hq, _⟩
    · exact ⟨.nil, by simp⟩
    · omega
  | succ k ih =>
    rcases cornerPred p with rfl | ⟨q, hq, edge⟩
    · exact ⟨.nil, by simp⟩
    · obtain ⟨w, hw⟩ := ih q (by omega)
      exact ⟨w.concat edge, by rw [SimpleGraph.Walk.length_concat]; omega⟩

lemma cornerLower {p q : Board 4} (w : (knightGraph 4).Walk p q) :
    cornerLevel q ≤ cornerLevel p + w.length := by
  induction w with
  | nil => simp
  | cons e w ih =>
    have h := cornerStep _ _ e
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_437443.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨p, hp⟩ := h.nonempty_neighborSet_right (by decide)
    have hn : ∀ q : Board 2, ¬ (knightGraph 2).Adj (1,1,1) q := by decide
    exact hn p hp
  · intro h
    obtain ⟨p, hp⟩ := h.nonempty_neighborSet_right (by decide)
    have hn : ∀ q : Board 3, ¬ (knightGraph 3).Adj (1,1,1) q := by decide
    exact hn p hp
  · exact fun q => cornerUpper 4 q ((by decide : ∀ p : Board 4, cornerLevel p ≤ 4) q)
  · refine ⟨(2,3,3), fun w => ?_⟩
    have h := cornerLower w
    change 4 ≤ 0 + w.length at h
    simpa using h
