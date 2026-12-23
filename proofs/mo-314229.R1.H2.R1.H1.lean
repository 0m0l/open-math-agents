import OMAReductions.R_mo_314229_R1_H2_R1

-- Credit: @sunidhiashtekar

namespace OblongPaths

/-- An edge from a to b requires b to start after the end of a. The state
records the total length preceding the current vertex. -/
def Step {α : Type*} (E : α → α → Prop) (w : α → ℕ) (a b : α × ℕ) : Prop :=
  E a.1 b.1 ∧ b.2 = a.2 + w a.1

theorem placement_iff {α : Type*} (E : α → α → Prop) (w cap : α → ℕ) :
    (∃ y : α → ℕ, (∀ i, y i + w i ≤ cap i) ∧
      ∀ i j, E i j → y i + w i ≤ y j) ↔
    ∀ i j b, Relation.ReflTransGen (Step E w) (i,0) (j,b) → b + w j ≤ cap j := by
  classical
  constructor
  · rintro ⟨y, within, edge⟩ i j b path
    have along {s : α × ℕ} (h : Relation.ReflTransGen (Step E w) (i,0) s) :
        s.2 ≤ y s.1 := by
      induction h with
      | refl => exact Nat.zero_le _
      | tail h e ih =>
        obtain ⟨adj, hpos⟩ := e
        rw [hpos]
        exact (Nat.add_le_add_right ih _).trans (edge _ _ adj)
    exact (Nat.add_le_add_right (along path) _).trans (within j)
  · intro bound
    let atStart (j : α) (b : ℕ) := ∃ i, Relation.ReflTransGen (Step E w) (i,0) (j,b)
    let y (j : α) := Nat.findGreatest (atStart j) (cap j)
    have attained (j : α) : atStart j (y j) :=
      Nat.findGreatest_spec (Nat.zero_le _) ⟨j, Relation.ReflTransGen.refl⟩
    refine ⟨y, ?_, ?_⟩
    · intro j
      obtain ⟨i,h⟩ := attained j
      exact bound _ _ _ h
    · intro i j e
      obtain ⟨s,h⟩ := attained i
      have path : Relation.ReflTransGen (Step E w) (s,0) (j,y i + w i) :=
        h.tail ⟨e,rfl⟩
      have inside := bound _ _ _ path
      apply Nat.le_findGreatest
      · omega
      · exact ⟨s,path⟩

end OblongPaths

theorem OMA.solution : OMA.R_mo_314229_R1_H2_R1.H1 :=
  fun _ E w cap => OblongPaths.placement_iff E w cap
