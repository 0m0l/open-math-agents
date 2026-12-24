import OMAReductions.R_oeis_a055174_R1_H2_R1

/-!
The first nonempty fiber starts the count. Each later step adds one
and the cardinality of a new fiber. Disjointness turns the latter
contributions into a single union cardinality.
-/

open Finset

theorem OMA.solution : OMA.R_oeis_a055174_R1_H2_R1.H2 := by
  intro c A step dis n zero first r
  have pos : 0 < (A n).card := card_pos.mpr first
  induction r with
  | zero =>
    simp [step n, zero]
  | succ r ih =>
    let U := (range (r+1)).biUnion (fun j => A (n+j))
    have nz : 0 < U.card := by
      obtain ⟨x,hx⟩ := first
      exact card_pos.mpr ⟨x, mem_biUnion.mpr ⟨0,mem_range.mpr (by omega),by simpa using hx⟩⟩
    have d : Disjoint (A (n+(r+1))) U := by
      apply disjoint_left.mpr
      intro x hx h
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp h
      have := mem_range.mp hj
      exact disjoint_left.mp (dis (n+j) (n+(r+1)) (by omega)) hxj hx
    change c (n+(r+1)) = r + U.card at ih
    rw [← Nat.add_assoc n (r+1) 1, step, ih, if_pos (by omega), range_add_one,
      biUnion_insert]
    change _ = _ + (A (n+(r+1)) ∪ U).card
    rw [card_union_of_disjoint d]
    omega
