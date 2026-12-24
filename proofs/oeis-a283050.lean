import OMAStatements.S_oeis_a283050

open OMA.S_oeis_a283050 in
theorem OMA.solution : type_of% @OMA.S_oeis_a283050.main := by
  have hit (k : ℕ) : IsTerm (4*k+4) :=
    ⟨by omega, by rw [(Nat.minFac_eq_two_iff _).2 ⟨2*k+2,by ring⟩]; exact ⟨k+1,by ring⟩⟩
  have mono : StrictMono a :=
    Nat.nth_strictMono (Set.infinite_of_forall_exists_gt fun k => ⟨_,hit k,by omega⟩)
  intro n
  have := mono n.lt_add_one
  refine ⟨by omega, ?_⟩
  by_contra! h
  have hl : 4*(a n/4)+4 < a (n+1) := by omega
  have : 4*(a n/4)+4 ≤ a n := Nat.le_nth_of_lt_nth_succ hl (hit _)
  omega
