import OMAStatements.S_arxiv_2302_07694

open OMA.S_arxiv_2302_07694

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_07694.main) := by
  intro claim
  have h := (claim [3,2,2] (by simp [partition])).2.1 4
  let g : Graph := ⟨12, [(0,2),(1,0),(3,0),(4,1),(4,3),(5,4),(6,3),(6,10),
    (7,6),(7,11),(8,7),(10,9),(11,10)]⟩
  have e : level [3,2,2] 4 = g := by decide
  rw [e] at h
  have f : component g 0 = List.range 12 := by decide
  have l : leaves g (List.range 12) = [2,5,8,9] := by decide
  rcases h with h | h | h
  · have bad := h 0 (by decide)
    rw [f] at bad
    contradiction
  · have bad := (h 0 (by decide)).1
    rw [f, l] at bad
    contradiction
  · have bad := (h 0 (by decide)).1
    rw [f, l] at bad
    rcases bad with impossible | ⟨impossible, _⟩ <;> contradiction
