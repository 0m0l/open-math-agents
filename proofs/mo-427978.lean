import OMAStatements.S_mo_427978

open Set

theorem OMA.solution : type_of% @OMA.S_mo_427978.main := by
  intro k f c hf hm hc hlo hhi
  have hex (i : Fin k) : c i ∈ f '' Icc (0 : ℝ) 1 :=
    intermediate_value_Icc zero_le_one hf ⟨(hlo i).le, (hhi i).le⟩
  choose a ha he using hex
  refine ⟨a, fun i => ⟨ha i, he i⟩, fun i j hij => ?_⟩
  by_contra! hn
  have h := hm (ha j) (ha i) hn
  rw [he, he] at h
  exact (not_le_of_gt (hc hij)) h
