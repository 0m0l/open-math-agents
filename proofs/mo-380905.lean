import OMAStatements.S_mo_380905
open OMA.S_mo_380905
-- Build the equivalence directly with an explicit inverse (split on b = a+1), then unfold
-- cross, between and key and close every if-branch with omega.
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_380905.main := fun n => by
  refine ⟨⟨fun | .inl ⟨i,h⟩ => ⟨(i,i+1), by simp; omega⟩ | .inr ⟨⟨a,b⟩,h⟩ => ⟨(a-1,b+2), by simp; omega⟩,
    fun ⟨⟨a,b⟩,h⟩ => if e : b = a+1 then .inl ⟨a, by simp at h; omega⟩ else .inr ⟨(a+1,b-2), by simp at h; omega⟩,
    by rintro (⟨i,h⟩|⟨⟨a,b⟩,h⟩) <;> dsimp only <;> split_ifs <;> simp_all <;> omega,
    by rintro ⟨⟨a,b⟩,h⟩; dsimp only; split_ifs <;> simp_all <;> omega⟩, fun _ => rfl, ?_⟩
  rintro ε ⟨k,hk⟩ ⟨⟨a,b⟩,h⟩
  simp [cross, between, key, Xor] at h ⊢
  split_ifs <;> simp [coord] <;> omega
