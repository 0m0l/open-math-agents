import OMAStatements.S_mo_57310

open OMA.S_mo_57310 (a b)

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Equiv.ext
    rintro ⟨x,y⟩
    change a (a (x,y)) = (x,y)
    simp [a]
  · apply Equiv.ext
    rintro ⟨x,y⟩
    change b (b (b (b (x,y)))) = (x,y)
    apply Prod.ext <;> simp [b]
  · apply Equiv.ext
    rintro ⟨x,y⟩
    change a (b (a (b (a (b (a (b (x,y)))))))) = (x,y)
    apply Prod.ext <;> simp [a,b] <;> ring
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change a (b (b (((a*b^2)^n) (0,0)))) = _
      rw [ih]
      apply Prod.ext <;> simp [a,b,Nat.cast_succ] <;> ring
