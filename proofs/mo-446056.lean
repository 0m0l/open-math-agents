import OMAStatements.S_mo_446056

theorem OMA.solution : type_of% @OMA.S_mo_446056.main := by
  intro n m hn hm
  let j : Fin n := ⟨0, hn⟩
  refine ⟨fun _ => MvPolynomial.X j ^ 2, fun _ => by simp, ?_, ?_⟩
  · intro _ h
    have he := @h (fun _ => (1 : ZMod 3)) (fun _ => 2) (funext fun _ => by simp; decide)
    exact (by decide : (1 : ZMod 3) ≠ 2) (congrFun he j)
  · intro _ h
    obtain ⟨x, e⟩ := h (fun _ => 2)
    have he := congrFun e (⟨0, hm⟩ : Fin m)
    exact (by decide : ∀ a : ZMod 3, a ^ 2 ≠ 2) _ (by simpa using he)
