import OMAStatements.S_mo_155179

-- Credit: @bigdegenenergy

theorem OMA.solution : type_of% @OMA.S_mo_155179.main := by
  intro A _ _ e
  constructor
  · rintro ⟨m, hassoc, hadd₁, hadd₂, hunit₁, hunit₂⟩
    let L (a : A) : A →+ A :=
      { toFun := m a
        map_zero' := by
          have h := hadd₂ a 0 0
          rw [zero_add] at h
          apply add_left_cancel (a := m a 0)
          rw [add_zero]
          exact h.symm
        map_add' := hadd₂ a }
    let R (b : A) : A →+ A :=
      { toFun := fun a => m a b
        map_zero' := by
          have h := hadd₁ 0 0 b
          rw [zero_add] at h
          apply add_left_cancel (a := m 0 b)
          rw [add_zero]
          exact h.symm
        map_add' := fun a c => hadd₁ a c b }
    refine ⟨Set.range L, ?_, ?_⟩
    · intro a
      exact ⟨L a, ⟨a, rfl⟩, hunit₂ a⟩
    · intro b
      refine ⟨R b, hunit₁ b, ?_⟩
      rintro f ⟨a, rfl⟩ x
      exact (hassoc a x b).symm
  · rintro ⟨S, hS, hC⟩
    classical
    choose F hFS hFe using hS
    choose G hGe hGC using hC
    -- Evaluating commutation at e identifies the two formulas for multiplication.
    have hFG (a b : A) : F a b = G b a := by
      calc
        F a b = F a (G b e) := congrArg (F a) (hGe b).symm
        _ = G b (F a e) := hGC b (F a) (hFS a) e
        _ = G b a := congrArg (G b) (hFe a)
    refine ⟨fun a b => F a b, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c
      calc
        F (F a b) c = G c (F a b) := hFG (F a b) c
        _ = F a (G c b) := (hGC c (F a) (hFS a) b).symm
        _ = F a (F b c) := congrArg (F a) (hFG b c).symm
    · intro a b c
      calc
        F (a + b) c = G c (a + b) := hFG (a + b) c
        _ = G c a + G c b := (G c).map_add a b
        _ = F a c + F b c := congrArg₂ (· + ·) (hFG a c).symm (hFG b c).symm
    · intro a b c
      exact (F a).map_add b c
    · intro a
      exact (hFG e a).trans (hGe a)
    · exact hFe
