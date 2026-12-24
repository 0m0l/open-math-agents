import OMAStatements.S_mo_360738
open OMA.S_mo_360738

theorem OMA.solution : type_of% @OMA.S_mo_360738.main := by
  let F : (ℕ → Bool) → Str := fun x a i =>
    match a with
    | none => if i.2 then true else x i.1
    | some p => decide (i ∈ p.1)
  refine ⟨F, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro a
    apply continuous_pi
    rintro ⟨i, b⟩
    cases a with
    | some => exact continuous_const
    | none =>
      cases b
      · exact continuous_apply i
      · exact continuous_const
  · intro x pos neg hd
    refine ⟨fun n => some (pos, n), ?_, ?_⟩
    · intro n m h
      exact congrArg Prod.snd (Option.some.inj h)
    · intro n
      constructor
      · intro i hi
        simp [F, hi]
      · intro i hi
        have no : i ∉ pos := fun h => Finset.disjoint_left.mp hd h hi
        simp [F, no]
  · intro x y
    constructor
    · rintro ⟨e, he⟩
      have fixed : e none = none := by
        cases h : e none with
        | none => rfl
        | some p =>
          have all (n : ℕ) : (n, true) ∈ p.1 := by
            have eq := he none (n, true)
            simpa [F, h] using eq.symm
          have bound := Finset.le_sup (f := Prod.fst) (all (p.1.sup Prod.fst + 1))
          exact False.elim (Nat.not_succ_le_self _ bound)
      funext n
      have h := he none (n, false)
      rw [fixed] at h
      exact h
    · rintro rfl
      exact ⟨Equiv.refl _, fun _ _ => rfl⟩
