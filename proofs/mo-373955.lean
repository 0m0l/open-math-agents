import OMAStatements.S_mo_373955

open OMA.S_mo_373955

theorem OMA.solution : type_of% @OMA.S_mo_373955.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g n
    unfold logCanDeg
    constructor <;> omega
  · intro G E V n _
    unfold arithGenus
    ring
  · intro G E V hV hE
    unfold arithGenus
    omega
  · intro g val
    unfold logCanDeg
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · intro V0 step h0 hstep
    by_contra! h
    have bound : ∀ k ≤ V0, step k + k ≤ V0 := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk
        have hprev : k ≤ V0 := by omega
        have hbound := ih hprev
        have hlt := (hstep k (h k hprev)).1
        omega
    have hlast := bound V0 (Nat.le_refl V0)
    have hlarge := h V0 (Nat.le_refl V0)
    omega
