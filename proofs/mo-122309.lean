import OMAStatements.S_mo_122309
import Mathlib

-- Problem: mo-122309
-- Upstream: https://mathoverflow.net/questions/122309
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_122309

theorem OMA.solution : type_of% @OMA.S_mo_122309.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S a n z b m w η ε assoc ident inv hs ha hn sec
    refine ⟨fun x => congrArg η (sec (ε x)), ?_⟩
    intro x
    constructor
    · refine ⟨ε x, a (n (η (ε x))) x, ?_, ?_⟩
      · rw [← assoc, (inv _).1, (ident _).2]
      · rw [ha, hn, sec, (hs _).1]
    · intro s t k l h hk hl
      have e := congrArg ε h
      rw [ha, ha, sec, sec, hk, hl, (hs _).2, (hs _).2] at e
      subst t
      have d := congrArg (a (n (η s))) h
      rw [← assoc, ← assoc, (inv _).2, (ident _).2, (ident _).2] at d
      exact ⟨rfl, d⟩
  · intro R N mul one act unit
    constructor
    · rintro ⟨r, rs, y⟩
      simp [extraDeg, barFace, unit]
    · rintro k ⟨r, rs, y⟩ h
      cases rs with
      | nil => exact (h rfl).elim
      | cons s ss =>
        cases k with
        | zero => simp [extraDeg, barFace, listMulAt]
        | succ k =>
          simp only [extraDeg, barFace, List.length_cons, Nat.succ_lt_succ_iff]
          split
          · rfl
          · rw [popLast]
            cases popLast (s :: ss) with
            | none => rfl
            | some p => cases p; rfl
  · intro R mul one assoc unit
    refine ⟨fun r => ⟨(unit r).2, (unit r).1⟩, ?_, ?_⟩
    · intro x
      exact ⟨(assoc _ _ _).symm, assoc _ _ _, (assoc _ _ _).symm⟩
    · intro f x
      simp only [hhBound12, hhBound1, cycFace1_0, cycFace1_1, cycFace2_0,
        cycFace2_1, cycFace2_2, assoc]
      omega
  · intro R mul one assoc unit
    refine ⟨⟨(unit one).1, (unit one).1⟩, ?_, ?_⟩
    · rintro u u' v v' ⟨hu, hu'⟩ ⟨hv, hv'⟩
      constructor
      · rw [assoc, ← assoc v, hv, (unit _).1, hu]
      · rw [assoc, ← assoc u', hu', (unit _).1, hv']
    · intro u v w hv hw
      calc
        v = mul v one := (unit v).2.symm
        _ = mul v (mul u w) := congrArg (mul v) hw.1.symm
        _ = w := by rw [← assoc, hv.2, (unit _).1]
