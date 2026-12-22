import OMAStatements.S_mo_142425

open OMA.S_mo_142425

namespace OMA.P_mo_142425

theorem iff2 (P : CohomologyProfile) (m : Int) :
    ModuleRegular P m ↔
      SheafRegular P m ∧
      (∀ d : Int, d > m → P.dimH 0 d = 0) ∧
      (∀ d : Int, d ≥ m → P.dimH 1 d = 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro j hj d hd
      rw [P.serre_comparison j hj d]
      exact h (j + 1) d (by omega)
    · intro d hd
      exact h 0 d (by omega)
    · intro d hd
      exact h 1 d (by omega)
  · intro ⟨hs, h0, h1⟩ i d hd
    cases i with
    | zero => exact h0 d (by omega)
    | succ i =>
      cases i with
      | zero => exact h1 d (by omega)
      | succ k =>
        have e := P.serre_comparison (k + 1) (by omega) d
        have z := hs (k + 1) (by omega) d (by omega)
        rw [← e]
        exact z

def prof (r : Int) : CohomologyProfile where
  dimH := fun i d => if i = 1 ∧ d = r - 1 then 1 else if i = 2 ∧ d = -1 then 1 else 0
  dimSheafH := fun j d => if j = 0 ∧ d = r - 1 then 1 else if j = 1 ∧ d = -1 then 1 else 0
  dimMod := fun _ => 0
  serre_comparison := by
    intro j hj d
    show (if j = 0 ∧ d = r - 1 then 1 else if j = 1 ∧ d = -1 then 1 else 0)
      = (if j + 1 = 1 ∧ d = r - 1 then 1 else if j + 1 = 2 ∧ d = -1 then 1 else 0)
    rw [if_neg (show ¬(j = 0 ∧ d = r - 1) by omega),
      if_neg (show ¬(j + 1 = 1 ∧ d = r - 1) by omega)]
    by_cases h : j = 1 ∧ d = -1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  exact_euler := by
    intro d
    show (if (0:Nat) = 1 ∧ d = r - 1 then 1 else if (0:Nat) = 2 ∧ d = -1 then 1 else 0)
      + (if (0:Nat) = 0 ∧ d = r - 1 then 1 else if (0:Nat) = 1 ∧ d = -1 then 1 else 0)
      = 0 + (if (1:Nat) = 1 ∧ d = r - 1 then 1 else if (1:Nat) = 2 ∧ d = -1 then 1 else 0)
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases h : d = r - 1
    · rw [if_pos ⟨rfl, h⟩, if_pos ⟨rfl, h⟩]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end OMA.P_mo_142425

open OMA.P_mo_142425 in
theorem OMA.solution : type_of% @OMA.S_mo_142425.main := by
  refine ⟨?_, fun P m => iff2 P m, ?_, ?_, ?_⟩
  · intro P m h
    exact ((iff2 P m).1 h).1
  · intro P h0 h1 m
    rw [iff2 P m]
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, fun d _ => h0 d, fun d _ => h1 d⟩
  · intro P r
    refine ⟨fun m => Iff.rfl, ?_⟩
    intro h m hm hreg
    have z := hreg 1 (r - 1) (by omega)
    have hlt : r - 1 < r := by omega
    change (if r - 1 < r then P.dimSheafH 0 (r - 1) else 0) = 0 at z
    rw [if_pos hlt] at z
    exact h z
  · intro r hr
    refine ⟨prof r, ?_, ?_, ?_, ?_⟩
    · intro j hj d hd
      show (if j = 0 ∧ d = r - 1 then 1 else if j = 1 ∧ d = -1 then 1 else 0) = 0
      rw [if_neg (by omega), if_neg (by omega)]
    · intro h
      have z := h 1 (by omega) (-1) (by omega)
      change (if (1:Nat) = 0 ∧ (-1:Int) = r - 1 then 1
        else if (1:Nat) = 1 ∧ (-1:Int) = -1 then 1 else 0) = 0 at z
      rw [if_neg (by omega), if_pos ⟨rfl, rfl⟩] at z
      exact absurd z (by omega)
    · intro i d hd
      show (if i = 1 ∧ d = r - 1 then 1 else if i = 2 ∧ d = -1 then 1 else 0) = 0
      rw [if_neg (by omega), if_neg (by omega)]
    · intro m hm h
      have z := h 1 (r - 1) (by omega)
      change (if (1:Nat) = 1 ∧ r - 1 = r - 1 then 1
        else if (1:Nat) = 2 ∧ r - 1 = -1 then 1 else 0) = 0 at z
      rw [if_pos ⟨rfl, rfl⟩] at z
      exact absurd z (by omega)
