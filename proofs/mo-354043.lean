import OMAStatements.S_mo_354043
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354043.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _ KY X hX; rw [hX, add_neg_cancel]
  · intro χOX d hχ ⟨c, hc⟩
    exact ⟨c, hc, by rw [hc, hχ]; omega, by omega⟩
  · decide
  · intro K _ h2 α p q mul σ
    refine ⟨by simp [σ], by ext <;> simp [σ, mul] <;> ring, ?_⟩
    constructor
    · intro hp
      have hsnd : -p.2 = p.2 := congrArg Prod.snd hp
      have h2p : (2 : K) * p.2 = 0 := by linear_combination -hsnd
      exact (mul_eq_zero.mp h2p).resolve_left h2
    · intro hp2; ext <;> simp [σ, hp2]
