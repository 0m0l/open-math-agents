import OMAStatements.S_mo_497381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_497381.main := by
  intro L _ μ _ hmono
  unfold OMA.S_mo_497381.valuationDist
  constructor
  · rintro ⟨_, _, hzero, htri⟩
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hle : μ a ≤ μ b := hmono hab.le
      rcases hle.lt_or_eq with h | h
      · exact h
      · exfalso
        have := (hzero a b).1 (by rw [inf_eq_left.2 hab.le]; linarith)
        exact hab.ne this
    · intro a b c hac hbc
      have := htri a c b
      rw [inf_eq_left.2 hac, inf_comm c b, inf_eq_left.2 hbc] at this
      linarith
  · rintro ⟨hs, hineq⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      have h1 := hmono (inf_le_left : x ⊓ y ≤ x)
      have h2 := hmono (inf_le_right : x ⊓ y ≤ y)
      linarith
    · intro x y
      rw [inf_comm]; ring
    · intro x y
      constructor
      · intro h
        have h1 := hmono (inf_le_left : x ⊓ y ≤ x)
        have h2 := hmono (inf_le_right : x ⊓ y ≤ y)
        have e1 : μ (x ⊓ y) = μ x := by linarith
        have e2 : μ (x ⊓ y) = μ y := by linarith
        have k1 : x ⊓ y = x := by
          by_contra hne
          have := hs (lt_of_le_of_ne inf_le_left hne)
          linarith
        have k2 : x ⊓ y = y := by
          by_contra hne
          have := hs (lt_of_le_of_ne inf_le_right hne)
          linarith
        rw [← k1, k2]
      · rintro rfl
        rw [inf_idem]; ring
    · intro x y z
      have h := hineq (x ⊓ y) (y ⊓ z) y inf_le_right inf_le_left
      have h2 : μ (x ⊓ y ⊓ (y ⊓ z)) ≤ μ (x ⊓ z) :=
        hmono (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
      linarith

