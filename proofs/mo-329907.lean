import OMAStatements.S_mo_329907

/-!
Credit: @Kay0k1 for the Lean statement of this special case of MathOverflow 329907.
Source: https://mathoverflow.net/questions/329907

For positive genus, evaluating the given formula at the proposed bound B forces the value to be at least B+1. At genus zero the function vanishes. This only concerns the stated ray of divisors.
-/

theorem OMA.solution : type_of% @OMA.S_mo_329907.main := by
  intro g h hh
  constructor
  · rintro ⟨B, hB⟩
    by_contra hg
    have hle := hB B
    rw [hh] at hle
    have hpos : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hg
    have := Nat.mul_le_mul_right (B + 1) hpos
    omega
  · rintro rfl
    exact ⟨0, fun n => by simp [hh]⟩
