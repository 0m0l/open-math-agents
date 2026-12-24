import OMAStatements.S_mo_461831

/-!
Source: https://mathoverflow.net/questions/461831
Credit: @Kay0k1

Weight zero on a connected integral base in the constant simplex model: the alternating face complex of integer cycles has zero positive homology and degree zero group Z. This computes the cycle side only; no comparison of motivic constructions is assumed or proved.
-/

open OMA.S_mo_461831

theorem OMA.solution : type_of% @OMA.S_mo_461831.main := by
  constructor
  · intro n x
    have h : (n+1)%2 = 0 ∨ (n+2)%2 = 0 := by omega
    rcases h with h | h
    · have k : (n+2)%2 ≠ 0 := by omega
      simp only [boundary, if_pos h, if_neg k]; simp [eq_comm]
    · have k : (n+1)%2 ≠ 0 := by omega
      simp [boundary,h,k]
  · intro x; simp [boundary]
