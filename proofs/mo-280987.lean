import OMAStatements.S_mo_280987

/-!
Source: https://mathoverflow.net/questions/280987
Credit: @Kay0k1

At a two-in two-out vertex over any field, the incidence variety is exactly the union of the two strand routings. This is the local resolution calculation, not a comparison of homology theories.
-/

theorem OMA.solution : type_of% @OMA.S_mo_280987.main := by
  intro K _ a b c d
  constructor
  · rintro ⟨h,k⟩
    have e : (a-c)*(a-d) = 0 := by linear_combination a*h - k
    rcases mul_eq_zero.mp e with u | u
    · left; exact ⟨sub_eq_zero.mp u, by linear_combination h-u⟩
    · right; exact ⟨sub_eq_zero.mp u, by linear_combination h-u⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> constructor <;> ring
