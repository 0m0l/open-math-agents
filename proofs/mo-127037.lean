import OMAStatements.S_mo_127037

/-!
Source: https://mathoverflow.net/questions/127037
Credit: @Kay0k1

Two-puncture projective line model: compute degree zero and degree one of the Laurent polynomial de Rham complex in the dlog basis. The Euler differential has kernel the constants and image exactly residue zero, so the constant log subcomplex computes both groups. No general comparison theorem for singular divisors.
-/

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_127037.main := by
  intro a
  constructor
  · constructor
    · intro h k hk
      exact (mul_eq_zero.mp (h k)).resolve_left (by exact_mod_cast hk)
    · intro h k
      by_cases hk : k = 0
      · simp [hk]
      · rw [h k hk, mul_zero]
  · constructor
    · rintro ⟨b,h⟩
      simpa using (h 0).symm
    · intro h
      refine ⟨Finsupp.onFinset a.support (fun k => a k / (k : ℂ)) ?_, ?_⟩
      · intro k hk
        exact Finsupp.mem_support_iff.mpr (fun e => hk (by simp [e]))
      · intro k
        change (k : ℂ) * (a k / (k : ℂ)) = a k
        by_cases hk : k = 0
        · simp [hk,h]
        · exact mul_div_cancel₀ _ (by exact_mod_cast hk)
