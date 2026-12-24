import OMAStatements.S_mo_439466

/-!
Source: https://mathoverflow.net/questions/439466
Credit: @Kay0k1

Rank-two integral intersection forms: the hyperbolic and odd split forms cannot be identified even up to sign by any surjective coordinate change. This parity test is an obstruction, not a general diffeomorphism algorithm.
-/

open OMA.S_mo_439466

theorem OMA.solution : type_of% @OMA.S_mo_439466.main := by
  intro F hf ε he h
  obtain ⟨v,hv⟩ := hf (1,0)
  specialize h v
  rw [hv, mul_assoc] at h
  norm_num at h
  omega
