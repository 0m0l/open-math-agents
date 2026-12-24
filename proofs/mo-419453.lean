import OMAStatements.S_mo_419453

/-!
Source: https://mathoverflow.net/questions/419453
Credit: @Kay0k1

Numerical rank-three plane moduli: classify all integral Chern pairs with zero expected dimension 6c2 - 2c1² - 8. This excludes rigid expected dimension, not a construction of a fine space.
-/

open OMA.S_mo_419453

theorem OMA.solution : type_of% @OMA.S_mo_419453.main := by
  intro a b h
  have hr : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hr with r | r | r
  · have e : a = 3*(a/3) := by omega
    rw [e] at h
    ring_nf at h
    omega
  · have e : a = 3*(a/3)+1 := by omega
    rw [e] at h
    ring_nf at h
    omega
  · have e : a = 3*(a/3)+2 := by omega
    rw [e] at h
    ring_nf at h
    omega
