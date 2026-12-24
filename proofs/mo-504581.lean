import OMAStatements.S_mo_504581
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_504581.main := by
  intro L _ s D hs hD hI hP hF
  obtain ⟨x, hx, hm⟩ := hF
  have hsx : ∀ n, s n < x := by
    intro n
    by_contra h
    obtain ⟨k, hk⟩ := hI n x (not_lt.mp h)
    exact hx (hk ▸ hD k)
  obtain ⟨y, hy, hz⟩ := hP x (hsx 0)
  refine ⟨y, x, hm y hy, hx, hy, ?_, hz⟩
  intro n
  exact lt_of_lt_of_le (hs (Nat.lt_succ_self n)) (hz _ (hsx (n+1)))
