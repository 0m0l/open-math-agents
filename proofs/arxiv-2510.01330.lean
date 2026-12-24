import OMAStatements.S_arxiv_2510_01330
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_01330.main := by
  intro g p hg hp hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  constructor
  · intro h
    rcases Nat.lt_or_ge p 7 with h7 | h7
    · interval_cases p
      · exfalso
        have : 2 * (g - 1) = 2 * g := h.symm
        omega
      · exfalso; norm_num at hp
      · refine ⟨?_, rfl⟩
        have : 2 * g = 4 * (g - 1) := h
        omega
      · exfalso; norm_num at hp
    · exfalso
      have h6 : 6 * (g - 1) ≤ (p - 1) * (g - 1) := Nat.mul_le_mul (by omega) le_rfl
      omega
  · rintro ⟨rfl, rfl⟩
    norm_num
