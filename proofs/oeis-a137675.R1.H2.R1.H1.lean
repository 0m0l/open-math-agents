import OMAReductions.R_oeis_a137675_R1_H2_R1
import Mathlib

/-!
Step `oeis-a137675.R1.H2.R1.H1`: the single prime `p = 10007`.

Witnesses `a, b, c, d = 14, 26, 29, 34` (so `24 * d = 816 < 10007`):
`10007 ∓ 84 = 9923, 10091`, `10007 ∓ 156 = 9851, 10163`, `10007 ∓ 174 = 9833, 10181`,
`10007 ∓ 204 = 9803, 10211` are all prime.
-/

theorem OMA.solution : OMA.R_oeis_a137675_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a137675_R1_H2_R1.H1
  intro p _ _ hp
  subst hp
  refine ⟨14, 26, 29, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_⟩ <;>
  first
    | (unfold OMA.S_oeis_a137675.SymPrime; exact ⟨by norm_num, by norm_num⟩)
    | (simp only [OMA.S_oeis_a137675.SymPrime]; norm_num)
    | exact ⟨by norm_num, by norm_num⟩
