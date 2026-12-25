import OMAStatements.S_arxiv_2301_11369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_11369.main := by
  rintro q hq l1 l2 f g ⟨f1, f2, f3, f4, f5, f6, -⟩ ⟨g1, g2, g3, g4, g5, g6, -⟩ h0 a b
  have hc : q ≠ 0 ∧ (q : ℂ) ^ 2 + q ≠ 0 ∧ (q : ℂ) ^ 2 + q + 1 ≠ 0 := by
    refine ⟨by omega, ?_, ?_⟩ <;> norm_cast <;> positivity
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
  intro hab
  symm
  rcases a with _ | a <;> rcases b with _ | b <;> [exact h0.symm;
    rcases b.eq_zero_or_pos with rfl | hb <;> [have := f5; have := f6 b hb]; omega;
    rcases a.eq_zero_or_pos with rfl | ha <;>
      [rcases b.eq_zero_or_pos with rfl | hb <;> [have := f1; have := f2 b hb];
       rcases (by omega : a < b ∨ a = b) with h | rfl <;> [have := f4 a b ha h; have := f3 _ ha]]]
  all_goals simpa (disch := omega) [*] using this
