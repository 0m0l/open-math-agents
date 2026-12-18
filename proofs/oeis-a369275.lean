import OMAStatements.S_oeis_a369275
import Mathlib

open Real

namespace A369275aux

lemma shift (y : ℝ) : sin (y + 2) + sin (y - 2) = 2 * sin y * cos 2 := by
  rw [sin_add, sin_sub]
  ring

lemma key (x : ℝ) (h0 : sin x < sin (x + 1))
    (h2 : sin (x + 2) < sin (x + 3))
    (h4 : sin (x + 4) < sin (x + 5)) : False := by
  have e1 := shift (x + 3)
  have e2 := shift (x + 2)
  ring_nf at e1 e2 h0 h2 h4
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr h2) cos_two_neg]

end A369275aux

theorem OMA.solution : type_of% @OMA.S_oeis_a369275.main := by
  intro k hk hk1
  obtain ⟨h0, -, h2, -⟩ := hk
  obtain ⟨-, -, -, g3⟩ := hk1
  apply A369275aux.key (k : ℝ) h0 h2
  push_cast at g3
  convert g3 using 2 <;> ring
