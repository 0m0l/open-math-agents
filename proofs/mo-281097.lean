import OMAStatements.S_mo_281097
import Mathlib

-- f(a, s, u; b, t, v) = (a, b mod 2, u) is onto and g is the first projection, onto as well. The
-- point (0, 1, 0) lies in P, but every image of P × P has second coordinate b mod 2 with b = 0.
-- Same construction as the merged proof.

open OMA.S_mo_281097

theorem OMA.solution : type_of% @OMA.S_mo_281097.main := by
  refine ⟨AddMonoidHom.mk' (fun z => (z.1.1, (z.2.1 : ZMod 2), z.1.2.2)) (by simp), .fst _ _, fun ⟨a, s, u⟩ => ⟨((a, 0, u), (s.val, 0, 0)), by simp⟩, fun x => ⟨(x, 0), rfl⟩, fun h => ?_⟩
  have : ((0, 1, 0) : T) ∈ P := rfl
  rw [← h] at this
  obtain ⟨⟨x, y⟩, ⟨-, hy : y.1 = 0⟩, he⟩ := this
  simpa [hy] using congrArg (·.2.1) he
