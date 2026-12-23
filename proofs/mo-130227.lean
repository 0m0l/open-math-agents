import OMAStatements.S_mo_130227
import Mathlib

/-! Counterexample in dimension `d = 3` with `p = 0`, as in the merged proof. The 13-point set
`Xs` contains exactly one point of each pair `{v, -v}` (`v ≠ 0`) and not `0`, but contains no affine
plane `{x | a ⬝ x = b}` (`a ≠ 0`). All three facts are finite checks done by `decide`. -/

def Xs : Finset (Fin 3 → ZMod 3) :=
  {![1, 2, 1], ![2, 1, 1], ![1, 0, 1], ![1, 1, 0], ![0, 1, 0], ![1, 2, 0], ![1, 1, 2],
    ![1, 0, 0], ![0, 1, 2], ![1, 0, 2], ![0, 0, 1], ![1, 1, 1], ![0, 1, 1]}

theorem OMA.solution : type_of% @OMA.S_mo_130227.main := fun h => by
  obtain ⟨a, b, ha, hab⟩ := h 3 (by norm_num) 0 Xs (by decide) (by decide)
  obtain ⟨x, hx, hxX⟩ := (by decide : ∀ a : Fin 3 → ZMod 3, a ≠ 0 → ∀ b : ZMod 3, ∃ x : Fin 3 → ZMod 3, ∑ i, a i * x i = b ∧ x ∉ Xs) a ha b
  exact hxX (hab x hx)
