import OMAStatements.S_oeis_a229827

/-!
Sun's A229827(ii), statement #17522, first disproved in #63832 using a cubic.
The linear polynomial `2X` already fails on the arithmetic progression {0,1,2}.

For an affine map the constant term cancels in all label differences. The product of
the three differences detects a collision. Adding and subtracting those products for
the two cyclic orders isolates the midpoint condition and the three exceptional slopes.
-/

namespace A229827

variable {K : Type*} [Field K]

end A229827

open Polynomial
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a229827.main) := by
  intro H
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let A : Finset (ZMod 11) := {0,1,2}
  let P : (ZMod 11)[X] := X + X
  obtain ⟨f, hf⟩ := H (ZMod 11) (Or.inr ⟨inferInstance, by decide⟩) 3 (by decide)
    A (by decide) P (by
      intro p hp hc
      have := CharP.eq (ZMod 11) hc (ZMod.charP 11)
      subst p
      exact lt_of_le_of_lt (natDegree_add_le _ _) (by simp)) (by
      intro c e
      have := congrArg (fun q : (ZMod 11)[X] => q.coeff 1) e
      norm_num [P] at this
      exact (by decide : (2 : ZMod 11) ≠ -1) this)
  have bad : ∀ g : Fin 3 ≃ A, ¬ Function.Injective (fun i : Fin 3 =>
      (g i).val + (g i).val + (g ⟨(i.val+1)%3, by omega⟩).val) := by decide
  exact bad f (by simpa [P] using hf)
