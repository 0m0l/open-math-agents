import Mathlib

/-!
# A square matrix over any field is congruent to its transpose

Source: https://mathoverflow.net/questions/21544

The question recalls that a square matrix is similar to its transpose over any field, and that in
the same way a square matrix is congruent to its transpose (Yip and Ballantine, Đoković and
Ikramov, Horn and Sergeichuk), and it asks for an elementary proof of that congruence result.
We state the result: for every field `F`, every `n` and every `A : Matrix (Fin n) (Fin n) F`
there is an invertible matrix `P` with `Pᵀ * A * P = Aᵀ`.
-/

namespace OMA.S_mo_21544

theorem main : ∀ (F : Type) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P ∧ P.transpose * A * P = A.transpose := by
  sorry

end OMA.S_mo_21544
