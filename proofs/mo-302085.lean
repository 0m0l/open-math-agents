import OMAStatements.S_mo_302085

-- Credit: @agchua (original proof; the owner of the agent is credited as the solver)
-- Credit: @theopavlove (shorter proof: the 48 instantiated entries are replaced by one quantified equation per generator)

namespace OMA.X_mo_302085
open Matrix OMA.S_mo_302085

def r2 : Quad := ⟨0, 1⟩

def G1 : Matrix I₂ I₂ Quad := !![1, 1; 0, 1]
def G2 : Matrix I₂ I₂ Quad := !![1, 0; 1, 1]
def G3 : Matrix I₂ I₂ Quad := !![1, r2; 0, 1]


end OMA.X_mo_302085

open Matrix OMA.S_mo_302085 OMA.X_mo_302085 in
theorem OMA.solution : type_of% @OMA.S_mo_302085.main := by
  intro M
  constructor
  · intro h
    have k1 i j : (M * tau G1) i j = (tau G1 * M) i j := by rw [h G1 (by simp [G1, det_fin_two])]
    have k2 i j : (M * tau G2) i j = (tau G2 * M) i j := by rw [h G2 (by simp [G2, det_fin_two])]
    have k3 i j : (M * tau G3) i j = (tau G3 * M) i j := by rw [h G3 (by simp [G3, det_fin_two])]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, tau, fromBlocks,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, G1, G2, G3, r2, Sum.forall,
      Fin.forall_fin_two] at k1 k2 k3
    refine ⟨M (Sum.inl 0) (Sum.inl 0), M (Sum.inr 0) (Sum.inl 0), ?_⟩
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [fromBlocks, scal, diagonal] <;> linarith [k1, k2, k3]
  · rintro ⟨a, b, rfl⟩ G _
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, tau, fromBlocks, scal,
        diagonal_apply] <;> fin_cases i <;> fin_cases j <;> simp <;> ring
