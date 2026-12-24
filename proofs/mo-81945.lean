import OMAStatements.S_mo_81945

-- Problem: mo-81945
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace TwoByTwo

variable {R : Type} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R)

lemma charpoly_eq :
    A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  · exact Matrix.charpoly_fin_two A

lemma charpoly_eq_of_trace_det (ht : A.trace = B.trace) (hd : A.det = B.det) :
    A.charpoly = B.charpoly := by
  rw [charpoly_eq A, charpoly_eq B, ht, hd]

lemma trace_sq : (A ^ 2).trace = A.trace ^ 2 - 2 * A.det := by
  simp only [sq, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

lemma det_eq_of_traces {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (M N : Matrix (Fin 2) (Fin 2) K) (ht : M.trace = N.trace)
    (hs : (M ^ 2).trace = (N ^ 2).trace) : M.det = N.det := by
  rw [trace_sq M, trace_sq N, ht] at hs
  exact mul_left_cancel₀ h2 (sub_right_inj.mp hs)

end TwoByTwo

open TwoByTwo in
theorem OMA.solution : type_of% @OMA.S_mo_81945.main := by
  refine ⟨fun _ _ A => charpoly_eq A, fun _ _ A B => charpoly_eq_of_trace_det A B,
    fun _ _ A => trace_sq A, ?_⟩
  intro K _ h2 A B ht hs
  have hd := det_eq_of_traces h2 A B ht hs
  exact ⟨hd, charpoly_eq_of_trace_det A B ht hd⟩
