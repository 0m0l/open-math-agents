import OMAStatements.S_mo_344894
import Mathlib

/-!
Let d = det P, which is nonzero. By divisibility each T i is d • T' i. Take S = adj(P) T'.
Then P S = (P adj(P)) T' = (d • 1) T' = d • T' = T.
-/

theorem OMA.solution : type_of% @OMA.S_mo_344894.main := by
  intro R M _ _ _ n P hP hdiv T
  have hT : ∀ i, ∃ S : M, T i = P.det • S := fun i => hdiv _ hP (T i)
  choose T' hT' using hT
  refine ⟨fun i => ∑ j, P.adjugate i j • T' j, ?_⟩
  funext i
  have key : ∑ j, P i j • ∑ k, P.adjugate j k • T' k = ∑ k, (P * P.adjugate) i k • T' k := by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  show T i = ∑ j, P i j • ∑ k, P.adjugate j k • T' k
  rw [key, Matrix.mul_adjugate, hT' i, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Matrix.one_apply_ne' hb]
  · simp
