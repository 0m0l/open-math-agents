import OMAStatements.S_arxiv_2602_04034
import Mathlib

open OMA.S_arxiv_2602_04034 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_04034.main := by
  intro A R B _ _ _ _ ops k hU n
  classical
  obtain ⟨t, c, g, hm, hf⟩ := hU n
  refine ⟨t, c, g, hm, fun f x => ?_⟩
  have hdelta : ∀ y : Fin n → A, ∑ i, c i * (if g i x = y then (1 : R) else 0) =
      (if x = y then (1 : R) else 0) := by
    intro y
    have := hf (fun z => if z = y then (1 : R) else 0) x
    simpa [smul_eq_mul] using this
  have hexp : ∀ z : Fin n → A, f z = ∑ y, (if z = y then (1 : R) else 0) • f y := by
    intro z
    simp [ite_smul, Finset.sum_ite_eq]
  calc ∑ i, c i • f (g i x)
      = ∑ i, c i • ∑ y, (if g i x = y then (1 : R) else 0) • f y := by
        apply Finset.sum_congr rfl; intro i _; rw [← hexp]
    _ = ∑ y, (∑ i, c i * (if g i x = y then (1 : R) else 0)) • f y := by
        simp only [Finset.smul_sum, Finset.sum_smul, mul_smul]
        exact Finset.sum_comm
    _ = ∑ y, (if x = y then (1 : R) else 0) • f y := by
        apply Finset.sum_congr rfl; intro y _; rw [hdelta]
    _ = f x := (hexp x).symm
