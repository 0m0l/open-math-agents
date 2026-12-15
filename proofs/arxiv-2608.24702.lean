import OMAStatements.S_arxiv_2608_24702
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2608.24702`: Hilbert–Schmidt norm of the next Fréchet derivative

Unfolding `hilbertSchmidtSq`, the squared Hilbert–Schmidt norm of `iteratedFDeriv ℝ (k + 1) f x`
sums over all `(k + 1)`-tuples `j : Fin (k + 1) → Fin n`. Splitting `j` into its head coordinate
`j 0 : Fin n` and tail `Fin.tail j : Fin k → Fin n` via `(Fin.consEquiv _).symm` identifies this
sum with the double sum over `i : Fin n` and `j' : Fin k → Fin n`. By `iteratedFDeriv_succ_apply_left`,
evaluating the `(k + 1)`-st Fréchet derivative at `(e_{j 0}, e_{j 1}, ..., e_{j k})` equals evaluating
`fderiv ℝ (iteratedFDeriv ℝ k f) x e_{j 0}` at `(e_{j 1}, ..., e_{j k})`, proving equality of the
expressions under `Real.sqrt`.
-/

namespace OMA.S_arxiv_2608_24702.ProofAux

private lemma main_proof : ∀ (n k : ℕ), 0 < n → 0 < k →
    ∀ (f : E n → ℝ), ContDiff ℝ (k + 1 : ℕ) f →
    ∀ x : E n,
      Real.sqrt (hilbertSchmidtSq (iteratedFDeriv ℝ (k + 1) f x)) =
        Real.sqrt (∑ i : Fin n,
          hilbertSchmidtSq (fderiv ℝ (iteratedFDeriv ℝ k f) x (PiLp.single 2 i 1))) := by
  intro n k _ _ f _ x
  congr 1
  unfold hilbertSchmidtSq
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => Fin n)).symm _ _ fun j => ?_
  exact congrArg (fun r : ℝ => r ^ 2) (iteratedFDeriv_succ_apply_left (fun a => PiLp.single 2 (j a) 1))

end OMA.S_arxiv_2608_24702.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_24702.main :=
  OMA.S_arxiv_2608_24702.ProofAux.main_proof
