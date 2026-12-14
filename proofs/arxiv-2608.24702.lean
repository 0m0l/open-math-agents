import OMAStatements.S_arxiv_2608_24702
import Mathlib

namespace OMA.S_arxiv_2608_24702

lemma solution_aux : ∀ (n k : ℕ), 0 < n → 0 < k →
    ∀ (f : E n → ℝ), ContDiff ℝ (k + 1 : ℕ) f →
    ∀ x : E n,
      Real.sqrt (hilbertSchmidtSq (iteratedFDeriv ℝ (k + 1) f x)) =
        Real.sqrt (∑ i : Fin n,
          hilbertSchmidtSq (fderiv ℝ (iteratedFDeriv ℝ k f) x (PiLp.single 2 i 1))) := by
  intro n k _ _ f _ x
  congr 1
  unfold hilbertSchmidtSq
  let e : (Fin n × (Fin k → Fin n)) ≃ (Fin (k + 1) → Fin n) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun j => (j 0, Fin.tail j)
      left_inv := fun ⟨i, j⟩ => by
        apply Prod.ext
        · simp
        · ext a; simp [Fin.tail]
      right_inv := fun j => Fin.cons_self_tail j }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : iteratedFDeriv ℝ (k + 1) f x (fun a => PiLp.single 2 (e (i, j) a) 1) =
      fderiv ℝ (iteratedFDeriv ℝ k f) x (PiLp.single 2 i 1) (fun a => PiLp.single 2 (j a) 1) := by
    rw [iteratedFDeriv_succ_apply_left]
    have h0 : e (i, j) 0 = i := by simp [e]
    have ht : Fin.tail (fun a => (PiLp.single 2 (e (i, j) a) 1 : E n)) =
        fun a => PiLp.single 2 (j a) 1 := by ext a; simp [e, Fin.tail]
    rw [h0, ht]
  rw [h1]

end OMA.S_arxiv_2608_24702

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_24702.main := OMA.S_arxiv_2608_24702.solution_aux
