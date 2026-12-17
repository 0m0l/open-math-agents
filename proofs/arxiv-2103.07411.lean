import OMAStatements.S_arxiv_2103_07411
import Mathlib

namespace OMA.P_arxiv_2103_07411

open Polynomial in
theorem exists_lin {k r : ℕ} (v : Fin r → Fin k → ℂ) (hv : ∀ i, v i ≠ 0) :
    ∃ c : Fin k → ℂ, ∀ i, ∑ j, c j * v i j ≠ 0 := by
  classical
  let f : Fin r → ℂ[X] := fun i => ∑ j : Fin k, C (v i j) * X ^ (j : ℕ)
  have hcoeff : ∀ i (j : Fin k), (f i).coeff j = v i j := by
    intro i j
    simp only [f, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h).symm
    · simp
  have hf : ∀ i, f i ≠ 0 := by
    intro i h
    apply hv i
    funext j
    rw [← hcoeff i j, h]
    simp
  have hP : (∏ i, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)
  obtain ⟨t, ht⟩ : ∃ t : ℂ, (∏ i, f i).eval t ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hP
    apply Polynomial.funext
    intro s
    rw [h s]
    simp
  refine ⟨fun j => t ^ (j : ℕ), fun i => ?_⟩
  rw [eval_prod, Finset.prod_ne_zero_iff] at ht
  have := ht i (Finset.mem_univ _)
  simp only [f, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at this
  simpa [mul_comm] using this

open MvPolynomial in
theorem solution_main : type_of% @OMA.S_arxiv_2103_07411.main := by
  intro m n r d e x y hx hy
  obtain ⟨a, ha⟩ := exists_lin x hx
  obtain ⟨b, hb⟩ := exists_lin y hy
  let L : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ j, C (a j) * X (Sum.inl j)
  let M : MvPolynomial (Fin (m + 1) ⊕ Fin (n + 1)) ℂ :=
    ∑ j, C (b j) * X (Sum.inr j)
  refine ⟨L ^ d * M ^ e, ?_, ?_⟩
  · have hL : L.IsWeightedHomogeneous OMA.S_arxiv_2103_07411.blockWeight (1, 0) :=
      IsWeightedHomogeneous.sum _ _ _ (fun j _ =>
        (isWeightedHomogeneous_X ℂ _ (Sum.inl j)).C_mul _)
    have hM : M.IsWeightedHomogeneous OMA.S_arxiv_2103_07411.blockWeight (0, 1) :=
      IsWeightedHomogeneous.sum _ _ _ (fun j _ =>
        (isWeightedHomogeneous_X ℂ _ (Sum.inr j)).C_mul _)
    have := (hL.pow d).mul (hM.pow e)
    convert this using 1
    simp
  · intro i
    simp only [L, M, map_mul, map_pow, map_sum, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (pow_ne_zero _ (ha i)) (pow_ne_zero _ (hb i))

end OMA.P_arxiv_2103_07411

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07411.main :=
  OMA.P_arxiv_2103_07411.solution_main
