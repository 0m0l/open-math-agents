import OMAStatements.S_arxiv_2302_01156
import Mathlib

open OMA.S_arxiv_2302_01156 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_01156.main := by
  intro Ω _ μ _ T a n han hint hcov x y
  simp only [bandField]
  have h : ∀ ω, normalization a n * (∑ l ∈ Finset.Icc a n, T l x ω) *
      (normalization a n * ∑ l ∈ Finset.Icc a n, T l y ω) =
      normalization a n ^ 2 *
        ∑ l ∈ Finset.Icc a n, ∑ l' ∈ Finset.Icc a n, T l x ω * T l' y ω := by
    intro ω
    rw [← Finset.sum_mul_sum]
    ring
  simp_rw [h]
  rw [integral_const_mul]
  congr 1
  rw [integral_finset_sum _ (fun l _ => integrable_finset_sum _ (fun l' _ => hint l l' x y))]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [integral_finset_sum _ (fun l' _ => hint l l' x y)]
  simp only [hcov]
  rw [Finset.sum_ite_eq', if_pos hl]
