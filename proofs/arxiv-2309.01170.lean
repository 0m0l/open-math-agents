import OMAStatements.S_arxiv_2309_01170
import Mathlib

open OMA.S_arxiv_2309_01170

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01170.main := by
  rintro n ⟨a, b, c⟩ ⟨a', b', c'⟩ s _ h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i; simp [multiply, dilate]; ring
  · funext i; simp [multiply, dilate]; ring
  · simp [multiply, dilate] at h ⊢
    have e : (∑ x, a x * (-(s * b x) + s * b' x) - ∑ x, (-(s * a x) + s * a' x) * b x)
        = -s * ∑ x, (-(a x * b' x) + a' x * b x) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    linear_combination 2 * e + (s ^ 2 - s) * h
