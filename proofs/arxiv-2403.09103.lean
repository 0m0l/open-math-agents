import OMAStatements.S_arxiv_2403_09103
import Mathlib

open Quaternion in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_09103.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h := hx (star x)
    rw [Quaternion.self_mul_star, Quaternion.re_coe] at h
    exact Quaternion.normSq_eq_zero.mp h
  · intro x y
    simp only [Quaternion.re_mul]
    ring
  · intro r x y
    rw [star_add, Quaternion.star_smul]
  · intro x
    exact star_star x
  · intro x y
    exact star_mul x y
  · intro x
    exact Quaternion.re_star x
