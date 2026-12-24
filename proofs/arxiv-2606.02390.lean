import OMAStatements.S_arxiv_2606_02390
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02390.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [OMA.S_arxiv_2606_02390.R2, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    norm_num
  · simp only [OMA.S_arxiv_2606_02390.R3, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    norm_num
  · rfl
  · simp only [OMA.S_arxiv_2606_02390.T1, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    norm_num
  · simp only [OMA.S_arxiv_2606_02390.T9, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    norm_num
  · simp only [OMA.S_arxiv_2606_02390.T25, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    norm_num
  · simp only [OMA.S_arxiv_2606_02390.T49, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    norm_num
