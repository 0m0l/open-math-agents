import OMAStatements.S_arxiv_2111_04401
import Mathlib

open Finset Set Function

namespace OMA.P_arxiv_2111_04401

theorem tsupport_sub_aux {n : ℕ} (B : Fin n → ℝ → ℝ) (s : Finset (Fin n)) (g : ℝ → ℝ)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = ∑ i ∈ s, B i x) :
    tsupport ((Set.Icc 0 1).indicator g) ⊆
      ⋃ i ∈ (↑s : Set (Fin n)), tsupport ((Set.Icc 0 1).indicator (B i)) := by
  apply closure_minimal _ (s.finite_toSet.isClosed_biUnion (fun i _ => isClosed_tsupport _))
  intro x hx
  rw [Function.mem_support] at hx
  by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hxI, hg x hxI] at hx
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    refine Set.mem_iUnion₂.2 ⟨i, hi, subset_tsupport _ ?_⟩
    rw [Function.mem_support, Set.indicator_of_mem hxI]
    exact hne
  · exact absurd (Set.indicator_of_notMem hxI _) hx

theorem solution_main : type_of% @OMA.S_arxiv_2111_04401.main := by
  intro n m cells B smooth _hcells hP hC hsum
  simp only [OMA.S_arxiv_2111_04401.partitionWeight, OMA.S_arxiv_2111_04401.PolynomialOnCells] at hP ⊢
  choose P hPj using hP
  have hQ : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      1 - ∑ i ∈ smooth, B i x = ∑ i ∈ smoothᶜ, B i x := by
    intro x hx
    rw [← hsum x hx, ← Finset.sum_add_sum_compl smooth (fun i => B i x)]
    ring
  have hCB : ContDiffOn ℝ 1 (fun x => ∑ i ∈ smooth, B i x) (Set.Icc 0 1) :=
    ContDiffOn.sum (fun i hi => hC i hi)
  refine ⟨hCB, contDiffOn_const.sub hCB, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨∑ i ∈ smooth, P i j, ?_⟩
    intro x hx
    dsimp only
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl (fun i _ => hPj i j hx)
  · intro j
    refine ⟨1 - ∑ i ∈ smooth, P i j, ?_⟩
    intro x hx
    dsimp only
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum]
    exact congrArg (fun t => 1 - t)
      (Finset.sum_congr rfl (fun i _ => hPj i j hx))
  · exact tsupport_sub_aux B smooth _ (fun x _ => rfl)
  · exact tsupport_sub_aux B smoothᶜ _ hQ
  · intro x _
    ring

end OMA.P_arxiv_2111_04401

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04401.main :=
  OMA.P_arxiv_2111_04401.solution_main
