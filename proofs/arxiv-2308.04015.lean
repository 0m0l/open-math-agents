import OMAStatements.S_arxiv_2308_04015
import Mathlib

open OMA.S_arxiv_2308_04015

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2308_04015.main) := by
  intro h
  let μ : Fin 1 → ℕ := fun _ => 1
  have hedge : edgeCount μ = 1 := by simp [edgeCount, μ]
  let σ : Equiv.Perm (Fin (edgeCount μ)) := 1
  have hcyc : allCycleLengths σ = faceLengths μ := by
    simp [allCycleLengths, faceLengths, σ, hedge, μ]
  have hmain := h 1 1 μ le_rfl (fun _ => le_rfl) σ hcyc
  have hrr : RealRooted (hurwitz 1 μ σ) := hmain.1
  have hzero : hurwitz 1 μ σ = 0 := by
    classical
    unfold hurwitz
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ab hab => ?_)
    have hi : 0 < edgeCount μ + 2 * 1 + 1 - 2 := by omega
    have hlt := (Finset.mem_filter.mp hab).2.1 ⟨0, hi⟩
    have h1 : (ab ⟨0, hi⟩).1.val < (ab ⟨0, hi⟩).2.val := hlt
    omega
  have hI := hrr Complex.I (by simp [hzero])
  simp at hI
