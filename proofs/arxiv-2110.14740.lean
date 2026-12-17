import OMAStatements.S_arxiv_2110_14740
import Mathlib

namespace OMA.Aux2110
open OMA.S_arxiv_2110_14740

theorem HV (K : Type) [Field K] (ℓ : ℕ) : H K ℓ * V K ℓ = Jb K (ℓ + 1) := by
  ext i j
  simp only [Matrix.mul_apply, H, V, Jb, Matrix.of_apply]
  by_cases hij : (j : ℕ) = (i : ℕ) + 1
  · have hi : (i : ℕ) < ℓ := by have := j.2; omega
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin ℓ)]
    · simp [hij]
    · intro k _ hk
      have hne : (i : ℕ) ≠ (k : ℕ) := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : (i : ℕ) = (k : ℕ)
    · have hne : ¬ (j : ℕ) = (k : ℕ) + 1 := by omega
      simp [hne]
    · simp [h1]

theorem VH (K : Type) [Field K] (ℓ : ℕ) : V K ℓ * H K ℓ = Jb K ℓ := by
  ext i j
  simp only [Matrix.mul_apply, H, V, Jb, Matrix.of_apply]
  by_cases hij : (j : ℕ) = (i : ℕ) + 1
  · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, by have := i.2; omega⟩ : Fin (ℓ + 1))]
    · simp [hij]
    · intro k _ hk
      have hne : ¬ (k : ℕ) = (i : ℕ) + 1 := fun h => hk (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : (k : ℕ) = (i : ℕ) + 1
    · have hne : ¬ (k : ℕ) = (j : ℕ) := by omega
      simp [hne]
    · simp [h1]

end OMA.Aux2110

open OMA.Aux2110 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14740.main := by
  intro K _ ℓ
  have h1 := HV K ℓ
  have h2 := VH K ℓ
  refine ⟨⟨h1, h2⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.one_mul, Matrix.mul_one, h1, h2, and_self]
