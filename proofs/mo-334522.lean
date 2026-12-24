import OMAStatements.S_mo_334522
import Mathlib

private lemma odd_hodge_split (r : ℕ) (h : ℕ → ℕ → ℕ) (hsym : ∀ p q : ℕ, h p q = h q p) :
    ∑ p ∈ Finset.range (2 * r + 2), h p (2 * r + 1 - p) =
      2 * ∑ p ∈ Finset.range (r + 1), h p (2 * r + 1 - p) := by
  have hadd : ∑ p ∈ Finset.range (2 * r + 2), h p (2 * r + 1 - p) =
      (∑ p ∈ Finset.range (r + 1), h p (2 * r + 1 - p)) +
      (∑ j ∈ Finset.range (r + 1), h (r + 1 + j) (2 * r + 1 - (r + 1 + j))) := by
    rw [show 2 * r + 2 = (r + 1) + (r + 1) by omega, Finset.sum_range_add]
  have hmirror : ∑ j ∈ Finset.range (r + 1), h (r + 1 + j) (2 * r + 1 - (r + 1 + j)) =
      ∑ p ∈ Finset.range (r + 1), h p (2 * r + 1 - p) := by
    refine Finset.sum_bij (fun j _ ↦ r - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_range] at hj1 hj2; omega
    · intro p hp; rw [Finset.mem_range] at hp
      exact ⟨r - p, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      have h1 : 2 * r + 1 - (r + 1 + j) = r - j := by omega
      have h2 : 2 * r + 1 - (r - j) = r + 1 + j := by omega
      rw [h1, h2, hsym]
  rw [hadd, hmirror, ← two_mul]

theorem OMA.solution : type_of% @OMA.S_mo_334522.main := by
  refine ⟨odd_hodge_split, ?_, ?_, fun p q r h ↦ by omega⟩
  · intro r h hsym hvan
    rw [odd_hodge_split r h hsym]
    congr 1
    have hs : ∑ p ∈ Finset.range (r + 1), h p (2 * r + 1 - p) = h r (2 * r + 1 - r) := by
      refine Finset.sum_eq_single r ?_ ?_
      · intro p hp hne
        have hlt : p < r + 1 := Finset.mem_range.mp hp
        exact hvan p (by omega) hne (by omega)
      · intro hr; exact absurd (Finset.mem_range.mpr (by omega)) hr
    rw [hs]; congr 1; omega
  · intro V _ _ _
    have h := Module.finrank_mul_finrank ℝ ℂ V
    rw [Complex.finrank_real_complex] at h
    exact h.symm
