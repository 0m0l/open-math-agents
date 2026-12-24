import OMAStatements.S_mo_18372
import Mathlib
open Finset

open OMA.S_mo_18372 

theorem OMA.solution : type_of% @OMA.S_mo_18372.main := by
  intro k d hd A B hA hB hdisj hne hcol
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      exact absurd ((card_eq_zero.mp hA).trans (card_eq_zero.mp hB).symm) hne
    · exact h
  have hAn : A.Nonempty := card_pos.mp (by omega)
  have hBn : B.Nonempty := card_pos.mp (by omega)
  simp only [col, hAn, hBn, dite_true] at hcol
  have hminA := A.min'_mem hAn
  have hminB := B.min'_mem hBn
  by_cases hsame : A.min' hAn = B.min' hBn
  · exact disjoint_left.mp hdisj hminA (hsame ▸ hminB)
  · -- colors equal but mins differ: both must be ≥ d+1
    have hA' : d + 1 ≤ (A.min' hAn).val := by
      by_contra h1
      split_ifs at hcol with h2 h3 <;> (try omega)
    have hB' : d + 1 ≤ (B.min' hBn).val := by
      by_contra h1
      split_ifs at hcol with h2 h3 <;> (try omega)
    -- A ∪ B lies in the top 2k-1 elements
    have hsub : A ∪ B ⊆ univ.filter (fun i : Fin (2 * k + d) => d + 1 ≤ i.val) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and]
      rcases mem_union.mp hx with h | h
      · exact le_trans hA' (min'_le A x h)
      · exact le_trans hB' (min'_le B x h)
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hA, hB] at hcard
    have hfilt : (univ.filter (fun i : Fin (2 * k + d) => d + 1 ≤ i.val)).card ≤ 2 * k - 1 := by
      calc _ ≤ ((univ : Finset (Fin (2 * k - 1))).image
            (fun j : Fin (2 * k - 1) => (⟨j.val + d + 1, by have := j.isLt; omega⟩ : Fin (2 * k + d)))).card := by
            apply card_le_card
            intro x hx
            simp only [mem_filter, mem_univ, true_and] at hx
            simp only [mem_image, mem_univ, true_and]
            exact ⟨⟨x.val - (d + 1), by have := x.isLt; omega⟩, Fin.ext (by simp; omega)⟩
        _ ≤ 2 * k - 1 := le_trans card_image_le (by simp)
    omega
