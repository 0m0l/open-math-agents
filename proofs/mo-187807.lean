import OMAStatements.S_mo_187807
import Mathlib

open OMA.S_mo_187807

theorem OMA.solution : type_of% @OMA.S_mo_187807.main := by
  have bound (α : Fin 3 → Bool) (k : Fin 3 → ℤ) (i : Fin 3) :
      (shiftedMom α k i) ^ 2 ≤ diracEigSq α k := by
    unfold diracEigSq
    exact Finset.single_le_sum (f := fun j => (shiftedMom α k j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have gap (α : Fin 3 → Bool) (k : Fin 3 → ℤ)
      (h : ∃ i, α i = false) : (1 / 4 : ℝ) ≤ diracEigSq α k := by
    obtain ⟨i, hi⟩ := h
    apply le_trans _ (bound α k i)
    simp only [shiftedMom, hi, Bool.false_eq_true, if_false]
    by_cases hk : 0 ≤ k i
    · have h0 : (0 : ℝ) ≤ k i := by exact_mod_cast hk
      nlinarith [sq_nonneg (k i : ℝ)]
    · have hn : k i ≤ -1 := by omega
      have h1 : (k i : ℝ) ≤ -1 := by exact_mod_cast hn
      nlinarith [sq_nonneg ((k i : ℝ) + 1)]
  refine ⟨gap, ?_, ?_⟩
  · intro k
    constructor
    · intro h
      funext i
      have hi := bound (fun _ => true) k i
      rw [h] at hi
      have hz := le_antisymm hi (sq_nonneg _)
      simpa [shiftedMom] using hz
    · rintro rfl
      simp [diracEigSq, shiftedMom]
  · intro α
    constructor
    · rintro ⟨k, hk⟩ i
      cases hi : α i with
      | true => rfl
      | false =>
        have h := gap α k ⟨i, hi⟩
        rw [hk] at h
        norm_num at h
    · intro h
      exact ⟨0, by simp [diracEigSq, shiftedMom, h]⟩
