-- Credit: @zhibuzhibu
import OMAStatements.S_oeis_a337276

namespace OMA.Work

open OMA.S_oeis_a337276

theorem next_initial : next [2, 1] = 0 := by
  unfold next
  apply Nat.eq_zero_of_le_zero
  refine csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ ?_
  exact ⟨by decide, by decide, by decide, 3,
    by decide, by decide, by decide⟩

theorem next_of_head_zero (L : List ℕ) (h : L.getD 0 0 = 0) :
    next L = 0 := by
  unfold next
  rw [h]
  simp

theorem next_terms (k : ℕ) : next (terms k) = 0 := by
  induction k with
  | zero =>
      exact next_initial
  | succ k ih =>
      apply next_of_head_zero
      change next (terms k) = 0
      exact ih

theorem six_not_mem_terms (k : ℕ) : (6 : ℕ) ∉ terms k := by
  induction k with
  | zero =>
      change (6 : ℕ) ∉ ([2, 1] : List ℕ)
      decide
  | succ k ih =>
      change (6 : ℕ) ∉ next (terms k) :: terms k
      rw [next_terms k]
      simpa using ih

theorem getD_ne_six (L : List ℕ) :
    ∀ i : ℕ, (6 : ℕ) ∉ L → L.getD i 0 ≠ 6 := by
  induction L with
  | nil =>
      intro i h
      simp [List.getD]
  | cons a L ih =>
      intro i h
      simp only [List.mem_cons, not_or] at h
      cases i with
      | zero =>
          change a ≠ 6
          exact Ne.symm h.1
      | succ i =>
          change L.getD i 0 ≠ 6
          exact ih i h.2

theorem wolley_ne_six (k : ℕ) : wolley k ≠ 6 := by
  unfold wolley
  apply getD_ne_six
  simpa only [List.mem_reverse] using six_not_mem_terms k

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337276.main) := by
  intro h
  obtain ⟨k, _, hk⟩ := h 3 (show Odd (3 : ℕ) from ⟨1, rfl⟩)
  exact OMA.Work.wolley_ne_six k hk
