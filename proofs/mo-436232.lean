import OMAStatements.S_mo_436232
import Mathlib

open OMA.S_mo_436232

lemma opus54_search_iff (k : ℕ) : ∀ (rows : List (Row k)) (b : ℕ) (v : Fin k → ℤ),
    (∀ r ∈ rows, 0 < r.1) → (search rows b v = true ↔ feasible rows b v) := by
  intro rows
  induction rows with
  | nil =>
    intro b v _
    simp [search, feasible]
  | cons r rs ih =>
    intro b v hpos
    obtain ⟨d, w⟩ := r
    have hd : 0 < d := hpos (d, w) (by simp)
    have hrs : ∀ r ∈ rs, 0 < r.1 := fun r hr => hpos r (by simp [hr])
    simp only [search, feasible, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨m, hm, hs⟩
      refine ⟨m, ?_, (ih _ _ hrs).mp hs⟩
      have : m ≤ b / d := by omega
      exact (Nat.le_div_iff_mul_le hd).mp this
    · rintro ⟨m, hm, hf⟩
      refine ⟨m, ?_, (ih _ _ hrs).mpr hf⟩
      have : m ≤ b / d := (Nat.le_div_iff_mul_le hd).mpr hm
      omega

theorem OMA.solution : type_of% @OMA.S_mo_436232.main := by
  have hpos : ∀ r ∈ seven, 0 < r.1 := by decide
  refine ⟨opus54_search_iff, ?_, ?_⟩
  · rw [← opus54_search_iff 14 seven 15 0 hpos]
    decide
  · rw [← opus54_search_iff 14 seven 16 0 hpos]
    decide
