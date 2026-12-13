import OMAStatements.S_mo_436232
import Mathlib

namespace OMA.P_mo_436232
open OMA.S_mo_436232

theorem part1 : ∀ (k : ℕ) (rows : List (Row k)) (b : ℕ) (v : Fin k → ℤ),
    (∀ r ∈ rows, 0 < r.1) → (search rows b v = true ↔ feasible rows b v) := by
  intro k rows
  induction rows with
  | nil => intro b v _; simp [search, feasible]
  | cons r rs ih =>
    intro b v hpos
    obtain ⟨d, w⟩ := r
    have hd : 0 < d := hpos (d, w) (List.mem_cons_self ..)
    have hrs : ∀ r ∈ rs, 0 < r.1 := fun r hr => hpos r (List.mem_cons_of_mem _ hr)
    simp only [search, feasible, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨m, hm, hs⟩
      refine ⟨m, ?_, (ih _ _ hrs).mp hs⟩
      have : m ≤ b / d := by omega
      exact (Nat.le_div_iff_mul_le hd).mp this
    · rintro ⟨m, hm, hf⟩
      refine ⟨m, ?_, (ih _ _ hrs).mpr hf⟩
      have := (Nat.le_div_iff_mul_le hd).mpr hm
      omega

theorem hpos : ∀ r ∈ seven, 0 < r.1 := by decide

theorem s15 : search seven 15 0 = false := by decide +kernel
theorem s16 : search seven 16 0 = true := by decide +kernel

end OMA.P_mo_436232

open OMA.S_mo_436232 OMA.P_mo_436232 in
theorem OMA.solution : type_of% @OMA.S_mo_436232.main := by
  refine ⟨part1, ?_, ?_⟩
  · rw [← part1 _ seven 15 0 hpos, s15]; simp
  · rw [← part1 _ seven 16 0 hpos]; exact s16
