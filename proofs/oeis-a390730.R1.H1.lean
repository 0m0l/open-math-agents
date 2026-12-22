import OMAReductions.R_oeis_a390730_R1
import Mathlib

namespace OMAFaddatA390730

open OMA.S_oeis_a390730

def Sl : List ℕ := [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 14]

theorem Sl_sub (m : ℕ) (hm : m ∈ Sl) : m ∈ S := by
  simp only [Sl, List.mem_cons, List.not_mem_nil, or_false] at hm
  show 2 * m = 0 ∨ IsPractical (2 * m)
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  all_goals exact Or.inr (by unfold IsPractical; decide +kernel)

def rowB (n : ℕ) : Bool :=
  !(decide (n % 4 = 0 ∨ n % 4 = 1 ∨ n % 6 = 2 ∨ n % 6 = 4)) ||
    Sl.any (fun w => Sl.any (fun x => Sl.any (fun y => Sl.any (fun z => n == w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem table : (List.range 201).all rowB = true := by decide +kernel

end OMAFaddatA390730

open OMAFaddatA390730 in
theorem OMA.solution : OMA.R_oeis_a390730_R1.H1 := by
  intro n hn hc
  have h := List.all_eq_true.mp table n (List.mem_range.mpr (by omega))
  simp only [rowB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true,
    beq_iff_eq] at h
  rcases h with h | ⟨w, hw, x, hx, y, hy, z, hz, he⟩
  · exact absurd hc h
  · exact ⟨w, Sl_sub w hw, x, Sl_sub x hx, y, Sl_sub y hy, z, Sl_sub z hz, he⟩
