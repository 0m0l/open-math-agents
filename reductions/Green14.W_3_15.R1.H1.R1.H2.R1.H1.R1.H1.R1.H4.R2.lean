import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# A four-case reduction for extension with cells 119, 125 and 131 blue

Cell numbers start at zero. If cell 1 or 163 is red, cell 109 supplies a
red progression ending at 217. Cells 107 and 110 must be blue since their
neighbours 108 and 109 are red. Divide the remaining cases by the first red
cell among 155, 147, 135, 123 and 139. If all five are blue, nine of the
fifteen terms from 107 to 163 in steps of four are blue, so at least one
of the other six is red.
-/

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R2

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r 109 = true →
    r 131 = false → r 119 = false → r 125 = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    (∀ x ∈ ([1, 107, 110, 163] : List (Fin 217)), r x = false) →
    (r 155 = true) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r 109 = true →
    r 131 = false → r 119 = false → r 125 = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    (∀ x ∈ ([1, 107, 110, 163] : List (Fin 217)), r x = false) →
    (r 155 = false) →
    (r 147 = true ∨ r 135 = true) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r 109 = true →
    r 131 = false → r 119 = false → r 125 = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    (∀ x ∈ ([1, 107, 110, 163] : List (Fin 217)), r x = false) →
    (r 155 = false) →
    (r 147 = false ∧ r 135 = false) →
    (r 123 = true ∨ r 139 = true) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r 109 = true →
    r 131 = false → r 119 = false → r 125 = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    (∀ x ∈ ([1, 107, 110, 163] : List (Fin 217)), r x = false) →
    (r 155 = false) →
    (r 147 = false ∧ r 135 = false) →
    (r 123 = false ∧ r 139 = false) →
    (∃ x ∈ ([111, 115, 127, 143, 151, 159] : List (Fin 217)), r x = true) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro part1 part2 part3 part4 r h108 h109 _ b131 b119 b125 nr nb
  by_cases solved : ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true
  · exact solved
  have b1 : r 1 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    apply solved
    refine ⟨108, by decide, ?_⟩
    intro t
    fin_cases t <;> first | exact h | exact h109
  have b163 : r 163 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    apply solved
    refine ⟨54, by decide, ?_⟩
    intro t
    fin_cases t <;> first | exact h | exact h109
  have b107 : r 107 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    apply nr 107 1 (by decide) (by decide)
    intro t
    fin_cases t <;> first | exact h | exact h108 | exact h109
  have b110 : r 110 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    apply nr 108 1 (by decide) (by decide)
    intro t
    fin_cases t <;> first | exact h | exact h108 | exact h109
  have forced : ∀ x ∈ ([1, 107, 110, 163] : List (Fin 217)), r x = false := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  by_cases h155 : r 155 = true
  · exact part1 r h108 h109 b131 b119 b125 nr nb forced h155
  have b155 := Bool.eq_false_iff.mpr h155
  by_cases red2 : r 147 = true ∨ r 135 = true
  · exact part2 r h108 h109 b131 b119 b125 nr nb forced b155 red2
  have b147 := Bool.eq_false_iff.mpr (fun h => red2 (Or.inl h))
  have b135 := Bool.eq_false_iff.mpr (fun h => red2 (Or.inr h))
  by_cases red3 : r 123 = true ∨ r 139 = true
  · exact part3 r h108 h109 b131 b119 b125 nr nb forced b155 ⟨b147, b135⟩ red3
  have b123 := Bool.eq_false_iff.mpr (fun h => red3 (Or.inl h))
  have b139 := Bool.eq_false_iff.mpr (fun h => red3 (Or.inr h))
  apply part4 r h108 h109 b131 b119 b125 nr nb forced b155 ⟨b147, b135⟩ ⟨b123, b139⟩
  by_contra empty
  have blue (x : Fin 217) (hx : x ∈ ([111, 115, 127, 143, 151, 159] : List (Fin 217))) : r x = false :=
    Bool.eq_false_iff.mpr (fun h => empty ⟨x, hx, h⟩)
  apply nb 107 4 (by decide) (by decide)
  intro t
  fin_cases t <;> first | assumption | exact blue _ (by decide)

end OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R2
