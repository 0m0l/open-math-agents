-- Dedicated in honour of Brigid Hemingway - I'm sorry for not getting you the A* in maths GCSE. I hope this makes up for it.
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2
import Mathlib

/-! Reduction of Erdos1182.erdos_1182.variants.small_values.R1.H1.R1.H2.R2.H1:
splits the four remaining dense-template sizes n = 6, 7, 8, 9 into independent hypotheses
H1 (n = 6, mask 541065248), H2 (n = 7, masks 8757838336 and 33688088),
H3 (n = 8, masks 36169948434793600 and 70781333153792), and
H4 (n = 9, mask 2251801971660822) so each size can be proved independently. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1

open SimpleGraph

/-- Template case n = 6 (mask 541065248). -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 11), C.CliqueFree 3 →
    ∃ e : Fin 6 ↪ Fin 11,
      ∀ i j, i ≠ j → (541065248 : ℕ).testBit ((min i j).val * 6 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

/-- Template cases n = 7 (masks 8757838336 and 33688088). -/
def H2 : Prop := ∀ m ∈ ([8757838336, 33688088] : List ℕ),
  ∀ C : SimpleGraph (Fin 13), C.CliqueFree 3 →
    ∃ e : Fin 7 ↪ Fin 13,
      ∀ i j, i ≠ j → m.testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

/-- Template cases n = 8 (masks 36169948434793600 and 70781333153792). -/
def H3 : Prop := ∀ m ∈ ([36169948434793600, 70781333153792] : List ℕ),
  ∀ C : SimpleGraph (Fin 15), C.CliqueFree 3 →
    ∃ e : Fin 8 ↪ Fin 15,
      ∀ i j, i ≠ j → m.testBit ((min i j).val * 8 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

/-- Template case n = 9 (mask 2251801971660822). -/
def H4 : Prop := ∀ m ∈ ([2251801971660822] : List ℕ),
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    ∃ e : Fin 9 ↪ Fin 17,
      ∀ i j, i ≠ j → m.testBit ((min i j).val * 9 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 k
  dsimp only
  intro m hm C ht
  fin_cases k
  · have hm' : m = 541065248 := by simpa using hm
    subst hm'
    exact h1 C ht
  · exact h2 m hm C ht
  · exact h3 m hm C ht
  · exact h4 m hm C ht

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1
