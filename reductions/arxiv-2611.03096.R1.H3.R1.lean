import OMAReductions.R_arxiv_2611_03096_R1

/-!
Source: Roman Parpalak and Denis Utkin, Non-simple Arrangements of Lines and
Pseudolines with Many Triangles, https://arxiv.org/abs/2611.03096.
The Euler face estimate and segment balance are from the accepted parent.
https://github.com/lefttosolve2/open-math-agents/pull/129251

The Euler estimate pays for the required waste whenever the multiple points
remove sufficiently many faces. With six wires it also gives the seven-triangle
bound for a quadruple point or at least three triple points.
-/

namespace OMA.R_arxiv_2611_03096_R1_H3_R1

open OMA.S_arxiv_2611_03096
open OMA.R_arxiv_2611_03096_R1 hiding H1 H2 H3 main
open scoped BigOperators

/-- Six wires with one or two triple points and no quadruple point. -/
def H1 : Prop :=
  ∀ word : List Crossing, Complete 6 word →
    (∀ j : Fin word.length, (word.get j).width ≤ 3) →
    (∃ j : Fin word.length, (word.get j).width = 3) →
    (∑ j : Fin word.length, if (word.get j).width = 3 then 1 else 0) ≤ 2 →
    triangleCount 6 word ≤ 7

/-- At least eight wires when the loss in the face count falls short of the target. -/
def H2 : Prop :=
  ∀ (n : ℕ) (word : List Crossing), 8 ≤ n → Even n → Complete n word →
    (∀ j : Fin word.length, (word.get j).width ≤ 4) →
    (∃ j : Fin word.length, 3 ≤ (word.get j).width) →
    n * (n - 2) + 3 * (∑ j : Fin word.length,
      ((word.get j).width - 1) * ((word.get j).width - 2) / 2) <
      3 * ((n - 1) * (n - 2) / 2) + (n / 2 - 1) →
    3 * triangleCount n word + (n / 2 - 1) ≤ n * (n - 2)

theorem main : H1 → H2 → OMA.R_arxiv_2611_03096_R1.H3 := by
  intro h6 h8 n word hn hEven hC hle hlarge
  have six_triangle_bound {w : List Crossing} (hw : Complete 6 w)
      (hwle : ∀ j : Fin w.length, (w.get j).width ≤ 4)
      (hwlarge : ∃ j : Fin w.length, 3 ≤ (w.get j).width) : triangleCount 6 w ≤ 7 := by
    let faceLoss : ℕ := ∑ j : Fin w.length, ((w.get j).width - 1) * ((w.get j).width - 2) / 2
    have hface : triangleCount 6 w + faceLoss ≤ 10 :=
      euler_face_bound (by decide : 2 ≤ 6) hw
    by_cases hquad : ∃ j : Fin w.length, (w.get j).width = 4
    · obtain ⟨j, hj⟩ := hquad
      have hsingle : ((w.get j).width - 1) * ((w.get j).width - 2) / 2 ≤ faceLoss :=
        Finset.single_le_sum (f := fun i : Fin w.length =>
          ((w.get i).width - 1) * ((w.get i).width - 2) / 2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hloss : 3 ≤ faceLoss := by
        rw [hj] at hsingle
        exact hsingle
      omega
    · have hthree : ∀ j : Fin w.length, (w.get j).width ≤ 3 := by
        intro j
        have hne : (w.get j).width ≠ 4 := fun hj => hquad ⟨j, hj⟩
        have hj := hwle j
        omega
      have hloss : faceLoss =
          ∑ j : Fin w.length, if (w.get j).width = 3 then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h₂ : 2 ≤ (w.get j).width := (hw.1 j).1
        have h₃ := hthree j
        rcases (show (w.get j).width = 2 ∨ (w.get j).width = 3 by omega) with h | h <;>
          (rw [h] <;> decide)
      by_cases hsmall : faceLoss ≤ 2
      · obtain ⟨j, hj⟩ := hwlarge
        exact h6 w hw hthree ⟨j, le_antisymm (hthree j) hj⟩ (hloss ▸ hsmall)
      · omega
  let faceLoss : ℕ := ∑ j : Fin word.length, ((word.get j).width - 1) * ((word.get j).width - 2) / 2
  let simpleFaceCeiling : ℕ := (n - 1) * (n - 2) / 2
  have hwaste : 3 * triangleCount n word + (n / 2 - 1) ≤ n * (n - 2) := by
    by_cases hsix : n = 6
    · subst n
      have ht := six_triangle_bound hC hle hlarge
      omega
    · have hn8 : 8 ≤ n := by
        obtain ⟨k, hk⟩ := hEven
        omega
      by_cases hsparse : n * (n - 2) + 3 * faceLoss < 3 * simpleFaceCeiling + (n / 2 - 1)
      · exact h8 n word hn8 hEven hC hle hlarge hsparse
      · have hface : triangleCount n word + faceLoss ≤ simpleFaceCeiling :=
          euler_face_bound (by omega : 2 ≤ n) hC
        omega
  have hbal := segment_balance (by omega : 2 ≤ n) hEven hC
  dsimp only at hbal ⊢
  omega

end OMA.R_arxiv_2611_03096_R1_H3_R1
