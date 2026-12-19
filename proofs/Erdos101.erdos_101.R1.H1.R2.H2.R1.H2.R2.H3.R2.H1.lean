import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R2
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace Scratch101W6A1

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial BigOperators

theorem t1_card_union3 :
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card := by
  intro W1 W2 W3 h12 h13 h23
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12]

end Scratch101W6A1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R2.H1 := Scratch101W6A1.t1_card_union3
