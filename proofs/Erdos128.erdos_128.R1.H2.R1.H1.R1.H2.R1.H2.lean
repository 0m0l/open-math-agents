import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @sturdy4days, direct proof of Erdos128.erdos_128.R1.H2.R1.H1.R1.H2.R1.H2
-- Parent reduction by @bigdegenenergy (PR #297706). See also their conditional split in PR #310075.

/-
The degree hypotheses already contradict the edge bound. Summing over the
vertices gives n² < 6e, whereas 20e ≤ 3n². This argument applies without
using triangle-freeness or a structural classification.
-/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro V _ G _ hn _ hedge _ hdeg _
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsum : (∑ _v : V, Fintype.card V) <
      ∑ v : V, 3 * (G.neighborSet v).ncard :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hdeg v)
  have hand : (∑ v : V, (G.neighborSet v).ncard) = 2 * G.edgeSet.ncard := by
    simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset, SimpleGraph.edgeFinset,
      Set.ncard_eq_toFinset_card'] using G.sum_degrees_eq_twice_card_edges
  rw [← Finset.mul_sum, hand, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← pow_two] at hsum
  omega
