import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- Removing one vertex `u` from `S` lowers the inner degree sum by twice the inner degree of `u`. -/
theorem peel {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : V) (hu : u ∈ S) :
    ∑ w ∈ S, (G.neighborFinset w ∩ S).card =
      ∑ w ∈ S.erase u, (G.neighborFinset w ∩ S.erase u).card +
        2 * (G.neighborFinset u ∩ S).card := by
  have h1 : ∀ w ∈ S.erase u, (G.neighborFinset w ∩ S).card =
      (G.neighborFinset w ∩ S.erase u).card + if G.Adj u w then 1 else 0 := by
    intro w _
    rw [Finset.inter_erase]
    split_ifs with h
    · exact (Finset.card_erase_add_one (Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset w u).mpr h.symm, hu⟩)).symm
    · rw [Finset.erase_eq_of_notMem, Nat.add_zero]
      intro hm
      exact h ((G.mem_neighborFinset w u).mp (Finset.mem_inter.mp hm).1).symm
  have h2 : (S.erase u).filter (fun w => G.Adj u w) = G.neighborFinset u ∩ S := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨_, a⟩, b⟩
      exact ⟨b, a⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨a.ne', b⟩, a⟩
  rw [← Finset.add_sum_erase S _ hu, Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    ← Finset.card_filter, h2]
  ring

end OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS hc
    rcases Nat.lt_or_ge 2 S.card with h3 | h2
    · obtain ⟨u, hu, hd⟩ := hS S (Finset.Subset.refl S) (Finset.card_pos.mp (by omega))
      have hce := Finset.card_erase_of_mem hu
      have h := ih (S.erase u) (Finset.erase_ssubset hu)
        (fun T hT hne => hS T (hT.trans (Finset.erase_subset u S)) hne) (by omega)
      rw [OMA.P_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.peel G S u hu]
      omega
    · have hb : ∀ u ∈ S, (G.neighborFinset u ∩ S).card ≤ 1 := by
        intro u hu
        have hle : (G.neighborFinset u ∩ S).card ≤ (S.erase u).card := by
          refine Finset.card_le_card fun t ht => ?_
          obtain ⟨t1, t2⟩ := Finset.mem_inter.mp ht
          exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u t).mp t1).ne', t2⟩
        rw [Finset.card_erase_of_mem hu] at hle
        omega
      have := Finset.sum_le_card_nsmul S _ 1 hb
      rw [smul_eq_mul, Nat.mul_one] at this
      omega
