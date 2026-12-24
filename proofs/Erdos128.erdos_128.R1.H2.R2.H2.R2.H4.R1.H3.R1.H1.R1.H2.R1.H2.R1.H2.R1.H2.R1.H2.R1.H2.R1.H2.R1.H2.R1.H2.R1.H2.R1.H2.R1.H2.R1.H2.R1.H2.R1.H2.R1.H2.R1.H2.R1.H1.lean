import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum a symmetric pair bound using the neighbor count of each vertex. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ P G _ f a b h
  dsimp only
  let w (p : V) := #(P.filter (G.Adj p))
  have hs :
      (∑ p∈P, ∑ q∈P.filter (G.Adj p), (f p+f q+a)) ≤
      ∑ p∈P, ∑ _q∈P.filter (G.Adj p), b := by
    apply sum_le_sum
    intro p hp
    apply sum_le_sum
    intro q hq
    exact h p hp q (mem_filter.mp hq).1 (mem_filter.mp hq).2
  have hfixed (g : V → ℕ) :
      (∑ p∈P, ∑ _q∈P.filter (G.Adj p), g p) = ∑ p∈P,w p*g p := by
    simp [w]
  have hswap : (∑ p∈P, ∑ q∈P.filter (G.Adj p), f q) = ∑ p∈P,w p*f p := by
    calc
      _ = ∑ p∈P, ∑ _q∈P.filter (G.Adj p), f p := by
        simp only [sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        apply sum_congr rfl
        intro q hq
        by_cases hqp : G.Adj q p
        · simp [hqp, hqp.symm]
        · have hpq : ¬G.Adj p q := fun h => hqp h.symm
          simp [hqp, hpq]
      _ = _ := hfixed f
  simp only [sum_add_distrib] at hs
  rw [hfixed f, hswap, hfixed (fun _ => a), hfixed (fun _ => b), ← sum_mul, ← sum_mul] at hs
  simpa only [two_mul] using hs
