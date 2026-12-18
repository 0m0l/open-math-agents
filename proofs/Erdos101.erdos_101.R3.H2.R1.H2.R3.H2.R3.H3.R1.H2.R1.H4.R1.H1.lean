import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1_H4_R1
/-! # Count the four supporting ordered pairs of each point by exchanging the two finite sums. -/
-- Credit: @Aranduil
open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1_H4_R1.H1 := by
  classical
  intro V B cap supports
  let P := B.offDiag
  have each (p : ℝ²) (hp : p∈V) : 4≤(P.filter (fun z=>p∈line[ℝ,z.1,z.2])).card := by
    obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,ac,ad,bc,bd,cd,_,mem1,mem2⟩ := supports p hp
    let F : Finset (ℝ²×ℝ²) := {(a,b),(b,a),(c,d),(d,c)}
    have size : F.card=4 := by simp [F,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm cd]
    have ba : p∈line[ℝ,b,a] := by rwa [Set.pair_comm b a]
    have dc : p∈line[ℝ,d,c] := by rwa [Set.pair_comm d c]
    have sub : F⊆P.filter (fun z=>p∈line[ℝ,z.1,z.2]) := by
      intro z hz
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha,hb,ab⟩,mem1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb,ha,Ne.symm ab⟩,ba⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hc,hd,cd⟩,mem2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hd,hc,Ne.symm cd⟩,dc⟩
    exact size ▸ Finset.card_le_card sub
  have exchange : ∑ p∈V,(P.filter (fun z=>p∈line[ℝ,z.1,z.2])).card =
      ∑ z∈P,(V.filter (fun p=>p∈line[ℝ,z.1,z.2])).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have upper (z : ℝ²×ℝ²) (hz : z∈P) : (V.filter (fun p=>p∈line[ℝ,z.1,z.2])).card≤2 := by
    obtain ⟨h1,h2,h3⟩ := Finset.mem_offDiag.mp hz
    exact cap _ h1 _ h2 h3
  have bounds := (Finset.sum_le_sum each).trans (exchange.le.trans (Finset.sum_le_sum upper))
  simp only [Finset.sum_const,smul_eq_mul,P,Finset.offDiag_card] at bounds
  rw [Nat.mul_sub_left_distrib,mul_one]
  omega
