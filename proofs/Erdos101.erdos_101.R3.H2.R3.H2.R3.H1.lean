import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3
import Mathlib

-- Credit: @DPS0340

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H1 := by
  intro B p a b c₁ d hpB ha hb hc₁ hd hab hcd hline hpab hpcd
  have hpa : p ≠ a := fun h => hpB (h ▸ ha)
  have hpb : p ≠ b := fun h => hpB (h ▸ hb)
  have hpc : p ≠ c₁ := fun h => hpB (h ▸ hc₁)
  have hpd : p ≠ d := fun h => hpB (h ▸ hd)
  have hcomm (x y : ℝ²) : line[ℝ, x, y] = line[ℝ, y, x] := congrArg _ (Set.pair_comm x y)
  have H (x z w : ℝ²) (hx : p ≠ x) (hz : p ∈ line[ℝ, x, z]) (hw : p ∈ line[ℝ, x, w]) :
      line[ℝ, x, z] = line[ℝ, x, w] :=
    (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ x z) hz hx.symm).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ x w) hw hx.symm)
  have hpba : p ∈ line[ℝ, b, a] := by rwa [hcomm] at hpab
  have hpdc : p ∈ line[ℝ, d, c₁] := by rwa [hcomm] at hpcd
  have hac : a ≠ c₁ := fun h => by subst h; exact hline (H a b d hpa hpab hpcd)
  have had : a ≠ d := fun h => by
    subst h; exact hline ((H a b c₁ hpa hpab (by rwa [hcomm] at hpcd)).trans (hcomm a c₁))
  have hbc : b ≠ c₁ := fun h => by
    subst h; exact hline ((hcomm a b).trans (H b a d hpb hpba hpcd))
  have hbd : b ≠ d := fun h => by
    subst h
    exact hline (((hcomm a b).trans (H b a c₁ hpb hpba (by rwa [hcomm] at hpcd))).trans (hcomm b c₁))
  simp [hab, hac, had, hbc, hbd, hcd]
