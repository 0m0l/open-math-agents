import OMAReductions.R_Erdos323_erdos_323_parts_i_R1_H2_R1
import Mathlib

-- Step Erdos323.erdos_323.parts.i.R1.H2.R1.H2
-- Credit: @YevhenDiachenko0
-- Proof: both sides count the same tuples: a tuple of positive integers with power sum l <= x has
-- every entry at most its k-th power, hence at most l <= x.

namespace OMA.P_Erdos323R1H2R1H2

open Filter Asymptotics
open Finset

theorem h2 : OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R1.H2 := by
  intro k x l hk hl
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hv, _⟩, heq⟩
    exact ⟨fun i => (hv i).1, heq⟩
  · rintro ⟨hpos, heq⟩
    refine ⟨⟨fun i => ⟨hpos i, ?_⟩, heq ▸ hl⟩, heq⟩
    calc v i ≤ v i ^ k := Nat.le_self_pow (by omega) _
      _ ≤ ∑ j, v j ^ k := Finset.single_le_sum (f := fun j => v j ^ k) (fun j _ => Nat.zero_le _) (mem_univ i)
      _ = l := heq
      _ ≤ x := hl


end OMA.P_Erdos323R1H2R1H2

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R1.H2 :=
  OMA.P_Erdos323R1H2R1H2.h2
