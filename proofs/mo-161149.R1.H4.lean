import OMAReductions.R_mo_161149_R1
import Mathlib

open OMA.S_mo_161149 in
theorem OMA.solution : OMA.R_mo_161149_R1.H4 := by
  intro f
  refine ⟨fun i => f (Finsupp.single i 1), fun x => ?_⟩
  change phiOf (fun i => f (Finsupp.single i 1)) x = f x
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i r y _ hr ih =>
    rw [map_add, map_add, ih]
    congr 1
    fin_cases r
    · exact absurd rfl hr
    · change Finsupp.sum (Finsupp.single i (1 : ZMod 2))
        (fun j xj => xj * f (Finsupp.single j 1)) = f (Finsupp.single i 1)
      rw [Finsupp.sum_single_index (by simp)]
      simp
