import OMAReductions.R_mo_412276_R1
import Mathlib

/-! The Collatz trajectories of `3^x` for `x ≤ 60`, with their explicit lengths, evaluated by the
kernel. -/

namespace MO412276H1

def J : List ℕ := [0, 7, 19, 111, 22, 96, 33, 76, 75, 43, 135, 134, 133, 132, 144, 205, 129, 190, 140, 95, 94, 261, 428, 91, 258, 394, 331, 255, 254, 390, 389, 388, 462, 461, 460, 459, 458, 457, 456, 455, 454, 453, 501, 500, 450, 498, 497, 752, 495, 494, 493, 748, 491, 746, 489, 488, 487, 742, 741, 740, 739]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_ok : (List.range 61).all
    (fun x => OMA.S_mo_412276.T^[J.getD x 0] (3 ^ x) == 1) = true := by
  decide +kernel

end MO412276H1

theorem OMA.solution : OMA.R_mo_412276_R1.H1 := by
  intro x hx
  have h := List.all_eq_true.mp MO412276H1.all_ok x (List.mem_range.mpr (by omega))
  exact ⟨_, beq_iff_eq.mp h⟩
