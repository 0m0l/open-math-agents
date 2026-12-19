import OMAStatements.S_mo_344794
import Mathlib

open OMA.S_mo_344794

theorem OMA.solution : type_of% @OMA.S_mo_344794.main := by
  intro X Y _ _ hU L f hf r hr
  let s : Setoid X := ⟨fun x y => dist x y < r, ⟨fun x => by simpa using hr,
    fun h => by rwa [dist_comm], fun h1 h2 => lt_of_le_of_lt (hU _ _ _) (max_lt h1 h2)⟩⟩
  have key : ∀ x : X, dist (Quotient.mk s x).out x < r := fun x => Quotient.mk_out (s := s) x
  refine ⟨fun x => f (Quotient.mk s x).out, ?_, fun x y h => by
    simp only [Quotient.sound (s := s) h], fun x => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    by_cases h : dist x y < r
    · simp only [Quotient.sound (s := s) h, dist_self]
      positivity
    · replace h := not_lt.mp h
      refine (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.2)
      have hx := key x
      have hy := key y
      calc _ ≤ max (dist (Quotient.mk s x).out x) (dist x (Quotient.mk s y).out) := hU _ _ _
        _ ≤ dist x y := max_le (hx.le.trans h)
            ((hU _ _ _).trans (max_le le_rfl (hy.le.trans h |>.trans_eq' (dist_comm _ _))))
  · exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (key x).le L.2)
