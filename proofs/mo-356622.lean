import OMAStatements.S_mo_356622
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Complex.Basic

open OMA.S_mo_356622

theorem OMA.solution : type_of% @OMA.S_mo_356622.main := by
  intro G _ _
  refine ⟨?_, ?_, ?_⟩
  · intro g ρ f
    funext x
    simp only [heckeOp, OMA.S_mo_356622.trans]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [add_sub_right_comm]
  · intro ρ₁ ρ₂ f
    funext x
    simp only [heckeOp, conv, Finset.mul_sum, Finset.sum_mul]
    calc ∑ s : G, ∑ t : G, ρ₁ s * (ρ₂ t * f (x + s + t))
        = ∑ s : G, ∑ u : G, ρ₁ s * ρ₂ (u - s) * f (x + u) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            refine Fintype.sum_equiv (Equiv.addLeft s) _ _ fun t => ?_
            simp [mul_assoc, add_assoc]
      _ = ∑ u : G, ∑ s : G, ρ₁ s * ρ₂ (u - s) * f (x + u) := Finset.sum_comm
  · intro ρ f
    have hvec : WithLp.toLp 2 (heckeOp ρ f) =
        ∑ s : G, ρ s • WithLp.toLp 2 (fun x : G => f (x + s)) := by
      ext x
      simp [heckeOp]
    have htrans_norm : ∀ s : G,
        ‖WithLp.toLp 2 (fun x : G => f (x + s))‖ = ‖WithLp.toLp 2 f‖ := by
      intro s
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      exact Fintype.sum_equiv (Equiv.addRight s) _ _ fun _ => rfl
    rw [hvec]
    calc ‖∑ s : G, ρ s • WithLp.toLp 2 (fun x : G => f (x + s))‖
        ≤ ∑ s : G, ‖ρ s • WithLp.toLp 2 (fun x : G => f (x + s))‖ := norm_sum_le _ _
      _ = ∑ s : G, ‖ρ s‖ * ‖WithLp.toLp 2 f‖ := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [norm_smul, htrans_norm s]
      _ = (∑ s : G, ‖ρ s‖) * ‖WithLp.toLp 2 f‖ := (Finset.sum_mul _ _ _).symm
