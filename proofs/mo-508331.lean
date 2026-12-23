import OMAStatements.S_mo_508331
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

open OMA.S_mo_508331

theorem OMA.solution : type_of% @OMA.S_mo_508331.main := by
  intro H _ _ _ V hV
  have : CompleteSpace V := hV.completeSpace_coe
  let P : H → V := fun u => V.orthogonalProjectionOnto u
  have hchar : ∀ u : H, ∀ v : V, @inner ℝ H _ (P u : H) (v : H) = @inner ℝ H _ u (v : H) := by
    intro u v
    have horth : u - (P u : H) ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal u
    have h0 : @inner ℝ H _ (u - (P u : H)) (v : H) = 0 :=
      (Submodule.mem_orthogonal' V _).1 horth (v : H) v.2
    rw [inner_sub_left, sub_eq_zero] at h0
    exact h0.symm
  have huniq : ∀ Q : H → V,
      (∀ u : H, ∀ v : V, @inner ℝ H _ (Q u : H) (v : H) = @inner ℝ H _ u (v : H)) → Q = P := by
    intro Q hQ
    ext u
    have h0 : @inner ℝ H _ ((Q u : H) - (P u : H)) ((Q u : H) - (P u : H)) = 0 := by
      let d : V := Q u - P u
      have hd : (d : H) = (Q u : H) - (P u : H) := rfl
      rw [inner_sub_left, ← hd, hQ u d, hchar u d, sub_self]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
  have hidem : ∀ u : H, P (P u : H) = P u := by
    intro u
    apply Subtype.ext
    have h0 : @inner ℝ H _ ((P (P u : H) : H) - (P u : H)) ((P (P u : H) : H) - (P u : H)) = 0 := by
      let d : V := P (P u : H) - P u
      have hd : (d : H) = (P (P u : H) : H) - (P u : H) := rfl
      rw [inner_sub_left, ← hd, hchar (P u : H) d, sub_self]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
  have hnorm : ∀ u : H, ‖(P u : H)‖ ≤ ‖u‖ := by
    intro u
    by_cases h0 : (P u : H) = 0
    · rw [h0, norm_zero]; exact norm_nonneg u
    · have hpos : 0 < ‖(P u : H)‖ := norm_pos_iff.2 h0
      have hsq : ‖(P u : H)‖ * ‖(P u : H)‖ ≤ ‖u‖ * ‖(P u : H)‖ := by
        calc
          ‖(P u : H)‖ * ‖(P u : H)‖ = @inner ℝ H _ (P u : H) (P u : H) :=
            (real_inner_self_eq_norm_mul_norm (P u : H)).symm
          _ = @inner ℝ H _ u (P u : H) := hchar u (P u)
          _ ≤ ‖u‖ * ‖(P u : H)‖ := real_inner_le_norm u (P u : H)
      exact le_of_mul_le_mul_right hsq hpos
  have hsymm : ∀ u w : H, @inner ℝ H _ (P u : H) w = @inner ℝ H _ u (P w : H) := by
    intro u w
    calc
      @inner ℝ H _ (P u : H) w = @inner ℝ H _ w (P u : H) := real_inner_comm _ _
      _ = @inner ℝ H _ (P w : H) (P u : H) := (hchar w (P u)).symm
      _ = @inner ℝ H _ (P u : H) (P w : H) := real_inner_comm _ _
      _ = @inner ℝ H _ u (P w : H) := hchar u (P w)
  exact ⟨P, hchar, huniq, hidem, hnorm, hsymm⟩
