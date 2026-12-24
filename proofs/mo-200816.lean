import OMAStatements.S_mo_200816
import Mathlib.NumberTheory.Padics.PadicNumbers
namespace OMA.P_mo_200816

noncomputable def u : (Fin 2 → ℚ_[2]) →L[ℚ_[2]] ℚ_[2] := ContinuousLinearMap.proj 0

lemma u_apply (x : Fin 2 → ℚ_[2]) : u x = x 0 := rfl

noncomputable def F : (Fin 2 → ℚ_[2]) → ℚ_[2] := (fun y : ℚ_[2] => Ring.inverse (1 - y)) ∘ u

lemma F_apply (x : Fin 2 → ℚ_[2]) : F x = (1 - x 0)⁻¹ := by
  simp [F, u_apply, Ring.inverse_eq_inv']

lemma u_enorm : ‖u‖ₑ ≤ 1 := by
  have hu : ‖u‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound u zero_le_one (fun x => by
    rw [u_apply, one_mul]; exact norm_le_pi_norm x 0)
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr hu

lemma F_series : ∃ p : FormalMultilinearSeries ℚ_[2] (Fin 2 → ℚ_[2]) ℚ_[2],
    HasFPowerSeriesOnBall F p 0 (ENNReal.ofReal 1) := by
  have h0 : HasFPowerSeriesOnBall (fun y : ℚ_[2] => Ring.inverse (1 - y))
      (formalMultilinearSeries_geometric ℚ_[2] ℚ_[2]) (u 0) 1 := by
    rw [map_zero]; exact hasFPowerSeriesOnBall_inverse_one_sub ℚ_[2] ℚ_[2]
  refine ⟨_, (h0.compContinuousLinearMap).mono (by simp) ?_⟩
  rw [ENNReal.ofReal_one, one_div]
  exact ENNReal.one_le_inv.mpr u_enorm

lemma x0_ne (x : Fin 2 → ℚ_[2]) (hx : x ∈ Metric.ball (0 : Fin 2 → ℚ_[2]) 1) : x 0 ≠ 1 := by
  intro h
  rw [mem_ball_zero_iff] at hx
  have := norm_le_pi_norm x 0
  rw [h, norm_one] at this
  linarith

lemma infinite : (OMA.S_mo_200816.boundaryPoles F (0 : Fin 2 → ℚ_[2]) 1).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ![(1 : ℚ_[2]), (k : ℚ_[2])])
    ?_ ?_
  · intro a b hab
    have := congrFun hab 1
    simpa using this
  · intro k
    have hlin := u.hasFPowerSeriesOnBall (0 : Fin 2 → ℚ_[2])
    have hc := hasFPowerSeriesOnBall_const (𝕜 := ℚ_[2]) (c := (1 : ℚ_[2]))
      (e := (0 : Fin 2 → ℚ_[2]))
    refine ⟨?_, ⊤, fun _ => 1, (fun _ => (1 : ℚ_[2])) - ⇑u, ENNReal.ofReal_lt_top,
      ⟨_, hc⟩, ⟨_, hc.sub hlin⟩, ⟨0, Metric.mem_ball_self one_pos, by simp [u_apply]⟩, ?_, ?_, ?_⟩
    · rw [dist_zero_right]
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
        intro i
        fin_cases i
        · simp
        · simpa using IsUltrametricDist.norm_natCast_le_one ℚ_[2] k
      · have := norm_le_pi_norm (![(1 : ℚ_[2]), (k : ℚ_[2])]) 0
        simpa using this
    · intro x hx
      rw [F_apply]
      simp only [Pi.sub_apply, u_apply]
      exact mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm (x0_ne x hx)))
    · simp [u_apply]
    · simp

end OMA.P_mo_200816

/-- Disproof: over ℚ_2 with n = 2, f(x) = 1/(1 - x₀) satisfies T(1 - X₀) - 1 = 0 and is analytic on
the unit ball, but its boundary poles {(1, k)} form an infinite set. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200816.main) := by
  intro H
  obtain ⟨p, hp⟩ := OMA.P_mo_200816.F_series
  refine OMA.P_mo_200816.infinite (H ℚ_[2] 2 0 1 one_pos OMA.P_mo_200816.F p hp ?_)
  refine ⟨MvPolynomial.X none * (1 - MvPolynomial.X (some 0)) - 1, ?_, ?_⟩
  · intro hP
    have := congrArg (MvPolynomial.eval (0 : Option (Fin 2) → ℚ_[2])) hP
    simp at this
  · intro x hx
    simp only [map_sub, map_mul, map_one, MvPolynomial.eval_X, Option.elim]
    rw [OMA.P_mo_200816.F_apply]
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (OMA.P_mo_200816.x0_ne x hx))), sub_self]
