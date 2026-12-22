import OMAStatements.S_mo_484851
import Mathlib

open scoped SchwartzMap FourierTransform in
theorem OMA.solution : type_of% @OMA.S_mo_484851.main := by
  intro q r hq hr b χ F X hX L c f
  have hL : 0 < L := Nat.mul_pos hq hr
  have : NeZero L := ⟨hL.ne'⟩
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have hc : c ≠ 0 := by positivity
  let e1 : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e1 F
  have hg : (g : ℝ → ℂ) = f := by funext u; simp [g, e1, f, mul_comm]
  have hP : ∀ x : ℝ, ∑' m : ℤ, f (x + m) = ∑' k : ℤ, 𝓕 f k * fourier k (x : UnitAddCircle) := by
    intro x
    have := SchwartzMap.tsum_eq_tsum_fourier g x
    rw [SchwartzMap.fourier_coe, hg] at this
    exact this
  let e2 : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 X⁻¹ (inv_ne_zero hX.ne'))
  let h2 : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e2 F
  have hsF : Summable (fun n : ℤ => ‖F (n / X)‖) := by
    have := summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (((h2.isBigO_cocompact_rpow (-2)).norm_left).comp_tendsto Int.tendsto_coe_cofinite)
    refine this.congr (fun n => ?_)
    simp [h2, e2, div_eq_mul_inv]
  set G : ℤ → ℂ := fun n => if n % (r : ℤ) = b % (r : ℤ) then χ (n : ZMod q) * F (n / X) else 0
    with hG
  have hGs : Summable G := by
    refine Summable.of_norm_bounded hsF (fun n => ?_)
    simp only [hG]
    split_ifs
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
    · simp
  have hs1 : Summable (fun p : Fin L × ℤ => G ((Int.divModEquiv L).symm p.swap)) :=
    ((Int.divModEquiv L).symm.summable_iff.mpr hGs).comp_injective (Prod.swap_injective)
  have key : ∀ (a : Fin L) (m : ℤ), G ((Int.divModEquiv L).symm (a, m).swap) =
      if ((a : ℕ) : ℤ) % (r : ℤ) = b % (r : ℤ) then
        χ ((a : ℕ) : ZMod q) * f (((a : ℕ) : ℝ) / (L : ℝ) + m) else 0 := by
    intro a m
    simp only [hG, Prod.swap_prod_mk, Int.divModEquiv_symm_apply]
    have e1 : (m * (L : ℤ) + ((a : ℕ) : ℤ)) % (r : ℤ) = ((a : ℕ) : ℤ) % (r : ℤ) := by
      rw [show m * (L : ℤ) + ((a : ℕ) : ℤ) = ((a : ℕ) : ℤ) + (m * q) * r by push_cast [L]; ring]
      exact Int.add_mul_emod_self_right _ _ _
    have e2 : (((m * (L : ℤ) + ((a : ℕ) : ℤ)) : ℤ) : ZMod q) = (((a : ℕ) : ℕ) : ZMod q) := by
      push_cast [L]; simp
    have e3 : F (((m * (L : ℤ) + ((a : ℕ) : ℤ) : ℤ) : ℝ) / X) = f (((a : ℕ) : ℝ) / (L : ℝ) + m) := by
      simp only [f, c]; congr 1; push_cast; field_simp; ring
    rw [e1, e2, e3]
  calc (∑' n : ℤ, G n) = ∑' p : Fin L × ℤ, G ((Int.divModEquiv L).symm p.swap) := by
        rw [← (Int.divModEquiv L).symm.tsum_eq G]
        exact ((Equiv.prodComm (Fin L) ℤ).tsum_eq (fun p => G ((Int.divModEquiv L).symm p))).symm
    _ = ∑ a : Fin L, ∑' m : ℤ, G ((Int.divModEquiv L).symm (a, m).swap) := by
        rw [hs1.tsum_prod' (fun a => hs1.prod_factor a), tsum_fintype]
    _ = _ := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simp_rw [key]
        split_ifs
        · rw [tsum_mul_left, hP]
        · simp
