import OMAStatements.S_mo_476071

-- Credit: @yhay81

open OMA.S_mo_476071

namespace OMA.P_mo_476071

noncomputable abbrev Seq := lp (fun _ : ℤ => ℂ) 2

theorem two_pos : 0 < (2 : ENNReal).toReal := by norm_num

noncomputable def transform (e : ℤ ≃ ℤ) (w : ℤ → ℂ)
    (hw : ∀ n, ‖w n‖ = 1) (x : Seq) : Seq :=
  ⟨fun n => w n * x (e n), by
    apply memℓp_gen
    simpa only [norm_mul, hw, one_mul, Function.comp_def] using
      (e.summable_iff.mpr ((lp.memℓp x).summable two_pos) :
        Summable fun n => ‖x (e n)‖ ^ (2 : ENNReal).toReal)⟩

noncomputable def weightedPerm (e : ℤ ≃ ℤ) (w : ℤ → ℂ)
    (hw : ∀ n, ‖w n‖ = 1) : Seq ≃ₗᵢ[ℂ] Seq where
  toFun := transform e w hw
  invFun := transform e.symm (fun n => (w (e.symm n))⁻¹)
    (fun n => by rw [norm_inv, hw, inv_one])
  left_inv x := by
    apply lp.ext
    funext n
    change (w (e.symm n))⁻¹ * (w (e.symm n) * x (e (e.symm n))) = x n
    have h : w (e.symm n) ≠ 0 := by
      intro hz
      simpa [hz] using hw (e.symm n)
    rw [e.apply_symm_apply, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
  right_inv x := by
    apply lp.ext
    funext n
    change w n * ((w (e.symm (e n)))⁻¹ * x (e.symm (e n))) = x n
    have h : w n ≠ 0 := by
      intro hz
      simpa [hz] using hw n
    rw [e.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  map_add' x y := by
    apply lp.ext
    funext n
    exact mul_add (w n) (x (e n)) (y (e n))
  map_smul' c x := by
    apply lp.ext
    funext n
    change w n * (c * x (e n)) = c * (w n * x (e n))
    exact mul_left_comm _ _ _
  norm_map' x := by
    change ‖transform e w hw x‖ = ‖x‖
    rw [lp.norm_eq_tsum_rpow two_pos, lp.norm_eq_tsum_rpow two_pos x]
    change (∑' n, ‖w n * x (e n)‖ ^ (2 : ENNReal).toReal) ^
        (1 / (2 : ENNReal).toReal) =
      (∑' n, ‖x n‖ ^ (2 : ENNReal).toReal) ^ (1 / (2 : ENNReal).toReal)
    simp only [norm_mul, hw, one_mul]
    rw [e.tsum_eq (fun n => ‖x n‖ ^ (2 : ENNReal).toReal)]

end OMA.P_mo_476071

open OMA.P_mo_476071

theorem OMA.solution : type_of% @OMA.S_mo_476071.main := by
  intro θ
  let a : ℂ := 2 * Real.pi * Complex.I * θ
  let w : ℤ → ℂ := fun n => Complex.exp ((n : ℂ) * a)
  have hw (n : ℤ) : ‖w n‖ = 1 := by
    have he : (n : ℂ) * a = ((n * 2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      dsimp [a]
      push_cast
      ring
    simpa only [w, he] using Complex.norm_exp_ofReal_mul_I (n * 2 * Real.pi * θ)
  refine ⟨weightedPerm (Equiv.addRight 1) (fun _ => 1) (fun _ => norm_one),
    weightedPerm (Equiv.refl ℤ) w hw, ?_⟩
  intro x
  apply lp.ext
  funext n
  change 1 * (w (n + 1) * x (n + 1)) = Complex.exp a * (w n * (1 * x (n + 1)))
  simp only [one_mul, w, Int.cast_add, Int.cast_one, add_mul, one_mul, Complex.exp_add]
  ring
