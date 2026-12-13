import OMAStatements.S_mo_477681
import Mathlib
-- Credit: @pankajarm

noncomputable def OMA.normDetHom477681 (F : Type) [NormedField F] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) F →* ℝˣ where
  toFun g := Units.mk0 ‖g.val.det‖ (by
    rw [norm_ne_zero_iff]
    exact (Matrix.isUnit_det_of_left_inverse (B := g.inv) (by simp)).ne_zero)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [Matrix.det_mul]

theorem OMA.solution : type_of% @OMA.S_mo_477681.main := by
  intro F _ n
  refine ⟨(OMA.normDetHom477681 F n).ker, MonoidHom.normal_ker _, fun g => ?_⟩
  rw [MonoidHom.mem_ker, Units.ext_iff]
  rfl
