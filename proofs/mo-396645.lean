import OMAStatements.S_mo_396645
import Mathlib

/-!
Subtracting a real preserves the imaginary part. Its positive lower bound excludes zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_396645.main := by
  intro z hz t
  have h : z.im ≤ ‖z - (t : ℂ)‖ := by
    simpa using Complex.im_le_norm (z - (t : ℂ))
  exact ⟨h, norm_pos_iff.mp (hz.trans_le h)⟩
