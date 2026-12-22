import OMAStatements.S_mo_354185
import Mathlib

open OMA.S_mo_354185

theorem OMA.solution : type_of% @OMA.S_mo_354185.main := by
  intro U V pair z f x0 hz hmin
  have hstar0 : fenchelConjugate pair f z = (((-f x0 : ℝ)) : EReal) := by
    unfold fenchelConjugate
    apply le_antisymm
    · apply iSup_le
      intro x
      rw [hz x]
      exact EReal.coe_le_coe_iff.mpr (by linarith [hmin x])
    · refine le_trans ?_ (le_iSup _ x0)
      rw [hz x0]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hlow : ∀ x, ((f x0 : ℝ) : EReal) ≤ fenchelBiconjugate pair f x := by
    intro x
    unfold fenchelBiconjugate
    refine le_trans ?_ (le_iSup _ z)
    rw [hstar0, hz x, ← EReal.coe_sub]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hup : fenchelBiconjugate pair f x0 ≤ ((f x0 : ℝ) : EReal) := by
    unfold fenchelBiconjugate
    apply iSup_le
    intro w
    have h1 : (((pair x0 w - f x0 : ℝ)) : EReal) ≤ fenchelConjugate pair f w := by
      unfold fenchelConjugate
      exact le_iSup (fun x => (((pair x w - f x : ℝ)) : EReal)) x0
    calc ((pair x0 w : ℝ) : EReal) - fenchelConjugate pair f w
        ≤ ((pair x0 w : ℝ) : EReal) - (((pair x0 w - f x0 : ℝ)) : EReal) :=
          EReal.sub_le_sub le_rfl h1
      _ = ((f x0 : ℝ) : EReal) := by
          rw [← EReal.coe_sub]; congr 1; ring
  exact le_antisymm (le_trans (iInf_le _ x0) hup) (le_iInf hlow)
