import OMAStatements.S_mo_353500
import Mathlib.GroupTheory.SemidirectProduct

open OMA.S_mo_353500

theorem OMA.solution : type_of% @OMA.S_mo_353500.main := by
  intro G H _ _ τ α hequiv hpeiffer
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; rfl
  · intro x y
    simp only [tgt, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, hequiv]
    simp only [mul_assoc, inv_mul_cancel_left]
  · intro g₁ g₂
    ext <;> simp [idMor]
  · intro g
    simp [src, tgt, idMor]
  · intro a b c
    ext <;> simp [vcomp, mul_assoc]
  · intro a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext <;> simp [vcomp, idMor]
    · ext <;> simp [vcomp, idMor, src]
    · rfl
    · simp [tgt, vinv, src, ← mul_assoc]
    · ext <;> simp [vcomp, vinv, idMor, src]
    · ext <;> simp [vcomp, vinv, idMor, tgt]
  · intro a₁ a₂ b₁ b₂ ha hb
    have ha' : a₂.right = τ a₁.left * a₁.right := ha
    ext
    · simp only [vcomp, SemidirectProduct.mul_left, ha', map_mul, MulAut.mul_apply, hpeiffer]
      simp only [mul_assoc, inv_mul_cancel_left]
    · simp [vcomp]
