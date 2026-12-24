import OMAStatements.S_mo_353500

open OMA.S_mo_353500

theorem OMA.solution : type_of% @OMA.S_mo_353500.main := by
  intro G H _ _ τ α heq hpeiffer
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [tgt, heq, mul_assoc]
  · intro g₁ g₂
    apply SemidirectProduct.ext
    · simp [idMor]
    · rfl
  · intro g
    simp [src, tgt, idMor]
  · intro a b c
    simp [vcomp, mul_assoc]
  · intro a
    cases a
    simp [vcomp, vinv, idMor, src, tgt]
  · intro a₁ a₂ b₁ b₂ ha _
    change a₂.right = τ a₁.left * a₁.right at ha
    apply SemidirectProduct.ext
    · simp [vcomp, ha, MulAut.mul_apply, hpeiffer, mul_assoc]
    · rfl
