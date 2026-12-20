import OMAStatements.S_mo_351003

/-!
Proof for MathOverflow 351003: `Monad.adj T` witnesses `Monad.free T ⊣ Monad.forget T`,
and `Adjunction.rightAdjoint_preservesLimits` gives preservation of all small limits by
`Monad.forget T`.
Credit: @yhay81
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_351003.main := by
  intro C _ T
  exact ⟨⟨Monad.adj T⟩, (Monad.adj T).rightAdjoint_preservesLimits⟩
