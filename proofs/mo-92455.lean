import OMAStatements.S_mo_92455
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_92455.main := by
  intro X Y _ _
  refine ⟨{ toFun := fun p => (ContinuousMap.fst.comp p, ContinuousMap.snd.comp p)
            invFun := fun q => q.1.prodMk q.2
            left_inv := fun p => by ext t <;> rfl
            right_inv := fun q => by ext t <;> rfl }, fun p t => rfl⟩
