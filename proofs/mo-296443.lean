import OMAStatements.S_mo_296443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_296443.main := by
  rintro ⟨e, he⟩
  let χ : OMA.S_mo_296443.H (OMA.S_mo_296443.L × OMA.S_mo_296443.L) :=
    (Int.castAddHom ℂ).comp ((AddMonoidHom.fst ℤ ℤ).comp
      (AddMonoidHom.snd OMA.S_mo_296443.L OMA.S_mo_296443.L))
  have h := DFunLike.congr_fun (e.injective (he χ)) ((1,0),(0,0))
  simp [χ, OMA.S_mo_296443.shear] at h
