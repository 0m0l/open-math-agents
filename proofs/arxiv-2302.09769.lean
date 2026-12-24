import OMAStatements.S_arxiv_2302_09769
import Mathlib
open scoped TensorProduct
open Coalgebra TensorProduct OMA.S_arxiv_2302_09769
noncomputable section
private lemma extSelf : IsAbelianExtension ℂ ℂ := by
  refine ⟨ℂ, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, BialgHom.id ℂ ℂ, BialgHom.id ℂ ℂ, Function.injective_id, Function.surjective_id, ?_, ?_⟩
  · ext x
    simp
    apply (TensorProduct.lid ℂ ℂ).injective
    simp [BialgHom.toCoalgHom_apply]
  · simp
    rfl
private def yd : YetterDrinfeld (k := ℂ) (A := ℂ) (V := ℂ) where
  action := Algebra.ofId ℂ _
  coaction := TensorProduct.mk ℂ ℂ ℂ 1
  counital := by simp
  coassociative := by simp
  compatibility := by
    intro a v
    conv_lhs => arg 2; rw [show a = a • (1 : ℂ) by simp]
    conv_rhs => arg 2; rw [show a = a • (1 : ℂ) by simp]
    simp [compatibilityLeft, compatibilityRight]
    apply (TensorProduct.lid ℂ ℂ).injective
    simp
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_09769.main) := by
  intro h
  obtain ⟨n,b,r,hn,_⟩ := h ℂ inferInstance inferInstance inferInstance ℂ inferInstance inferInstance inferInstance extSelf ℂ inferInstance inferInstance inferInstance yd
  have he := Module.finrank_eq_card_basis b
  simp at he
  omega
