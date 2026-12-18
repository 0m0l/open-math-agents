import OMAStatements.S_mo_423617
import Mathlib

-- Problem: zero divisors in Q_p ⊗ K pass to Q_p ⊗ D (MathOverflow 423617, Will Sawin's comment)
-- Credit: @yhay81
-- id ⊗ (S ↪ D) is an injective ring hom since Q_p is flat over the field Q.

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_423617.main := by
  intro p _ D _ _ S ⟨a, b, ha, hb, hab⟩
  let f : ℚ_[p] ⊗[ℚ] S →ₐ[ℚ] ℚ_[p] ⊗[ℚ] D :=
    Algebra.TensorProduct.map (AlgHom.id ℚ ℚ_[p]) S.val
  have hf : Function.Injective f := by
    have : Function.Injective ((S.val.toLinearMap).lTensor ℚ_[p]) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    exact this
  refine ⟨f a, f b, ?_, ?_, ?_⟩
  · intro h; exact ha (hf (h.trans (map_zero f).symm))
  · intro h; exact hb (hf (h.trans (map_zero f).symm))
  · rw [← map_mul, hab, map_zero]
