import OMAStatements.S_mo_334839
import Mathlib

namespace OMA.W237
open scoped TensorProduct

noncomputable def gg (c : RatFunc (ZMod 2)) :
    DualNumber (ZMod 2) →ₐ[ZMod 2] (RatFunc (ZMod 2) ⊗[ZMod 2] DualNumber (ZMod 2)) :=
  DualNumber.lift ⟨(Algebra.ofId _ _, c ⊗ₜ DualNumber.eps), by
    constructor
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · intro a; show _ * _ = _ * _; exact mul_comm (G := RatFunc (ZMod 2) ⊗[ZMod 2] DualNumber (ZMod 2)) _ _⟩

noncomputable def GG (c : RatFunc (ZMod 2)) :
    (RatFunc (ZMod 2) ⊗[ZMod 2] DualNumber (ZMod 2)) →ₐ[RatFunc (ZMod 2)]
    (RatFunc (ZMod 2) ⊗[ZMod 2] DualNumber (ZMod 2)) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (gg c) (fun x y => by show _ * _ = _ * _; exact mul_comm (G := RatFunc (ZMod 2) ⊗[ZMod 2] DualNumber (ZMod 2)) _ _)

theorem GG_eps (c d : RatFunc (ZMod 2)) :
    GG c (d ⊗ₜ DualNumber.eps) = (d * c) ⊗ₜ DualNumber.eps := by
  simp [GG, gg, Algebra.ofId_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

theorem GG_comp (c d : RatFunc (ZMod 2)) (h : d * c = 1) :
    (GG c).comp (GG d) = AlgHom.id _ _ := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply DualNumber.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, GG_eps, AlgHom.id_apply, mul_assoc, h, mul_one]

noncomputable def psi : (RatFunc (ZMod 2) ⊗[ZMod 2] DualNumber (ZMod 2)) ≃ₐ[RatFunc (ZMod 2)]
    (RatFunc (ZMod 2) ⊗[ZMod 2] DualNumber (ZMod 2)) :=
  AlgEquiv.ofAlgHom (GG RatFunc.X) (GG RatFunc.X⁻¹)
    (GG_comp _ _ (inv_mul_cancel₀ RatFunc.X_ne_zero))
    (GG_comp _ _ (mul_inv_cancel₀ RatFunc.X_ne_zero))

theorem two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

end OMA.W237

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_334839.main := by
  intro H
  have : Finite (DualNumber (ZMod 2)) := inferInstanceAs (Finite (ZMod 2 × ZMod 2))
  have key := H (ZMod 2) (DualNumber (ZMod 2)) (TrivSqZeroExt.sndHom (ZMod 2) (ZMod 2))
    (by
      intro x hx
      have h1 := hx 1
      have h2 := hx DualNumber.eps
      simp at h1 h2
      ext <;> simp [h1, h2])
    (by
      intro x hx
      have h1 := hx 1
      have h2 := hx DualNumber.eps
      simp at h1 h2
      ext <;> simp [h1, h2])
    (by
      intro φ
      have h0 : TrivSqZeroExt.fst (φ DualNumber.eps) = 0 := by
        have h : φ DualNumber.eps * φ DualNumber.eps = 0 := by
          rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
        have := congrArg TrivSqZeroExt.fst h
        simpa using this
      have h1 : TrivSqZeroExt.snd (φ DualNumber.eps) = 1 := by
        rcases OMA.W237.two_cases (TrivSqZeroExt.snd (φ DualNumber.eps)) with h | h
        · exfalso
          have : φ DualNumber.eps = 0 := by ext <;> simp [h0, h]
          have h2 : (DualNumber.eps : DualNumber (ZMod 2)) = 0 := by
            apply φ.injective; rw [this, map_zero]
          have := congrArg TrivSqZeroExt.snd h2
          simp at this
        · exact h
      apply LinearMap.ext
      intro b
      have hb : b = TrivSqZeroExt.fst b • (1 : DualNumber (ZMod 2))
          + TrivSqZeroExt.snd b • DualNumber.eps := by
        ext <;> simp
      rw [hb]
      simp [h1])
    (RatFunc (ZMod 2)) OMA.W237.psi
  have k2 := congrArg (fun L => TensorProduct.rid _ _ (L (1 ⊗ₜ DualNumber.eps))) key
  simp [OMA.W237.psi, OMA.W237.GG_eps] at k2
  have k3 : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Polynomial.X
      = algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) 1 := by
    rw [RatFunc.algebraMap_X, map_one]; exact k2
  exact Polynomial.X_ne_C (1 : ZMod 2) (RatFunc.algebraMap_injective (ZMod 2) k3)
