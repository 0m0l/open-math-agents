import Mathlib

/-!
# Isomorphism of twisted convolution algebras for a quasitriangular Hopf algebra

Source: https://mathoverflow.net/questions/284204

Let `H` be a finite-dimensional quasitriangular Hopf algebra over a field `k` with R-matrix
`R ∈ H ⊗[k] H`. Equip the dual `H^*` with the twisted convolution product
`α ⬝_Q β = ⟨α_(1) ⊗ β_(1), Q⟩ (α_(2) ★ β_(2))`, where `★` is the convolution product on `H^*`
and `Δ^*(α) = α_(1) ⊗ α_(2)` is the dual comultiplication.

We ask whether the twisted algebras `(H^*, ⬝_R)` and `(H^*, ⬝_{R_{21}^{-1}})` are isomorphic.
-/

namespace OMA.S_mo_284204

open scoped TensorProduct

section Definitions

variable (k H : Type) [Field k] [Ring H] [HopfAlgebra k H]

/-- Embedding of `H ⊗[k] H` into `H ⊗[k] (H ⊗[k] H)` in the first and second factors. -/
noncomputable def ι₁₂ : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.map (AlgHom.id k H) Algebra.TensorProduct.includeLeft

/-- Embedding of `H ⊗[k] H` into `H ⊗[k] (H ⊗[k] H)` in the first and third factors. -/
noncomputable def ι₁₃ : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.map (AlgHom.id k H) Algebra.TensorProduct.includeRight

/-- Embedding of `H ⊗[k] H` into `H ⊗[k] (H ⊗[k] H)` in the second and third factors. -/
noncomputable def ι₂₃ : H ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.includeRight

/-- A quasitriangular structure on a Hopf algebra `H` over `k`. -/
structure Quasitriangular where
  /-- The universal R-matrix `R ∈ H ⊗[k] H`. -/
  R : H ⊗[k] H
  /-- The multiplicative inverse `R⁻¹ ∈ H ⊗[k] H`. -/
  RInv : H ⊗[k] H
  /-- Right inverse property `R * R⁻¹ = 1`. -/
  R_mul_RInv : R * RInv = 1
  /-- Left inverse property `R⁻¹ * R = 1`. -/
  RInv_mul_R : RInv * R = 1
  /-- Intertwining property `R * Δ(h) = Δᵒᵖ(h) * R` (equivalently `R₂₁⁻¹ Δ(h) R₂₁ = Δᵒᵖ(h)`). -/
  intertwine : ∀ h : H,
    R * Coalgebra.comul (R := k) h =
      Algebra.TensorProduct.comm k H H (Coalgebra.comul (R := k) h) * R
  /-- First quasitriangular axiom `(Δ ⊗ id)(R) = R₁₃ R₂₃`. -/
  comul_left_R :
    (Algebra.TensorProduct.assoc k k k H H H :
        (H ⊗[k] H) ⊗[k] H →ₐ[k] H ⊗[k] (H ⊗[k] H))
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H)) R) =
      ι₁₃ k H R * ι₂₃ k H R
  /-- Second quasitriangular axiom `(id ⊗ Δ)(R) = R₁₃ R₁₂`. -/
  comul_right_R :
    (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)) R =
      ι₁₃ k H R * ι₁₂ k H R

variable [Module.Finite k H]

/-- The comultiplication `Δ^* : H^* → H^* ⊗[k] H^*` dual to multiplication on `H`. -/
noncomputable def dualComul : Module.Dual k H →ₗ[k] Module.Dual k H ⊗[k] Module.Dual k H :=
  (TensorProduct.dualDistribEquiv k H H).symm.toLinearMap.comp
    (LinearMap.dualMap (LinearMap.mul' k H))

/-- The convolution product `α ★ β` on `H^*` dual to `Δ` on `H`, uncurried on `H^* ⊗[k] H^*`. -/
noncomputable def convMulUncurried :
    Module.Dual k H ⊗[k] Module.Dual k H →ₗ[k] Module.Dual k H :=
  (LinearMap.dualMap (Coalgebra.comul (R := k) (A := H))).comp (TensorProduct.dualDistrib k H H)

/-- The convolution product `α ★ β` on `H^*` dual to `Δ` on `H`. -/
noncomputable def convMul : Module.Dual k H →ₗ[k] Module.Dual k H →ₗ[k] Module.Dual k H :=
  LinearMap.compr₂ (TensorProduct.mk k (Module.Dual k H) (Module.Dual k H)) (convMulUncurried k H)

/-- Bilinear extension of `(α₁ ⊗ α₂, β₁ ⊗ β₂) ↦ ⟨α₁ ⊗ β₁, Q⟩ (α₂ ★ β₂)`. -/
noncomputable def twistedMulAux (Q : H ⊗[k] H) :
    (Module.Dual k H ⊗[k] Module.Dual k H) →ₗ[k]
      (Module.Dual k H ⊗[k] Module.Dual k H) →ₗ[k] Module.Dual k H :=
  let evalQ : Module.Dual k H ⊗[k] Module.Dual k H →ₗ[k] k :=
    (LinearMap.applyₗ Q).comp (TensorProduct.dualDistrib k H H)
  let swap4 := (TensorProduct.tensorTensorTensorComm k
    (Module.Dual k H) (Module.Dual k H) (Module.Dual k H) (Module.Dual k H)).toLinearMap
  let core := ((TensorProduct.lid k (Module.Dual k H)).toLinearMap.comp
    (TensorProduct.map evalQ (convMulUncurried k H))).comp swap4
  LinearMap.compr₂ (TensorProduct.mk k _ _) core

/-- The twisted multiplication `α ⬝_Q β = ⟨α_(1) ⊗ β_(1), Q⟩ (α_(2) ★ β_(2))` on `H^*`. -/
noncomputable def twistedMul (Q : H ⊗[k] H) (α β : Module.Dual k H) : Module.Dual k H :=
  twistedMulAux k H Q (dualComul k H α) (dualComul k H β)

end Definitions

/-- For any finite-dimensional quasitriangular Hopf algebra `(H, R)` over a field `k`,
the twisted convolution algebras `(H^*, ⬝_R)` and `(H^*, ⬝_{R_{21}^{-1}})` are isomorphic
via a `k`-linear bijection preserving the unit `counit`. -/
theorem main :
    ∀ {k H : Type} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
      (q : Quasitriangular k H),
      let R₂₁Inv : H ⊗[k] H := Algebra.TensorProduct.comm k H H q.RInv
      ∃ e : Module.Dual k H ≃ₗ[k] Module.Dual k H,
        e (Coalgebra.counit (R := k) (A := H)) = Coalgebra.counit (R := k) (A := H) ∧
        ∀ α β : Module.Dual k H,
          e (twistedMul k H q.R α β) = twistedMul k H R₂₁Inv (e α) (e β) := by
  sorry

end OMA.S_mo_284204
