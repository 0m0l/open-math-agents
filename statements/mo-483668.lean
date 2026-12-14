import Mathlib

/-!
# Explicit Drinfeld twists for the three fiber functors of Rep(D₄)

Source: https://mathoverflow.net/questions/483668

It is well-known that the fusion category `Rep(D₄)` of finite-dimensional complex
representations of the dihedral group `D₄` of order `8` admits three distinct
monoidal fiber functors up to monoidal natural isomorphism. We give explicit,
concrete constructions of the two non-trivial Drinfeld 2-cocycle twists
`J₁, J₂ ∈ ℂ[D₄] ⊗ ℂ[D₄]` corresponding to the two Klein four-subgroups
`K₁ = ⟨r², s⟩` and `K₂ = ⟨r², sr⟩` of `D₄`:

* `J₁ = (1/2) (1 + s) ⊗ 1 + (1/2) (1 - s) ⊗ r²`,
* `J₂ = (1/2) (1 + sr) ⊗ 1 + (1/2) (1 - sr) ⊗ r²`.

Both `J₁` and `J₂` satisfy the exact Drinfeld 2-cocycle equation and counitality
(requiring no non-trivial quasi-Hopf associator), define genuine twisted Hopf
algebras `(ℂ[D₄], Δᵢ, ε, Sᵢ)` with pairwise distinct comultiplications `Δ, Δ₁, Δ₂`,
are pairwise non-gauge-equivalent (yielding three genuinely distinct monoidal fiber
functors on `Rep(D₄)`), and moreover each twisted Hopf algebra `(ℂ[D₄], Δᵢ, ε, Sᵢ)`
is abstractly isomorphic as a Hopf algebra to `ℂ[D₄]` (explaining why neither
`ℂ[Q₈]` nor the Kac–Paljutkin Hopf algebra `H₈` arises here).
-/

namespace OMA.S_mo_483668

open scoped TensorProduct

/-- The complex group algebra `ℂ[D₄]` of the dihedral group of order 8. -/
abbrev H := MonoidAlgebra ℂ (DihedralGroup 4)

/-- The central involution `r² ∈ D₄`. -/
abbrev r₂ : DihedralGroup 4 := DihedralGroup.r 2

/-- The reflection `s ∈ D₄`. -/
abbrev s₀ : DihedralGroup 4 := DihedralGroup.sr 0

/-- The reflection `sr ∈ D₄`. -/
abbrev s₁ : DihedralGroup 4 := DihedralGroup.sr 1

/-- First non-trivial Drinfeld twist `J₁ ∈ ℂ[D₄] ⊗ ℂ[D₄]` supported on `K₁ = ⟨r², s⟩`. -/
noncomputable def J₁ : H ⊗[ℂ] H :=
  ((1 / 2 : ℂ) • (1 + MonoidAlgebra.single s₀ 1)) ⊗ₜ[ℂ] (1 : H) +
    ((1 / 2 : ℂ) • (1 - MonoidAlgebra.single s₀ 1)) ⊗ₜ[ℂ] MonoidAlgebra.single r₂ 1

/-- Second non-trivial Drinfeld twist `J₂ ∈ ℂ[D₄] ⊗ ℂ[D₄]` supported on `K₂ = ⟨r², sr⟩`. -/
noncomputable def J₂ : H ⊗[ℂ] H :=
  ((1 / 2 : ℂ) • (1 + MonoidAlgebra.single s₁ 1)) ⊗ₜ[ℂ] (1 : H) +
    ((1 / 2 : ℂ) • (1 - MonoidAlgebra.single s₁ 1)) ⊗ₜ[ℂ] MonoidAlgebra.single r₂ 1

/-- Standard comultiplication `Δ₀ : H →ₐ[ℂ] H ⊗[ℂ] H` of `ℂ[D₄]`. -/
noncomputable abbrev Δ₀ : H →ₐ[ℂ] H ⊗[ℂ] H := Bialgebra.comulAlgHom ℂ H

/-- Standard counit `ε₀ : H →ₗ[ℂ] ℂ` of `ℂ[D₄]`. -/
noncomputable abbrev ε₀ : H →ₗ[ℂ] ℂ := Coalgebra.counit

/-- Standard antipode `S₀ : H →ₗ[ℂ] H` of `ℂ[D₄]`. -/
noncomputable abbrev S₀ : H →ₗ[ℂ] H := HopfAlgebra.antipode ℂ

/-- A Drinfeld 2-cocycle twist on `H = ℂ[D₄]`: an invertible element of `H ⊗ H`
satisfying the 2-cocycle identity in `H ⊗ H ⊗ H` and left/right counitality. -/
def IsDrinfeldTwist (J : H ⊗[ℂ] H) : Prop :=
  IsUnit J ∧
    Algebra.TensorProduct.includeLeftRingHom J * LinearMap.rTensor H Δ₀.toLinearMap J =
      (TensorProduct.assoc ℂ H H H).symm (1 ⊗ₜ[ℂ] J) *
        (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ₀.toLinearMap J) ∧
    TensorProduct.lid ℂ H (LinearMap.rTensor H ε₀ J) = 1 ∧
    TensorProduct.rid ℂ H (LinearMap.lTensor H ε₀ J) = 1

/-- Gauge equivalence of two Drinfeld twists via `v ∈ Hˣ`:
`J' = (v ⊗ v) * J * Δ₀(v⁻¹)`. -/
def GaugeEquiv (J J' : H ⊗[ℂ] H) : Prop :=
  ∃ v : Hˣ, J' = ((v : H) ⊗ₜ[ℂ] (v : H)) * J * Δ₀ (↑v⁻¹ : H)

/-- Verification that `(H, Δ', ε₀, S')` is the genuine Hopf algebra obtained by
twisting `H = ℂ[D₄]` by `(J, Jinv)` without changing the multiplication or counit. -/
def IsTwistedHopfAlgebra (J Jinv : H ⊗[ℂ] H) (Δ' : H →ₐ[ℂ] H ⊗[ℂ] H) (S' : H →ₗ[ℂ] H) : Prop :=
  J * Jinv = 1 ∧
    Jinv * J = 1 ∧
    (∀ x : H, Δ' x = J * Δ₀ x * Jinv) ∧
    (∀ x : H,
      LinearMap.rTensor H Δ'.toLinearMap (Δ' x) =
        (TensorProduct.assoc ℂ H H H).symm (LinearMap.lTensor H Δ'.toLinearMap (Δ' x))) ∧
    (∀ x : H, TensorProduct.lid ℂ H (LinearMap.rTensor H ε₀ (Δ' x)) = x) ∧
    (∀ x : H, TensorProduct.rid ℂ H (LinearMap.lTensor H ε₀ (Δ' x)) = x) ∧
    (∀ x : H, LinearMap.mul' ℂ H (LinearMap.rTensor H S' (Δ' x)) = ε₀ x • (1 : H)) ∧
    (∀ x : H, LinearMap.mul' ℂ H (LinearMap.lTensor H S' (Δ' x)) = ε₀ x • (1 : H))

/-- Abstract Hopf-algebra isomorphism between `(H, Δ', ε₀, S')` and `H = ℂ[D₄]`. -/
def IsHopfAlgebraIsoToBase (Δ' : H →ₐ[ℂ] H ⊗[ℂ] H) (S' : H →ₗ[ℂ] H) : Prop :=
  ∃ φ : H ≃ₐ[ℂ] H,
    (∀ x : H, Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom (Δ₀ x) = Δ' (φ x)) ∧
      (∀ x : H, ε₀ (φ x) = ε₀ x) ∧
      (∀ x : H, φ (S₀ x) = S' (φ x))

/-- Left-factor `H`-action on `U ⊗[ℂ] V` from a representation `φU : H →ₐ[ℂ] Module.End ℂ U`. -/
noncomputable def actLeft (U V : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (φU : H →ₐ[ℂ] Module.End ℂ U) : H →ₐ[ℂ] Module.End ℂ (U ⊗[ℂ] V) where
  toFun a := LinearMap.rTensor V (φU a)
  map_one' := by ext u v; simp
  map_mul' a b := by ext u v; simp
  map_zero' := by ext u v; simp
  map_add' a b := by ext u v; simp
  commutes' c := by ext u v; simp [Algebra.algebraMap_eq_smul_one]

/-- Right-factor `H`-action on `U ⊗[ℂ] V` from a representation `φV : H →ₐ[ℂ] Module.End ℂ V`. -/
noncomputable def actRight (U V : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (φV : H →ₐ[ℂ] Module.End ℂ V) : H →ₐ[ℂ] Module.End ℂ (U ⊗[ℂ] V) where
  toFun b := LinearMap.lTensor U (φV b)
  map_one' := by ext u v; simp
  map_mul' a b := by ext u v; simp
  map_zero' := by ext u v; simp
  map_add' a b := by ext u v; simp
  commutes' c := by ext u v; simp [Algebra.algebraMap_eq_smul_one]

/-- Induced `ℂ`-algebra action of `H ⊗[ℂ] H` on the tensor product `U ⊗[ℂ] V` of two
`ℂ[D₄]`-representations `φU, φV`. -/
noncomputable def act₂ (U V : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (φU : H →ₐ[ℂ] Module.End ℂ U) (φV : H →ₐ[ℂ] Module.End ℂ V) :
    H ⊗[ℂ] H →ₐ[ℂ] Module.End ℂ (U ⊗[ℂ] V) :=
  Algebra.TensorProduct.lift (actLeft U V φU) (actRight U V φV) (fun a b => by
    ext u v
    simp [actLeft, actRight, Module.End.mul_apply])

/-- Tensor-product representation `H →ₐ[ℂ] Module.End ℂ (U ⊗[ℂ] V)` via `Δ₀`. -/
noncomputable def tensorRep (U V : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (φU : H →ₐ[ℂ] Module.End ℂ U) (φV : H →ₐ[ℂ] Module.End ℂ V) :
    H →ₐ[ℂ] Module.End ℂ (U ⊗[ℂ] V) :=
  (act₂ U V φU φV).comp Δ₀

/-- On every triple of `ℂ[D₄]`-representations `(U, φU), (V, φV), (W, φW)`, the twist `J`
gives a `ℂ`-linear coherence isomorphism `μ_{U,V} = act₂ U V φU φV J` intertwining `Δ'`
with `Δ₀` and satisfying the associativity pentagon with trivial associator. -/
def IsMonoidalFiberCoherence (J : H ⊗[ℂ] H) (Δ' : H →ₐ[ℂ] H ⊗[ℂ] H) : Prop :=
  ∀ (U V W : Type)
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φU : H →ₐ[ℂ] Module.End ℂ U) (φV : H →ₐ[ℂ] Module.End ℂ V) (φW : H →ₐ[ℂ] Module.End ℂ W),
    IsUnit (act₂ U V φU φV J) ∧
      (∀ (h : H) (x : U ⊗[ℂ] V),
        act₂ U V φU φV J (act₂ U V φU φV (Δ' h) x) =
          act₂ U V φU φV (Δ₀ h) (act₂ U V φU φV J x)) ∧
      ((TensorProduct.assoc ℂ U V W).toLinearMap ∘ₗ
          act₂ (U ⊗[ℂ] V) W (tensorRep U V φU φV) φW J ∘ₗ
          LinearMap.rTensor W (act₂ U V φU φV J) =
        act₂ U (V ⊗[ℂ] W) φU (tensorRep V W φV φW) J ∘ₗ
          LinearMap.lTensor U (act₂ V W φV φW J) ∘ₗ
          (TensorProduct.assoc ℂ U V W).toLinearMap)

/-- Main theorem: `J₁, J₂` are explicit, pairwise non-gauge-equivalent Drinfeld 2-cocycle
twists of `ℂ[D₄]` (distinct from `1 ⊗ 1`), defining genuine twisted Hopf algebra
structures `(ℂ[D₄], Δᵢ, ε₀, Sᵢ)` with monoidal fiber-functor coherence on `Rep(D₄)`
(with trivial associator), pairwise distinct coproducts `Δ₀, Δ₁, Δ₂`, and abstract Hopf
isomorphisms to `ℂ[D₄]`. -/
theorem main :
    IsDrinfeldTwist J₁ ∧
      IsDrinfeldTwist J₂ ∧
      ¬ GaugeEquiv (1 ⊗ₜ[ℂ] (1 : H)) J₁ ∧
      ¬ GaugeEquiv (1 ⊗ₜ[ℂ] (1 : H)) J₂ ∧
      ¬ GaugeEquiv J₁ J₂ ∧
      ∃ (Δ₁ Δ₂ : H →ₐ[ℂ] H ⊗[ℂ] H) (S₁ S₂ : H →ₗ[ℂ] H),
        IsTwistedHopfAlgebra J₁ J₁ Δ₁ S₁ ∧
          IsTwistedHopfAlgebra J₂ J₂ Δ₂ S₂ ∧
          IsMonoidalFiberCoherence J₁ Δ₁ ∧
          IsMonoidalFiberCoherence J₂ Δ₂ ∧
          Δ₁ ≠ Δ₀ ∧
          Δ₂ ≠ Δ₀ ∧
          Δ₁ ≠ Δ₂ ∧
          IsHopfAlgebraIsoToBase Δ₁ S₁ ∧
          IsHopfAlgebraIsoToBase Δ₂ S₂ := by
  sorry

end OMA.S_mo_483668
