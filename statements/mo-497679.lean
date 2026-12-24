import Mathlib

/-!
# A distinguished summand of `V ⊗ V*` in a rigid abelian tensor category

Source: https://mathoverflow.net/questions/497679

Let `k` be an algebraically closed field and let `𝒞` be a rigid abelian `k`-linear tensor category
with a commutativity constraint (in particular, the category of finite-dimensional representations
of a finite-dimensional cocommutative Hopf algebra `H` over `k`, which is a symmetric rigid abelian
`k`-linear tensor category).

Given a simple object `V` of `𝒞`, consider `W := V ⊗ V*`. There is a nonzero morphism `W → 𝟏`
(unique up to a scalar), and a unique indecomposable direct summand `W₀` of `W` through which this
morphism factors. The first question of MathOverflow 497679 asks whether `W₀` is necessarily
self-dual (`W₀ ≅ W₀*`).

Formalization notes:
* `k : Type` is an algebraically closed field (`[Field k] [IsAlgClosed k]`), and `H : Type` is a
  finite-dimensional cocommutative Hopf algebra over `k` (`[Ring H] [HopfAlgebra k H]
  [Coalgebra.IsCocomm k H] [FiniteDimensional k H]`).
* `Rep k H` is the type of finite-dimensional `k`-linear representations of `H`, equipped with
  direct sums (`Rep.sum`), the unit representation (`Rep.unit`), tensor products (`Rep.tensor`),
  and dual representations (`Rep.dual`, using the antipode).
* `theorem main` states the positive answer to the first question of MO 497679 for every
  finite-dimensional cocommutative Hopf algebra `H` over an algebraically closed field `k`:
  whenever `V` is simple, `W₀` is an indecomposable direct summand of `V ⊗ V*` (with complement
  `U`), and a nonzero `H`-module morphism `φ : V ⊗ V* → 𝟏` factors through `W₀`, then `W₀ ≅ W₀*`.
-/

namespace OMA.S_mo_497679

open scoped TensorProduct

/-- A finite-dimensional `k`-linear representation of a `k`-algebra `H`. -/
structure Rep (k H : Type) [Field k] [Ring H] [Algebra k H] where
  /-- The underlying `k`-vector space. -/
  V : Type
  [instAddCommGroup : AddCommGroup V]
  [instModule : Module k V]
  [instFiniteDimensional : FiniteDimensional k V]
  /-- The `k`-algebra homomorphism defining the action of `H`. -/
  ρ : H →ₐ[k] Module.End k V

section

variable {k H : Type} [Field k] [Ring H] [Algebra k H]

instance (A : Rep k H) : AddCommGroup A.V := A.instAddCommGroup
instance (A : Rep k H) : Module k A.V := A.instModule
instance (A : Rep k H) : FiniteDimensional k A.V := A.instFiniteDimensional

/-- A `k`-linear map is a morphism of representations if it intertwines the `H`-actions. -/
def Rep.IsHom {A B : Rep k H} (f : A.V →ₗ[k] B.V) : Prop :=
  ∀ (h : H) (v : A.V), f (A.ρ h v) = B.ρ h (f v)

/-- Isomorphism of representations: a `k`-linear equivalence intertwining the `H`-actions. -/
def Rep.Iso (A B : Rep k H) : Prop :=
  ∃ e : A.V ≃ₗ[k] B.V, ∀ (h : H) (v : A.V), e (A.ρ h v) = B.ρ h (e v)

/-- Direct sum of two representations. -/
noncomputable def Rep.sum (A B : Rep k H) : Rep k H where
  V := A.V × B.V
  ρ := (LinearMap.prodMapAlgHom k A.V B.V).comp (A.ρ.prod B.ρ)

/-- A representation is simple if it is nonzero and has no proper nontrivial `H`-submodules. -/
def Rep.IsSimple (A : Rep k H) : Prop :=
  Nontrivial A.V ∧ ∀ S : Submodule k A.V, (∀ h : H, ∀ v ∈ S, A.ρ h v ∈ S) → S = ⊥ ∨ S = ⊤

/-- A representation is indecomposable if it is nonzero and cannot be written as a direct sum of
two nonzero representations. -/
def Rep.IsIndecomposable (A : Rep k H) : Prop :=
  Nontrivial A.V ∧ ∀ B C : Rep k H, A.Iso (B.sum C) → Subsingleton B.V ∨ Subsingleton C.V

end

section

variable {k H : Type} [Field k] [Ring H] [Bialgebra k H]

/-- The tensor unit representation `𝟏`: `k` with `H` acting via the counit. -/
noncomputable def Rep.unit : Rep k H where
  V := k
  ρ := (Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k H)

/-- Tensor product of representations: `H` acts through the comultiplication. -/
noncomputable def Rep.tensor (A B : Rep k H) : Rep k H where
  V := A.V ⊗[k] B.V
  ρ := (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    ((Algebra.TensorProduct.map A.ρ B.ρ).comp (Bialgebra.comulAlgHom k H))

end

section

variable {k H : Type} [Field k] [Ring H] [HopfAlgebra k H]

/-- The dual representation `A*`: `Module.Dual k A.V` with `h` acting by precomposition with
`A.ρ (antipode k h)`. -/
noncomputable def Rep.dual (A : Rep k H) : Rep k H where
  V := Module.Dual k A.V
  ρ :=
    { toFun := fun h => (A.ρ (HopfAlgebra.antipode k h)).dualMap
      map_one' := by
        ext f v
        simp [LinearMap.dualMap_apply]
      map_mul' := fun h₁ h₂ => by
        ext f v
        simp [LinearMap.dualMap_apply, HopfAlgebra.antipode_mul_antidistrib]
      map_zero' := by
        ext f v
        simp [LinearMap.dualMap_apply]
      map_add' := fun h₁ h₂ => by
        ext f v
        simp [LinearMap.dualMap_apply]
      commutes' := fun c => by
        ext f v
        simp [LinearMap.dualMap_apply, Algebra.algebraMap_eq_smul_one] }

end

theorem main :
    ∀ (k H : Type) [Field k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H]
      [Coalgebra.IsCocomm k H] [FiniteDimensional k H]
      (V W₀ U : Rep k H),
      V.IsSimple →
      W₀.IsIndecomposable →
      ∀ (e : (V.tensor V.dual).V ≃ₗ[k] (W₀.sum U).V),
        (∀ (h : H) (w : (V.tensor V.dual).V),
          e ((V.tensor V.dual).ρ h w) = (W₀.sum U).ρ h (e w)) →
        ∀ (φ : (V.tensor V.dual).V →ₗ[k] (Rep.unit (k := k) (H := H)).V),
          φ ≠ 0 →
          Rep.IsHom φ →
          (∃ ψ : W₀.V →ₗ[k] (Rep.unit (k := k) (H := H)).V,
            Rep.IsHom ψ ∧ ∀ w, φ w = ψ (e w).1) →
          W₀.Iso W₀.dual := by
  sorry

end OMA.S_mo_497679
