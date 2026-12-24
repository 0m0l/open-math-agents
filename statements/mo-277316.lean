import Mathlib

/-!
# Categorical interpretation of the quantum double `D(A, B, η)`

Source: https://mathoverflow.net/questions/277316 (Manuel Bärenz, 2017-07-26; edited 2017-11-10;
CC BY-SA).

For Hopf algebras `A` and `B` over a field `k` and a (possibly degenerate) skew-Hopf pairing
`η : A ⊗[k] B →ₗ[k] k`, Klimyk and Schmüdgen (*Quantum Groups and Their Representations*,
Springer, 1997, Section 8.2.1) define the generalized quantum double `D(A, B, η)` on `B ⊗[k] A`:
- `η` is a dual bialgebra pairing of `A` and `Bᵐᵒᵖ`, satisfying `η(a ⊗ 1) = ε_A(a)`,
  `η(1 ⊗ b) = ε_B(b)`, `η(a₁ a₂ ⊗ b) = ∑ η(a₁ ⊗ b₍₁₎) η(a₂ ⊗ b₍₂₎)`, and
  `η(a ⊗ b₁ b₂) = ∑ η(a₍₂₎ ⊗ b₁) η(a₍₁₎ ⊗ b₂)`, with two-sided convolution inverse
  `η̄(a ⊗ b) = η(S_A(a) ⊗ b)`.
- The quantum double `D(A, B, η)` is `B ⊗[k] A` with unit `1 ⊗ 1` and twisted multiplication
  `(b₁ ⊗ a₁)(b₂ ⊗ a₂) = ∑ η(S_A(a₁₍₁₎) ⊗ b₂₍₁₎) η(a₁₍₃₎ ⊗ b₂₍₃₎) (b₁ b₂₍₂₎ ⊗ a₁₍₂₎ a₂)`,
  recovering Drinfeld's quantum double `D(A)` when `B = (A*)ᵐᵒᵖ` with the evaluation pairing.

In the edit to the question, the author proposes that the category of left `D(A, B, η)`-modules is
equivalent to the category of `k`-vector spaces `M` that are both left `A`-modules and right
`B`-modules (compatible with the `k`-vector space structure) and satisfy
`∑ η(a₍₁₎ ⊗ b₍₁₎) ((a₍₂₎ · m) · b₍₂₎) = ∑ η(a₍₂₎ ⊗ b₍₂₎) (a₍₁₎ · (m · b₍₁₎))`
for all `a ∈ A`, `b ∈ B`, and `m ∈ M`.

Conventions:
- Left `D(A, B, η)`-modules are `k`-vector spaces with a unital, multiplicative `k`-linear action
  of `(B ⊗[k] A, doubleMul η)` and intertwining `k`-linear morphisms (canonically isomorphic to the
  category of left modules over the `k`-algebra `D(A, B, η)`).
- Compatible `(A, B)`-modules are `k`-vector spaces equipped with a left `A`-action (`k`-algebra
  module) and a right `B`-action (`k`-linear anti-representation `rmul`, so `rmul b m` denotes
  `m · b` with `rmul (b₁ * b₂) m = rmul b₂ (rmul b₁ m)`) satisfying the above identity, with
  `k`-linear morphisms preserving both actions.

Not stated here: the open-ended request for other categorical characterizations of `D(A, B, η)` in
analogy with Yetter-Drinfeld modules or the Drinfeld center.
-/

namespace OMA.S_mo_277316

open CategoryTheory Coalgebra HopfAlgebra TensorProduct

universe u

/-- A (possibly degenerate) skew-Hopf pairing `η : A ⊗[k] B →ₗ[k] k` between two Hopf algebras over
a field `k` (Klimyk-Schmüdgen, Section 8.2.1): a dual bialgebra pairing of `A` and `Bᵐᵒᵖ`. -/
def IsSkewHopfPairing {k A B : Type u} [Field k]
    [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
    (η : A ⊗[k] B →ₗ[k] k) : Prop :=
  (∀ a : A, η (a ⊗ₜ[k] 1) = counit (R := k) a) ∧
  (∀ b : B, η (1 ⊗ₜ[k] b) = counit (R := k) b) ∧
  (∀ (a₁ a₂ : A) (b : B),
    η ((a₁ * a₂) ⊗ₜ[k] b) =
      LinearMap.mul' k k
        (TensorProduct.map (TensorProduct.curry η a₁) (TensorProduct.curry η a₂)
          (comul (R := k) b))) ∧
  (∀ (a : A) (b₁ b₂ : B),
    η (a ⊗ₜ[k] (b₁ * b₂)) =
      LinearMap.mul' k k
        (TensorProduct.map ((TensorProduct.curry η).flip b₁) ((TensorProduct.curry η).flip b₂)
          ((TensorProduct.comm k A A) (comul (R := k) a))))

/-- The cross-product map `a ⊗ b ↦ ∑ η(S_A(a₍₁₎) ⊗ b₍₁₎) η(a₍₃₎ ⊗ b₍₃₎) (b₍₂₎ ⊗ a₍₂₎)` encoding
`(1 ⊗ a)(b ⊗ 1)` in the quantum double `D(A, B, η)`. -/
noncomputable def doubleCross {k A B : Type u} [Field k]
    [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
    (η : A ⊗[k] B →ₗ[k] k) : A ⊗[k] B →ₗ[k] B ⊗[k] A :=
  let cA : A →ₗ[k] A ⊗[k] (A ⊗[k] A) := (comul (R := k)).lTensor A ∘ₗ comul (R := k)
  let cB : B →ₗ[k] B ⊗[k] (B ⊗[k] B) := (comul (R := k)).lTensor B ∘ₗ comul (R := k)
  let etaBar : A ⊗[k] B →ₗ[k] k := η ∘ₗ TensorProduct.map (antipode (R := k)) LinearMap.id
  let inner : (A ⊗[k] A) ⊗[k] (B ⊗[k] B) →ₗ[k] B ⊗[k] A :=
    (TensorProduct.rid k (B ⊗[k] A)).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.comm k A B).toLinearMap η ∘ₗ
      (TensorProduct.tensorTensorTensorComm k A A B B).toLinearMap
  (TensorProduct.lid k (B ⊗[k] A)).toLinearMap ∘ₗ
    TensorProduct.map etaBar inner ∘ₗ
    (TensorProduct.tensorTensorTensorComm k A (A ⊗[k] A) B (B ⊗[k] B)).toLinearMap ∘ₗ
    TensorProduct.map cA cB

/-- The twisted multiplication `(b₁ ⊗ a₁)(b₂ ⊗ a₂)` of the quantum double `D(A, B, η)` on
`B ⊗[k] A` (Klimyk-Schmüdgen, Section 8.2.1). -/
noncomputable def doubleMul {k A B : Type u} [Field k]
    [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
    (η : A ⊗[k] B →ₗ[k] k) : (B ⊗[k] A) →ₗ[k] (B ⊗[k] A) →ₗ[k] B ⊗[k] A :=
  let reassocIn : (B ⊗[k] A) ⊗[k] (B ⊗[k] A) →ₗ[k] B ⊗[k] ((A ⊗[k] B) ⊗[k] A) :=
    TensorProduct.map LinearMap.id (TensorProduct.assoc k A B A).symm.toLinearMap ∘ₗ
      (TensorProduct.assoc k B A (B ⊗[k] A)).toLinearMap
  let reassocOut : B ⊗[k] ((B ⊗[k] A) ⊗[k] A) →ₗ[k] (B ⊗[k] B) ⊗[k] (A ⊗[k] A) :=
    (TensorProduct.assoc k B B (A ⊗[k] A)).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (TensorProduct.assoc k B A A).toLinearMap
  TensorProduct.curry
    (TensorProduct.map (LinearMap.mul' k B) (LinearMap.mul' k A) ∘ₗ
      reassocOut ∘ₗ
      TensorProduct.map LinearMap.id (TensorProduct.map (doubleCross η) LinearMap.id) ∘ₗ
      reassocIn)

/-- Objects of the category of left `D(A, B, η)`-modules. -/
structure QuantumDoubleMod {k A B : Type u} [Field k]
    [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
    (η : A ⊗[k] B →ₗ[k] k) : Type (u + 1) where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  act : (B ⊗[k] A) →ₗ[k] carrier →ₗ[k] carrier
  one_act : ∀ m : carrier, act (1 ⊗ₜ[k] 1) m = m
  mul_act : ∀ (x y : B ⊗[k] A) (m : carrier), act (doubleMul η x y) m = act x (act y m)

/-- Morphisms of left `D(A, B, η)`-modules. -/
structure QuantumDoubleModHom {k A B : Type u} [Field k]
    [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
    {η : A ⊗[k] B →ₗ[k] k} (M N : QuantumDoubleMod η) : Type u where
  toLinearMap : @LinearMap k k _ _ (RingHom.id k)
    M.carrier N.carrier M.addCommGroup.toAddCommMonoid N.addCommGroup.toAddCommMonoid
    M.module N.module
  map_act : ∀ (x : B ⊗[k] A) (m : M.carrier), toLinearMap (M.act x m) = N.act x (toLinearMap m)

instance quantumDoubleModCategory {k A B : Type u} [Field k]
    [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
    (η : A ⊗[k] B →ₗ[k] k) : Category (QuantumDoubleMod η) where
  Hom M N := QuantumDoubleModHom M N
  id M :=
    letI := M.addCommGroup
    letI := M.module
    { toLinearMap := LinearMap.id, map_act := fun _ _ => rfl }
  comp {L M N} f g :=
    letI := L.addCommGroup; letI := L.module
    letI := M.addCommGroup; letI := M.module
    letI := N.addCommGroup; letI := N.module
    { toLinearMap := g.toLinearMap.comp f.toLinearMap
      map_act := fun x m => (congrArg g.toLinearMap (f.map_act x m)).trans (g.map_act x _) }
  id_comp f :=
    match f with
    | ⟨_, _⟩ => rfl
  comp_id f :=
    match f with
    | ⟨_, _⟩ => rfl
  assoc f g h :=
    match f, g, h with
    | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩ => rfl

/-- Left-hand side `∑ η(a₍₁₎ ⊗ b₍₁₎) ((a₍₂₎ · m) · b₍₂₎)` of the proposed compatibility relation. -/
noncomputable def compatLHS {k A B M : Type u} [Field k]
    [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
    [AddCommGroup M] [Module k M]
    (η : A ⊗[k] B →ₗ[k] k) (lmul : A →ₗ[k] M →ₗ[k] M) (rmul : B →ₗ[k] M →ₗ[k] M)
    (a : A) (b : B) (m : M) : M :=
  let step : A ⊗[k] B →ₗ[k] M := TensorProduct.lift (rmul.flip.comp (lmul.flip m))
  (TensorProduct.lid k M)
    (TensorProduct.map η step
      ((TensorProduct.tensorTensorTensorComm k A A B B)
        (comul (R := k) a ⊗ₜ[k] comul (R := k) b)))

/-- Right-hand side `∑ η(a₍₂₎ ⊗ b₍₂₎) (a₍₁₎ · (m · b₍₁₎))` of the proposed compatibility
relation. -/
noncomputable def compatRHS {k A B M : Type u} [Field k]
    [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
    [AddCommGroup M] [Module k M]
    (η : A ⊗[k] B →ₗ[k] k) (lmul : A →ₗ[k] M →ₗ[k] M) (rmul : B →ₗ[k] M →ₗ[k] M)
    (a : A) (b : B) (m : M) : M :=
  let step : A ⊗[k] B →ₗ[k] M :=
    TensorProduct.lift (((LinearMap.llcomp k B M M).flip (rmul.flip m)).comp lmul)
  (TensorProduct.rid k M)
    (TensorProduct.map step η
      ((TensorProduct.tensorTensorTensorComm k A A B B)
        (comul (R := k) a ⊗ₜ[k] comul (R := k) b)))

/-- Objects of the category of `k`-vector spaces carrying a left `A`-module structure and a right
`B`-module structure satisfying the proposed compatibility identity. -/
structure CompatibleMod {k A B : Type u} [Field k]
    [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
    (η : A ⊗[k] B →ₗ[k] k) : Type (u + 1) where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  lmul : A →ₗ[k] carrier →ₗ[k] carrier
  rmul : B →ₗ[k] carrier →ₗ[k] carrier
  one_lmul : ∀ m : carrier, lmul 1 m = m
  mul_lmul : ∀ (a₁ a₂ : A) (m : carrier), lmul (a₁ * a₂) m = lmul a₁ (lmul a₂ m)
  rmul_one : ∀ m : carrier, rmul 1 m = m
  rmul_mul : ∀ (b₁ b₂ : B) (m : carrier), rmul (b₁ * b₂) m = rmul b₂ (rmul b₁ m)
  compatible : ∀ (a : A) (b : B) (m : carrier),
    compatLHS η lmul rmul a b m = compatRHS η lmul rmul a b m

/-- Morphisms of compatible left-`A`, right-`B` modules. -/
structure CompatibleModHom {k A B : Type u} [Field k]
    [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
    {η : A ⊗[k] B →ₗ[k] k} (M N : CompatibleMod η) : Type u where
  toLinearMap : @LinearMap k k _ _ (RingHom.id k)
    M.carrier N.carrier M.addCommGroup.toAddCommMonoid N.addCommGroup.toAddCommMonoid
    M.module N.module
  map_lmul : ∀ (a : A) (m : M.carrier), toLinearMap (M.lmul a m) = N.lmul a (toLinearMap m)
  map_rmul : ∀ (b : B) (m : M.carrier), toLinearMap (M.rmul b m) = N.rmul b (toLinearMap m)

instance compatibleModCategory {k A B : Type u} [Field k]
    [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]
    (η : A ⊗[k] B →ₗ[k] k) : Category (CompatibleMod η) where
  Hom M N := CompatibleModHom M N
  id M :=
    letI := M.addCommGroup
    letI := M.module
    { toLinearMap := LinearMap.id
      map_lmul := fun _ _ => rfl
      map_rmul := fun _ _ => rfl }
  comp {L M N} f g :=
    letI := L.addCommGroup; letI := L.module
    letI := M.addCommGroup; letI := M.module
    letI := N.addCommGroup; letI := N.module
    { toLinearMap := g.toLinearMap.comp f.toLinearMap
      map_lmul := fun a m => (congrArg g.toLinearMap (f.map_lmul a m)).trans (g.map_lmul a _)
      map_rmul := fun b m => (congrArg g.toLinearMap (f.map_rmul b m)).trans (g.map_rmul b _) }
  id_comp f :=
    match f with
    | ⟨_, _, _⟩ => rfl
  comp_id f :=
    match f with
    | ⟨_, _, _⟩ => rfl
  assoc f g h :=
    match f, g, h with
    | ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩ => rfl

theorem main :
    ∀ (k : Type u) [Field k]
      (A : Type u) [Ring A] [HopfAlgebra k A]
      (B : Type u) [Ring B] [HopfAlgebra k B]
      (η : A ⊗[k] B →ₗ[k] k),
      IsSkewHopfPairing η →
      Nonempty (QuantumDoubleMod η ≌ CompatibleMod η) := by
  sorry

end OMA.S_mo_277316
