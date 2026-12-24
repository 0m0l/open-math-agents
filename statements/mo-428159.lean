import Mathlib

namespace OMA.S_mo_428159

open CategoryTheory

/-- The `k`-vector space of natural transformations between two diagrams `F, G` of `k`-vector
spaces indexed by a small category `J`. -/
def NatSpace {k : Type} [Field k] {J : Type} [SmallCategory J]
    {F G : J → Type}
    [∀ j, AddCommGroup (F j)] [∀ j, Module k (F j)]
    [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)]
    (Fmap : ∀ {j j' : J}, (j ⟶ j') → (F j →ₗ[k] F j'))
    (Gmap : ∀ {j j' : J}, (j ⟶ j') → (G j →ₗ[k] G j')) :
    Submodule k (∀ j : J, F j →ₗ[k] G j) where
  carrier := {η | ∀ {j j' : J} (u : j ⟶ j') (x : F j),
    Gmap u (η j x) = η j' (Fmap u x)}
  zero_mem' := by intro j j' u x; simp
  add_mem' := by
    intro η₁ η₂ h₁ h₂ j j' u x
    simp [h₁ u x, h₂ u x]
  smul_mem' := by
    intro c η h j j' u x
    simp [h u x]

/-- The coend relation submodule in `∏ j, (G j)* ⊗ F j` defining the tensor product of functors
`D(G) ⊗_J F = ∫^j (G j)* ⊗ F j` for a finite category `J`. -/
def CoendRel {k : Type} [Field k] {J : Type} [SmallCategory J] [DecidableEq J]
    {F G : J → Type}
    [∀ j, AddCommGroup (F j)] [∀ j, Module k (F j)]
    [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)]
    (Fmap : ∀ {j j' : J}, (j ⟶ j') → (F j →ₗ[k] F j'))
    (Gmap : ∀ {j j' : J}, (j ⟶ j') → (G j →ₗ[k] G j')) :
    Submodule k (∀ j : J, TensorProduct k (Module.Dual k (G j)) (F j)) :=
  Submodule.span k
    {v | ∃ (j j' : J) (u : j ⟶ j') (ϕ : Module.Dual k (G j')) (x : F j),
      v = Pi.single j (TensorProduct.tmul k (ϕ.comp (Gmap u)) x) -
          Pi.single j' (TensorProduct.tmul k ϕ (Fmap u x))}

/-- For diagrams `F, G` of finite-dimensional `k`-vector spaces over a finite category `J`,
the evaluation pairing `(ϕ ⊗ x, η) ↦ ϕ(η_j(x))` induces a surjective `k`-linear map from
`∏ j, (G j)* ⊗ F j` onto the linear dual `(Nat(F, G))*` whose kernel is precisely the coend
relation submodule `CoendRel F G`, identifying the tensor product of functors `D(G) ⊗_J F`
with `(Nat(F, G))*`. -/
theorem main :
    ∀ {k : Type} [Field k] {J : Type} [SmallCategory J] [DecidableEq J] [Finite J]
      {F G : J → Type}
      [∀ j, AddCommGroup (F j)] [∀ j, Module k (F j)]
      [∀ j, AddCommGroup (G j)] [∀ j, Module k (G j)]
      [∀ j, FiniteDimensional k (F j)]
      [∀ j, FiniteDimensional k (G j)]
      (Fmap : ∀ {j j' : J}, (j ⟶ j') → (F j →ₗ[k] F j'))
      (Gmap : ∀ {j j' : J}, (j ⟶ j') → (G j →ₗ[k] G j')),
      ∃ Φ : (∀ j : J, TensorProduct k (Module.Dual k (G j)) (F j)) →ₗ[k]
          Module.Dual k (NatSpace Fmap Gmap),
        Function.Surjective Φ ∧
        LinearMap.ker Φ = CoendRel Fmap Gmap ∧
        ∀ (j : J) (ϕ : Module.Dual k (G j)) (x : F j) (η : NatSpace Fmap Gmap),
          Φ (Pi.single j (TensorProduct.tmul k ϕ x)) η = ϕ (η.1 j x) := by
  sorry

end OMA.S_mo_428159
