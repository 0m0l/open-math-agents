import Mathlib

/-!
# Centralizers in a tensor product over `ℤ/4ℤ`

Source: https://mathoverflow.net/questions/176867 (asked by Xandi Tuni)
Credit: formalized by @fabiengrilleau

Let `R` be a (noetherian) commutative ring, `V` and `W` finitely generated free `R`-modules, and
`X ⊆ End_R(V)`, `Y ⊆ End_R(W)` finite subsets. Let `X ⊠ Y ⊆ End_R(V ⊗ W)` be the set of the
endomorphisms `x ⊗ 1` (`x ∈ X`) and `1 ⊗ y` (`y ∈ Y`), and let `C_X`, `C_Y`, `C_{X ⊠ Y}` be the
algebras of endomorphisms commuting with all elements of `X`, `Y`, `X ⊠ Y`. The canonical morphism
of algebras `C_X ⊗ C_Y → C_{X ⊠ Y}` sends `f ⊗ g` to `v ⊗ w ↦ f v ⊗ g w`. The question:

  Under which condition on `R` is this morphism always an isomorphism?

The asker notes that it is one when `R` is a Dedekind domain. No answer or comment was posted when
the page was read on 2026-11-30 UTC.

This statement is a partial answer: being commutative and noetherian is not enough. It gives an
example over `R = ℤ/4ℤ` where the morphism is not injective, so it is not an isomorphism. The
full characterization of the rings `R` is not formalized. The example and its proof are this
submission's own.

Formalization. `C_X` is Mathlib's `Subalgebra.centralizer R X` inside `Module.End R V`. The map
`canon X Y : C_X ⊗ C_Y → End_R(V ⊗ W)` sends `f ⊗ g` to `TensorProduct.map f g`, the endomorphism
`v ⊗ w ↦ f v ⊗ g w`. The statement takes `V = W = (ℤ/4ℤ)²` and `X = Y = {x₀}` with
`x₀ = diag(0, 2)`. It asserts that `ℤ/4ℤ` is noetherian, that `canon` takes values in `C_{X ⊠ Y}`,
and that `canon` is not injective. So the morphism `C_X ⊗ C_Y → C_{X ⊠ Y}` is not injective.
-/

namespace OMA.S_mo_176867

open TensorProduct

section

variable {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- `X ⊠ Y`: the endomorphisms `x ⊗ 1` (`x ∈ X`) and `1 ⊗ y` (`y ∈ Y`) of `V ⊗ W`. -/
def box (X : Set (Module.End R V)) (Y : Set (Module.End R W)) :
    Set (Module.End R (V ⊗[R] W)) :=
  (fun x => LinearMap.rTensor W x) '' X ∪ (fun y => LinearMap.lTensor V y) '' Y

/-- The canonical map `C_X ⊗ C_Y → End_R(V ⊗ W)` sending `f ⊗ g` to `v ⊗ w ↦ f v ⊗ g w`; here
`C_X = Subalgebra.centralizer R X` is the algebra of endomorphisms commuting with all of `X`. -/
noncomputable def canon (X : Set (Module.End R V)) (Y : Set (Module.End R W)) :
    Subalgebra.centralizer R X ⊗[R] Subalgebra.centralizer R Y →ₗ[R] Module.End R (V ⊗[R] W) :=
  TensorProduct.homTensorHomMap (RingHom.id R) V W V W ∘ₗ
    TensorProduct.map (Subalgebra.centralizer R X).val.toLinearMap
      (Subalgebra.centralizer R Y).val.toLinearMap

end

/-- `x₀ = diag(0, 2)`, an endomorphism of `V = (ℤ/4ℤ)²`. -/
noncomputable def x₀ : Module.End (ZMod 4) (Fin 2 → ZMod 4) := Matrix.toLin' !![0, 0; 0, 2]

theorem main :
    IsNoetherianRing (ZMod 4) ∧
    (∀ t, canon {x₀} {x₀} t ∈ Subalgebra.centralizer (ZMod 4) (box {x₀} {x₀})) ∧
    ¬ Function.Injective (canon (R := ZMod 4) {x₀} {x₀}) := by
  sorry

end OMA.S_mo_176867
