import Mathlib

/-!
# Functorial mapping cones and Neeman-style good morphisms of triangles in homotopy categories

Source: https://mathoverflow.net/q/111941 (question body update and comments).

In the updated question body, the author asks for a category `G` whose objects represent
distinguished triangles `X → Y →[v] Z →[w] X[1]` in a triangulated category `C` and whose morphisms
represent morphisms of triangles, such that:
1. every morphism `f : X → Y` extends to an object of `G`,
2. every commutative square `(α, β)` extends to a `G`-morphism `(α, β, γ)`, and
3. whenever a `G`-morphism is zero on `X` and `Y` in `C`, its third component `γ : Z → Z'` equals
   `v' ∘ θ ∘ w` (in Mathlib composition order, `w ≫ θ ≫ v'`) for some `θ : X[1] → Y'` in `C`.

We formalize this exact construction for the homotopy category of cochain complexes over any
preadditive category `A` with binary biproducts (using explicit `ℤ`-indexed cochain complexes
`d : ∀ n : ℤ, X n ⟶ X (n + 1)` with `d² = 0`, cochain maps, and chain homotopies
`∃ h : ∀ n, X (n + 1) ⟶ Y n, ∀ n, f (n + 1) - g (n + 1) = X.d (n + 1) ≫ h (n + 1) + h n ≫ Y.d n`):
- `G` consists of cochain maps `f : X → Y` (with their mapping cone triangles
  `X →[f] Y →[v] cone(f) →[w] X[1]`, where `cone(f)^n = X^{n+1} ⊞ Y^n` and
  `d_cone^n = (-d_X^{n+1}, f^{n+1} + d_Y^n)`) and strictly commutative squares `(α, β)`.
- The mapping cone assignment `(α, β) ↦ cone(α, β) = biprod.map (α (n + 1)) (β n)` is strictly
  functorial (preserves identities and compositions) and forms a morphism of triangles
  (`v ≫ cone(α, β) = β ≫ v'` and `cone(α, β) ≫ w' = w ≫ α[1]`).
- If `α` and `β` are both null-homotopic (i.e. zero in the homotopy category `K(A)`), then there
  exists a cochain map `θ : X[1] → Y'` such that `cone(α, β)` is chain-homotopic to
  `w ≫ θ ≫ v'` (explicitly `θ^n = h_X^n ≫ f'^n - f^{n+1} ≫ h_Y^n`).
- We also verify `d_cone² = 0`, `v ≫ d_cone = d_Y ≫ v`, and `d_cone ≫ w = w ≫ d_{X[1]}`, and
  that the relation of being chain-homotopic is an equivalence relation compatible with composition.

We do not formalize the motivic stable homotopy category `SH`, model categories, or the full set of
Neeman's axioms beyond the vanishing property stated in the question update.

Credit: @yhay81
-/

namespace OMA.S_mo_111941

open CategoryTheory CategoryTheory.Limits

universe u v

theorem main : ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasBinaryBiproducts A], let isComplex (X : ℤ → A) (dX : ∀ n : ℤ, X n ⟶ X (n + 1)) : Prop := ∀ n : ℤ, dX n ≫ dX (n + 1) = 0; let isChainMap {X Y : ℤ → A} (dX : ∀ n : ℤ, X n ⟶ X (n + 1)) (dY : ∀ n : ℤ, Y n ⟶ Y (n + 1)) (f : ∀ n : ℤ, X n ⟶ Y n) : Prop := ∀ n : ℤ, f n ≫ dY n = dX n ≫ f (n + 1); let homotopic {X Y : ℤ → A} (dX : ∀ n : ℤ, X n ⟶ X (n + 1)) (dY : ∀ n : ℤ, Y n ⟶ Y (n + 1)) (f g : ∀ n : ℤ, X n ⟶ Y n) : Prop := ∃ h : ∀ n : ℤ, X (n + 1) ⟶ Y n, ∀ n : ℤ, f (n + 1) - g (n + 1) = dX (n + 1) ≫ h (n + 1) + h n ≫ dY n; let shiftObj (X : ℤ → A) : ℤ → A := fun n => X (n + 1); let shiftD {X : ℤ → A} (dX : ∀ n : ℤ, X n ⟶ X (n + 1)) : ∀ n : ℤ, shiftObj X n ⟶ shiftObj X (n + 1) := fun n => -dX (n + 1); let coneObj (X Y : ℤ → A) : ℤ → A := fun n => X (n + 1) ⊞ Y n; let coneD {X Y : ℤ → A} (dX : ∀ n : ℤ, X n ⟶ X (n + 1)) (dY : ∀ n : ℤ, Y n ⟶ Y (n + 1)) (f : ∀ n : ℤ, X n ⟶ Y n) : ∀ n : ℤ, coneObj X Y n ⟶ coneObj X Y (n + 1) := fun n => biprod.lift (biprod.fst ≫ (-dX (n + 1))) (biprod.fst ≫ f (n + 1) + biprod.snd ≫ dY n); let coneMap {X Y X' Y' : ℤ → A} (α : ∀ n : ℤ, X n ⟶ X' n) (β : ∀ n : ℤ, Y n ⟶ Y' n) : ∀ n : ℤ, coneObj X Y n ⟶ coneObj X' Y' n := fun n => biprod.map (α (n + 1)) (β n); let inlM (X Y : ℤ → A) : ∀ n : ℤ, Y n ⟶ coneObj X Y n := fun _ => biprod.inr; let projM (X Y : ℤ → A) : ∀ n : ℤ, coneObj X Y n ⟶ shiftObj X n := fun _ => biprod.fst; (∀ (X : ℤ → A) (dX : ∀ n, X n ⟶ X (n + 1)) (Y : ℤ → A) (dY : ∀ n, Y n ⟶ Y (n + 1)) (f : ∀ n, X n ⟶ Y n), isComplex X dX → isComplex Y dY → isChainMap dX dY f → isComplex (coneObj X Y) (coneD dX dY f) ∧ isChainMap dY (coneD dX dY f) (inlM X Y) ∧ isChainMap (coneD dX dY f) (shiftD dX) (projM X Y) ∧ isComplex (shiftObj X) (shiftD dX)) ∧ (∀ (X Y X' Y' : ℤ → A) (dX : ∀ n, X n ⟶ X (n + 1)) (dY : ∀ n, Y n ⟶ Y (n + 1)) (dX' : ∀ n, X' n ⟶ X' (n + 1)) (dY' : ∀ n, Y' n ⟶ Y' (n + 1)) (f : ∀ n, X n ⟶ Y n) (f' : ∀ n, X' n ⟶ Y' n) (α : ∀ n, X n ⟶ X' n) (β : ∀ n, Y n ⟶ Y' n), isChainMap dX dX' α → isChainMap dY dY' β → (∀ n, f n ≫ β n = α n ≫ f' n) → isChainMap (coneD dX dY f) (coneD dX' dY' f') (coneMap α β) ∧ (∀ n, inlM X Y n ≫ coneMap α β n = β n ≫ inlM X' Y' n) ∧ (∀ n, coneMap α β n ≫ projM X' Y' n = projM X Y n ≫ α (n + 1))) ∧ (∀ (X Y : ℤ → A), (∀ n, coneMap (fun k => 𝟙 (X k)) (fun k => 𝟙 (Y k)) n = 𝟙 (coneObj X Y n))) ∧ (∀ (X Y X' Y' X'' Y'' : ℤ → A) (α₁ : ∀ n, X n ⟶ X' n) (β₁ : ∀ n, Y n ⟶ Y' n) (α₂ : ∀ n, X' n ⟶ X'' n) (β₂ : ∀ n, Y' n ⟶ Y'' n), ∀ n, coneMap (fun k => α₁ k ≫ α₂ k) (fun k => β₁ k ≫ β₂ k) n = coneMap α₁ β₁ n ≫ coneMap α₂ β₂ n) ∧ (∀ (X Y X' Y' : ℤ → A) (dX : ∀ n, X n ⟶ X (n + 1)) (dY : ∀ n, Y n ⟶ Y (n + 1)) (dX' : ∀ n, X' n ⟶ X' (n + 1)) (dY' : ∀ n, Y' n ⟶ Y' (n + 1)) (f : ∀ n, X n ⟶ Y n) (f' : ∀ n, X' n ⟶ Y' n) (α : ∀ n, X n ⟶ X' n) (β : ∀ n, Y n ⟶ Y' n), isChainMap dX dY f → isChainMap dX' dY' f' → (∀ n, f n ≫ β n = α n ≫ f' n) → homotopic dX dX' α (fun _ => 0) → homotopic dY dY' β (fun _ => 0) → ∃ θ : ∀ n : ℤ, shiftObj X n ⟶ Y' n, isChainMap (shiftD dX) dY' θ ∧ homotopic (coneD dX dY f) (coneD dX' dY' f') (coneMap α β) (fun n => projM X Y n ≫ θ n ≫ inlM X' Y' n)) := by sorry

end OMA.S_mo_111941
