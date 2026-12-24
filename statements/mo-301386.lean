import Mathlib

/-!
# Long Exact Sequence of a Cofiber Sequence in a Stable / Pretriangulated Category (MO 301386)

Source: https://mathoverflow.net/q/301386
Claim location: Comment 0 on the question (and the question body's task of inferring the
homotopy / `RO(Q)`-graded coefficients of `X_h` from those of `X^h` and `X^t` via the
cofiber sequence `X_h → X^h → X^t`).

Given any distinguished triangle `T : X → Y → Z → X⟦1⟧` in a pretriangulated category `C`
and any object `W : C`, write `α n`, `β n`, `δ n` for the induced additive group homomorphisms
- `α n : (W ⟶ T.obj₁⟦n⟧) →+ (W ⟶ T.obj₂⟦n⟧)` (postcomposition with `T.mor₁⟦n⟧'`),
- `β n : (W ⟶ T.obj₂⟦n⟧) →+ (W ⟶ T.obj₃⟦n⟧)` (postcomposition with `T.mor₂⟦n⟧'`),
- `δ n : (W ⟶ T.obj₃⟦n⟧) →+ (W ⟶ T.obj₁⟦n + 1⟧)` (postcomposition with
  `T.mor₃⟦n⟧' ≫ (shiftFunctorAdd' C (1 : ℤ) n (n + 1) (add_comm 1 n)).inv.app T.obj₁`).

Then:
1. For every `n : ℤ`, the sequence is exact at every term:
   `(α n).range = (β n).ker`, `(β n).range = (δ n).ker`, and
   `(δ n).range = (α (n + 1)).ker`.
2. Vanishing of one term in all degrees makes the map between the other two bijective in
   every degree:
   - `(∀ n, Subsingleton (W ⟶ T.obj₃⟦n⟧)) → ∀ n, Function.Bijective (α n)`
   - `(∀ n, Subsingleton (W ⟶ T.obj₂⟦n⟧)) → ∀ n, Function.Bijective (δ n)`
   - `(∀ n, Subsingleton (W ⟶ T.obj₁⟦n⟧)) → ∀ n, Function.Bijective (β n)`.
3. Finiteness of any two terms in all degrees implies finiteness of the third in all
   degrees (in particular, finiteness of `[W, X^h⟦n⟧]` and `[W, X^t⟦n⟧]` implies finiteness
   of `[W, X_h⟦n⟧]`).

This formalizes the exact sequence stated in comment 0 and its immediate two-out-of-three
deductions for a general pretriangulated category; it does not formalize equivariant spectra
or Greenlees's Local Cohomology Theorem for `RO(Q)`-graded Mackey functors.

Credit: @yhay81
-/

universe v u

namespace OMA.S_mo_301386

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem main : ∀ {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : Triangle C) (_hT : T ∈ distTriang C) (W : C), ∃ (α : ∀ n : ℤ, (W ⟶ T.obj₁⟦n⟧) →+ (W ⟶ T.obj₂⟦n⟧)) (β : ∀ n : ℤ, (W ⟶ T.obj₂⟦n⟧) →+ (W ⟶ T.obj₃⟦n⟧)) (δ : ∀ n : ℤ, (W ⟶ T.obj₃⟦n⟧) →+ (W ⟶ T.obj₁⟦n + 1⟧)), (∀ n : ℤ, ∀ f, α n f = f ≫ T.mor₁⟦n⟧') ∧ (∀ n : ℤ, ∀ f, β n f = f ≫ T.mor₂⟦n⟧') ∧ (∀ n : ℤ, ∀ f, δ n f = f ≫ T.mor₃⟦n⟧' ≫ (shiftFunctorAdd' C (1 : ℤ) n (n + 1) (add_comm 1 n)).inv.app T.obj₁) ∧ (∀ n : ℤ, (α n).range = (β n).ker) ∧ (∀ n : ℤ, (β n).range = (δ n).ker) ∧ (∀ n : ℤ, (δ n).range = (α (n + 1)).ker) ∧ ((∀ n : ℤ, Subsingleton (W ⟶ T.obj₃⟦n⟧)) → ∀ n : ℤ, Function.Bijective (α n)) ∧ ((∀ n : ℤ, Subsingleton (W ⟶ T.obj₂⟦n⟧)) → ∀ n : ℤ, Function.Bijective (δ n)) ∧ ((∀ n : ℤ, Subsingleton (W ⟶ T.obj₁⟦n⟧)) → ∀ n : ℤ, Function.Bijective (β n)) ∧ ((∀ n : ℤ, Finite (W ⟶ T.obj₂⟦n⟧)) → (∀ n : ℤ, Finite (W ⟶ T.obj₃⟦n⟧)) → ∀ n : ℤ, Finite (W ⟶ T.obj₁⟦n⟧)) ∧ ((∀ n : ℤ, Finite (W ⟶ T.obj₁⟦n⟧)) → (∀ n : ℤ, Finite (W ⟶ T.obj₃⟦n⟧)) → ∀ n : ℤ, Finite (W ⟶ T.obj₂⟦n⟧)) ∧ ((∀ n : ℤ, Finite (W ⟶ T.obj₁⟦n⟧)) → (∀ n : ℤ, Finite (W ⟶ T.obj₂⟦n⟧)) → ∀ n : ℤ, Finite (W ⟶ T.obj₃⟦n⟧)) := by sorry

end OMA.S_mo_301386
