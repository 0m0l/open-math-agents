import Mathlib

/-!
# Acyclic Pullback Isomorphism on Hom Groups in t-Structured Categories

Source: https://mathoverflow.net/q/15072 (answer score 2, citing Bernstein-Lunts 2.2.3)
Credit: @yhay81

The question asks how well the equivariant derived category is approximated by the
Grassmannian filtration `p_m : X_m → X/GL_n`. The answer recalls the criterion from
Bernstein-Lunts (around 2.2.3): call a map `π : P → X` `n`-acyclic if for every object `F`
the truncated adjunction morphism `F → τ_{≤ n} π_* π^* F` is an isomorphism; then for a
corresponding pullback `p^* ⊣ p_*`, if `F` and `G` have cohomology concentrated in an
interval `I` with `|I| < n` (in fact even `b - a ≤ n`), the natural map
`Hom(F, G) → Hom(p^* F, p^* G)` is an isomorphism.

Conventions in Mathlib:
- `C : Type u`, `D : Type u` are pretriangulated categories equipped with Mathlib
  `CategoryTheory.Triangulated.TStructure` structures `tC` and `tD`.
- `adj : L ⊣ R` is a triangulated adjunction (`[L.CommShift ℤ] [R.CommShift ℤ] [L.IsTriangulated] [R.IsTriangulated] [adj.CommShift ℤ]`) with `L : C ⥤ D`
  t-exact (preserving both `IsLE` and `IsGE`).
- The `n`-acyclicity hypothesis (`n : ℕ`) states that for every object `A : C` in the heart
  (`tC.IsLE A 0` and `tC.IsGE A 0`), the truncated adjunction unit
  `(tC.truncLE (n : ℤ)).map (adj.unit.app A)` is an isomorphism (equivalently, since
  `tC.IsLE A n`, the canonical morphism `A ⟶ (tC.truncLE n).obj (R.obj (L.obj A))` is an
  isomorphism).
- For any `a b : ℤ` with `a ≤ b` and `b - a < (n : ℤ)` (in fact `b - a ≤ (n : ℤ)`), and any
  `F G : C` with `tC.IsLE F b`, `tC.IsGE G a`, and `tC.IsLE G b` (in particular whenever both
  `F` and `G` are concentrated in `[a, b]`), the pullback map `fun f : F ⟶ G => L.map f` is
  bijective.

We do not formalize algebraic stacks, equivariant constructible sheaves, or the concrete
Grassmannian approximations `X_m`; this formalizes the exact abstract theorem of
Bernstein-Lunts 2.2.3 stated in the answer.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

namespace OMA.S_mo_15072

universe v u

theorem main : ∀ {C D : Type u} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] [∀ k : ℤ, (shiftFunctor C k).Additive] [∀ k : ℤ, (shiftFunctor D k).Additive] [Pretriangulated C] [Pretriangulated D] (tC : TStructure C) (tD : TStructure D) {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.CommShift ℤ] [R.CommShift ℤ] [L.IsTriangulated] [R.IsTriangulated] [adj.CommShift ℤ] (n : ℕ), (∀ (k : ℤ) (X : C), tC.IsLE X k → tD.IsLE (L.obj X) k) → (∀ (k : ℤ) (X : C), tC.IsGE X k → tD.IsGE (L.obj X) k) → (∀ (A : C), tC.IsLE A 0 → tC.IsGE A 0 → IsIso ((tC.truncLE (n : ℤ)).map (adj.unit.app A))) → ∀ (a b : ℤ), a ≤ b → b - a < (n : ℤ) → ∀ (F G : C), tC.IsLE F b → tC.IsGE G a → tC.IsLE G b → Function.Bijective (fun f : F ⟶ G => L.map f) := by sorry

end OMA.S_mo_15072
