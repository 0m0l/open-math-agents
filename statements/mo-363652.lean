import Mathlib

/-!
# Minimal number of cells in K(n)-local homotopy: the lower bound `numcells ≥ dim`

Source: https://mathoverflow.net/questions/363652
Question (quoted): "Clearly, if $X \in Sp_{K(n)}$, we have
$numcells_{Pic(Sp_{K(n)})} (X) \geq \dim_{K(n)_\ast} K(n)_\ast(X)$ and, more weakly,
$numcells_{\{\Sigma^k \mathbb S_{K(n)}\}_{k \in \mathbb Z}}(X) \geq \dim_{K(n)_\ast} K(n)_\ast(X)$.
My questions are about whether equality is "always" attained."
Proved here: in any pretriangulated category `C`, for any homological functor
`H : C ⥤ ModuleCat k` (`k` a field) and any class of "cells" `P` such that `H (A⟦1⟧)` is
finite-dimensional of dimension `≤ 1` for every cell `A`, every object `X` built from cells in
finitely many steps (the post's `C_n`, with `C_0 = {0}` and `C_{n+1}` the cofibers of maps
`A → B` with `A` a cell and `B ∈ C_n`) has `H X` finite-dimensional and
`dim_k H X ≤ numcells_P X`.
Relation to the question: this is the inequality the post states as "clearly" true without proof,
in the abstract form it rests on. In the post's case take `C = Sp_{K(n)}`, `P` = the shifts of
`S_{K(n)}` (or `Pic(Sp_{K(n)})`), and `H X = ⊕_{0 ≤ i < 2(p^n-1)} K(n)_i X` over `𝔽_p`, which is
homological and whose `𝔽_p`-dimension equals `dim_{K(n)_*} K(n)_* X` (by 2(p^n−1)-periodicity,
since `K(n)_*` is a graded field); invertible objects have this dimension 1.
Not settled here: all three questions (whether equality holds) stay open here; the `K(n)`-local
category itself is not formalized. (A comment notes that the Hovey–Strickland example
falsifies the Picard version, question 3.)
Modelling choices: `Cells P n X` is the post's `X ∈ C_n`, with `0` read as "any zero object" and
the cofiber sequence `A → B → X` as a distinguished triangle `A → B → X → A⟦1⟧`;
`numcells P X` is the infimum in `ℕ∞` of such `n` (`⊤` if none exists), as in the post.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_363652

open CategoryTheory Limits Pretriangulated

universe v u w

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `Cells P n X` means `X ∈ C_n` in the post's notation: `C_0` = zero objects, and
`X ∈ C_{n+1}` iff there is a cofiber sequence (distinguished triangle) `A → B → X → A⟦1⟧`
with `P A` and `B ∈ C_n`. -/
def Cells (P : C → Prop) : ℕ → C → Prop
  | 0, X => IsZero X
  | n + 1, X => ∃ (A B : C) (f : A ⟶ B) (g : B ⟶ X) (h : X ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C ∧ P A ∧ Cells P n B

/-- The post's `numcells_P X`: the least `n` with `X ∈ C_n`, or `⊤` if there is none. -/
noncomputable def numcells (P : C → Prop) (X : C) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Cells P n X), (n : ℕ∞)

theorem main : ∀ (k : Type w) [Field k] (H : C ⥤ ModuleCat.{w} k) [H.IsHomological]
    (P : C → Prop),
    (∀ A, P A → FiniteDimensional k (H.obj (A⟦(1 : ℤ)⟧)) ∧
      Module.finrank k (H.obj (A⟦(1 : ℤ)⟧)) ≤ 1) →
    ∀ (X : C), numcells P X < ⊤ →
    FiniteDimensional k (H.obj X) ∧ (Module.finrank k (H.obj X) : ℕ∞) ≤ numcells P X := by
  sorry

end OMA.S_mo_363652
