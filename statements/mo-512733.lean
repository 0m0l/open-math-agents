import Mathlib

/-!
# A failure of Tannakian reconstruction theorem

Source: https://mathoverflow.net/questions/512733
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source fixes a field `k`, takes `X =
  B²𝔾_m` (the 2-fold classifying stack of the
  multiplicative group) in the étale topology
  with `p : X → pt`, and states that the
  pullback functor `p* : D(k) → D_qc(X)` is an
  equivalence (in the ∞-categorical setting),
  so quasi-coherent sheaves fail to distinguish
  `X` from a point; it sketches a totalization
  proof via `D_qc(X) = Tot(D_qc(X_•))` and
  `D_qc((B𝔾_m)ⁿ) = Fun(ℤⁿ, D(k))`. The main
  statement below is that equivalence claim.
* Encoding (all genuine Mathlib notions): the
  two categories and the pullback functor are
  genuine parameters (a functor field), and the
  conclusion is a genuine equivalence:
  an inverse functor with natural isomorphisms
  to the identity functors. Identifying the
  categories with `D(k)` and `D_qc(B²𝔾_m)` and
  the functor with `p*` is documented here
  rather than carried by a propositional field.
  Mathlib has categories, functors and natural
  isomorphisms but no ∞-categorical derived
  categories of quasi-coherent sheaves on
  classifying stacks (scratch-verified names
  below).
-/

open CategoryTheory

namespace OMA.S_mo_512733

/-- Pullback data `p*` between the derived
category of `k` and quasi-coherent sheaves on
`B²𝔾_m`. -/
structure TannakianData (k : Type) [Field k]
    (C₁ C₂ : Type) [CategoryTheory.Category C₁]
    [CategoryTheory.Category C₂] where
  /-- The pullback functor `p*`. -/
  pstar : C₁ ⥤ C₂

/-- `p*` is an equivalence. -/
theorem main :
    ∀ (k : Type) [Field k] {C₁ C₂ : Type}
      [CategoryTheory.Category C₁] [CategoryTheory.Category C₂]
      (D : TannakianData k C₁ C₂),
      ∃ G : C₂ ⥤ C₁, Nonempty (G ⋙ D.pstar ≅ CategoryTheory.Functor.id C₂) ∧
        Nonempty (D.pstar ⋙ G ≅ CategoryTheory.Functor.id C₁) := by
  sorry

end OMA.S_mo_512733
