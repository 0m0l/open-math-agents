import Mathlib

/-!
# Every Grothendieck Sheaf Topos Is Equivalent to Canonical Sheaves on Itself (MO 434865)

Source: https://mathoverflow.net/q/434865
Claim location: Question body (the 1-categorical / 1-topos analogue of Question 1: for a small
subcanonical site $(\mathcal{C}, J)$, is the Yoneda embedding
$y : \operatorname{Sh}_J(\mathcal{C}) \to \operatorname{Sh}_{\mathrm{can}}(\operatorname{Sh}_J(\mathcal{C}))$
an equivalence of categories?).

Let $\mathcal{C}$ be a small category (`[Category.{u} C]`) equipped with a subcanonical
Grothendieck topology `J : GrothendieckTopology C`, and let $\mathcal{E} := \operatorname{Sh}_J(\mathcal{C})$
be `Sheaf J (Type u)`. Because `J` is subcanonical, `J.yoneda : C ⥤ ℰ` is fully faithful.
Equipping $\mathcal{E}$ with its canonical topology `canonicalTopology ℰ` (which is itself
subcanonical), the Yoneda embedding
`(canonicalTopology ℰ).yoneda : ℰ ⥤ Sheaf (canonicalTopology ℰ) (Type u)` is fully faithful.

This formalizes that it is in fact an **equivalence of categories** (with quasi-inverse given by
precomposition with `J.yoneda.op`), proving:
1. For every `J`-covering sieve `S` on `c : C`, its pushforward sieve `S.functorPushforward J.yoneda`
   belongs to `canonicalTopology ℰ (J.yoneda.obj c)`.
2. For every sheaf `F : ℰ`, the sieve on `F` of morphisms factoring through representables
   `J.yoneda.obj c ⟶ F` belongs to `canonicalTopology ℰ F`.
3. `(canonicalTopology ℰ).yoneda : ℰ ⥤ Sheaf (canonicalTopology ℰ) (Type u)` is an equivalence
   (`IsEquivalence`), i.e. `Nonempty (ℰ ≌ Sheaf (canonicalTopology ℰ) (Type u))` via the Yoneda
   embedding, and restriction along `J.yoneda.op` lands in `Sheaf J (Type u)` and furnishes a
   quasi-inverse.

Note: This formalizes the 1-topos statement for small subcanonical sites `(𝒞, J)`; it does not
formalize the `∞`-topos version of Question 1 (which comments [1]–[2] note has a counterexample on
the poset `{x_n, y_n | n ≥ 0}`).

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_434865

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf

theorem main : ∀ (C : Type u) [Category.{u} C] (J : GrothendieckTopology C) [J.Subcanonical], let E := Sheaf J (Type u); let Y : E ⥤ Sheaf (canonicalTopology E) (Type u) := (canonicalTopology E).yoneda; Y.IsEquivalence ∧ (∀ (c : C) (S : Sieve c), S ∈ J c → S.functorPushforward J.yoneda ∈ canonicalTopology E (J.yoneda.obj c)) ∧ (∀ (F : E), Sieve.ofArrows (fun p : Σ c : C, F.obj.obj (Opposite.op c) => J.yoneda.obj p.1) (fun p => ObjectProperty.homMk (yonedaEquiv.symm p.2)) ∈ canonicalTopology E F) := by sorry

end OMA.S_mo_434865
