import Mathlib

/-!
# True vs. Fake Injectives and Full Faithfulness on `Ext` / `DerivedCategory` (MO 462804)

Source: https://mathoverflow.net/q/462804
Claim location: Question body (the "true" vs. "fake" injective obstruction to identifying
$D^+(\mathcal{A})$ with $D^+_{\mathcal{A}}(\mathcal{B})$, namely whether an injective object
$I \in \mathcal{A}$ has nonvanishing higher $\operatorname{Ext}^k_{\mathcal{B}}(i(M), i(I))$
for $k \ge 1$, together with a concrete counterexample exhibiting a fake injective).

Let $F : \mathcal{C} \⥤ \mathcal{D}$ be a fully faithful exact functor between abelian categories
where $\mathcal{C}$ has enough injectives. This formalizes:
1. **Exact "true injective" iff criterion on `Ext`:**
   `F` induces bijections `F.mapExtAddHom X Y n : Ext X Y n →+ Ext (F.obj X) (F.obj Y) n` for all
   `X Y : 𝒞` and all `n : ℕ` if and only if every injective object `I : 𝒞` is "true" (i.e.
   `Subsingleton (Ext (F.obj X) (F.obj I) k)` for all `X : 𝒞` and all `k ≥ 1`).
   *(Proof adapts `Functor.mapExt_bijective_of_preservesInjectiveObjects`, needing only
   `Ext`-acyclicity of `F(I)` on `F(𝒞)` rather than `Injective (F.obj I)` in `𝒟`.)*
2. **Concrete nonvanishing criterion on `DerivedCategory`:**
   For `F` as above and `HasDerivedCategory 𝒞`, `HasDerivedCategory 𝒟`, the exact iff criterion
   characterizes when every morphism in `DerivedCategory 𝒟` between `(single 0).obj (F.obj X)` and
   `((single 0).obj (F.obj I))⟦k⟧` (for `I` injective in `𝒞`, `k ≥ 1`) vanishes, and when
   `F` preserves injective objects (true injectives), `F.mapExtAddHom X Y n` is bijective for all
   `X Y n`.
3. **Explicit "fake injective" counterexample:**
   For the fully faithful exact inclusion `F = ModuleCat.restrictScalars (Int.castRingHom (ZMod 2))
   : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} ℤ` (which exhibits `Mod(𝔽₂)` as a full exact abelian
   subcategory of `Ab`, closed under subobjects and quotients, not under extensions):
   - `ZMod 2` is injective in `ModuleCat (ZMod 2)`,
   - yet `Ext¹_ℤ(F(ZMod 2), F(ZMod 2))` is nontrivial (witnessed by the non-split short exact
     sequence `0 → ZMod 2 → ZMod 4 → ZMod 2 → 0`),
   - hence `F.mapExtAddHom (ModuleCat.of (ZMod 2) (ZMod 2)) (ModuleCat.of (ZMod 2) (ZMod 2)) 1`
     fails to be surjective.

Note: This formalizes the exact homological "true vs. fake injective" criterion for any fully
faithful exact inclusion `F : 𝒞 ⥤ 𝒟` of abelian categories with enough injectives and exhibits a
concrete abelian fake-injective counterexample; it does not construct a non-qc or non-affine-diagonal
scheme `X` for which `D^+(QC(X)) → D_{qc}(X)^+` fails to be an equivalence (which the question
notes is open to the asker).

Credit: @yhay81
-/

universe w w' v v' u u'

namespace OMA.S_mo_462804

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

theorem main : (∀ (C : Type u) [Category.{v} C] [Abelian C] (D : Type u') [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Full] [F.Faithful] [EnoughInjectives C] [HasExt.{w} C] [HasExt.{w'} D], (∀ (X Y : C) (n : ℕ), Function.Bijective (F.mapExtAddHom X Y n)) ↔ (∀ (X I : C) [Injective I] (k : ℕ), 0 < k → Subsingleton (Ext.{w'} (F.obj X) (F.obj I) k))) ∧ (let F : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} ℤ := ModuleCat.restrictScalars.{0} (Int.castRingHom (ZMod 2)); let M : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2); F.Full ∧ F.Faithful ∧ PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧ Injective M ∧ ¬ Subsingleton (Ext.{0} (F.obj M) (F.obj M) 1) ∧ ¬ Function.Surjective (F.mapExtAddHom M M 1)) := by sorry

end OMA.S_mo_462804
