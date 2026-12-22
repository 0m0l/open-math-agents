import Mathlib
/-! # Sort of units for the Yoneda product
https://mathoverflow.net/questions/158649 -/
namespace OMA.S_mo_158649
open CategoryTheory Abelian
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
/-- Extensions spliced from short exact sequences whose middle terms are left Ext-orthogonal to the target in positive degrees. -/
inductive Admissible (T : C) : {X Y : C} → {q : ℕ} → Ext X Y q → Prop where
  | start (X : C) : Admissible T (Ext.mk₀ (𝟙 X))
  | step {S : ShortComplex C} (h : S.ShortExact) (van : ∀ n : ℕ, Subsingleton (Ext S.X₂ T (n+1))) {Y : C} {q : ℕ} {a : Ext S.X₁ Y q} (ha : Admissible T a) : Admissible T (h.extClass.comp a (show 1+q=1+q from rfl))

theorem main : ∀ [EnoughProjectives C] (X : C) (q : ℕ) (_ : 0 < q) (b : Ext X X q), Admissible X b → ∀ p : ℕ, Function.Surjective (fun a : Ext X X p => b.comp a (show q+p=p+q by omega)) ∧ (0 < p → Function.Injective (fun a : Ext X X p => b.comp a (show q+p=p+q by omega))) := by sorry
end OMA.S_mo_158649
