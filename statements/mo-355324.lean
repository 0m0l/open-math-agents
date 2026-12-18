import Mathlib
/-! # On the subcategory of product-preserving functors
https://mathoverflow.net/questions/355324 -/
namespace OMA.S_mo_355324
open CategoryTheory CategoryTheory.Limits
universe u
variable {A : Type u} [SmallCategory A] [HasBinaryProducts A]
def ProductModel (G : A ⥤ Type u) : Prop := ∀ X Y : A, Function.Bijective (fun z : G.obj (X ⨯ Y) => (G.map prod.fst z, G.map prod.snd z))
inductive Term (F : A ⥤ Type u) : A → Type u where
| gen {X} : F.obj X → Term F X
| act {X Y} : (X ⟶ Y) → Term F X → Term F Y
| pair {X Y} : Term F X → Term F Y → Term F (X ⨯ Y)
noncomputable def eval {F G : A ⥤ Type u} (h : ProductModel G) (e : F ⟶ G) : {X : A} → Term F X → G.obj X
| _, .gen x => e.app _ x
| _, .act f t => G.map f (eval h e t)
| _, .pair s t => (h _ _).surjective.hasRightInverse.choose (eval h e s, eval h e t)
def rel (F : A ⥤ Type u) (X : A) (s t : Term F X) : Prop := ∀ (G : A ⥤ Type u) (h : ProductModel G) (e : F ⟶ G), eval h e s = eval h e t
abbrev Q (F : A ⥤ Type u) (X : A) := Quot (rel F X)
theorem main : ∀ F : A ⥤ Type u, ∃ (R : A ⥤ Type u) (η : F ⟶ R) (i : ∀ X, R.obj X ≃ Q F X), (∀ X x, i X (η.app X x) = Quot.mk _ (.gen x)) ∧ ProductModel R ∧ ∀ (G : A ⥤ Type u), ProductModel G → ∀ e : F ⟶ G, ∃! d : R ⟶ G, η ≫ d = e := by sorry
end OMA.S_mo_355324
