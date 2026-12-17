import Mathlib

namespace OMA.S_mo_250182

open CategoryTheory AlgebraicGeometry Opposite

universe u

abbrev Family := Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}

abbrev Fiber (F : Family.{u}) (S : Scheme.{u}) := F.obj (.mk (op S))

abbrev pull (F : Family.{u}) {T S : Scheme.{u}} (f : T ⟶ S) :=
  (F.map f.op.toLoc).toFunctor

variable {F : Family.{u}} {U V : Scheme.{u}}

/-- Points of the fiber product of two schemes over the stack.
Every arrow in a fiber is invertible by the groupoid condition below. -/
structure Point (x : Fiber F U) (y : Fiber F V) (W : Scheme.{u}) where
  left : W ⟶ U
  right : W ⟶ V
  arrow : (pull F left).obj x ⟶ (pull F right).obj y

variable {x : Fiber F U} {y : Fiber F V} {W E : Scheme.{u}}

def Point.restrict (p : Point x y W) (f : E ⟶ W) : Point x y E where
  left := f ≫ p.left
  right := f ≫ p.right
  arrow :=
    (F.mapComp p.left.op.toLoc f.op.toLoc).hom.toNatTrans.app x ≫
    (pull F f).map p.arrow ≫
    (F.mapComp p.right.op.toLoc f.op.toLoc).inv.toNatTrans.app y

/-- The chart E is representable, étale and surjective over the fiber product. -/
def IsChart (p : Point x y E) : Prop :=
  ∀ (T : Scheme.{u}) (q : Point x y T),
    ∃ (D : Scheme.{u}) (a : D ⟶ E) (b : D ⟶ T),
      Etale b ∧ Surjective b ∧ p.restrict a = q.restrict b ∧
      ∀ (Z : Scheme.{u}) (i : Z ⟶ E) (j : Z ⟶ T),
        p.restrict i = q.restrict j → ∃! k : Z ⟶ D, k ≫ a = i ∧ k ≫ b = j

/-- A stack in groupoids with an étale surjective atlas by a scheme,
allowing algebraic spaces as base changes of the atlas. -/
def IsDM (M : Family.{u}) : Prop :=
  M.IsStack Scheme.etaleTopology ∧ (∀ S, IsGroupoid (Fiber M S)) ∧
  ∃ (A : Scheme.{u}) (a : Fiber M A), ∀ (B : Scheme.{u}) (b : Fiber M B),
    ∃ (C : Scheme.{u}) (p : Point a b C), IsChart p ∧ Etale p.right ∧ Surjective p.right

theorem main :
    (∃ (T S : Scheme.{u}) (f : T ⟶ S), (¬ ∃ s : S ⟶ T, s ≫ f = 𝟙 S) ∧
      ∀ (M : Family.{u}), IsDM M → ∀ (a b : Fiber M S),
        Nonempty ((pull M f).obj a ≅ (pull M f).obj b) → Nonempty (a ≅ b)) ∧
    (∃ (X Y : Scheme.{u}) (g : X ⟶ Y) (s : Y ⟶ X),
      s ≫ g = 𝟙 Y ∧ ¬ IsClopen (Set.range s.base)) := by sorry

end OMA.S_mo_250182
