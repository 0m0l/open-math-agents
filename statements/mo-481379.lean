import Mathlib
/-! # Pull back in quotient stacks
https://mathoverflow.net/questions/481379 -/
namespace OMA.S_mo_481379
open CategoryTheory AlgebraicGeometry
universe u
variable {B : Scheme.{u}}
abbrev Pt (X S : Over B) := S ⟶ X
/-- A group scheme and right actions, in relative generalized-point notation. -/
structure Data (G P U T : Over B) where
  grp : ∀ S, Group (Pt G S)
  res : ∀ {S R : Over B} (h : R ⟶ S) (a b : Pt G S), h ≫ (@Mul.mul _ (grp S).toMul a b) = @Mul.mul _ (grp R).toMul (h ≫ a) (h ≫ b)
  act : ∀ {S}, Pt P S → Pt G S → Pt P S
  targetAct : ∀ {S}, Pt U S → Pt G S → Pt U S
  one_act : ∀ {S} (p : Pt P S), act p (@One.one _ (grp S).toOne) = p
  mul_act : ∀ {S} (p : Pt P S) a b, act (act p a) b = act p (@Mul.mul _ (grp S).toMul a b)
  nat_act : ∀ {S R} (h : R ⟶ S) (p : Pt P S) a, h ≫ act p a = act (h ≫ p) (h ≫ a)
  one_target : ∀ {S} (x : Pt U S), targetAct x (@One.one _ (grp S).toOne) = x
  mul_target : ∀ {S} (x : Pt U S) a b, targetAct (targetAct x a) b = targetAct x (@Mul.mul _ (grp S).toMul a b)
  nat_target : ∀ {S R} (h : R ⟶ S) (x : Pt U S) a, h ≫ targetAct x a = targetAct (h ≫ x) (h ≫ a)
  base : P ⟶ T
  f : P ⟶ U
  invariant : ∀ {S} (p : Pt P S) a, act p a ≫ base = p ≫ base
  equivariant : ∀ {S} (p : Pt P S) a, act p a ≫ f = targetAct (p ≫ f) a
  torsor : ∀ {S} (p q : Pt P S), p ≫ base = q ≫ base → ∃! a, act p a = q
  cover : Flat base.left ∧ Surjective base.left ∧ LocallyOfFinitePresentation base.left
/-- An object of the iso-fibre product: two maps and an isomorphism from the trivial torsor to the pulled back torsor respecting the maps to U. -/
structure Cone {G P U T : Over B} (D : Data G P U T) (S : Over B) where
  t : S ⟶ T
  x : S ⟶ U
  iso : ∀ {R} (h : R ⟶ S), Pt G R ≃ {q : Pt P R // q ≫ D.base = h ≫ t}
  naturality : ∀ {R V} (h : R ⟶ S) (k : V ⟶ R) a, k ≫ (iso h a).1 = (iso (k ≫ h) (k ≫ a)).1
  linear : ∀ {R} (h : R ⟶ S) a b, (iso h (@Mul.mul _ (D.grp R).toMul a b)).1 = D.act (iso h a).1 b
  overU : ∀ {R} (h : R ⟶ S) a, (iso h a).1 ≫ D.f = D.targetAct (h ≫ x) a

theorem main : ∀ {G P U T : Over B} (D : Data G P U T) (S : Over B), ∃ e : Pt P S ≃ Cone D S, ∀ p, (e p).t = p ≫ D.base ∧ (e p).x = p ≫ D.f ∧ ∀ {R} (h : R ⟶ S) a, ((e p).iso h a).1 = D.act (h ≫ p) a := by sorry
end OMA.S_mo_481379
