import Mathlib

open CategoryTheory CategoryTheory.Limits
universe v u
namespace OMA.S_mo_386702
variable {C : Type u} [Category.{v} C] [HasPullbacks C] {O A : C}
variable (dom cod : A ⟶ O)
noncomputable abbrev P := pullback cod dom
noncomputable abbrev L := pullback (pullback.snd cod dom ≫ cod) dom
noncomputable abbrev R := pullback cod (pullback.fst cod dom ≫ dom)
noncomputable abbrev l12 : L dom cod ⟶ P dom cod := pullback.fst _ _
noncomputable abbrev l3 : L dom cod ⟶ A := pullback.snd _ _
noncomputable abbrev r1 : R dom cod ⟶ A := pullback.fst _ _
noncomputable abbrev r23 : R dom cod ⟶ P dom cod := pullback.snd _ _
variable (m : P dom cod ⟶ A)
variable (hd : m ≫ dom = pullback.fst cod dom ≫ dom)
variable (hc : m ≫ cod = pullback.snd cod dom ≫ cod)
noncomputable def leftComposite : L dom cod ⟶ A :=
  pullback.lift (f := cod) (g := dom) (l12 dom cod ≫ m) (l3 dom cod) (by
    rw [Category.assoc, hc]
    exact pullback.condition (f := pullback.snd cod dom ≫ cod) (g := dom)) ≫ m
noncomputable def rightComposite : R dom cod ⟶ A :=
  pullback.lift (f := cod) (g := dom) (r1 dom cod) (r23 dom cod ≫ m) (by
    rw [Category.assoc, hd]
    exact pullback.condition (f := cod) (g := pullback.fst cod dom ≫ dom)) ≫ m
variable {W : C} (f g h : W ⟶ A)
variable (hfg : f ≫ cod = g ≫ dom) (hgh : g ≫ cod = h ≫ dom)
noncomputable def tripleL : W ⟶ L dom cod :=
  pullback.lift (pullback.lift f g hfg) h (by rw [← Category.assoc, pullback.lift_snd, hgh])
noncomputable def tripleR : W ⟶ R dom cod :=
  pullback.lift f (pullback.lift g h hgh) (by rw [← Category.assoc, pullback.lift_fst, hfg])

/-- 'The' object of composable triples in an internal category.
Source: https://mathoverflow.net/questions/386702
The canonical comparison preserves each generalized triple. The associativity
diagram can thus be based on either pullback, and commutativity is equivalent
to associativity on every generalized composable triple. -/
theorem main :
    ∀ {C : Type u} [Category.{v} C] [HasPullbacks C] {O A : C}
    (dom cod : A ⟶ O) (m : P dom cod ⟶ A)
    (hd : m ≫ dom = pullback.fst cod dom ≫ dom)
    (hc : m ≫ cod = pullback.snd cod dom ≫ cod),
    let α := pullbackAssoc cod dom cod dom
    let lm := leftComposite dom cod m hc
    let rm := rightComposite dom cod m hd
    (∀ (W : C) (f g h : W ⟶ A) (hfg : f ≫ cod = g ≫ dom) (hgh : g ≫ cod = h ≫ dom),
      tripleL dom cod f g h hfg hgh ≫ α.hom = tripleR dom cod f g h hfg hgh) ∧
    ((lm = α.hom ≫ rm) ↔ (α.inv ≫ lm = rm)) ∧
    ((lm = α.hom ≫ rm) ↔
      ∀ (W : C) (f g h : W ⟶ A) (hfg : f ≫ cod = g ≫ dom) (hgh : g ≫ cod = h ≫ dom),
        tripleL dom cod f g h hfg hgh ≫ lm = tripleR dom cod f g h hfg hgh ≫ rm) := by sorry
end OMA.S_mo_386702
