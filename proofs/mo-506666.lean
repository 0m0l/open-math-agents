import OMAStatements.S_mo_506666

/-!
Disproof: the thin category on `Bool` (`false ≤ true`) with `⊗ = &&` and unit `true` (the cartesian
monoidal structure of a two-element lattice) is symmetric monoidal, in any universes. A trace would
send the identity of `false = true && false = false && false` to a morphism `true ⟶ false`, which
does not exist. (The same obstruction as in `(Set, ×)`: `Hom(1 × ∅, ∅ × ∅)` is inhabited but
`Hom(1, ∅)` is empty.)
-/

namespace OMA.Disproof

open CategoryTheory MonoidalCategory

universe v u

/-- Objects: a boolean, lifted to universe `u`. -/
structure Obj : Type u where
  b : Bool

instance cat : Category.{v} Obj.{u} where
  Hom a b := ULift.{v} (PLift (a.b ≤ b.b))
  id a := ⟨⟨le_refl _⟩⟩
  comp f g := ⟨⟨le_trans f.down.down g.down.down⟩⟩

def mk {a b : Obj.{u}} (h : a.b ≤ b.b) : a ⟶ b := ⟨⟨h⟩⟩

def iso {a b : Obj.{u}} (h : a.b = b.b) : a ≅ b where
  hom := mk h.le
  inv := mk h.ge

instance mon : MonoidalCategory.{v} Obj.{u} where
  tensorObj a b := ⟨a.b && b.b⟩
  whiskerLeft a {b c} f := mk (by
    have := f.down.down; revert this; cases a.b <;> cases b.b <;> cases c.b <;> decide)
  whiskerRight {b c} f a := mk (by
    have := f.down.down; revert this; cases a.b <;> cases b.b <;> cases c.b <;> decide)
  tensorHom {a b c d} f g := mk (by
    have := f.down.down; have := g.down.down; revert this; revert this
    cases a.b <;> cases b.b <;> cases c.b <;> cases d.b <;> decide)
  tensorUnit := ⟨true⟩
  associator a b c := iso (Bool.and_assoc _ _ _)
  leftUnitor a := iso (Bool.true_and _)
  rightUnitor a := iso (Bool.and_true _)
  tensorHom_def := by intros; rfl
  id_tensorHom_id := by intros; rfl
  tensorHom_comp_tensorHom := by intros; rfl
  whiskerLeft_id := by intros; rfl
  id_whiskerRight := by intros; rfl
  associator_naturality := by intros; rfl
  leftUnitor_naturality := by intros; rfl
  rightUnitor_naturality := by intros; rfl
  pentagon := by intros; rfl
  triangle := by intros; rfl

instance sym : SymmetricCategory.{v} Obj.{u} where
  braiding a b := iso (Bool.and_comm _ _)
  braiding_naturality_right := by intros; rfl
  braiding_naturality_left := by intros; rfl
  hexagon_forward := by intros; rfl
  hexagon_reverse := by intros; rfl
  symmetry := by intros; rfl

/-- This symmetric monoidal category has no trace: `Tr^false_{true,false}(id)` would be a
morphism `true ⟶ false`. -/
theorem noTrace (T : OMA.S_mo_506666.TraceStructure.{v} Obj.{u}) : False := by
  exact absurd (T.tr (A := ⟨true⟩) (B := ⟨false⟩) ⟨false⟩ (mk (by decide))).down.down
    (by decide)

end OMA.Disproof

open OMA.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506666.main) := by
  intro h
  obtain ⟨T⟩ := h Obj
  exact noTrace T
