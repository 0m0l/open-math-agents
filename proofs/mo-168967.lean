import OMAStatements.S_mo_168967
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

-- Collapse the two nonidentity elements of a three-element max monoid.
-- The map has a homomorphic section and a singleton identity-fiber kernel,
-- but its source has three elements while kernel × target has two.

inductive Three
  | low | mid | high
  deriving DecidableEq

inductive Two
  | low | high
  deriving DecidableEq

instance : Fintype Three where
  elems := {.low, .mid, .high}
  complete x := by cases x <;> simp

instance : Fintype Two where
  elems := {.low, .high}
  complete x := by cases x <;> simp

abbrev threeMonoid : CommMonoid Three where
  mul x y := if x = .low then y else if y = .low then x else
    if x = .high ∨ y = .high then .high else .mid
  one := .low
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide

abbrev twoMonoid : CommMonoid Two where
  mul x y := if x = .low then y else .high
  one := .low
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168967.main) := by
  intro h
  let : CommMonoid Three := threeMonoid
  let : CommMonoid Two := twoMonoid
  let p : Three →* Two := ⟨⟨fun x => if x = .low then .low else .high, by decide⟩, by decide⟩
  let s : Two →* Three := ⟨⟨fun x => if x = .low then .low else .mid, by decide⟩, by decide⟩
  have hs : p.comp s = MonoidHom.id Two := by
    ext x
    cases x <;> rfl
  obtain ⟨e⟩ := h Three Two p s hs
  have hk : Fintype.card (MonoidHom.mker p) = 1 := by decide
  have hm : Fintype.card Three = 3 := by decide
  have hn : Fintype.card Two = 2 := by decide
  have hc := Fintype.card_congr e
  simp only [Fintype.card_prod, hk, hm, hn] at hc
  exact (by decide : (3 : ℕ) ≠ 1 * 2) hc

