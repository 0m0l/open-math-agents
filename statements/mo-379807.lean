import Mathlib.Order.RelClasses
import Mathlib.Logic.Relation

/-!
# Which raw game forms are represented by a Hackenbush stalk?

Source: https://mathoverflow.net/questions/379807
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

This formalizes the source's explicitly separate question about games before
canonicalization. The states are the distinct raw followers, including the
initial game itself. Left and Right option sets record moves with equal raw
followers identified. A stalk is an ordinal-indexed word in blue, red and
green, with no finiteness restriction. Cutting at a position replaces the word
by the proper prefix below it. A cut is allowed for Left at blue or green and
for Right at red or green. The characterization uses just the two option
relations on the raw game. It concerns the stalk subquestion.
-/

namespace OMA.S_mo_379807

universe u

inductive Paint where
  | blue
  | red
  | green

def Paint.left (c : Paint) : Prop := c ≠ .red

def Paint.right (c : Paint) : Prop := c ≠ .blue

/-- An option points from the resulting game to the game it was played in.
Extensionality identifies states with identical raw option sets. -/
structure RawGame (P : Type u) where
  root : P
  left : P → P → Prop
  right : P → P → Prop
  terminating : WellFounded (fun x y => left x y ∨ right x y)
  followers : ∀ x, Relation.ReflTransGen (fun a b => left a b ∨ right a b) x root
  extensional : ∀ x y, (∀ z, left z x ↔ left z y) → (∀ z, right z x ↔ right z y) → x = y

def RawGame.cut {P : Type u} (G : RawGame P) (x y : P) : Prop := G.left x y ∨ G.right x y

/-- Positions in the word are ordered from bottom to top, with one additional
largest cut index representing the full word. Its color is immaterial. -/
def RawGame.stalkForm {P : Type u} (G : RawGame P) : Prop :=
  ∃ (A : Type u) (below : A → A → Prop) (top : A) (color : A → Paint) (index : P ≃ A),
    IsWellOrder A below ∧ index G.root = top ∧ (∀ i, i = top ∨ below i top) ∧
      (∀ x y, G.left x y ↔ below (index x) (index y) ∧ (color (index x)).left) ∧
      (∀ x y, G.right x y ↔ below (index x) (index y) ∧ (color (index x)).right)

/-- A raw form is a stalk exactly when any two distinct states can be compared
by a single cut and the side permitted to make a cut is independent of the
longer position in which the cut is made. -/
theorem main : ∀ {P : Type u} (G : RawGame P), G.stalkForm ↔
    (∀ x y, x ≠ y → G.cut x y ∨ G.cut y x) ∧
    (∀ x y z, G.cut x y → G.cut y z →
      (G.left x y ↔ G.left x z) ∧ (G.right x y ↔ G.right x z)) := by
  sorry

end OMA.S_mo_379807
