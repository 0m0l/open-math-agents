import Mathlib.Computability.RE

/-!
# Two connected polyominoes, translations only: decidable?

Source: https://arxiv.org/abs/2612.35666
Problem: https://lefttosolve.com/cs/p/two-connected-polyominoes-translations
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_two_connected_polyominoes_translations

abbrev Cell := Int × Int
def adj (p q : Cell) : Prop := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1
inductive Reach (P : List Cell) : Cell → Cell → Prop
  | refl {p} : p ∈ P → Reach P p p
  | tail {p q r} : Reach P p q → adj q r → r ∈ P → Reach P p r
def Connected (P : List Cell) : Prop := P ≠ [] ∧ ∀ p ∈ P, ∀ q ∈ P, Reach P p q
def Tiles2 (P Q : List Cell) : Prop := ∃ T : Bool × Int × Int → Prop, ∀ c : Cell,
  ∃ t p, T t ∧ p ∈ (bif t.1 then P else Q) ∧ (p.1 + t.2.1, p.2 + t.2.2) = c ∧
    ∀ t' p', T t' → p' ∈ (bif t'.1 then P else Q) → (p'.1 + t'.2.1, p'.2 + t'.2.2) = c → t' = t

theorem main : ComputablePred fun c : List Cell × List Cell =>
    c.1.Nodup ∧ c.2.Nodup ∧ Connected c.1 ∧ Connected c.2 ∧ Tiles2 c.1 c.2 := by
  sorry

end OMA.S_two_connected_polyominoes_translations
