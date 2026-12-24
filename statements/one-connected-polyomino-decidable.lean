import Mathlib.Computability.RE

/-!
# Can a computer decide whether one connected polyomino tiles the plane?

Source: https://arxiv.org/abs/2612.35666
Problem: https://lefttosolve.com/cs/p/one-connected-polyomino-decidable
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_one_connected_polyomino_decidable

abbrev Cell := Int × Int
/-- the eight symmetries of the square, then a translation -/
def sym (s : Fin 8) (p : Cell) : Cell :=
  let q := if s.val / 4 = 1 then (p.2, p.1) else p
  ((if s.val % 2 = 1 then -q.1 else q.1), (if s.val / 2 % 2 = 1 then -q.2 else q.2))
def adj (p q : Cell) : Prop := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1
inductive Reach (P : List Cell) : Cell → Cell → Prop
  | refl {p} : p ∈ P → Reach P p p
  | tail {p q r} : Reach P p q → adj q r → r ∈ P → Reach P p r
def Connected (P : List Cell) : Prop := P ≠ [] ∧ ∀ p ∈ P, ∀ q ∈ P, Reach P p q
def Tiles (P : List Cell) : Prop := ∃ T : Fin 8 × Int × Int → Prop, ∀ c : Cell,
  ∃ t p, T t ∧ p ∈ P ∧ ((sym t.1 p).1 + t.2.1, (sym t.1 p).2 + t.2.2) = c ∧
    ∀ t' p', T t' → p' ∈ P → ((sym t'.1 p').1 + t'.2.1, (sym t'.1 p').2 + t'.2.2) = c → t' = t

theorem main : ComputablePred fun P : List Cell => P.Nodup ∧ Connected P ∧ Tiles P := by
  sorry

end OMA.S_one_connected_polyomino_decidable
