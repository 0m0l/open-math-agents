import Mathlib

/-!
# Does Adian's algorithm always stop on the monoid abababaa = baaba?

Source: https://www.imn.htwk-leipzig.de/~waldmann/WST2025/proceedings/WST2025_paper_16.pdf
Problem: https://lefttosolve.com/p/wp1m-abababaa-baaba
Credit: @nlhoahiep

Question, as the source states it: "Take the monoid given by two letters a, b and the single
relation abababaa = baaba. Let P be the set of non-empty prefixes of the two sides u = abababaa and
v = baaba. Add one new letter q_p for each p in P and use these rewriting rules: q_p x → q_(px)
when px is in P; q_p x → q_p q_x when px is not in P and p is neither u nor v (x is a or b);
q_u → v; q_v → u. Does this rewriting system terminate?"

Conventions:
* Words over `a, b` are `List Bool` (`a = false`, `b = true`). The letters of the rewriting system
  are `Sum.inl x` for `x ∈ {a, b}` and `Sum.inr p` for `q_p` (only `p ∈ P` occur in rules; any
  other `Sum.inr p` is an inert letter).
* A rule `l → r` rewrites any factor: `s ++ l ++ t → s ++ r ++ t` (string rewriting).
* The system terminates when there is no infinite rewriting sequence, i.e. the converse of the
  one-step relation is well founded.

`main` states termination. Its negation (an infinite rewriting sequence) is non-termination.
-/

namespace OMA.S_wp1m_abababaa_baaba

/-- The letters `a` and `b`. -/
def a : Bool := false
/-- The letter `b`. -/
def b : Bool := true

/-- The left side `u`. -/
def u : List Bool := [a, b, a, b, a, b, a, a]

/-- The right side `v`. -/
def v : List Bool := [b, a, a, b, a]

/-- `P`: the non-empty prefixes of `u` and `v`. -/
def P (p : List Bool) : Prop :=
  p ≠ [] ∧ (p <+: u ∨ p <+: v)

/-- The letters of the rewriting system: `a`, `b` and `q_p`. -/
abbrev Letter := Bool ⊕ List Bool

/-- The rules `l → r` of the rewriting system. -/
def Rule (l r : List Letter) : Prop :=
  (∃ p x, P p ∧ P (p ++ [x]) ∧ l = [.inr p, .inl x] ∧ r = [.inr (p ++ [x])]) ∨
  (∃ p x, P p ∧ ¬ P (p ++ [x]) ∧ p ≠ u ∧ p ≠ v ∧
    l = [.inr p, .inl x] ∧ r = [.inr p, .inr [x]]) ∨
  (l = [.inr u] ∧ r = v.map .inl) ∨
  (l = [.inr v] ∧ r = u.map .inl)

/-- One rewriting step: a rule applied to a factor. -/
def Step (w w' : List Letter) : Prop :=
  ∃ s t l r, Rule l r ∧ w = s ++ l ++ t ∧ w' = s ++ r ++ t

/-- Adian's rewriting system for `abababaa = baaba` terminates. -/
theorem main : WellFounded (fun w' w => Step w w') := by
  sorry

end OMA.S_wp1m_abababaa_baaba
