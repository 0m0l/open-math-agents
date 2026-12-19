import Mathlib

/-!
# Deletion-contraction-extraction for the "one free colour" chromatic polynomial
Source: https://mathoverflow.net/questions/103650

The asker considers the polynomial `chi-bar_G(n)` counting colourings of the vertices of a graph `G` with `n`
colours such that `n - 1` of the colours are distributed properly (no two adjacent vertices get the same colour
among these) and the last colour may be used arbitrarily; they state that it satisfies a recurrence
`chi-bar_G = chi-bar_{G \ e} - chi-bar_{G / e} + chi-bar_{G † e}` (deletion, contraction, "extraction").
The definition of the extraction `G † e` is cut off in the question text; the only graph operation making this
recurrence true is deleting both endpoints of `e`, which is what is used here.

This file formalizes the objects directly and the claim:
* `bchi G m` is the number of colourings `V → Option (Fin m)` (so `n = m + 1` colours: the colours `some i` are
  the properly distributed ones and `none` is the free last colour) such that two adjacent vertices never
  receive the same colour unless it is `none`.
* `contract G u v` is the simple graph obtained by contracting the edge `u v` (the vertex `v` is identified
  with `u`, loops are dropped and parallel edges merge).
* `G.deleteEdges {s(u,v)}` is the deletion, `G.induce {w | w ≠ u ∧ w ≠ v}` the extraction.

`main` proves (1) the identity `chi-bar_G + chi-bar_{G/e} = chi-bar_{G\e} + chi-bar_{G†e}` (the recurrence, with
no truncated subtraction) for every finite simple graph, every edge and every `m`, and (2) that `chi-bar_G(n)` is
a polynomial in `n = m + 1` with integer coefficients, for every finite simple graph.
-/

namespace OMA.S_mo_103650

/-- A colouring `c` with `m` proper colours `some i` and one free colour `none` is admissible for `G` if two
adjacent vertices never receive the same colour, unless this colour is the free one. -/
def IsValid {V : Type} (G : SimpleGraph V) (m : ℕ) (c : V → Option (Fin m)) : Prop :=
  ∀ x y, G.Adj x y → c x = c y → c x = none

/-- Number of admissible colourings with `n = m + 1` colours, one of them free. -/
noncomputable def bchi {V : Type} (G : SimpleGraph V) (m : ℕ) : ℕ :=
  Nat.card {c : V → Option (Fin m) // IsValid G m c}

/-- Contraction of the edge `u v`: the vertex `v` is identified with `u`. -/
def contract {V : Type} (G : SimpleGraph V) (u v : V) : SimpleGraph {w : V // w ≠ v} where
  Adj a b := a ≠ b ∧ ∃ x y, G.Adj x y ∧ (x = a.1 ∨ (x = v ∧ a.1 = u)) ∧ (y = b.1 ∨ (y = v ∧ b.1 = u))
  symm := ⟨fun a b h => by
    obtain ⟨hab, x, y, hxy, hx, hy⟩ := h
    exact ⟨hab.symm, y, x, hxy.symm, hy, hx⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

theorem main :
    (∀ (V : Type) [Finite V] (G : SimpleGraph V) (u v : V), G.Adj u v → ∀ m : ℕ,
      bchi G m + bchi (contract G u v) m =
        bchi (G.deleteEdges {s(u, v)}) m + bchi (G.induce {w | w ≠ u ∧ w ≠ v}) m) ∧
    (∀ (V : Type) [Finite V] (G : SimpleGraph V), ∃ p : Polynomial ℤ,
      ∀ m : ℕ, (bchi G m : ℤ) = p.eval ((m : ℤ) + 1)) := by
  sorry

end OMA.S_mo_103650
