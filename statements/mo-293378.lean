import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# MathOverflow 293378: Combinatorial characterizations of potentially countably chromatic graphs

Source: https://mathoverflow.net/questions/293378

We formalize the core combinatorial and forcing-poset obstructions for countable colorability
(`χ(G) ≤ ℵ₀`) and potentially countably chromatic graphs:
1. Uncountable clique obstruction (`K_{ℵ₁}`): any graph containing an uncountable clique is
   not countably colorable and its finite-partial-coloring forcing poset fails the countable
   chain condition (admits an uncountable pairwise-incompatible antichain).
2. Generic countable coloring via finite partial colorings: for every simple graph `G`, the
   poset of finite partial `ℕ`-colorings has dense vertex-coloring sets `D_v`, and any
   pairwise-compatible family meeting every `D_v` yields a proper `ℕ`-coloring of `G`.
3. Erdős–Hajnal shift graph `Sh₂(I)` on any linear order `I`: `Sh₂(I)` is triangle-free
   (`CliqueFree 3`), and `Sh₂(I)` is countably colorable if and only if `#I ≤ 𝔠` (`2 ^ ℵ₀`).
4. Existence of a triangle-free uncountably chromatic graph (`Sh₂(I)` for `#I > 𝔠`), showing
   that countable colorability can depend purely on the size of the continuum `2 ^ ℵ₀` rather
   than on cliques.
-/

namespace OMA.S_mo_293378

open SimpleGraph Cardinal

/-- The Erdős–Hajnal shift graph `Sh₂(I)` on ordered pairs `(a, b)` with `a < b` in a linear
order `I`, where `(a, b)` and `(c, d)` are adjacent iff `b = c` or `d = a`. -/
def shiftGraph (I : Type 0) [LinearOrder I] : SimpleGraph { p : I × I // p.1 < p.2 } where
  Adj x y := x.1.2 = y.1.1 ∨ y.1.2 = x.1.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with h | h
    · exact ne_of_lt x.2 h.symm
    · exact ne_of_lt x.2 h.symm⟩

/-- The forcing poset of finite partial proper `ℕ`-colorings of a simple graph `G`, ordered by
reverse inclusion (extension of partial colorings). -/
def finitePartialColorings {V : Type 0} (G : SimpleGraph V) : Type 0 :=
  { f : V → Option ℕ //
      Set.Finite { v | (f v).isSome } ∧
      ∀ u v n, G.Adj u v → f u = some n → f v ≠ some n }

/-- Core combinatorial and forcing-poset characterization results for potentially countably
chromatic graphs (`mo-293378`):
1. Uncountable cliques forbid countable colorings and induce uncountable antichains in the
   finite-partial-coloring forcing poset.
2. Vertex-coloring sets are dense in `finitePartialColorings G`, and any pairwise-compatible
   family meeting all of them produces a proper `ℕ`-coloring of `G`.
3. For every linear order `I`, `shiftGraph I` is triangle-free and is countably colorable iff
   `#I ≤ 𝔠`.
4. There exists a linear order `I` such that `shiftGraph I` is triangle-free and uncountably
   chromatic. -/
theorem main :
    (∀ (V : Type 0) (G : SimpleGraph V) (κ : Type 0) (ι : κ ↪ V),
      ℵ₀ < #κ →
      (∀ a b, a ≠ b → G.Adj (ι a) (ι b)) →
      IsEmpty (G.Coloring ℕ) ∧
      ∃ p : κ → finitePartialColorings G,
        ∀ a b, a ≠ b →
          ¬ ∃ r : finitePartialColorings G,
              (∀ v n, (p a).1 v = some n → r.1 v = some n) ∧
              (∀ v n, (p b).1 v = some n → r.1 v = some n)) ∧
    (∀ (V : Type 0) (G : SimpleGraph V),
      (∀ (p : finitePartialColorings G) (v : V),
        ∃ q : finitePartialColorings G,
          (∀ u n, p.1 u = some n → q.1 u = some n) ∧ (q.1 v).isSome) ∧
      (∀ H : Set (finitePartialColorings G),
        (∀ p ∈ H, ∀ q ∈ H,
          ∃ r ∈ H,
            (∀ u n, p.1 u = some n → r.1 u = some n) ∧
            (∀ u n, q.1 u = some n → r.1 u = some n)) →
        (∀ v : V, ∃ p ∈ H, (p.1 v).isSome) →
        Nonempty (G.Coloring ℕ))) ∧
    (∀ (I : Type 0) [LinearOrder I],
      (shiftGraph I).CliqueFree 3 ∧
      (Nonempty ((shiftGraph I).Coloring ℕ) ↔ #I ≤ Cardinal.continuum)) ∧
    (∃ (I : Type 0) (_ : LinearOrder I),
      (shiftGraph I).CliqueFree 3 ∧ IsEmpty ((shiftGraph I).Coloring ℕ)) := by
  sorry

end OMA.S_mo_293378
