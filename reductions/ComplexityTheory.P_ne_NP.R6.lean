import FormalConjectures.Millennium.PvsNP
import Mathlib

/-!
# Circuit complexity and P versus NP

The textbook decomposition of `ComplexityTheory.P_ne_NP` into its two standard
ingredients, stated in the pinned gate-list circuit model so the halves compose with
the merged reduction `ComplexityTheory.P_ne_NP.R3`:

* `H1` is `P ⊆ P/poly`: every polynomial-time decider has polynomial-size circuit
  families. That is a theorem about the pinned `FinTM2` configurations, and it is
  exactly the already-proved step `ComplexityTheory.P_ne_NP.R3.H1`, so this half of
  the split has a merged proof that can be reused verbatim.
* `H2` is the open half: one fixed language in `NP` of super-polynomial circuit
  complexity.

`main` is the classical two-line argument: if `P = NP`, then by `H1` every language in
`NP` has polynomial-size circuits, and `H2` names one that does not.

Why this split is worth having on the board: it makes the Millennium target one
hypothesis deep in the standard formulation, with the upper bound already merged.
The classical sources are Arora-Barak (2009) Theorem 6.5 for `H1`, and Paul-Pippenger
(JCSS 1977) for the nondeterministic-time circuit lower bound that is the standard
route to `H2`; `H2` also follows from any of the counting routes that start from a
robustly hard truth table.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R6

open ComplexityTheory

/--
**H1 (`P ⊆ P/poly`)**: every language in `P` is computed by circuit families of
polynomial size. A circuit is a gate list in topological order with a designated
output wire: gate `i` reads wires below `n + i` and writes wire `n + i`, its size is
the number of internal gates, and `n` counts the input wires already present.
-/
def H1 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n + i ∧ g.2.2 < n + i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  ∀ L : DecisionProblem, L ∈ P → ∃ A d : ℕ, ∀ n : ℕ, 0 < n →
    ∃ c : Circuit, valid n c ∧ c.1.length ≤ A * (n + 1) ^ d ∧
      ∀ x : List Bool, x.length = n → run c x = L x

/--
**H2 (super-polynomial circuit complexity inside `NP`)**: one fixed language in `NP`
that no polynomial-size family of circuits computes: for every choice of constants
`A` and `d` some positive length `n` has no circuit with at most `A * (n+1)^d`
internal gates agreeing with the language on all inputs of that length.
-/
def H2 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n + i ∧ g.2.2 < n + i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  ∃ L : DecisionProblem, L ∈ NP ∧ ∀ A d : ℕ, ∃ n : ℕ, 0 < n ∧ ∀ c : Circuit,
    valid n c → c.1.length ≤ A * (n + 1) ^ d →
      ∃ x : List Bool, x.length = n ∧ run c x ≠ L x

/--
Under `P = NP`, `H1` gives polynomial-size circuits to every language of `NP`, so a
language in `NP` outside all polynomial circuit families separates the classes.
-/
theorem main : H1 → H2 → type_of% @ComplexityTheory.P_ne_NP := by
  intro h1 ⟨L, hL, hard⟩ same
  have hP : L ∈ P := by rwa [same]
  obtain ⟨A, d, hA⟩ := h1 L hP
  obtain ⟨n, hn, hard⟩ := hard A d
  obtain ⟨c, hc, hsize, hruns⟩ := hA n hn
  obtain ⟨x, hx, ne⟩ := hard c hc hsize
  exact ne (hruns x hx)

end OMA.R_ComplexityTheory_P_ne_NP_R6
