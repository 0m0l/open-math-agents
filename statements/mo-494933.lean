import Mathlib

/-!
# Generating totally balanced hypergraphs

Source: https://mathoverflow.net/questions/494933
Credit: @Venkat-RJ

Vertices are labeled 0 through n-1. Each edge is encoded by its usual
binary subset mask, and bit e of a family code indicates membership of
edge e. These are simple hypergraphs: an edge may occur at most once.
The Boolean input selects whether to include families having the empty
edge. Isolated vertices are allowed. The generator must return every
eligible hyperedge family exactly once.
-/
namespace OMA.S_mo_494933

/-- The edge at j meets the selected cyclic vertices exactly at j and its successor. -/
def SpecialCycle (n H : ℕ) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ ∃ v : Fin k ↪ Fin n, ∀ j : Fin k, ∃ e < 2^n,
    H.testBit e = true ∧ ∀ i : Fin k,
      (e.testBit (v i).val = true ↔ i = j ∨ i.val = (j.val + 1) % k)

/-- A computable list of all totally balanced hypergraphs, with canonical labeled outputs. -/
theorem main : ∃ generate : ℕ → Bool → List ℕ, Computable₂ generate ∧
    ∀ n emptyOK, (generate n emptyOK).Nodup ∧
      ∀ H, H ∈ generate n emptyOK ↔
        H < 2^(2^n) ∧ (emptyOK = true ∨ H.testBit 0 = false) ∧ ¬SpecialCycle n H := by
  sorry

end OMA.S_mo_494933
