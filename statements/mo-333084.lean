import Mathlib

namespace OMA.S_mo_333084

/-- The Gilbert-Varshamov bound for binary linear codes: whenever
`∑_{i=0}^{d-2} C(n - 1, i) < 2^(n - k)` (with `1 ≤ d` and `k ≤ n`),
there exists a binary linear code `C ⊆ (Fin n → ZMod 2)` of dimension at least `k`
and minimum Hamming weight at least `d`. -/
theorem main :
    ∀ (n k d : ℕ), 1 ≤ d → k ≤ n →
    (∑ i ∈ Finset.range (d - 1), Nat.choose (n - 1) i) < 2 ^ (n - k) →
    ∃ C : Submodule (ZMod 2) (Fin n → ZMod 2),
      k ≤ Module.finrank (ZMod 2) C ∧
      ∀ v ∈ C, v ≠ 0 → d ≤ (Finset.univ.filter (fun i => v i ≠ 0)).card := by
  sorry

end OMA.S_mo_333084
