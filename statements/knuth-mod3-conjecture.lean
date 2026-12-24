import Mathlib

/-!
# Knuth's conjecture on the circuit size of MOD3

Source: https://arxiv.org/abs/2102.12579
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_knuth_mod3_conjecture

/-- A gate of a `B₂` circuit: an arbitrary binary Boolean function and the indices of its two inputs
(an index below `n` is an input variable, index `n + j` is the `j`-th gate). -/
abbrev Gate := (Bool → Bool → Bool) × ℕ × ℕ

/-- The values of all nodes (inputs `x₀, …, x_{n-1}` first, then the gates in order). -/
def values {n : ℕ} (x : Fin n → Bool) (C : List Gate) : List Bool :=
  C.foldl (fun vs g => vs ++ [g.1 (vs.getD g.2.1 false) (vs.getD g.2.2 false)]) (List.ofFn x)

/-- `C` is a `B₂` circuit on `n` inputs computing `f` with its last gate as output: each gate reads only
inputs and earlier gates, and on every input the last gate has the value of `f`. -/
def Computes (n : ℕ) (C : List Gate) (f : (Fin n → Bool) → Bool) : Prop :=
  C ≠ [] ∧ (∀ j (h : j < C.length), C[j].2.1 < n + j ∧ C[j].2.2 < n + j) ∧
    ∀ x, (values x C).getLast? = some (f x)

/-- `MOD3^r_n(x) = 1` iff `x₁ + ⋯ + xₙ ≡ r (mod 3)`. -/
def mod3 (n r : ℕ) (x : Fin n → Bool) : Bool :=
  decide ((∑ i, (x i).toNat) % 3 = r)

/-- For all `n ≥ 3` and `r ∈ {0, 1, 2}`, the minimum number of gates of a `B₂` circuit computing
`MOD3^r_n` is `3n - 5 - [(n + r) ≡ 0 (mod 3)]`. -/
theorem main : ∀ n r : ℕ, 3 ≤ n → r < 3 →
    IsLeast {s | ∃ C : List Gate, C.length = s ∧ Computes n C (mod3 n r)}
      (3 * n - 5 - if (n + r) % 3 = 0 then 1 else 0) := by
  sorry

end OMA.S_knuth_mod3_conjecture
