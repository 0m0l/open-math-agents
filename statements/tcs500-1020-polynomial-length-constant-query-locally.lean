import Mathlib

/-!
# Polynomial-length constant-query locally decodable codes

Source: https://vaclavrozhon.github.io/TCS500/catalog.csv
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_tcs500_1020_polynomial_length_constant_query_locally

/-- A deterministic adaptive procedure reading bits of a word indexed by `I`: a leaf outputs a
bit, a query node reads coordinate `i` and continues on the branch selected by the bit read. -/
inductive QueryTree (I : Type) : Type where
  | leaf (b : Bool) : QueryTree I
  | query (i : I) (ifFalse ifTrue : QueryTree I) : QueryTree I

/-- The largest number of bits read on one execution. -/
def QueryTree.depth {I : Type} : QueryTree I → ℕ
  | .leaf _ => 0
  | .query _ a b => 1 + max a.depth b.depth

/-- The output of the procedure on the word `z`. -/
def QueryTree.run {I : Type} (z : I → Bool) : QueryTree I → Bool
  | .leaf b => b
  | .query i a b => if z i then b.run z else a.run z

/-- The Hamming distance between two binary words of length `n`. -/
def hamming {n : ℕ} (x y : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i ≠ y i).card

/-- A randomized local decoder for bit `i` reading at most `q` bits on every execution: a finite
probability distribution `p` over procedures `a j` of depth at most `q`, which outputs `x i` with
probability at least `2/3` on every word `z` with fewer than `δ n` errors from `enc x`. (A finite
mixture loses nothing: there are finitely many procedures of depth at most `q` up to their
behaviour on words of length `n`.) -/
def LocallyDecodes {k n : ℕ} (enc : (Fin k → Bool) → (Fin n → Bool)) (q : ℕ) (δ : ℝ)
    (i : Fin k) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (a : Fin m → QueryTree (Fin n)),
    (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧ (∀ j, (a j).depth ≤ q) ∧
    ∀ x : Fin k → Bool, ∀ z : Fin n → Bool, (hamming z (enc x) : ℝ) < δ * n →
      2 / 3 ≤ ∑ j, if (a j).run z = x i then p j else 0

/-- TCS500 problem 1020 (model of its Lean declaration, Atlas500 GroupD/Codes.lean,
`localDecode`): there are `q ≥ 1`, `C ≥ 1`, `d ≥ 1` and `0 < δ < 1/2` such that every message
length `k ≥ 1` has an injective encoding `{0,1}ᵏ → {0,1}ⁿ` with `k ≤ n ≤ C kᵈ` and, for each `i`,
a randomized decoder reading at most `q` bits that recovers `x_i` with probability at least
`2/3` from any word differing from `E(x)` in fewer than `δ n` coordinates. -/
theorem main : ∃ (q : ℕ) (C d δ : ℝ), 1 ≤ q ∧ 1 ≤ C ∧ 1 ≤ d ∧ 0 < δ ∧ δ < 1 / 2 ∧
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, k ≤ n ∧ (n : ℝ) ≤ C * (k : ℝ) ^ d ∧
      ∃ enc : (Fin k → Bool) → (Fin n → Bool), Function.Injective enc ∧
        ∀ i, LocallyDecodes enc q δ i := by
  sorry

end OMA.S_tcs500_1020_polynomial_length_constant_query_locally
