import Mathlib

/-!
# Price of anarchy of the sponsored-search (GSP) auction with five or more slots

Source: https://arxiv.org/abs/1305.5404
Credit: @SkylerIreland

Fix `n`, values `v_1 ≥ ⋯ ≥ v_n ≥ 0` and click rates `a_1 ≥ ⋯ ≥ a_n ≥ 0`. An assignment is a
permutation `π` (bidder `π(k)` wins slot `k`) with bids `b_{π(1)} ≥ ⋯ ≥ b_{π(n)}`, `0 ≤ b_i ≤ v_i`
(no overbidding) and `b_{π(n+1)} := 0`. It is a pure Nash equilibrium if for every slot `k`,
writing `i = π(k)`: `a_k (v_i - b_{π(k+1)}) ≥ a_j (v_i - b_{π(j)})` for all `j < k`, and
`a_k (v_i - b_{π(k+1)}) ≥ a_j (v_i - b_{π(j+1)})` for all `j > k`. Let `PoA_n` be the supremum of
`∑_k a_k v_k / ∑_k a_k v_{π(k)}` over all such equilibria with positive denominator. Prove or
disprove: `PoA_n = PoA_3 (≈ 1.25913)` for every `n ≥ 5`.

Slots and bidders are `Fin n`; `nb b π k` is the price `b_{π(k+1)}` of slot `k`, which is `0` for
the last slot.
-/

namespace OMA.S_finance_gsp_auction_anarchy

/-- `b_{π(k+1)}`, with `b_{π(n+1)} = 0`. -/
def nb {n : ℕ} (b : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (k : Fin n) : ℝ :=
  if h : k.val + 1 < n then b (π ⟨k.val + 1, h⟩) else 0

/-- The assignment `π` with bids `b` is a pure Nash equilibrium. -/
def IsEquilibrium {n : ℕ} (v a b : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  (∀ k l : Fin n, k ≤ l → b (π l) ≤ b (π k)) ∧ (∀ i, 0 ≤ b i ∧ b i ≤ v i) ∧
    ∀ k : Fin n, (∀ j, j < k → a j * (v (π k) - b (π j)) ≤ a k * (v (π k) - nb b π k)) ∧
      ∀ j, k < j → a j * (v (π k) - nb b π j) ≤ a k * (v (π k) - nb b π k)

/-- `PoA_n`. -/
noncomputable def PoA (n : ℕ) : ℝ :=
  sSup {r | ∃ (v a b : Fin n → ℝ) (π : Equiv.Perm (Fin n)), Antitone v ∧ (∀ i, 0 ≤ v i) ∧
    Antitone a ∧ (∀ k, 0 ≤ a k) ∧ IsEquilibrium v a b π ∧ 0 < ∑ k, a k * v (π k) ∧
      r = (∑ k, a k * v k) / ∑ k, a k * v (π k)}

theorem main : ∀ n : ℕ, 5 ≤ n → PoA n = PoA 3 := by
  sorry

end OMA.S_finance_gsp_auction_anarchy
