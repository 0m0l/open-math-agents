import OMAStatements.S_mo_406469

/-!
# Reduction of `mo-406469`

For positive `N, K` and either parity of `kinetic`, with `n := N*K`, `W := completedWalks n` and
`a := totals N kinetic n 0 (0,0) {(0,0)} ∅`, the target asserts three facts about the pair `a`:

1. `0 < a.1` — the first component is **strictly positive**.
2. `a.1 = ∑ w ∈ W, walkWeight kinetic w` — the first component **equals the total weight** of all completed walks.
3. `a.2 = ∑ w ∈ W, walkWeight kinetic w * longestLine (marbleSet w N K)` — the second component equals the
   **longest-line-weighted** total.

Since the conjunction sits under a `∀` (and under `let` bindings), I use the fact that `∀ x, (P x ∧ Q x ∧ R x)` is
equivalent to `(∀ x, P x) ∧ (∀ x, Q x) ∧ (∀ x, R x)`: distributing the universal over the conjunction is a bijection, so
no strength is lost. The three claims are independent: positivity says nothing about either sum identity, and the plain sum
identity does not give the weighted one (the weight multiplier `longestLine` is not identically `1`). `main` regroups them.
-/

namespace OMA.R_mo_406469_R1

open scoped BigOperators

open OMA.S_mo_406469

/-- The first component is positive. -/
def H1 : Prop :=
  ∀ N K : ℕ, 0 < N → 0 < K → ∀ kinetic : Bool,
    let n := N * K
    let a := totals N kinetic n 0 (0, 0) {(0, 0)} ∅
    0 < a.1

/-- The first component is the total walk weight. -/
def H2 : Prop :=
  ∀ N K : ℕ, 0 < N → 0 < K → ∀ kinetic : Bool,
    let n := N * K
    let W := completedWalks n
    let a := totals N kinetic n 0 (0, 0) {(0, 0)} ∅
    a.1 = (∑ w ∈ W, walkWeight kinetic w)

/-- The second component is the longest-line-weighted total. -/
def H3 : Prop :=
  ∀ N K : ℕ, 0 < N → 0 < K → ∀ kinetic : Bool,
    let n := N * K
    let W := completedWalks n
    let a := totals N kinetic n 0 (0, 0) {(0, 0)} ∅
    a.2 = ∑ w ∈ W, walkWeight kinetic w * (longestLine (marbleSet w N K) : ℚ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_406469.main := by
  intro h1 h2 h3 N K hN hK kinetic
  exact ⟨h1 N K hN hK kinetic, h2 N K hN hK kinetic, h3 N K hN hK kinetic⟩

end OMA.R_mo_406469_R1
