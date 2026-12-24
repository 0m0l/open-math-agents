import Mathlib

namespace OMA.S_oeis_a003440

/-- A binary vector of length `2 * n` (with `false` representing `0` and `true` representing `1`)
has `n` zeros (and hence `n` ones), starts with `0` when nonempty, and has at most two
consecutive equal entries. -/
def isValidVector (n : ℕ) (v : Fin (2 * n) → Bool) : Prop :=
  (Finset.filter (fun i : Fin (2 * n) => v i = false) Finset.univ).card = n ∧
  (∀ i : Fin (2 * n), i.val = 0 → v i = false) ∧
  (∀ i j k : Fin (2 * n), j.val = i.val + 1 → k.val = j.val + 1 → ¬ (v i = v j ∧ v j = v k))

/-- `a n` is the `n`-th term of OEIS A003440: the number of valid binary vectors of `n` zeros
and `n` ones starting with `0` (when `n > 0`) and having no three consecutive equal entries. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card { v : Fin (2 * n) → Bool // isValidVector n v }

/-- Paul D. Hanna's closed-form formula for OEIS A003440: `a 0 = 1`, and for `n > 0`,
`a n = (1 / 2) * ∑ k ∈ 0..n, (C(k, n - k) + C(k + 1, n - k - 1))^2`. -/
theorem main :
    a 0 = 1 ∧
    ∀ n : ℕ, 0 < n →
      2 * a n = ∑ k ∈ Finset.range (n + 1),
        (Nat.choose k (n - k) + if k < n then Nat.choose (k + 1) (n - (k + 1)) else 0) ^ 2 := by
  sorry

end OMA.S_oeis_a003440