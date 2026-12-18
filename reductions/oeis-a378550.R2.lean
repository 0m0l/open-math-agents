-- Credit: @MBimrose
import OMAStatements.S_oeis_a378550

/-!
# A378550: `a(n) = pow2Ind(n) + nondefInd(n)`

`a(n)` is the indicator of `σ(n) ≥ 2n - 1`, `pow2Ind(n)` the indicator of "`n` is a power of
two" and `nondefInd(n)` the indicator of `σ(n) ≥ 2n` (nondeficient).  Splitting on whether
`σ(n) ≥ 2n`, the two sides can only disagree at an `n` with `σ(n) = 2n - 1` that is not a power
of two, so `main` is equivalent to the classical open statement

  `σ(n) = 2n - 1  ⟹  n = 2^k`   (every "almost perfect" number is a power of two).

The reduction below splits that into the three parts the literature treats separately: the
power-of-two side of the identity (a computation with `σ(2^k) = 2^(k+1) - 1`), the *even*
almost perfect numbers (only partial results in the literature), and the *odd* ones (the
classical "no odd almost perfect number" problem).
-/

namespace OMA.R_oeis_a378550_R2

open ArithmeticFunction

/-- The power-of-two side of the identity: for `n = 2^k` both sides are `1` (this rests on the
divisor sum `σ(2^k) = 2^(k+1) - 1`, which is where the whole `n = 2^k` case lives). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∃ k : ℕ, n = 2 ^ k) → OMA.S_oeis_a378550.a n =
    OMA.S_oeis_a378550.pow2Ind n + OMA.S_oeis_a378550.nondefInd n

/-- No *even* almost perfect number other than a power of two exists. -/
def H2 : Prop := ∀ n : ℕ, Even n → 1 ≤ n → sigma 1 n = 2 * n - 1 → ∃ k : ℕ, n = 2 ^ k

/-- `1` is the only *odd* almost perfect number. -/
def H3 : Prop := ∀ n : ℕ, Odd n → 1 ≤ n → sigma 1 n = 2 * n - 1 → n = 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a378550.main := by
  intro h1 h2 h3 n hn
  show OMA.S_oeis_a378550.a n = OMA.S_oeis_a378550.pow2Ind n + OMA.S_oeis_a378550.nondefInd n
  by_cases hP : ∃ k, n = 2 ^ k
  · exact h1 n hn hP
  · unfold OMA.S_oeis_a378550.a OMA.S_oeis_a378550.pow2Ind OMA.S_oeis_a378550.nondefInd
    -- `n` is not a power of two: the indicator of powers of two is `0`
    have hP0 : (if ∃ k < n + 1, n = 2 ^ k then 1 else 0) = 0 := by
      rw [if_neg]
      rintro ⟨k, _, hk⟩
      exact hP ⟨k, hk⟩
    rw [hP0, Nat.add_zero]
    by_cases hd : 2 * n ≤ sigma 1 n
    · rw [if_pos hd, if_pos (by omega)]
    · have hd0 : (if 2 * n ≤ sigma 1 n then 1 else 0) = 0 := by rw [if_neg hd]
      have hlt : sigma 1 n < 2 * n := Nat.lt_of_not_le hd
      rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
      · -- even case: the only disagreement is at `σ(n) = 2n - 1`, excluded by `H2`
        by_cases heq : sigma 1 n + 1 = 2 * n
        · obtain ⟨k, hk⟩ := h2 n ⟨j, hj⟩ hn (by omega)
          exact absurd ⟨k, hk⟩ hP
        · rw [hd0, if_neg (by omega)]
      · -- odd case: the only disagreement is at `σ(n) = 2n - 1`, excluded by `H3`
        by_cases heq : sigma 1 n + 1 = 2 * n
        · have h1' : n = 1 := h3 n ⟨j, hj⟩ hn (by omega)
          exact absurd ⟨0, by simpa using h1'⟩ hP
        · rw [hd0, if_neg (by omega)]

end OMA.R_oeis_a378550_R2
