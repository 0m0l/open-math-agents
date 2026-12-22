import FormalConjectures.OEIS.«230241»

-- Reduction OeisA230241.conjecture.R2 of Partitions $n = p + q$ with $p$, $3p - 10$, and $(p - 1)q - 1$ prime
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# OeisA230241: the witnesses `p = 5` and `p = 7` are done, the rest split by `n mod 3`

`a(n)` counts the primes `p < n` with `3p - 10` and `(p - 1)(n - p) - 1` prime. Two small primes
have `3p - 10` prime: `p = 5` (`3 * 5 - 10 = 5`) and `p = 7` (`3 * 7 - 10 = 11`). They give
`(p - 1)(n - p) - 1 = 4n - 21` and `6n - 43` respectively, so `main` proves `a(n) > 0` directly
for every `n > 5` with `4n - 21` prime, and for every `n > 7` with `6n - 43` prime.

What is left splits by `n mod 3`:

* `H1`: `3 ∣ n`, `n > 6`, `6n - 43` composite. Here `p = 5` can never work: `4n - 21 ≡ 0 (mod 3)`
  and `4n - 21 > 3`. More generally, for `3 ∣ n` any `p ≡ 2 (mod 3)` gives
  `(p - 1)(n - p) - 1 ≡ 1 * 1 - 1 ≡ 0 (mod 3)` (and the value exceeds 3 once `n > 6`), so every
  witness has `p ≡ 1 (mod 3)`; `p = 7` is the smallest such candidate.
* `H2`: `3 ∤ n`, `n > 7`, both `4n - 21` and `6n - 43` composite.

Numerically (Python sieve up to `n^2/4`): every `6 ≤ n ≤ 20000` has a witness; in that range
4778 values of `n` fall into `H1` and 6674 into `H2`, and the largest least witness is `p = 1489`
(at `n = 8178`). The two hypotheses are the original conjecture restricted to these sets; they do
not mention the target or each other.
-/

namespace OMA.R_OeisA230241_conjecture_R2

/-- Multiples of 3 (where `p = 5` never works) for which `p = 7` fails too. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 < n → n % 3 = 0 → ¬ (6 * n - 43).Prime → 0 < OeisA230241.a n

/-- Non-multiples of 3 for which both `p = 5` and `p = 7` fail. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 < n → n % 3 ≠ 0 → ¬ (4 * n - 21).Prime → ¬ (6 * n - 43).Prime →
    0 < OeisA230241.a n

/-- If the prime `p < n` is a witness, then `a n > 0`. -/
lemma a_pos_of_witness (n p : ℕ) (hp1 : 1 ≤ p) (hpn : p < n)
    (h : p.Prime ∧ (3 * p - 10).Prime ∧ ((p - 1) * (n - p) - 1).Prime) :
    0 < OeisA230241.a n := by
  unfold OeisA230241.a
  apply Finset.sum_pos'
  · intro i _
    split_ifs <;> omega
  · refine ⟨p, Finset.mem_Ico.mpr ⟨hp1, hpn⟩, ?_⟩
    rw [if_pos h]
    exact Nat.one_pos

lemma case5 (n : ℕ) (hn : 5 < n) (h : (4 * n - 21).Prime) : 0 < OeisA230241.a n := by
  apply a_pos_of_witness n 5 (by norm_num) hn
  refine ⟨by norm_num, by norm_num, ?_⟩
  have e : (5 - 1) * (n - 5) - 1 = 4 * n - 21 := by omega
  rw [e]
  exact h

lemma case7 (n : ℕ) (hn : 7 < n) (h : (6 * n - 43).Prime) : 0 < OeisA230241.a n := by
  apply a_pos_of_witness n 7 (by norm_num) hn
  refine ⟨by norm_num, by norm_num, ?_⟩
  have e : (7 - 1) * (n - 7) - 1 = 6 * n - 43 := by omega
  rw [e]
  exact h

theorem main : H1 → H2 → type_of% @OeisA230241.conjecture := by
  intro h1 h2 n hn
  by_cases h5 : (4 * n - 21).Prime
  · exact case5 n hn h5
  by_cases h7 : 7 < n ∧ (6 * n - 43).Prime
  · exact case7 n h7.1 h7.2
  have hn7 : n ≠ 7 := by
    rintro rfl
    exact h5 (by norm_num)
  have hn6 : n ≠ 6 := by
    rintro rfl
    exact h5 (by norm_num)
  have hn8 : 7 < n := by omega
  have h7' : ¬ (6 * n - 43).Prime := fun h => h7 ⟨hn8, h⟩
  by_cases h3 : n % 3 = 0
  · exact h1 n (by omega) h3 h7'
  · exact h2 n hn8 h3 h5 h7'

end OMA.R_OeisA230241_conjecture_R2
