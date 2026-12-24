import OMAStatements.S_theta_sum_odd_part_positive_for_every_modulus
import Mathlib

/-!
# Half of the first-order sum: a finite range and a tail

For `k ≥ 2` put `M(k) = ∑ ⌊k / a⌋` over the odd `a`, `1 ≤ a < k`. This reduction rests on the claim

    M(k) ≤ 2 A(k)        for every k ≥ 2,

which gives `A(k) ≥ M(k) / 2 ≥ k / 2 > 0`, since the term `a = 1` of `M(k)` is `k`
(`first_order_ge`). `H1` is the claim for `2 ≤ k < 4096`, a finite statement; `H2` is the claim
for `k ≥ 4096`.

Why `M(k)`. `A(k)` is the sum of `S(k - a, k)` over the odd `a < k`. For `a` prime to `k` this term
is the row `∑_{0<j<k} (-1)^⌊a j / k⌋`, which is close to `k / a` when `a` is small: the merged step
`theta-sum-odd-part-positive-for-every-modulus.R2.H1` has `row(a) ≥ ⌊(k - 1) / a⌋ - (a - 1) / 2`.
`M(k)` adds the first-order values `⌊k / a⌋` over all odd `a < k`, and `M(k) = (k/2) log k + O(k)`.
At primes the merged reduction `Arxiv.2501.03234.conjecture_1_1.R1` has the same shape: its step
`H2` is `∑ p / a ≤ 2 S(p)`, the sum over the odd `a < p`, for the primes `p ≥ 100000`. Here the
inequality is stated with floors, at every modulus, prime or not, and from `k = 2` on.

Evidence (exact integer computation by the proposer, 24 December 2026; tables with the proposer):
* `M(k) ≤ 2 A(k)` for every `2 ≤ k ≤ 299999`, with equality only at `k = 2`. The smallest values
  of `A(k) / M(k)` are `0.500` (`k = 2`), `0.510` (`44`), `0.531` (`179`), `0.545` (`98`), `0.574`
  (`314`) and `0.596` (`2204`). For `4096 ≤ k ≤ 299999` the ratio is at least `0.617` (`k = 17324`),
  and for `10^5 ≤ k ≤ 299999` at least `0.644` (`k = 245699`).
* The ratio is small when `k + 1` has many small odd divisors (`2204 + 1 = 3^2·5·7^2`,
  `17324 + 1 = 3^2·5^2·7·11`, `245699 + 1 = 2^2·3^3·5^2·7·13`). At seventeen moduli between
  `6.7·10^5` and `3.3·10^9` for which `k + 1` or `2k - 1` is such a number, the largest being
  `3346393049 = 30·(3·5·7·11·13·17·19·23) - 1`, the ratio lies between `0.678` and `0.807`. At
  `669278611` and `3346393051`, where `k - 1` is such a number, it is `1.20` and `1.24`.
* For large `k`: `A(k) = (k/2) log k + O(k (log k)^c)` with some `c < 1` at every modulus, by the
  proposer's note in github.com/surjray/theta-sum-composite (seventh version, Theorem 53; not
  formalized and not yet refereed; it rests on a theorem of M. A. Korolev, Izvestiya: Mathematics
  64 (2000), 1129-1152, on incomplete Kloosterman sums to an arbitrary modulus). With
  `M(k) = (k/2) log k + O(k)` this gives `H2` for all `k` beyond a bound that the argument does not
  make explicit. For primes the asymptotic formula is in S. Fraser, doi:10.5281/zenodo.23935368,
  and in R. Renneson, hexagon:2611.01493v1, and the merged proof of
  `Arxiv.2501.03234.conjecture_4_4` on this site has `S(p) ≥ p log p / (4 π²)` for all large primes.

`H1` and `H2` are stronger than the problem: they give `2 A(k) ≥ M(k)`, about half of the true
size, so `H2` could fail while the problem is true. `H1` can be settled by computation:
`A(k) = 2 N(k) - ⌊k/2⌋ (k - 1)`, where `N(k)` counts the pairs `(a, j)`, `a` odd, `k < a < 2k`,
`0 < j < k`, with `⌊a j / k⌋` odd.
-/

open Finset

namespace OMA.R_theta_sum_odd_part_positive_for_every_modulus_R3

open OMA.S_theta_sum_odd_part_positive_for_every_modulus

/-- Finite range: `M(k) ≤ 2 A(k)` for `2 ≤ k < 4096`, where `M(k)` is the sum of `⌊k / a⌋` over the
odd `a < k` and `A(k)` is the sum of `S(h, k)` over the `h < k` with `h + k` odd. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → k < 4096 →
    ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ) ≤
      2 * ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)),
        ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k)

/-- Tail: `M(k) ≤ 2 A(k)` for every `k ≥ 4096`: the odd part of the theta sum is at least half of
its first-order sum. -/
def H2 : Prop := ∀ k : ℕ, 4096 ≤ k →
    ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ) ≤
      2 * ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)),
        ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k)

lemma A_def (k : ℕ) : A k = ∑ h ∈ (Ico 1 k).filter (fun h => Odd (h + k)),
    ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k) := rfl

/-- `S(h, k) = -row(h + k)`: the factor `(-1)^j` is absorbed by `⌊(h + k) j / k⌋ = j + ⌊h j / k⌋`. -/
lemma S_eq_neg_row (h k : ℕ) (hk : 0 < k) :
    S h k = -∑ j ∈ Ico 1 k, (-1 : ℤ) ^ ((h + k) * j / k) := by
  unfold S
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have e : (h + k) * j / k = h * j / k + j := by
    rw [add_mul, Nat.add_mul_div_left _ _ hk]
  rw [e, show j + 1 + h * j / k = h * j / k + j + 1 by ring, pow_succ]
  ring

/-- The first-order sum is at least `k`: its term `a = 1`. -/
lemma first_order_ge {k : ℕ} (hk : 2 ≤ k) :
    (k : ℤ) ≤ ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ) := by
  have h1 : 1 ∈ (Ico 1 k).filter Odd := by
    simp only [mem_filter, mem_Ico]
    exact ⟨⟨le_refl 1, by omega⟩, odd_one⟩
  have h := Finset.single_le_sum (f := fun a => ((k / a : ℕ) : ℤ))
    (fun a _ => Int.natCast_nonneg _) h1
  simpa using h

theorem main : H1 → H2 → type_of% @OMA.S_theta_sum_odd_part_positive_for_every_modulus.main := by
  intro h1 h2 k hk
  have hge := first_order_ge hk
  have hle : ∑ a ∈ (Ico 1 k).filter Odd, ((k / a : ℕ) : ℤ) ≤ 2 * A k := by
    rw [A_def]
    rcases Nat.lt_or_ge k 4096 with h | h
    · exact h1 k hk h
    · exact h2 k h
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  linarith

end OMA.R_theta_sum_odd_part_positive_for_every_modulus_R3
