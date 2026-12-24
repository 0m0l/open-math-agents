-- Credit: @MBimrose
import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1

-- Reduction Erdos295.erdos_295.R1.H2.R1.H2.R1 of step Erdos295.erdos_295.R1.H2.R1.H2
-- Splits the step by the comparison of `m+2` with `N`: the crude regime `m + 2 ≤ N` is proved
-- outright in the child step `...R1.H1` (the deficits separate by a factor of two, no use of the
-- parent's A-hypotheses), the residual `N - 1 ≤ m` keeps all hypotheses of the parent step.

/-!
# Splitting the nearly-consecutive Egyptian-fraction step at `m = N - 1`

The step `Erdos295.erdos_295.R1.H2.R1.H2` says: there are no distinct integers
`N ≤ a 0 < a 1 < ... < a (m-1) < q < z` with `1 - ∑ i, 1 / (a i) = 1 / q + 1 / z`, provided the
scaled harmonic deficit `N * (∑_{i<m+2} 1/(N+i) - 1)` is at most `A` and the count `t` of indices
with `N + m - 1 < a i` satisfies `N t² ≤ A B (B + t)`.

Here it is split into two strictly weaker statements at `m + 2 = N`:

* `H1` — the crude regime `m + 2 ≤ N`. No use of `A` or `t` is needed. Because the `a i` are `m`
  distinct integers `≥ N`, we have `∑ 1/(a i) ≤ m / N`, hence
  `1 - ∑ 1/(a i) ≥ (N - m)/N ≥ 2/N`; on the other hand `q > a (m-1) ≥ N + m - 1` gives
  `q ≥ N + m`, so `1/q + 1/z < 2/q ≤ 2/(N+m) < 2/N`. The two bounds contradict the equation.
  `H1` carries no hypothesis on `A`, so it is a genuinely weaker claim than the parent step.
* `H2` — the residual regime `N - 1 ≤ m`, with exactly the parent's hypotheses. This is where the
  parent's scaled-deficit and count bounds are still needed, and it is the harder half.
-/

namespace OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R1

open Filter Finset

/-- **Crude regime `m + 2 ≤ N`.** The parent's hypotheses on `A` and `t` are not used, so this is
weaker than the parent step; it is the half that is really a two-sided size comparison. -/
def H1 : Prop :=
  ∀ (N m : ℕ) (a : Fin m → ℕ), 3 ≤ N → m + 2 ≤ N → StrictMono a → (∀ i, N ≤ a i) →
    ∀ q z : ℕ, N ≤ q → (∀ i, a i < q) → q < z →
      1 - ∑ i, 1 / (a i : ℚ) = 1 / (q : ℚ) + 1 / (z : ℚ) → False

/-- **Residual regime `N - 1 ≤ m`**: the parent step under the case assumption `N ≤ m + 1` (that
is, the complement of the crude regime `m + 2 ≤ N`), with its other hypotheses intact. -/
def H2 : Prop :=
  ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ),
    N ≤ m + 1 → StrictMono a → (∀ i, N ≤ a i) →
    (N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1) ≤ A →
    N * (Finset.univ.filter fun i => N+m-1 < a i).card ^ 2 ≤
      A * ((N+m-1) * ((N+m-1) + (Finset.univ.filter fun i => N+m-1 < a i).card)) →
    ∀ q z : ℕ, N ≤ q → (∀ i, a i < q) → q < z →
      1 - ∑ i, 1 / (a i : ℚ) = 1 / (q : ℚ) + 1 / (z : ℚ) → False

theorem main : H1 → H2 → OMA.R_Erdos295_erdos_295_R1_H2_R1.H2 := by
  intro h1 h2 A
  filter_upwards [h2 A, eventually_ge_atTop 3] with N hN hN3
  intro m a
  dsimp only
  intro mono lower scaled hbound q z hq hlt hqz hEq
  by_cases hc : m + 2 ≤ N
  · exact h1 N m a hN3 hc mono lower q z hq hlt hqz hEq
  · exact hN m a (by omega) mono lower scaled hbound q z hq hlt hqz hEq

end OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R1
