import FormalConjectures.ErdosProblems.«685»
import Mathlib

/-!
# Erdős Problem 685, part (i) — `R2`: large-`k` packaging and low-`k` residual

Reduction of `Erdos685.erdos_685.parts.i`:

  `∀ ε > 0, ∀ δ > 0, ∀ᶠ n in atTop, ∀ k, n^ε < k → k ≤ n^(1-ε) →
      |ω (n.choose k) - k * primeRecipSum k n| ≤ δ * (k * primeRecipSum k n)`

to two hypotheses, both **strict restrictions** of the target (each adds an extra range
restriction on `k`, so each is a strict special case: the target quantifies over a strictly
larger set of pairs `(n, k)`):

* `H1` — the **large-`k` binomial-coefficient consequence of Younis's smooth-number
  theorem** `k > n^(17/30+η)` (plus the target's own `n^ε < k` and `k ≤ n^(1-ε)`).
  It follows from K. Younis, *Asymptotics for smooth numbers in short intervals*,
  arXiv:2409.05761, Thm 1.1, **via Kummer's formula and smooth-number asymptotics**;
  it is not Theorem 1.1 verbatim.  The `∀ η > 0` form is forced by the constant
  degeneration as `θ ↓ 17/30`.  It is **known literature, not proved here**;
  formalizing it is a separate project (it needs smooth-number asymptotics and
  Guth–Maynard zero density, none of which is in Mathlib).

Attribution: the Younis-based large-`k` range was already described in the
[Erdős 685 forum observation of 2 April 2026](https://www.erdosproblems.com/forum/thread/685#post-5206).
This file only packages that range split; it does not claim the observation or H1 as new.

* `H2` — the **low-`k` residual** `n^ε < k ≤ n^(3/5)` (with the target's upper bound
  `k ≤ n^(1-ε)` retained).  This is exactly the range not covered by `H1`, and it is the
  genuine open low-range content; it is **not** a claim of solving Erdős 685.

`main : H1 → H2 → target` is unconditional: it instantiates `H1` at `η = 1/30` (so that
`17/30 + 1/30 = 3/5`), filters both eventual statements, and splits on `k ≤ n^(3/5)`:
the low case is `H2` verbatim, the high case is `H1` after rewriting the exponent.

Nothing in this file uses an unproved placeholder or an unchecked decision procedure.
-/

open Filter Real
open scoped ArithmeticFunction.omega

namespace OMA.R_Erdos685_erdos_685_parts_i_R2

/-- **H1 (Younis large-`k` NL4, statement only).** For every `η > 0`, the target
asymptotic for `ω (n.choose k)` holds uniformly once `k > n^(17/30+η)`.
This is the binomial-coefficient consequence of Younis, arXiv:2409.05761, Thm 1.1,
obtained via Kummer's formula and smooth-number asymptotics; it is not Theorem 1.1
verbatim and is not proved here. -/
def H1 : Prop :=
  ∀ η > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (n : ℝ) ^ (17 / 30 + η) < (k : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n)

/-- **H2 (strictly lower-range residual).** The same asymptotic restricted to
`n^ε < k ≤ n^(3/5)` (and `k ≤ n^(1-ε)`).  This is the range left open by `H1`; it is the
residual obligation, not a claim of solving Erdős 685. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    (n : ℝ) ^ ε < (k : ℝ) → (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      (k : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        |(ω (n.choose k) : ℝ) - (k : ℝ) * Erdos685.primeRecipSum k n| ≤
          δ * ((k : ℝ) * Erdos685.primeRecipSum k n)

/-- Packaging: `H1` (large `k`, at `η = 1/30`) together with `H2` (the low range) yields the
full target. -/
theorem main : H1 → H2 → type_of% @Erdos685.erdos_685.parts.i := by
  intro h1 h2 ε hε δ hδ
  have hη : (0 : ℝ) < 1 / 30 := by norm_num
  filter_upwards [h2 ε hε δ hδ, h1 (1 / 30) hη ε hε δ hδ] with n hlow hhigh
  intro k hk hk2
  by_cases hk3 : (k : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ)
  · exact hlow k hk hk3 hk2
  · have hk3' : (n : ℝ) ^ (3 / 5 : ℝ) < (k : ℝ) := not_le.mp hk3
    have hexp : (17 : ℝ) / 30 + 1 / 30 = 3 / 5 := by norm_num
    exact hhigh k hk (by simpa only [hexp] using hk3') hk2

end OMA.R_Erdos685_erdos_685_parts_i_R2
