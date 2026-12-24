import Mathlib

/-!
# Efficient (divergent) summation for sum of zetas at negative arguments?

Source: https://mathoverflow.net/questions/127968
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The question

The asker considers the divergent series `L(m) = -ζ(1m)/1 - ζ(2m)/2 - ζ(3m)/3 - ...` for negative `m` and asks:
*Which (efficient) procedure can I use to get meaningful evaluations for `L(m)` at negative `m`?*
For `m = -1` they Borel-summed it: the Borel transform `-Σ_{k ≥ 0} ζ(-1-k)/(1+k) x^k/k!` has the closed form
`B_1(x) = (1/2 - 1/x - 1/(1 - exp x))/x` and `L(-1) = ∫_0^∞ exp(-t) B_1(t) dt`, guessed to be `1 - log √(2π)`;
but they *cannot generalize that transformation to closed form* for other negative `m` (say `m = -1/2` or `m = -3`).

## The answer formalized here

Borel (moment) summation of order `s = -m`, with an explicit closed form of the Borel transform for every real
`m < 0`. With `θ = π s / 2` and `r_n(t) = (t / (2π(n+1)))^s`:
* `borelTerm m t k = a_k t^(k s - 1) / Γ(k s)` with `a_k = -ζ(k m)/k` the asker's terms (for `m = -1` these are
  exactly the asker's terms `-ζ(-k)/k · x^(k-1)/(k-1)!`);
* closed form `B m t = (s / (π t)) Σ_{n ≥ 0} 1/(n+1) · r_n sin θ / (1 - 2 r_n cos θ + r_n²)`;
* the Borel sum `L m = ∫_0^∞ exp(-t) B m t dt`.

`main` states: (1) the kernel reproduces each term (`∫_0^∞ e^{-t} t^(ks-1)/Γ(ks) dt = 1`), (2) for every `m < 0`
the Borel transform series converges to `B m t` for `0 < t < 2π`, (3) the series defining `B m t` converges for
every `t > 0`, (4) `B m` is real-analytic on `(0, ∞)` (so, by (2), it is the analytic continuation of the Borel
transform along the positive axis), (5) the integral defining `L m` converges for every `m < 0`, (6) for `m = -1`
the closed form is the asker's `B_1`, and (7) `L(-1) = 1 - log √(2π)`.
-/

namespace OMA.S_mo_127968

open Real MeasureTheory Set

/-- The `k`-th term `-ζ(k m)/k` of the asker's series `L(m) = -Σ_{k ≥ 1} ζ(k m)/k`. -/
noncomputable def a (m : ℝ) (k : ℕ) : ℂ :=
  -riemannZeta ((k : ℂ) * (m : ℂ)) / (k : ℂ)

/-- The `k`-th term of the Borel transform of order `s = -m` of the asker's series:
`a_k · t^(k s - 1) / Γ(k s)`. -/
noncomputable def borelTerm (m t : ℝ) (k : ℕ) : ℂ :=
  a m k * ((t ^ ((k : ℝ) * (-m) - 1) / Real.Gamma ((k : ℝ) * (-m)) : ℝ) : ℂ)

/-- `r_n(t) = (t / (2π(n+1)))^s` with `s = -m`. -/
noncomputable def r (m t : ℝ) (n : ℕ) : ℝ :=
  (t / (2 * π * ((n : ℝ) + 1))) ^ (-m)

/-- The `n`-th term of the closed form: `1/(n+1) · r_n sin θ / (1 - 2 r_n cos θ + r_n²)`, `θ = π s / 2`. -/
noncomputable def closedTerm (m t : ℝ) (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) *
    (r m t n * Real.sin (π * (-m) / 2) / (1 - 2 * r m t n * Real.cos (π * (-m) / 2) + r m t n ^ 2))

/-- Closed form of the Borel transform: `B m t = (s / (π t)) Σ_{n ≥ 0} closedTerm m t n`. -/
noncomputable def B (m t : ℝ) : ℝ :=
  (-m) / (π * t) * ∑' n : ℕ, closedTerm m t n

/-- The Borel sum `L(m) = ∫_0^∞ exp(-t) B m t dt`. -/
noncomputable def L (m : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-t) * B m t

theorem main :
    -- (1) the Borel kernel reproduces each term: `∫_0^∞ e^{-t} t^(ks-1)/Γ(ks) dt = 1`
    (∀ m : ℝ, m < 0 → ∀ k : ℕ, 1 ≤ k →
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (t ^ ((k : ℝ) * (-m) - 1) / Real.Gamma ((k : ℝ) * (-m))) = 1) ∧
    -- (2) closed form of the Borel transform, where the transform series converges
    (∀ m : ℝ, m < 0 → ∀ t : ℝ, 0 < t → t < 2 * π →
      HasSum (fun k : ℕ => borelTerm m t (k + 1)) (B m t : ℂ)) ∧
    -- (3) the closed form is a convergent series for every `t > 0`
    (∀ m : ℝ, m < 0 → ∀ t : ℝ, 0 < t → Summable (closedTerm m t)) ∧
    -- (4) the closed form is real-analytic on `(0, ∞)`: with (2), it is the analytic continuation
    --     of the Borel transform along the positive axis
    (∀ m : ℝ, m < 0 → AnalyticOnNhd ℝ (B m) (Ioi 0)) ∧
    -- (5) the Laplace integral defining `L m` converges
    (∀ m : ℝ, m < 0 → IntegrableOn (fun t => Real.exp (-t) * B m t) (Ioi 0)) ∧
    -- (6) for `m = -1` the closed form is the asker's `B_1`
    (∀ t : ℝ, 0 < t → B (-1) t = (1 / 2 - 1 / t - 1 / (1 - Real.exp t)) / t) ∧
    -- (7) the asker's guess `L(-1) = 1 - log √(2π)`
    L (-1) = 1 - Real.log (Real.sqrt (2 * π)) := by
  sorry

end OMA.S_mo_127968
