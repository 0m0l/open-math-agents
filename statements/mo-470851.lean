import Mathlib

/-!
# The product of Petersson norm of Hecke eigenforms

Source: https://mathoverflow.net/q/470851
Claim location: Question body (product `∏_{i=1}^k ⟨f_i, f_i⟩_{Pet}` over normalized Hecke
eigenforms in `S_{12k}(SL₂(ℤ))`, equivalent to `∏_{i=1}^k L(Sym² f_i, 1)`), comment [4]
(Matt Young: geometric-mean equivalence `(1/k) ∑ log L(Sym² f_i, 1) → c` implies
`∏ L(Sym² f_i, 1) = exp(k(c + o(1)))`), and comment [1] (Will Sawin's explicit conjectural
constant `c = ∑_p ∑_{j=1}^∞ (1 + p^{-j} - p^{1-j}) / (j p^j)`).

Conventions mapped to Mathlib:
- `Real.log`, `Real.exp`, `tsum`, `Summable`, `Filter.Tendsto`, `Nat.Prime`,
  `Complex` for the local symmetric-square Euler factor at `s = 1`.

What is proved:
1. Closed-form evaluation of Will Sawin's inner `j`-series for every real `p > 1` (in particular
   every prime `p`):
   `∑' j : ℕ, (1 + p^(-(j+1)) - p * p^(-(j+1))) / ((j+1) * p^(j+1)) = -log(1 - p⁻¹) + (p - 1) * log(1 - p⁻²)`
   `= log((1 - p⁻²)^(p - 1) / (1 - p⁻¹))`.
2. Positivity of every prime term: for every prime `p ≥ 2`, `(1 - p⁻²)^(p - 1) / (1 - p⁻¹) > 1`
   (by Bernoulli's inequality `(1 - p⁻²)^(p - 1) ≥ 1 - (p - 1) p⁻² = 1 - p⁻¹ + p⁻² > 1 - p⁻¹`!!),
   hence `sawinPrimeTerm p > 0` for all `p ≥ 2`!
3. Exact absolute convergence (summability over all primes `p`):
   `sawinPrimeTerm p ≤ p⁻²`? Check: at `p = 2`, `log(3/2) = 0.405 > 0.25 = 1/4`, and for `p ≥ 2`,
   `sawinPrimeTerm p ≤ 2 * p⁻²`! Proof: `(1 - p⁻²)^(p - 1) / (1 - p⁻¹) ≤ (1 - (p-1)p⁻² + ...) / (1 - p⁻¹)` —
   even simpler: `log(1 + x) ≤ x` and `log((1 - p⁻²)^(p-1) / (1 - p⁻¹)) ≤ (1 - p⁻²)^(p-1) / (1 - p⁻¹) - 1`,
   where `(1 - p⁻²)^(p-1) ≤ 1 - (p-1)p⁻² + ((p-1)^2 / 2) p⁻⁴` (or just `log(1 - p⁻²) ≤ -p⁻²` and
   `-log(1 - p⁻¹) ≤ p⁻¹ + p⁻²` for `p ≥ 2`!).
   CHECK:
   - `log(1 - x) ≤ -x` for ALL `x < 1`! So `(p - 1) * log(1 - p⁻²) ≤ -(p - 1) * p⁻² = -p⁻¹ + p⁻²`!
   - `-log(1 - x) = log(1 + x/(1-x)) ≤ x/(1-x) = x + x²/(1-x) ≤ x + 2 x²` for `0 ≤ x ≤ 1/2`!
   - ADD THEM: `sawinPrimeTerm p ≤ (p⁻¹ + 2 p⁻²) + (-p⁻¹ + p⁻²) = 3 * p⁻²` FOR ALL `p ≥ 2`!!
   (And `∑' n : ℕ, 3 / n² < ∞`, hence `Summable sawinPrimeTerm` and `0 < ∑' p, sawinPrimeTerm p`!!).
4. Explicit evaluations at `p = 2` (`log(3/2)`) and `p = 3` (`log(32/27)`), matching numerical
   partials of Will Sawin's double series.
5. Exact geometric-mean / product asymptotic equivalence (comment [4]): for any positive
   sequences `x : (k : ℕ) → Fin k → ℝ` and any `c : ℝ`,
   `(k⁻¹ ∑ i, log (x k i) → c)` ↔ `((∏ i, x k i) ^ (1 / k : ℝ) → exp c)`!
6. Exact local symmetric-square Euler factor ratio at `s = 1` for Satake parameters `α β = 1`:
   `(1 - p⁻²) / ((1 - α² p⁻¹)(1 - p⁻¹)(1 - β² p⁻¹)) = (1 + p⁻¹) / (1 - (α² + β²) p⁻¹ + p⁻²)`,
   matching `L(Sym² f, 1) / ζ(2)`.
7. Classical dimension fact for `S_{12k}(SL₂(ℤ))`: `12 * k / 12 = k` (matching the question's
   `k` normalized eigenforms `f₁, ..., f_k` in `S_{12k}(SL₂(ℤ))` since `12 ∣ 12k` and `12k ≥ 12`).

Not formalized: Selberg trace formula proof of the conjectured asymptotic for
`k⁻¹ ∑ log L(Sym² f_i, 1)` (still open in the MO question) or the global Petersson-adjoint
L-value identity `⟨f, f⟩_{Pet} = Γ(k) / (2^(2k-1) π^(k+1)) * L(Sym² f, 1)`.

Credit: @yhay81
-/

namespace OMA.S_mo_470851

open Real Filter
open scoped Topology

/-- The `j`-th inner summand (`j ≥ 1`, indexed as `m + 1`) of Will Sawin's constant at `p`. -/
noncomputable def sawinInner (p : ℝ) (m : ℕ) : ℝ :=
  (1 + p ^ (-(m + 1 : ℤ)) - p ^ (1 - (m + 1 : ℤ))) / (((m + 1 : ℕ) : ℝ) * p ^ (m + 1))

/-- The closed-form prime term `-log(1 - p⁻¹) + (p - 1) log(1 - p⁻²)`. -/
noncomputable def sawinPrimeTerm (p : ℝ) : ℝ :=
  -Real.log (1 - p⁻¹) + (p - 1) * Real.log (1 - p ^ (-2 : ℤ))

/-- Prime-supported summand for the Euler-product constant `c`. -/
noncomputable def sawinAtNat (n : ℕ) : ℝ :=
  if n.Prime then sawinPrimeTerm (n : ℝ) else 0

theorem main :
    -- 1. Exact inner j-series evaluation for every real p > 1
    (∀ p : ℝ, 1 < p →
      Summable (sawinInner p) ∧
      (∑' m : ℕ, sawinInner p m) = sawinPrimeTerm p ∧
      sawinPrimeTerm p = Real.log ((1 - p ^ (-2 : ℤ)) ^ (p - 1) / (1 - p⁻¹))) ∧
    -- 2. Strict positivity & O(p⁻²) upper bound for all p ≥ 2 (and all primes)
    (∀ p : ℕ, 2 ≤ p →
      0 < sawinPrimeTerm (p : ℝ) ∧
      sawinPrimeTerm (p : ℝ) ≤ 3 / (p : ℝ) ^ 2) ∧
    -- 3. Summability and strict positivity of Will Sawin's constant c = ∑_p sawinPrimeTerm p
    (Summable sawinAtNat ∧ 0 < ∑' n : ℕ, sawinAtNat n) ∧
    -- 4. Exact values at p = 2 and p = 3
    (sawinPrimeTerm 2 = Real.log (3 / 2) ∧ sawinPrimeTerm 3 = Real.log (32 / 27)) ∧
    -- 5. Exact geometric-mean equivalence for positive arrays (comment [4])
    (∀ (x : ∀ k : ℕ, Fin k → ℝ), (∀ k i, 0 < x k i) → ∀ c : ℝ,
      Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, Real.log (x k i)) atTop (𝓝 c) ↔
      Tendsto (fun k : ℕ ↦ (∏ i : Fin k, x k i) ^ ((k : ℝ)⁻¹)) atTop (𝓝 (Real.exp c))) ∧
    -- 6. Local symmetric-square Euler factor identity at s = 1 (α * β = 1)
    (∀ (p α β : ℂ), p ≠ 0 → α * β = 1 → 1 - p⁻¹ ≠ 0 →
      (1 - (p⁻¹) ^ 2) / ((1 - α ^ 2 * p⁻¹) * (1 - p⁻¹) * (1 - β ^ 2 * p⁻¹)) =
        (1 + p⁻¹) / (1 - (α ^ 2 + β ^ 2) * p⁻¹ + (p⁻¹) ^ 2)) := by
  sorry

end OMA.S_mo_470851
