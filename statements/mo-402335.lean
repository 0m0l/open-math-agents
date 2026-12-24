import Mathlib

/-!
# Upper Bounds on `L(1, sym^2 f)`: Polylogarithmic vs Xiannan Li vs Convexity

Source: https://mathoverflow.net/q/402335 (question body asking whether
`L(1, sym^2 f) << (log q)^A` for a Maass cusp form `f` of square-free level `q`,
and comment `[1]` noting this is unknown without the Ramanujan conjecture and
that unconditionally Xiannan Li gives `L(1, sym^2 f) << exp(C (log q)^(1/2) (log log q)^(1/4))`).

This statement formalizes three exact analytic-NT pillars directly tied to the
thread:

1. Strict asymptotic hierarchy of the three bounds (for all `A, C, eps > 0`):
   - `(log q)^A = o(exp(C * (log q)^(1/2) * (log log q)^(1/4)))` as `q → ∞`,
   - `exp(C * (log q)^(1/2) * (log log q)^(1/4)) = o(q^eps)` as `q → ∞`.
   In particular, the question's hoped-for `(log q)^A` bound is strictly stronger
   than Xiannan Li's unconditional bound, which is in turn subconvex (`o(q^eps)`).
2. Local `sym^2` Euler factor under Ramanujan vs partial Ramanujan (Kim-Sarnak):
   For `alpha * beta = 1`, define `sym2Coeff alpha beta = alpha^2 + 1 + beta^2`
   and `sym2Euler alpha beta X = (1 - alpha^2 * X) * (1 - X) * (1 - beta^2 * X)`.
   - Under Ramanujan (`‖alpha‖ = 1, ‖beta‖ = 1`): `‖sym2Coeff‖ ≤ 3` and
     `sym2Euler alpha beta X ≠ 0` for `‖X‖ < 1`.
   - Under partial Ramanujan (`‖alpha‖ ≤ p^theta, ‖beta‖ ≤ p^theta`, `p >= 2`,
     `theta >= 0`): `‖sym2Coeff‖ ≤ 2 * p^(2*theta) + 1`, and `sym2Euler` is
     nonvanishing for `Re(s) > 2*theta` (sharp: vanishes at `s = 2*theta` when
     `alpha = p^theta`).
3. Uniform Ramanujan Euler-product envelope (source of `(log x)^3` / `(log x)^6`):
   For any finite set `S` of integers `p >= 2` and real phases `phi : ℕ → ℝ`,
   defining `sym2InvLocal p t = ((1 - 2 * cos t / p + 1 / p^2) * (1 - 1 / p))⁻¹`,
   we have:
   - `∏_{p ∈ S} ((1 + 1/p)^2 * (1 - 1/p))⁻¹ ≤ ∏_{p ∈ S} sym2InvLocal p (phi p) ≤ ∏_{p ∈ S} (1 - 1/p)^(-3)`,
   - and `∏_{p ∈ S} (1 - 1/p)^(-3) ≤ exp(6 * ∑_{p ∈ S} 1/p)`.

What is not formalized: Xiannan Li's theorem `L(1, sym^2 f) << exp(C (log q)^(1/2) (log log q)^(1/4))`
for Maass cusp forms of square-free level `q` (or the Ramanujan conjecture itself).

Credit: @yhay81
-/

namespace OMA.S_mo_402335

/-- Xiannan Li's unconditional upper-bound envelope. -/
noncomputable def xiannanLiBound (C q : ℝ) : ℝ :=
  Real.exp (C * (Real.log q) ^ ((1 : ℝ) / 2) * (Real.log (Real.log q)) ^ ((1 : ℝ) / 4))

/-- Local `sym^2` Frobenius trace `alpha^2 + 1 + beta^2`. -/
def sym2Coeff (α β : ℂ) : ℂ := α ^ 2 + 1 + β ^ 2

/-- Local `sym^2` Euler factor `(1 - alpha^2 X)(1 - X)(1 - beta^2 X)`. -/
def sym2Euler (α β X : ℂ) : ℂ := (1 - α ^ 2 * X) * (1 - X) * (1 - β ^ 2 * X)

/-- Inverse real local `sym^2` Euler factor at `s = 1` for `alpha = e^(i t / 2)`. -/
noncomputable def sym2InvLocal (p : ℕ) (t : ℝ) : ℝ :=
  ((1 - 2 * Real.cos t / (p : ℝ) + 1 / (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ)))⁻¹

theorem main :
    (∀ (A C ε : ℝ), 0 < A → 0 < C → 0 < ε →
      Filter.Tendsto (fun q : ℝ ↦ (Real.log q) ^ A / xiannanLiBound C q) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun q : ℝ ↦ xiannanLiBound C q / q ^ ε) Filter.atTop (nhds 0)) ∧
    (∀ (α β X : ℂ), ‖α‖ = 1 → ‖β‖ = 1 →
      ‖sym2Coeff α β‖ ≤ 3 ∧
      (‖X‖ < 1 → sym2Euler α β X ≠ 0)) ∧
    (∀ (p : ℝ) (θ : ℝ) (α β : ℂ) (s : ℂ), 2 ≤ p → 0 ≤ θ →
      ‖α‖ ≤ p ^ θ → ‖β‖ ≤ p ^ θ →
      ‖sym2Coeff α β‖ ≤ 2 * p ^ (2 * θ) + 1 ∧
      (2 * θ < s.re → sym2Euler α β ((p : ℂ) ^ (-s)) ≠ 0) ∧
      sym2Euler ((p ^ θ : ℝ) : ℂ) ((p ^ (-θ) : ℝ) : ℂ) ((p : ℂ) ^ (-((2 * θ : ℝ) : ℂ))) = 0) ∧
    (∀ (S : Finset ℕ) (φ : ℕ → ℝ), (∀ p ∈ S, 2 ≤ p) →
      ∏ p ∈ S, ((1 + 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ)))⁻¹ ≤
        ∏ p ∈ S, sym2InvLocal p (φ p) ∧
      ∏ p ∈ S, sym2InvLocal p (φ p) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ^ 3 ∧
      ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ^ 3 ≤ Real.exp (6 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ))) := by
  sorry

end OMA.S_mo_402335
