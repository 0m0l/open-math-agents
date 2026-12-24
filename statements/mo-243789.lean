import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-free regions from signs of Stieltjes constants

Source: Olivier Oloa, https://mathoverflow.net/questions/243789
Credit: @siddsg7

The question asks for a result connecting signs to some zero-free region,
for both Riemann and Hurwitz zeta. Here is a family indexed by a radius R
and the number m of initial signs used. It requires no coefficient magnitudes.

Write F(s) = 1 − (s−1) Z(s), with F(1) = 0. The Laurent normalization in the
question gives F(s) = Σ γₙ (1−s)^(n+1) / n!. Equivalently γₙ is the signed
derivative below. We prove reality of all these coefficients and recover
the Laurent expansion. The test in charge depends only on the sign of γₙ
and the sign of the real part of (1−s)^(n+1).

Put q = |1−s|/R and B = max |F| on the circle of radius R around 1. For
each initial sign pointing away from 1 in the real projection, we can
delete the corresponding power of q from B q/(1−q). In particular if
all m signs are favorable the region is B q^(m+1) < 1−q. A single favorable
sign already improves the ordinary geometric-series test strictly for B > 0.

The shifted function uses the standard finite translation of Hurwitz zeta.
Every positive real parameter is a + l with 0 < a ≤ 1 and l natural.
-/
namespace OMA.S_mo_243789

open Complex HurwitzZeta Finset Metric
noncomputable section

def shifted (a : ℝ) (l : ℕ) (s : ℂ) : ℂ :=
  hurwitzZeta a s - ∑ j ∈ range l, (j + a : ℂ) ^ (-s)

def regular (Z : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (fun s => 1 - (s-1) * Z s) 1 0

def stieltjes (Z : ℂ → ℂ) (n : ℕ) : ℂ :=
  (-1)^(n+1) * iteratedDeriv (n+1) (regular Z) 1 / ↑(n+1 : ℕ)

def circleMax (Z : ℂ → ℂ) (R : ℝ) : ℝ :=
  sSup ((fun z => ‖regular Z z‖) '' sphere 1 R)

def charge (Z : ℂ → ℂ) (s : ℂ) (q : ℝ) (n : ℕ) : ℝ :=
  if (stieltjes Z n).re * ((1-s)^(n+1)).re ≤ 0 then 0 else q^(n+1)

def Region (Z : ℂ → ℂ) : Prop :=
  (∀ n, (stieltjes Z n).im = 0) ∧
  (∀ s : ℂ, s ≠ 1 → HasSum (fun n : ℕ => stieltjes Z n * (1-s)^n / n.factorial)
    (Z s - 1 / (s-1))) ∧
  ∀ (R : ℝ) (m : ℕ) (s : ℂ), 0 < R → s ≠ 1 → ‖s-1‖ < R →
    let q := ‖s-1‖ / R
    circleMax Z R * ((∑ n ∈ range m, charge Z s q n) + q^(m+1) / (1-q)) < 1 →
    Z s ≠ 0

def Claim : Prop :=
  Region riemannZeta ∧
  (∀ a : UnitAddCircle, Region (hurwitzZeta a)) ∧
  (∀ (a : ℝ) (l : ℕ), 0 < a → a ≤ 1 → Region (shifted a l))

theorem main : Claim := by
  sorry

end
end OMA.S_mo_243789
