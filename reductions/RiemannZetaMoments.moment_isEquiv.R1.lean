import FormalConjectures.Paper.RiemannZetaMoments

-- Reduction RiemannZetaMoments.moment_isEquiv.R1 of Moments of the Riemann zeta function on the critical line — moment isEquiv
-- Credit: @green-notes
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Solved Low-Moment vs. Open Higher-Moment Decomposition (`RiemannZetaMoments.moment_isEquiv`)

Splits the moment asymptotic `moment k ~[atTop] fun T ↦ c_k * (log T) ^ (k^2)` at the exact
boundary between proved theorems and open conjectures:
- `H1` (elementary provable): the `k = 0` moment asymptotic (`moment 0 T = 1` for `T > 0`).
- `H2` (known theorems: Hardy–Littlewood 1918 for `k = 1`, Ingham 1926 for `k = 2`): the
  second and fourth moment asymptotics.
- `H3` (open cases `k ≥ 3`): the higher moment asymptotics starting at the sixth moment.
-/

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R1

def H1 : Prop :=
  ∃ c > (0 : ℝ), Asymptotics.IsEquivalent Filter.atTop
    (RiemannZetaMoments.moment 0) (fun T ↦ c * Real.log T ^ (0 ^ 2))

def H2 : Prop :=
  (∃ c > (0 : ℝ), Asymptotics.IsEquivalent Filter.atTop
    (RiemannZetaMoments.moment 1) (fun T ↦ c * Real.log T ^ (1 ^ 2))) ∧
  (∃ c > (0 : ℝ), Asymptotics.IsEquivalent Filter.atTop
    (RiemannZetaMoments.moment 2) (fun T ↦ c * Real.log T ^ (2 ^ 2)))

def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ), Asymptotics.IsEquivalent Filter.atTop
    (RiemannZetaMoments.moment k) (fun T ↦ c * Real.log T ^ (k ^ 2))

theorem main : H1 → H2 → H3 → type_of% @RiemannZetaMoments.moment_isEquiv := by
  intro h0 h12 h3 k
  rcases k with _ | _ | _ | k
  · exact h0
  · exact h12.1
  · exact h12.2
  · exact h3 (k + 3) (by omega)

end OMA.R_RiemannZetaMoments_moment_isEquiv_R1
