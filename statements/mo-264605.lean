import Mathlib

/-!
# An average of nonprincipal Dirichlet character sums

Source: https://mathoverflow.net/questions/264605

The post asks for a direct proof of its $O(\log x)$ average estimate.
After character orthogonality, for each modulus the coefficient of the
divisor count is Euler's totient times the indicator of the unit residue
$1$, minus the indicator of coprimality.
-/

namespace OMA.S_mo_264605

open scoped BigOperators
open Filter

def characterTotal (q n : ℕ) : ℝ :=
  (if n % q = 1 % q then (q.totient : ℝ) else 0) -
    (if n.Coprime q then 1 else 0)

noncomputable def average (x : ℝ) : ℝ :=
  (∑ q ∈ Finset.Icc 1 ⌊x⌋₊, (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    characterTotal q n * (n.divisors.card : ℝ)) / (q.totient : ℝ)) / x

theorem main :
    Asymptotics.IsBigO atTop average Real.log := by
  sorry

end OMA.S_mo_264605
