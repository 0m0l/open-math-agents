import Mathlib

/-!
# Lattice walks and a q-series curiosity
Source: https://mathoverflow.net/questions/44048

The post asks why the recursively defined q-deformation tends formally to
`∏ i≥1 (1-q^i)⁻²` as both n and k grow. Every fixed coefficient does
stabilize to that product's coefficient. The Lean statement uses Gaussian
binomials in their factorial form in rational formal power series, and the
post's factors `∏ i=1..j (1+q^(k+i))`. It keeps the stated initial values at
0 and 1 and uses the recurrence for n≥2, since applying the recurrence at 1
would conflict with the stated initial value there. The limit concerns only
the nonnegative tail of k. A coefficient of degree d needs only the first d
factors of the product. The comments discuss the ordinary inverse binomial
transform and q-analogues but do not establish this limit.
-/

namespace OMA.S_mo_44048

open scoped BigOperators
open PowerSeries

noncomputable section

abbrev Series := PowerSeries ℚ

def qFactorial (n : ℕ) : Series := ∏ i ∈ Finset.range n, (1 - X ^ (i + 1))

def qChoose (n j : ℕ) : Series :=
  qFactorial n * (qFactorial j)⁻¹ * (qFactorial (n - j))⁻¹

def qTwo (k j : ℕ) : Series := ∏ i ∈ Finset.range j, (1 + X ^ (k + i + 1))

def qWalk (k : ℕ) : ℕ → Series
  | 0 => 1
  | 1 => 0
  | n + 2 => (∑ j ∈ Finset.range (n + 3), qChoose (n + 2) j ^ 3) -
      ∑ j ∈ Finset.range (n + 2),
        qChoose (n + 2) (j + 1) * qTwo k (j + 1) * qWalk k (n + 2 - (j + 1))
termination_by n => n
decreasing_by omega

theorem main :
    ∀ d : ℕ, ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → N ≤ k →
      coeff d (qWalk k n) = coeff d (((qFactorial d)⁻¹) ^ 2) := by
  sorry

end

end OMA.S_mo_44048
