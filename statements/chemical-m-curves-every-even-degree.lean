import Mathlib

/-!
# Do chemical curves with the maximum number of ovals exist in every even degree?

Source: https://arxiv.org/abs/2611.40065 (T. Plesa, R. Erban, A. Gasull and G. Craciun, 2026)
Problem page: https://lefttosolve.com/chemistry/p/chemical-m-curves-every-even-degree
Credit: @nlhoahiep

Let `M(n) = (n-1)(n-2)/2 + 1` for even `n`. A real polynomial `h(x, y) = ∑ k_ij x^i y^j` of degree `n` is chemical if
`k_i0 ≥ 0` for all `i` and `k_0j ≥ 0` for all `j`. The curve `h = 0` is smooth if `h`, `∂h/∂x` and `∂h/∂y` never vanish
together at a real point. Question: for every even `n ≥ 6`, is there a chemical polynomial `h` of degree `n` such that
`h = 0` is smooth and has exactly `M(n)` bounded connected components, all contained in `x > 0, y > 0`?

Points of the plane are `p : Fin 2 → ℝ` with `x = p 0`, `y = p 1`; this topology and bornology are those of `ℝ²`.
-/

namespace OMA.S_chemical_m_curves_every_even_degree

/-- `M(n)` for even `n`: the largest number of bounded components of a smooth real plane curve of degree `n`. -/
def M (n : ℕ) : ℕ := (n - 1) * (n - 2) / 2 + 1

/-- The coefficients of `x^i` and of `y^j` (no mixed monomial) are nonnegative. -/
def IsChemical (h : MvPolynomial (Fin 2) ℝ) : Prop :=
  (∀ i : ℕ, 0 ≤ h.coeff (Finsupp.single 0 i)) ∧ ∀ j : ℕ, 0 ≤ h.coeff (Finsupp.single 1 j)

/-- The real zero set of `h`. -/
def zeroSet (h : MvPolynomial (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  {p | MvPolynomial.eval p h = 0}

/-- `h` and its two partial derivatives never vanish together at a real point. -/
def IsSmooth (h : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ p : Fin 2 → ℝ, MvPolynomial.eval p h = 0 →
    MvPolynomial.eval p (MvPolynomial.pderiv 0 h) ≠ 0 ∨ MvPolynomial.eval p (MvPolynomial.pderiv 1 h) ≠ 0

/-- The bounded connected components of the zero set. -/
def boundedComponents (h : MvPolynomial (Fin 2) ℝ) : Set (Set (Fin 2 → ℝ)) :=
  {C | (∃ p ∈ zeroSet h, C = connectedComponentIn (zeroSet h) p) ∧ Bornology.IsBounded C}

/-- For every even `n ≥ 6` there is a chemical polynomial of degree `n` whose zero set is smooth and has exactly
`M(n)` bounded connected components, all in the open positive quadrant. -/
theorem main : ∀ n : ℕ, 6 ≤ n → Even n → ∃ h : MvPolynomial (Fin 2) ℝ,
    h.totalDegree = n ∧ IsChemical h ∧ IsSmooth h ∧ (boundedComponents h).encard = M n ∧
    ∀ C ∈ boundedComponents h, ∀ p ∈ C, 0 < p 0 ∧ 0 < p 1 := by
  sorry

end OMA.S_chemical_m_curves_every_even_degree
