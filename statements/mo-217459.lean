import Mathlib

/-!
# Chern numbers of complete intersection surfaces: `c₁² > 2c₂` only for linear planes

Source: https://mathoverflow.net/questions/217459 (no answers), comments on the question. dhy:
"all smooth complete intersection surfaces of nonnegative Kodaira dimension satisfy
`c₁² ≤ 2c₂`"; Jason Starr: "for complete intersections, `ch_r` equals `(n+1-∑_i d_i^r)/r!`. So
the only complete intersections surfaces with `ch₂` positive are linear 2-planes" (and
`2 ch₂ = c₁² - 2c₂`).

Conventions. A smooth complete intersection surface `S ⊂ ℙⁿ` (`n ≥ 2`) of multidegree
`d = (d₁, …, d_{n-2})`, all `dᵢ ≥ 1`, has total Chern class `c(T_S) = (1+h)^{n+1} / ∏(1+dᵢh)`
with `h` the hyperplane class and `deg h² = D = ∏ dᵢ`. Its Chern numbers are therefore
`c₁² = (n+1-s)² D` and `c₂ = (C(n+1,2) - (n+1)s + h₂) D`, with `s = ∑ dᵢ` and
`h₂ = ∑_{i ≤ j} dᵢ dⱼ` (`c1sq`, `c2` below, in `ℤ`). This adjunction computation is taken as the
definition here, not proved.

Stated here: (1) `c₁² - 2c₂ = (n + 1 - ∑ dᵢ²) D` (Starr's `2 ch₂` times the degree);
(2) `c₁² > 2c₂` iff every `dᵢ = 1`, i.e. `S` is a linear 2-plane.

Credit: @yhay81

Not stated: the Chern class formula itself, the Kodaira-dimension remark, and the question's main
problem (smooth surfaces with `c₁² > 2c₂` in very general hypersurfaces).
-/

namespace OMA.S_mo_217459

/-- `c₁²` of a complete intersection surface of multidegree `d` in `ℙⁿ`. -/
def c1sq (n : ℕ) (d : Fin (n - 2) → ℕ) : ℤ :=
  ((n : ℤ) + 1 - ∑ i, (d i : ℤ)) ^ 2 * ∏ i, (d i : ℤ)

/-- `c₂` of a complete intersection surface of multidegree `d` in `ℙⁿ`. -/
def c2 (n : ℕ) (d : Fin (n - 2) → ℕ) : ℤ :=
  (((n + 1).choose 2 : ℤ) - ((n : ℤ) + 1) * ∑ i, (d i : ℤ) +
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), (d i : ℤ) * d j) * ∏ i, (d i : ℤ)

theorem main : ∀ (n : ℕ) (d : Fin (n - 2) → ℕ), 2 ≤ n → (∀ i, 1 ≤ d i) →
    c1sq n d - 2 * c2 n d = ((n : ℤ) + 1 - ∑ i, (d i : ℤ) ^ 2) * ∏ i, (d i : ℤ) ∧
    (2 * c2 n d < c1sq n d ↔ ∀ i, d i = 1) := by
  sorry

end OMA.S_mo_217459
