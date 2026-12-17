import Mathlib

/-!
# Multiplicity of a Cartier divisor at a point
Source: https://mathoverflow.net/questions/98190

The asker asks whether three notions of multiplicity of an effective Cartier divisor
`D = (f)` at a point `P` coincide: (1) the Hilbert-Samuel multiplicity of the local ring
`O_{X,P}/(f)`, (2) `ord_P(f) = max {j : f ∈ m^j}`.

Claim formalized (comparison of (1) and (2)):

* Smooth point (here the origin of affine `n`-space over any field `k`, `n ≥ 1`, so the local
  ring is the regular local ring of a smooth point): if `f ∈ m^d \ m^(d+1)` (that is
  `ord(f) = d`), then for every `N ≥ d` the Hilbert-Samuel function of `R/(f)` is
  `dim_k R/((f) + m^N) = C(N+n-1, n) - C(N-d+n-1, n)`, a polynomial in `N` of degree `n-1`
  with leading coefficient `d/(n-1)!`; hence the multiplicity
  `lim (n-1)! * dim_k R/((f)+m^N) / N^(n-1)` equals `d`. So (1) = (2) at smooth points.

* Singular point: for the cusp `O = k[x,y]/(y^2 - x^3)` at the origin and `f = x`, one has
  `ord(f) = 1` (`f ∈ m` but `f ∉ m^2 + (g)`), while `O/(f)` is zero dimensional of length
  `dim_k R/((g, f) + m^N) = 2` for all `N ≥ 2`, so its Hilbert-Samuel multiplicity is `2 ≠ 1`.
  Hence (1) and (2) do not agree in general.
-/

namespace OMA.S_mo_98190

open Filter Topology

theorem main :
    (∀ (k : Type) [Field k] (n : ℕ), 1 ≤ n → ∀ (f : MvPolynomial (Fin n) k) (d : ℕ),
      f ∈ (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))) ^ d →
      f ∉ (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))) ^ (d + 1) →
      (∀ N : ℕ, d ≤ N →
        Module.finrank k (MvPolynomial (Fin n) k ⧸
          (Ideal.span {f} ⊔
            (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))) ^ N)) =
          (N + n - 1).choose n - (N - d + n - 1).choose n) ∧
      Tendsto (fun N : ℕ => ((n - 1).factorial : ℝ) *
          (Module.finrank k (MvPolynomial (Fin n) k ⧸
            (Ideal.span {f} ⊔
              (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))) ^ N)) : ℝ)
          / (N : ℝ) ^ (n - 1)) atTop (𝓝 (d : ℝ))) ∧
    (∀ (k : Type) [Field k],
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∈
        Ideal.span {(MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) k)} ⊔
          (Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k))) ^ 1 ∧
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∉
        Ideal.span {(MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) k)} ⊔
          (Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k))) ^ 2 ∧
      ∀ N : ℕ, 2 ≤ N →
        Module.finrank k (MvPolynomial (Fin 2) k ⧸
          (Ideal.span {(MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) k),
              (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)} ⊔
            (Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) k))) ^ N)) = 2) := by
  sorry

end OMA.S_mo_98190
