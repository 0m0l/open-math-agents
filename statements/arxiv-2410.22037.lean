import Mathlib

/-!
# The four curves `F_i = 0` of the Galois cover of the Hermitian curve are isomorphic

Source: https://arxiv.org/abs/2410.22037, Lemma `lem16102024` (the lemma before the proof of the
main theorem; authors of "On a Galois cover of the Hermitian curve of genus `(q-1)²/8`").

For `q ≡ 1 (mod 4)`, write `q = 4m + 1`, so `(q-1)/2 = 2m`, `q - (q-1)/4 = 3m + 1` and
`(q²-1)/4 = 4m² + 2m`. With `λ` a primitive fourth root of unity in `𝔽_{q²}`, the paper sets
`F₁ = Y^q + Y X^{2m} - X^{3m+1}`, `F₂ = Y^q - Y X^{2m} + X^{3m+1}`,
`F₃ = Y^q + λ Y X^{2m} - λ X^{3m+1}`, `F₄ = Y^q - λ Y X^{2m} + λ X^{3m+1}` and shows that the curves
`F_i = 0` are pairwise isomorphic over `𝔽_{q²}`, by the maps `μ : (X, Y) ↦ (uX, vY)` with
`u = w²`, `v = u^{(q+3)/4}`, and `δ : (X, Y) ↦ (wX, v'Y)` with `v' = w^{(q+3)/4}`, for a primitive
element `w` of `𝔽_{q²}`.

Stated here, the identities behind these maps, in any field `K`, for `w` with
`w^{(q²-1)/2} = w^{8m²+4m} = -1` (true for a primitive element of `𝔽_{q²}`) and `λ` with
`λ² = -1`: (1) `F₁(uX, vY) = v^q F₂(X, Y)` and `F₃(uX, vY) = v^q F₄(X, Y)`; (2)
`λ = w^{4m²+2m}` or `λ = -w^{4m²+2m}`, and `F₁(wX, v'Y) = v'^q F₄(X, Y)` in the first case,
`F₁(wX, v'Y) = v'^q F₃(X, Y)` in the second. Since `u, v, v', w ≠ 0`, these diagonal maps send the
curve `F₁ = 0` onto `F₂ = 0` and `F₃`, `F₄` onto each other, and `F₁ = 0` onto `F₃ = 0` or
`F₄ = 0`.

Not stated: the rest of the paper (the Frobenius embedding, Weierstrass semigroups and
automorphism groups of the curve, and the abstract's question on the genus).
-/

namespace OMA.S_arxiv_2410_22037

variable {K : Type*} [Field K]

/-- `F₁ = Y^q + Y X^{(q-1)/2} - X^{q-(q-1)/4}` with `q = 4m + 1`. -/
def F1 (m : ℕ) (X Y : K) : K := Y ^ (4 * m + 1) + Y * X ^ (2 * m) - X ^ (3 * m + 1)
/-- `F₂ = Y^q - Y X^{(q-1)/2} + X^{q-(q-1)/4}`. -/
def F2 (m : ℕ) (X Y : K) : K := Y ^ (4 * m + 1) - Y * X ^ (2 * m) + X ^ (3 * m + 1)
/-- `F₃ = Y^q + λ Y X^{(q-1)/2} - λ X^{q-(q-1)/4}`. -/
def F3 (m : ℕ) (l X Y : K) : K := Y ^ (4 * m + 1) + l * Y * X ^ (2 * m) - l * X ^ (3 * m + 1)
/-- `F₄ = Y^q - λ Y X^{(q-1)/2} + λ X^{q-(q-1)/4}`. -/
def F4 (m : ℕ) (l X Y : K) : K := Y ^ (4 * m + 1) - l * Y * X ^ (2 * m) + l * X ^ (3 * m + 1)

theorem main : ∀ (K : Type) [Field K] (m : ℕ) (w l : K),
    w ^ (8 * m ^ 2 + 4 * m) = -1 → l ^ 2 = -1 →
    (∀ X Y : K, F1 m (w ^ 2 * X) ((w ^ 2) ^ (m + 1) * Y) =
        ((w ^ 2) ^ (m + 1)) ^ (4 * m + 1) * F2 m X Y) ∧
    (∀ X Y : K, F3 m l (w ^ 2 * X) ((w ^ 2) ^ (m + 1) * Y) =
        ((w ^ 2) ^ (m + 1)) ^ (4 * m + 1) * F4 m l X Y) ∧
    (l = w ^ (4 * m ^ 2 + 2 * m) ∨ l = -w ^ (4 * m ^ 2 + 2 * m)) ∧
    (l = w ^ (4 * m ^ 2 + 2 * m) → ∀ X Y : K,
        F1 m (w * X) (w ^ (m + 1) * Y) = (w ^ (m + 1)) ^ (4 * m + 1) * F4 m l X Y) ∧
    (l = -w ^ (4 * m ^ 2 + 2 * m) → ∀ X Y : K,
        F1 m (w * X) (w ^ (m + 1) * Y) = (w ^ (m + 1)) ^ (4 * m + 1) * F3 m l X Y) := by
  sorry

end OMA.S_arxiv_2410_22037
