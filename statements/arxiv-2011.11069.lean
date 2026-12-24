import Mathlib

/-!
# Exceptional Cases of the Alexander–Hirschowitz Theorem

Source: https://arxiv.org/abs/2011.11069 (Eric Larson, "An asymptotic Alexander-Hirschowitz theorem
for surfaces", Theorem `AH_thm`, Section 1).

Theorem `AH_thm` recalls the Alexander–Hirschowitz classification of all triples `(n, d, k)` where
the linear system of degree-`d` hypersurfaces in `ℙ^n` singular at a general collection of `k`
points fails to have the expected dimension `max(0, C(n + d, d) - k(n + 1))` (as a vector space
of homogeneous polynomials of degree `d` in `n + 1` variables). The exceptional cases are:
1. `d = 2` and `2 ≤ k ≤ n`: for ANY `k` points `p₁, …, p_k ∈ K^{n+1}` over any field `K`,
   the space of quadratic forms singular at all `p_i` has dimension at least
   `C(n + 2 - k, 2) > max(0, C(n + 2, 2) - k(n + 1))` (via products of linear forms vanishing
   on `span{p₁, …, p_k}`).
2. `(n, d, k) ∈ {(2, 4, 5), (3, 4, 9), (4, 4, 14)}`: for ANY `k` points `p₁, …, p_k ∈ K^{n+1}`,
   since `k < C(n + 2, 2)` (`5 < 6`, `9 < 10`, `14 < 15`), there exists a nonzero quadric `Q`
   vanishing at all `p_i`; its square `Q²` is a nonzero degree-`4` homogeneous polynomial singular
   at all `p_i`, so the singular space has dimension `≥ 1 > 0 = max(0, C(n + 4, 4) - k(n + 1))`.
3. `(n, d, k) = (4, 3, 7)`: for ANY `7` points lying on the `GL(5, K)`-image of the rational
   normal quartic curve `(s⁴, s³t, s²t², st³, t⁴)` in `ℙ⁴`, the `3 × 3` Hankel/catalecticant
   determinant cubic `det [[L₀, L₁, L₂], [L₁, L₂, L₃], [L₂, L₃, L₄]]` is a nonzero degree-`3`
   homogeneous polynomial singular at all `7` points (all `2 × 2` minors vanish identically along
   the curve), giving dimension `≥ 1 > 0 = max(0, C(7, 3) - 7 · 5)`.

Not stated:
- The non-exceptional (generic independence) direction of the Alexander–Hirschowitz theorem and
  the asymptotic theorem for general ample line bundles on surfaces are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2011_11069

/-- Submodule of homogeneous polynomials of degree `d` in `n + 1` variables over `K`. -/
def homogSubmodule (K : Type*) [Field K] (n d : ℕ) :
    Submodule K (MvPolynomial (Fin (n + 1)) K) where
  carrier := { F | F.IsHomogeneous d }
  add_mem' h1 h2 := h1.add h2
  zero_mem' := MvPolynomial.isHomogeneous_zero _ _ _
  smul_mem' c F h := by
    change MvPolynomial.IsHomogeneous (c • F) d
    rw [MvPolynomial.smul_eq_C_mul]
    exact MvPolynomial.IsHomogeneous.C_mul h c

/-- Submodule of homogeneous degree-`d` polynomials singular at every point `pts j`. -/
def singSubmodule (K : Type*) [Field K] (n d k : ℕ)
    (pts : Fin k → Fin (n + 1) → K) :
    Submodule K (MvPolynomial (Fin (n + 1)) K) where
  carrier := { F | F.IsHomogeneous d ∧
    ∀ j : Fin k, ∀ i : Fin (n + 1), MvPolynomial.eval (pts j) (MvPolynomial.pderiv i F) = 0 }
  add_mem' h1 h2 := ⟨h1.1.add h2.1, fun j i => by
    rw [map_add, map_add, h1.2 j i, h2.2 j i, add_zero]⟩
  zero_mem' := ⟨MvPolynomial.isHomogeneous_zero _ _ _, fun _ _ => by simp⟩
  smul_mem' c F h := ⟨by
      change MvPolynomial.IsHomogeneous (c • F) d
      rw [MvPolynomial.smul_eq_C_mul]
      exact h.1.C_mul c,
    fun j i => by
      simp [MvPolynomial.smul_eq_C_mul, h.2 j i]⟩

/-- Expected vector-space dimension `max 0 (C(n + d, d) - k (n + 1))` (in `ℤ`). -/
def expectedDim (n d k : ℕ) : ℤ :=
  max 0 ((Nat.choose (n + d) d : ℤ) - (k : ℤ) * ((n : ℤ) + 1))

/-- The `3 × 3` Hankel (catalecticant) cubic determinant in `5` variables. -/
noncomputable def hankelCubic (K : Type*) [Field K] : MvPolynomial (Fin 5) K :=
  let X := MvPolynomial.X (R := K)
  Matrix.det (Matrix.of ![![X 0, X 1, X 2], ![X 1, X 2, X 3], ![X 2, X 3, X 4]])

/-- All five exceptional families of the Alexander–Hirschowitz theorem have strictly larger
    singular linear system dimension than `expectedDim n d k`. -/
theorem main :
    ∀ (K : Type*) [Field K],
      -- (1) Degree 2, 2 ≤ k ≤ n: superabundant for ALL k points
      (∀ (n k : ℕ), 2 ≤ k → k ≤ n →
        expectedDim n 2 k < (Nat.choose (n + 2 - k) 2 : ℤ) ∧
        ∀ pts : Fin k → Fin (n + 1) → K,
          expectedDim n 2 k < (Module.finrank K (singSubmodule K n 2 k pts) : ℤ)) ∧
      -- (2) Double-quadric exceptions (2, 4, 5), (3, 4, 9), (4, 4, 14): for ALL k points
      (∀ (n k : ℕ), (n = 2 ∧ k = 5) ∨ (n = 3 ∧ k = 9) ∨ (n = 4 ∧ k = 14) →
        expectedDim n 4 k = 0 ∧
        ∀ pts : Fin k → Fin (n + 1) → K,
          ∃ F ∈ singSubmodule K n 4 k pts, F ≠ 0 ∧
          expectedDim n 4 k < (Module.finrank K (singSubmodule K n 4 k pts) : ℤ)) ∧
      -- (3) Rational normal quartic exception (4, 3, 7): Hankel cubic under any GL(5, K) frame
      (expectedDim 4 3 7 = 0 ∧
        ∀ (M : Matrix (Fin 5) (Fin 5) K), IsUnit M.det →
        ∀ (s t : Fin 7 → K),
          let pts : Fin 7 → Fin 5 → K := fun j =>
            M.mulVec ![s j ^ 4, s j ^ 3 * t j, s j ^ 2 * t j ^ 2, s j * t j ^ 3, t j ^ 4]
          ∃ F ∈ singSubmodule K 4 3 7 pts, F ≠ 0 ∧
          expectedDim 4 3 7 < (Module.finrank K (singSubmodule K 4 3 7 pts) : ℤ)) := by
  sorry

end OMA.S_arxiv_2011_11069
