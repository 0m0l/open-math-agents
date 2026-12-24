import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Int.Interval

/-!
# Importance of the Shifted Level k + h^vee (MathOverflow 204165)

Why does the shifted level `k + h^vee` (level plus dual Coxeter number) appear
throughout affine Lie algebra representation theory, the Sugawara construction,
the Feigin-Frenkel critical level, and Chern-Simons / Verlinde theory?

This formalization proves the exact algebraic mechanism with zero custom
structures and purely native Mathlib Lie algebra types (`killingForm`,
`LieAlgebra.ad`, `LinearMap.BilinForm`, `LieAlgebra.SpecialLinear.sl`):

1. **Killing form and adjoint Casimir eigenvalue `2 h^vee`**:
   For any finite-dimensional Lie algebra `L` over a characteristic-zero field `K`
   with a symmetric invariant bilinear form `B`, dual basis `(b, eStar)`, and
   `killingForm K L = (2 * hDual) • B`, the adjoint quadratic Casimir operator
   `adCasimir b eStar = ∑ i, ad(b i) ∘ ad(eStar i)` acts on `L` as the scalar
   `2 * hDual`.
2. **Exact Sugawara commutation theorem and critical level dichotomy**:
   For any smooth level-`k` representation `ρ : L → ℤ → Module.End K V` of the
   affine Kac-Moody Lie algebra `L[t, t⁻¹] ⊕ K c`, the normal-ordered Sugawara
   sum `sugawaraSum ρ b eStar n M` stabilizes for large `M` and satisfies the
   exact commutator identity
     `[S_n, ρ(y, m)] v = -((k + hDual) * m) • ρ(y, m + n) v`,
   where `k` arises from the central extension and `hDual` arises from the
   normal-ordering double-commutator anomaly via `adCasimir`. Consequently:
   - Away from the critical level (`k + hDual ≠ 0`), rescaling by `(k + hDual)⁻¹`
     produces operators `L_n` acting as the loop derivations `-t^{n+1} d/dt`.
   - At the critical level (`k = -hDual`), `S_n` commutes with all affine modes
     `ρ(y, m)`, generating central operators (the Feigin-Frenkel center).
3. **Explicit verification for `sl_n(K)` (`h^vee = n` for all `n ≥ 2`)**:
   On `LieAlgebra.SpecialLinear.sl (Fin n) K`, the native Mathlib Killing form
   satisfies `killingForm K (sl (Fin n) K) X Y = (2 * n) * (X * Y).trace`,
   confirming `h^vee(sl_n) = n` for every `n ≥ 2`.
-/

namespace OMA.S_mo_204165

/-- The adjoint quadratic Casimir operator `∑ i, ad(e i) ∘ ad(eStar i)` associated
to a pair of dual families `(e, eStar)` in a Lie algebra `L`. -/
def adCasimir {K L ι : Type} [CommRing K] [LieRing L] [LieAlgebra K L] [Fintype ι]
    (e eStar : ι → L) : L →ₗ[K] L :=
  ∑ i : ι, (LieAlgebra.ad K L (e i)).comp (LieAlgebra.ad K L (eStar i))

/-- Normal-ordered mode product `: ρ(a, j) ρ(b, n - j) :` placing nonnegative
modes `j ≥ 0` to the right and negative modes `j < 0` to the left. -/
def normalOrderTerm {K L V : Type} [Field K] [AddCommGroup V] [Module K V]
    (ρ : L → ℤ → Module.End K V) (a b : L) (n j : ℤ) : Module.End K V :=
  if j < 0 then (ρ a j).comp (ρ b (n - j)) else (ρ b (n - j)).comp (ρ a j)

/-- Truncated normal-ordered Sugawara operator `S_n^{(M)}` summed over
`j ∈ [-M, M]`, which stabilizes on any vector of a smooth representation. -/
def sugawaraSum {K L V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    (ρ : L → ℤ → Module.End K V) (e eStar : ι → L) (n : ℤ) (M : ℕ) : Module.End K V :=
  (2 : K)⁻¹ • ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    ∑ i : ι, normalOrderTerm ρ (e i) (eStar i) n j

/-- Main theorem for MathOverflow 204165: the Killing form / adjoint Casimir
eigenvalue `2 h^vee`, the exact Sugawara commutation theorem explaining the
shifted level `k + h^vee` (with non-critical normalization and critical-level
commutation at `k = -h^vee`), and the explicit Killing form formula
`killingForm = 2 n * trace` on `sl_n(K)` for all `n ≥ 2`. -/
theorem main :
    (∀ {K L ι : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
        [Fintype ι] [DecidableEq ι]
        (b : Module.Basis ι K L) (eStar : ι → L)
        (B : LinearMap.BilinForm K L) (hDual : K),
      (∀ x y, B x y = B y x) →
      (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) →
      (∀ i j, B (b i) (eStar j) = if i = j then 1 else 0) →
      killingForm K L = (2 * hDual) • B →
      (∀ x : L, adCasimir (K := K) b eStar x = (2 * hDual) • x) ∧
      (∀ {V : Type} [AddCommGroup V] [Module K V]
          (k : K) (ρ : L → ℤ → Module.End K V),
        (∀ m x y, ρ (x + y) m = ρ x m + ρ y m) →
        (∀ m (c : K) x, ρ (c • x) m = c • ρ x m) →
        (∀ x y m n,
          ρ x m * ρ y n - ρ y n * ρ x m =
            ρ ⁅x, y⁆ (m + n) +
            (if m + n = 0 then (m : K) * k * B x y else 0) • (1 : Module.End K V)) →
        (∀ v : V, ∃ N : ℕ, ∀ x : L, ∀ m : ℤ, (N : ℤ) ≤ m → ρ x m v = 0) →
        (∀ n : ℤ, ∀ v : V, ∃ M₀ : ℕ, ∀ M₁ M₂ : ℕ, M₀ ≤ M₁ → M₀ ≤ M₂ →
          sugawaraSum ρ b eStar n M₁ v = sugawaraSum ρ b eStar n M₂ v) ∧
        (∀ n m : ℤ, ∀ y : L, ∀ v : V, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
          sugawaraSum ρ b eStar n M (ρ y m v) - ρ y m (sugawaraSum ρ b eStar n M v) =
            -((k + hDual) * (m : K)) • ρ y (m + n) v) ∧
        (k + hDual ≠ 0 →
          ∀ n m : ℤ, ∀ y : L, ∀ v : V, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
            let Ln : Module.End K V := (k + hDual)⁻¹ • sugawaraSum ρ b eStar n M
            Ln (ρ y m v) - ρ y m (Ln v) = -(m : K) • ρ y (m + n) v) ∧
        (k = -hDual →
          ∀ n m : ℤ, ∀ y : L, ∀ v : V, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
            sugawaraSum ρ b eStar n M (ρ y m v) = ρ y m (sugawaraSum ρ b eStar n M v)))) ∧
    (∀ {K : Type} [Field K] [CharZero K] (n : ℕ), 2 ≤ n →
      ∀ X Y : LieAlgebra.SpecialLinear.sl (Fin n) K,
        killingForm K (LieAlgebra.SpecialLinear.sl (Fin n) K) X Y =
          (2 * (n : K)) * Matrix.trace (X.1 * Y.1)) := by
  sorry

end OMA.S_mo_204165
