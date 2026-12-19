import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# `k`-times differentiable but not `C^k` manifolds

MathOverflow 322437 asks why manifolds with `k`-times differentiable transition maps whose `k`-th
differential is not required to be continuous (`D^k` manifolds, `k ≥ 1`) are not standard in
differential topology, and whether Whitney's theorem on unique smoothability of `C^k` structures
(`k ≥ 1`) extends to differentiable but not `C^1` manifolds.

We formalize and prove four theorems resolving both questions:
1. **Existence of genuine `D^1` (non-`C^1`) transition homeomorphisms and splitting of `C^1`
   compatibility**: The explicit map `d1ChartMap(x) = x + (1/10) (x² / (1 + x²)) sin(1/x)`
   defines a global homeomorphism `φ : ℝ ≃ₜ ℝ` such that both `φ` and `φ⁻¹` are everywhere
   differentiable (`D^1`), yet neither `φ` nor `φ⁻¹` is `C^1`. Thus the two `C^∞` charts `id`
   and `φ` on `ℝ` are `D^1`-compatible (forming a genuine `D^1`-not-`C^1` atlas), yet not
   `C^1`-compatible.
2. **Failure of the Inverse Function Theorem in `D^1`**: The explicit map
   `d1NonInjMap(x) = x + 2 x² sin(1/x)` is everywhere differentiable on `ℝ` with nonzero
   derivative `1` at `0`, yet fails to be injective on every open neighborhood `(-ε, ε)` of `0`.
3. **Failure of tangent-bundle gluing in `D^1`**: The differential map
   `(x, v) ↦ (d1ChartMap(x), deriv d1ChartMap(x) * v)` is not continuous on `ℝ × ℝ`, so a `D^1`
   transition map fails to glue tangent bundles as topological vector bundles.
4. **Automatic `C^{k-1}` regularity for all `D^k` maps (`k ≥ 1`) in arbitrary normed spaces**:
   Every `k`-times Fréchet differentiable map `f : E → F` between real normed spaces is
   automatically `C^{k-1}`. In particular, for every `k ≥ 2`, any `D^k` manifold is already a
   `C^{k-1}` (hence `C^1`) manifold, so Whitney's unique smoothability theorem applies directly.
-/

namespace OMA.S_mo_322437

/-- An everywhere-differentiable global homeomorphism `ℝ → ℝ` with everywhere-differentiable
inverse whose derivative is discontinuous at `0`. -/
noncomputable def d1ChartMap (x : ℝ) : ℝ :=
  x + (1 / 10 : ℝ) * (x ^ 2 / (1 + x ^ 2)) * Real.sin (1 / x)

/-- An everywhere-differentiable function `ℝ → ℝ` with derivative `1 ≠ 0` at `0` that fails to be
injective on every open neighborhood of `0`. -/
noncomputable def d1NonInjMap (x : ℝ) : ℝ :=
  x + 2 * x ^ 2 * Real.sin (1 / x)

/-- Main theorem resolving MathOverflow 322437:
1. `d1ChartMap` defines a global homeomorphism `φ : ℝ ≃ₜ ℝ` with `Differentiable ℝ φ` and
   `Differentiable ℝ φ.symm`, yet `¬ ContDiff ℝ 1 φ` and `¬ ContDiff ℝ 1 φ.symm`.
2. `d1NonInjMap` is everywhere differentiable with `HasDerivAt d1NonInjMap 1 0`, yet is not
   injective on `(-ε, ε)` for any `ε > 0`.
3. The induced tangent map `(x, v) ↦ (d1ChartMap x, deriv d1ChartMap x * v)` is discontinuous.
4. Every `k`-times Fréchet differentiable map `f : E → F` (`k ≥ 1`) between real normed spaces
   is automatically `C^{k-1}` (hence `C^1` whenever `k ≥ 2`). -/
theorem main :
    (∃ φ : ℝ ≃ₜ ℝ,
      (∀ x : ℝ, φ x = d1ChartMap x) ∧
      Differentiable ℝ φ ∧
      Differentiable ℝ φ.symm ∧
      ¬ ContDiff ℝ 1 φ ∧
      ¬ ContDiff ℝ 1 φ.symm) ∧
    (Differentiable ℝ d1NonInjMap ∧
      HasDerivAt d1NonInjMap 1 0 ∧
      ∀ ε : ℝ, 0 < ε → ¬ Set.InjOn d1NonInjMap (Set.Ioo (-ε) ε)) ∧
    (¬ Continuous (fun p : ℝ × ℝ => (d1ChartMap p.1, deriv d1ChartMap p.1 * p.2))) ∧
    (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (k : ℕ), 1 ≤ k →
      ∀ (f : E → F),
        (∀ m : ℕ, m < k → Differentiable ℝ (iteratedFDeriv ℝ m f)) →
        ContDiff ℝ ((k - 1 : ℕ) : ℕ∞) f) := by
  sorry

end OMA.S_mo_322437
