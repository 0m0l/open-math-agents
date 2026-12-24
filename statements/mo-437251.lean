import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# MathOverflow 437251

Consider an integral operator `F : C^{1/2}([0, T], ℝ^n) → ℝ` of the form
`f ↦ ∫_0^T ⟨f(t), κ(T - t)⟩ dt`, equipped with the uniform norm
`‖f‖ = max_{0 ≤ t ≤ T} ‖f(t)‖_2`.

Are there conditions on `κ` and `f` such that for every `ε > 0` there are sample points
`0 ≤ t_1 ≤ ... ≤ t_{N(ε)} ≤ T` uniformly approximating `F(f)` over `‖f‖ ≤ 1`, and can we
ensure `N(ε) = O(ε^{-1/2})`?

1. Under `‖f‖_∞ ≤ 1` alone (even restricted to Lipschitz, hence `1/2`-Hölder functions),
   uniform quadrature approximation is impossible whenever `κ` is not identically zero on
   `[0, T]`.
2. On any `C^{1/2}`-Hölder ball (`‖f s - f u‖ ≤ M * √|s - u|`) with `κ` Lipschitz on `[0, T]`,
   uniform midpoint quadrature achieves error `< ε` with `N(ε) = O(ε^{-2})`.
3. On any `C^2`-bounded ball (`‖f‖_∞ ≤ 1`, `‖f'‖_∞ ≤ M₁`, `‖f''‖_∞ ≤ M₂`) with `κ ∈ C^2`,
   composite midpoint quadrature achieves error `< ε` with `N(ε) = O(ε^{-1/2})`.
-/

namespace OMA.S_mo_437251

open MeasureTheory

theorem main :
    (∀ (T : ℝ) (n : ℕ) (κ : ℝ → EuclideanSpace ℝ (Fin n)),
      0 < T →
      ContinuousOn κ (Set.Icc 0 T) →
      (∃ t₀ ∈ Set.Icc 0 T, κ (T - t₀) ≠ 0) →
      0 < ∫ s in (0 : ℝ)..T, ‖κ (T - s)‖ ∧
      ∀ (N : ℕ) (t : Fin N → ℝ) (w : Fin N → ℝ),
        (∀ m : Fin N, t m ∈ Set.Icc 0 T) →
        ∀ η : ℝ, 0 < η →
          ∃ f : ℝ → EuclideanSpace ℝ (Fin n),
            (∃ L : NNReal, LipschitzWith L f) ∧
            (∃ H : ℝ, 0 ≤ H ∧ ∀ s ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 T,
              ‖f s - f u‖ ≤ H * Real.sqrt |s - u|) ∧
            (∀ s ∈ Set.Icc 0 T, ‖f s‖ ≤ 1) ∧
            (∀ m : Fin N, f (t m) = 0) ∧
            (∫ s in (0 : ℝ)..T, ‖κ (T - s)‖) - η ≤
              |(∫ s in (0 : ℝ)..T, inner ℝ (f s) (κ (T - s))) -
                ∑ m : Fin N, w m * inner ℝ (f (t m)) (κ (T - t m))|) ∧
    (∀ (T : ℝ) (n : ℕ) (κ : ℝ → EuclideanSpace ℝ (Fin n)) (Lκ : NNReal) (M : ℝ),
      0 < T →
      LipschitzOnWith Lκ κ (Set.Icc 0 T) →
      0 ≤ M →
      ∃ (N : ℝ → ℕ) (t : ∀ ε : ℝ, Fin (N ε) → ℝ) (w : ∀ ε : ℝ, Fin (N ε) → ℝ) (C : ℝ),
        0 < C ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 → (N ε : ℝ) ≤ C / ε ^ 2) ∧
        (∀ ε : ℝ, 0 < ε →
          (∀ m : Fin (N ε), t ε m ∈ Set.Icc 0 T) ∧
          Monotone (t ε) ∧
          ∀ f : ℝ → EuclideanSpace ℝ (Fin n),
            (∀ s ∈ Set.Icc 0 T, ‖f s‖ ≤ 1) →
            (∀ s ∈ Set.Icc 0 T, ∀ u ∈ Set.Icc 0 T, ‖f s - f u‖ ≤ M * Real.sqrt |s - u|) →
            |(∫ s in (0 : ℝ)..T, inner ℝ (f s) (κ (T - s))) -
              ∑ m : Fin (N ε), w ε m * inner ℝ (f (t ε m)) (κ (T - t ε m))| < ε)) ∧
    (∀ (T : ℝ) (n : ℕ) (κ : ℝ → EuclideanSpace ℝ (Fin n)) (M₁ M₂ : ℝ),
      0 < T →
      ContDiff ℝ 2 κ →
      0 ≤ M₁ →
      0 ≤ M₂ →
      ∃ (N : ℝ → ℕ) (t : ∀ ε : ℝ, Fin (N ε) → ℝ) (w : ∀ ε : ℝ, Fin (N ε) → ℝ) (C : ℝ),
        0 < C ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 → (N ε : ℝ) ≤ C / Real.sqrt ε) ∧
        (∀ ε : ℝ, 0 < ε →
          (∀ m : Fin (N ε), t ε m ∈ Set.Icc 0 T) ∧
          Monotone (t ε) ∧
          ∀ f : ℝ → EuclideanSpace ℝ (Fin n),
            ContDiff ℝ 2 f →
            (∀ s ∈ Set.Icc 0 T, ‖f s‖ ≤ 1) →
            (∀ s ∈ Set.Icc 0 T, ‖deriv f s‖ ≤ M₁) →
            (∀ s ∈ Set.Icc 0 T, ‖deriv (deriv f) s‖ ≤ M₂) →
            |(∫ s in (0 : ℝ)..T, inner ℝ (f s) (κ (T - s))) -
              ∑ m : Fin (N ε), w ε m * inner ℝ (f (t ε m)) (κ (T - t ε m))| < ε)) := by
  sorry

end OMA.S_mo_437251
