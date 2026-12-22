import Mathlib

/-!
# Counterexample to spectral inclusion for 2n-th order differential operators on [-a, a] vs [0, infty)

Source: https://mathoverflow.net/questions/334801
Credit: @agi2029

Answers MathOverflow 334801 in the negative: for a constant-coefficient differential
operator T u = sum_{j=0}^{2n} a_j u^(j) (a_j in C, a_{2n} != 0), the spectrum of T_a
on L^2[-a, a] (with boundary conditions f^(j)(-a) = f^(j)(a) = 0 for 0 <= j < n) need
not be contained in the spectrum of T_infty on L^2[0, infty) (with boundary conditions
g^(j)(0) = 0 for 0 <= j < n). Specifically, there exist n = m + 1 >= 1, a > 0,
coefficients c : Fin (2 * m + 3) -> C with leading coefficient c_{2m+2} != 0, and a
complex scalar mu such that:
1. mu is an eigenvalue of T_a witnessed by a nonzero smooth eigenfunction f in D(T_a),
   so mu belongs to sigma(T_a); and
2. T_infty - mu I : D(T_infty) -> L^2[0, infty) is bijective with a bounded L^2 inverse,
   so mu does not belong to sigma(T_infty).
-/

open MeasureTheory

namespace OMA.S_mo_334801

noncomputable def diffOp {m : ℕ} (c : Fin (2 * m + 3) → ℂ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin (2 * m + 3), c j * iteratedDeriv j.val u x

def IsHalfLineSol {m : ℕ} (c : Fin (2 * m + 3) → ℂ) (μ : ℂ) (u g : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, 0 ≤ x →
    c (Fin.last (2 * m + 2)) *
        (iteratedDerivWithin (2 * m + 1) u (Set.Ici 0) x -
          iteratedDerivWithin (2 * m + 1) u (Set.Ici 0) 0) +
      (∫ t in (0 : ℝ)..x,
        ((∑ j : Fin (2 * m + 2),
            c j.castSucc * iteratedDerivWithin j.val u (Set.Ici 0) t) -
          μ * u t)) =
    ∫ t in (0 : ℝ)..x, g t

theorem main :
    ∃ (m : ℕ) (a : ℝ) (c : Fin (2 * m + 3) → ℂ) (μ : ℂ),
      0 < a ∧
      c (Fin.last (2 * m + 2)) ≠ 0 ∧
      (∃ f : ℝ → ℂ,
        ContDiff ℝ ((2 * m + 2 : ℕ) : WithTop ℕ∞) f ∧
        (∃ x ∈ Set.Ioo (-a) a, f x ≠ 0) ∧
        (∀ j : Fin (m + 1),
          iteratedDeriv j.val f (-a) = 0 ∧ iteratedDeriv j.val f a = 0) ∧
        (∀ x ∈ Set.Icc (-a) a, diffOp c f x = μ * f x)) ∧
      (∀ u : ℝ → ℂ,
        ContDiffOn ℝ ((2 * m + 1 : ℕ) : WithTop ℕ∞) u (Set.Ici 0) →
        IntegrableOn (fun x : ℝ => ‖u x‖ ^ 2) (Set.Ici 0) →
        (∀ j : Fin (m + 1), iteratedDerivWithin j.val u (Set.Ici 0) 0 = 0) →
        IsHalfLineSol c μ u (fun _ => 0) →
        ∀ x : ℝ, 0 ≤ x → u x = 0) ∧
      (∃ M : ℝ, 0 < M ∧
        ∀ g : ℝ → ℂ,
          AEStronglyMeasurable g (volume.restrict (Set.Ici (0 : ℝ))) →
          IntegrableOn (fun x : ℝ => ‖g x‖ ^ 2) (Set.Ici 0) →
          ∃ u : ℝ → ℂ,
            ContDiffOn ℝ ((2 * m + 1 : ℕ) : WithTop ℕ∞) u (Set.Ici 0) ∧
            IntegrableOn (fun x : ℝ => ‖u x‖ ^ 2) (Set.Ici 0) ∧
            (∀ j : Fin (m + 1), iteratedDerivWithin j.val u (Set.Ici 0) 0 = 0) ∧
            IsHalfLineSol c μ u g ∧
            (∫ x in Set.Ici (0 : ℝ), ‖u x‖ ^ 2) ≤
              M * (∫ x in Set.Ici (0 : ℝ), ‖g x‖ ^ 2)) := by
  sorry

end OMA.S_mo_334801
