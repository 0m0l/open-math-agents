import Mathlib

/-!
# An oscillation bound for residue-class Toeplitz paving

Source: https://mathoverflow.net/questions/110994

Compressing a Laurent operator to one residue class modulo r
keeps only multiples of r among its Fourier coefficients.
The resulting symbol is the average over the r equally spaced
preimages. Comparing each sample with the integral over its cell
bounds the mean-zero compression by the average cell oscillation.
For an L-Lipschitz symbol this gives the explicit bound L/r.
-/

namespace OMA.S_mo_110994

open MeasureTheory Set

noncomputable def coeff (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    f t * Complex.exp (-2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I)

noncomputable def average (f : ℝ → ℂ) (r : ℕ) (x : ℝ) : ℂ :=
  (∑ j : Fin r, f ((x + (j.val : ℝ)) / (r : ℝ))) / (r : ℂ)

noncomputable def oscillation (f : ℝ → ℂ) (a b : ℝ) : ℝ :=
  sSup {d : ℝ | ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, d = ‖f x - f y‖}

noncomputable def gap (f : ℝ → ℂ) (r : ℕ) : ℝ :=
  (∑ j : Fin r, oscillation f ((j.val : ℝ) / r) (((j.val : ℝ) + 1) / r)) / (r : ℝ)

noncomputable def compressed {n : ℕ} (f : ℝ → ℂ) (r : ℕ) (u v : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, (star (u i) *
    (coeff f ((r : ℤ) * ((i.val : ℤ) - (j.val : ℤ))) -
      (if i = j then coeff f 0 else 0)) * v j)

theorem main :
    ∀ f : ℝ → ℂ, Function.Periodic f 1 → IntervalIntegrable f volume 0 1 →
      (∃ B : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) →
      ∀ r : ℕ, 0 < r →
        (∀ k : ℤ, coeff (average f r) k = coeff f ((r : ℤ) * k)) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, ‖average f r x - coeff f 0‖ ≤ gap f r) ∧
        (∀ (n : ℕ) (u v : Fin n → ℂ),
          ‖compressed f r u v‖ ≤ gap f r *
            Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2)) ∧
        (∀ L : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
          ‖f x - f y‖ ≤ L * |x - y|) → gap f r ≤ L / (r : ℝ)) := by
  sorry

end OMA.S_mo_110994
