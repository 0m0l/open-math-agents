import Mathlib

/-!
# Stability of Hölder constants of frozen Itô stochastic integrals

Source: https://mathoverflow.net/questions/472595
The conditional Gaussian law is described in https://mathoverflow.net/a/471234/99469.

For `T > 0`, a jointly measurable diffusion coefficient `σ` on `[0,T] × ℝᵈ`
is uniformly elliptic and uniformly β-Hölder in space, with `0 < α < β < 1`.
The initial law has a bounded α-Hölder density `f`. The question asks whether
the densities of `X₀ + ∫₀ᵗ σ(s,X₀) dBₛ` have a common α-Hölder bound for
`0 ≤ t ≤ T` and `0 < |x-y| ≤ 1`.

We state the estimate for the canonical density given by the conditional
Gaussian law. For positive `t`, the conditional covariance at `X₀ = x` is
`t • averageCov σ t x`. The change of variables `x = y - √t • z` in the
density at `y` gives `density σ f t y`. At zero the density is `f`.
We use the Euclidean distance on vectors and the entrywise maximum norm
on coefficient matrices. All matrix norms here give the same Hölder
condition since the bound is existential. The coefficient is extended
measurably off the time interval, where its values play no role.
-/

namespace OMA.S_mo_472595

open MeasureTheory Matrix
open scoped Matrix.Norms.Elementwise

abbrev Vec (d : ℕ) := Fin d → ℝ

def energy {d : ℕ} (x : Vec d) : ℝ := ∑ i, (x i) ^ 2

noncomputable def lengthE {d : ℕ} (x : Vec d) : ℝ := Real.sqrt (energy x)

def quad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Vec d) : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

noncomputable def averageCov {d m : ℕ}
    (σ : ℝ × Vec d → Matrix (Fin d) (Fin m) ℝ) (t : ℝ) (x : Vec d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => t⁻¹ * ∫ s in (0 : ℝ)..t, (σ (s, x) * (σ (s, x))ᵀ) i j

noncomputable def gaussian {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (z : Vec d) : ℝ :=
  ((2 * Real.pi) ^ d * A.det).sqrt⁻¹ * Real.exp (-quad A⁻¹ z / 2)

noncomputable def density {d m : ℕ}
    (σ : ℝ × Vec d → Matrix (Fin d) (Fin m) ℝ)
    (f : Vec d → ℝ) (t : ℝ) (y : Vec d) : ℝ :=
  if t = 0 then f y else
    ∫ z : Vec d, f (y - Real.sqrt t • z) *
      gaussian (averageCov σ t (y - Real.sqrt t • z)) z

theorem main : ∀ (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (T α β : ℝ) (hT : 0 < T) (hα : 0 < α) (hαβ : α < β) (hβ : β < 1)
    (σ : ℝ × Vec d → Matrix (Fin d) (Fin m) ℝ) (hσ : ∀ i j, Measurable (fun p => σ p i j))
    (C : ℝ) (hC : 0 < C)
    (hell : ∀ s ∈ Set.Icc 0 T, ∀ x y : Vec d,
      C⁻¹ * energy y ≤ quad (σ (s, x) * (σ (s, x))ᵀ) y ∧
      quad (σ (s, x) * (σ (s, x))ᵀ) y ≤ C * energy y)
    (hspace : ∀ s ∈ Set.Icc 0 T, ∀ x y,
      ‖σ (s, x) - σ (s, y)‖ ≤ C * lengthE (x - y) ^ β)
    (f : Vec d → ℝ) (hf : Measurable f) (hfint : Integrable f)
    (hfnonneg : ∀ x, 0 ≤ f x) (hfmass : (∫ x, f x) = 1)
    (M H : ℝ) (hM : ∀ x, |f x| ≤ M)
    (hH : ∀ x y, |f x - f y| ≤ H * lengthE (x - y) ^ α),
    ∃ K : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x y : Vec d,
      0 < lengthE (x - y) → lengthE (x - y) ≤ 1 →
      |density σ f t x - density σ f t y| ≤ K * lengthE (x - y) ^ α := by
  sorry

end OMA.S_mo_472595
