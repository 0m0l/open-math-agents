import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1
import Mathlib

/-!
# Multibrot density of hyperbolicity: centers settle the boundary

Reduces `Mandelbrot.density_of_hyperbolicity_general_exponent.R1.H1`: for `n ≥ 2`, every
parameter whose critical orbit stays in the disk of radius `2 ^ (n - 1)⁻¹` is a limit of
parameters with an attracting cycle.

By `Mandelbrot.multibrotSet_eq` the bounded-orbit set is `multibrotSet n`, a closed set, so
each of its points is either interior or a frontier point.

* Frontier points. A *center* is a parameter `a` with `f_a^[p] 0 = 0` for some `p > 0`, where
  `f_a z = z ^ n + a`. We prove that every center has a superattracting cycle through `0`:
  since `n ≥ 2`, `f_a' 0 = n * 0 ^ (n - 1) = 0`, and the chain rule gives
  `(f_a^[p])' 0 = (f_a^[p-1])' a * f_a' 0 = 0`. So density of centers in the frontier of
  `multibrotSet n` (H1, which is verbatim `Mandelbrot.MLC_general_exponent.R2.H1`) handles
  every frontier point.
* Interior points. What remains (H2) is the Fatou conjecture for the interior of the
  Multibrot set: interior parameters are limits of hyperbolic parameters.
-/

namespace OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1_H1_R1

open Mandelbrot

/-- Centers are dense in the boundary of every Multibrot set. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ x ∈ frontier (multibrotSet n), ∀ t : ℝ, 0 < t →
    ∃ (a : ℂ) (p : ℕ), 0 < p ∧ (fun z : ℂ => z ^ n + a)^[p] 0 = 0 ∧ dist a x < t

/-- Fatou conjecture on the interior of every Multibrot set. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    interior (multibrotSet n) ⊆ closure {c | ∃ m z, IsAttractingCycle (fun z ↦ z ^ n + c) m z}

/-- Every center of `z ↦ z ^ n + a` (`n ≥ 2`) carries a superattracting cycle through `0`. -/
theorem center_isAttractingCycle (n : ℕ) (hn : 2 ≤ n) (a : ℂ) (p : ℕ) (hp : 0 < p)
    (h : (fun z : ℂ => z ^ n + a)^[p] 0 = 0) :
    IsAttractingCycle (fun w : ℂ ↦ w ^ n + a) p 0 := by
  have hd : Differentiable ℂ (fun w : ℂ ↦ w ^ n + a) := by fun_prop
  refine ⟨hp, h, (hd.iterate p) 0, ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h0 : deriv (fun w : ℂ ↦ w ^ n + a) 0 = 0 := by
    rw [deriv_add_const, deriv_pow_field]
    simp [zero_pow (show n - 1 ≠ 0 by omega)]
  have hc : deriv ((fun w : ℂ ↦ w ^ n + a)^[q] ∘ (fun w : ℂ ↦ w ^ n + a)) 0 =
      deriv ((fun w : ℂ ↦ w ^ n + a)^[q]) ((fun w : ℂ ↦ w ^ n + a) 0) *
        deriv (fun w : ℂ ↦ w ^ n + a) 0 :=
    deriv_comp (0 : ℂ) ((hd.iterate q) _) (hd 0)
  rw [Function.iterate_succ, hc, h0, mul_zero, norm_zero]
  exact one_pos

theorem main : H1 → H2 → OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1.H1 := by
  intro h1 h2 n hn c hc
  rw [← multibrotSet_eq hn] at hc
  by_cases hint : c ∈ interior (multibrotSet n)
  · exact h2 n hn hint
  · have hfr : c ∈ frontier (multibrotSet n) := ⟨subset_closure hc, hint⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨a, p, hp, ha, hdist⟩ := h1 n hn c hfr ε hε
    exact ⟨a, ⟨p, 0, center_isAttractingCycle n hn a p hp ha⟩, by rwa [dist_comm]⟩

end OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1_H1_R1
