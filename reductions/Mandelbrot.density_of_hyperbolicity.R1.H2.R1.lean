import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_R1
import Mathlib

/-!
# Boundary parameters via centers, interior parameters via the Fatou conjecture

Reduces `Mandelbrot.density_of_hyperbolicity.R1.H2`. A parameter `c` of the Mandelbrot set
`M` (upper half-plane, escape disk, outside the main cardioid and the period-2 bulb) must be
approximated by parameters with an attracting cycle. Since `c ∈ M ⊆ closure M`, either `c` is
an interior point of `M` or a frontier point of `M`.

* Frontier points. A *center* is a parameter `a` with `f_a^[p] 0 = 0` for some `p > 0`, where
  `f_a z = z ^ 2 + a`. We prove that every center has an attracting (in fact superattracting)
  cycle: `0` is `p`-periodic, and by the chain rule
  `(f_a^[p])' 0 = (f_a^[p-1])' (f_a 0) * f_a' 0 = (f_a^[p-1])' a * 0 = 0`, so the multiplier
  has norm `0 < 1`. Therefore density of centers in `∂M` (H1, the theorem of Douady and Hubbard
  proved with Montel's theorem applied to `c ↦ f_c^[k] 0 / c`) settles all frontier points.
  H1 is the `n = 2` instance of `Mandelbrot.MLC_general_exponent.R2.H1`.
* Interior points. What remains (H2) is the Fatou conjecture for the interior of `M` in the
  same region: interior parameters are limits of hyperbolic parameters, which amounts to the
  non-existence of queer components.
-/

namespace OMA.R_Mandelbrot_density_of_hyperbolicity_R1_H2_R1

open Mandelbrot

/-- Douady–Hubbard: centers are dense in the boundary of the Mandelbrot set. -/
def H1 : Prop :=
  ∀ x ∈ frontier mandelbrotSet, ∀ t : ℝ, 0 < t →
    ∃ (a : ℂ) (p : ℕ), 0 < p ∧ (fun z : ℂ => z ^ 2 + a)^[p] 0 = 0 ∧ dist a x < t

/-- Fatou conjecture on the interior of the Mandelbrot set, in the reduced region. -/
def H2 : Prop :=
  ∀ c : ℂ, c ∈ interior mandelbrotSet → 0 ≤ c.im → ‖c‖ ≤ 2 →
    (∀ μ : ℂ, ‖μ‖ < 1 → c ≠ μ / 2 - μ ^ 2 / 4) →
    ¬ (‖c + 1‖ < 1 / 4) →
    ∀ ε : ℝ, 0 < ε → ∃ c' : ℂ, ‖c' - c‖ < ε ∧
      ∃ m z, IsAttractingCycle (fun w ↦ w ^ 2 + c') m z

/-- Every center carries a superattracting cycle through the critical point `0`. -/
theorem center_isAttractingCycle (a : ℂ) (p : ℕ) (hp : 0 < p)
    (h : (fun z : ℂ => z ^ 2 + a)^[p] 0 = 0) :
    IsAttractingCycle (fun w : ℂ ↦ w ^ 2 + a) p 0 := by
  have hd : Differentiable ℂ (fun w : ℂ ↦ w ^ 2 + a) := by fun_prop
  refine ⟨hp, h, (hd.iterate p) 0, ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have h0 : deriv (fun w : ℂ ↦ w ^ 2 + a) 0 = 0 := by simp
  have hc : deriv ((fun w : ℂ ↦ w ^ 2 + a)^[q] ∘ (fun w : ℂ ↦ w ^ 2 + a)) 0 =
      deriv ((fun w : ℂ ↦ w ^ 2 + a)^[q]) ((fun w : ℂ ↦ w ^ 2 + a) 0) *
        deriv (fun w : ℂ ↦ w ^ 2 + a) 0 :=
    deriv_comp (0 : ℂ) ((hd.iterate q) _) (hd 0)
  rw [Function.iterate_succ, hc, h0, mul_zero, norm_zero]
  exact one_pos

theorem main : H1 → H2 → OMA.R_Mandelbrot_density_of_hyperbolicity_R1.H2 := by
  intro h1 h2 c hc him hn hcard hbulb ε hε
  by_cases hint : c ∈ interior mandelbrotSet
  · exact h2 c hint him hn hcard hbulb ε hε
  · have hfr : c ∈ frontier mandelbrotSet := ⟨subset_closure hc, hint⟩
    obtain ⟨a, p, hp, ha, hdist⟩ := h1 c hfr ε hε
    exact ⟨a, by rwa [← dist_eq_norm], p, 0, center_isAttractingCycle a p hp ha⟩

end OMA.R_Mandelbrot_density_of_hyperbolicity_R1_H2_R1
