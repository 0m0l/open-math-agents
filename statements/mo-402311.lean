import Mathlib

/-!
For scalar periodic advection u_t = u_x, use the spatial Lax operator
L f = f' + u f and the generator D f = f'. Its periodic spectrum consists
of the parameters at which the inhomogeneous first-order boundary value
problem fails to have a unique solution for every continuous forcing.
For two smooth travelling waves we compute that spectrum and the integral
of the conserved density u². Their spectra agree while their integrals differ.

Source: https://mathoverflow.net/questions/402311
Credit: @dzako.
-/

namespace OMA.S_mo_402311

noncomputable section

def period : ℝ := 2 * Real.pi

def wave (a t x : ℝ) : ℝ := a * Real.sin (x + t)

def lax (u : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv f x + (u x : ℂ) * f x

def boundarySolution (u : ℝ → ℝ) (z : ℂ) (f y : ℝ → ℂ) : Prop :=
  y period = y 0 ∧ ∀ x, HasDerivAt y ((z - (u x : ℂ)) * y x + f x) x

def periodicSpectrum (u : ℝ → ℝ) : Set ℂ :=
  {z | ¬ ∀ f : ℝ → ℂ, Continuous f → ∃! y, boundarySolution u z f y}

def energy (u : ℝ → ℝ) : ℝ := ∫ x in 0..period, (u x) ^ 2

theorem main :
    (∀ a t, Function.Periodic (wave a t) period) ∧
    (∀ a t x, deriv (fun s ↦ wave a s x) t = deriv (wave a t) x) ∧
    (∀ a t x (f : ℝ → ℂ), Differentiable ℝ f → Differentiable ℝ (deriv f) →
      deriv (fun s ↦ lax (wave a s) f x) t =
        deriv (lax (wave a t) f) x - lax (wave a t) (deriv f) x) ∧
    (∀ a t, periodicSpectrum (wave a t) = {z | ∃ n : ℤ, z = (n : ℂ) * Complex.I}) ∧
    (∀ g : ℝ → ℝ, Function.Periodic g period → ∀ t : ℝ,
      energy (fun x ↦ g (x+t)) = energy g) ∧
    (∀ a t, energy (wave a t) = a ^ 2 * Real.pi) ∧
    ¬ ∃ F : Set ℂ → ℝ, ∀ a t, energy (wave a t) = F (periodicSpectrum (wave a t)) := by
  sorry

end

end OMA.S_mo_402311
