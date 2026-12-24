import Mathlib

/-!
# A convergent perturbation series for linearly forced KdV

Source: https://mathoverflow.net/questions/96651
Credit: @asieke. For perturbative background see M. J. Ablowitz and
H. Segur, Solitons and the Inverse Scattering Transform. The source
discussion suggests complex parameter dependence.

No initial or boundary data are specified in the question. We give a
local construction on the line for every finite superposition of waves
with arbitrary real frequencies and complex amplitudes, including all
trigonometric polynomials. The solution and both signed variations
are classical. The series converges absolutely for complex |ε| ≤ 1
on an explicit common time interval, including negative times.
The coefficient of ε satisfies the linearized equation with a minus
sign on the left. We also solve the distinct plus-sign equation printed
in the question, for the very same unperturbed wave.

In the notation below Airy u F t means uₜ + uₓₓₓ = F at time t.
-/

noncomputable section
namespace OMA.S_mo_96651

abbrev Wave := ℝ → ℝ → ℂ

def dx (u : Wave) : Wave := fun x t => deriv (fun y => u y t) x

def Airy (u F : Wave) (t : ℝ) :=
  ∀ x : ℝ,
    HasDerivAt (fun y => u y t) (dx u x t) x ∧
    HasDerivAt (fun y => dx u y t) (dx (dx u) x t) x ∧
    HasDerivAt (fun y => dx (dx u) y t) (dx (dx (dx u)) x t) x ∧
    HasDerivAt (u x) (F x t - dx (dx (dx u)) x t) t

def forcing (ε : ℂ) (u : Wave) : Wave :=
  fun x t => 6 * u x t * dx u x t + ε * u x t

def variation (s : ℂ) (u v : Wave) : Wave :=
  fun x t => 6 * s * (u x t * dx v x t + v x t * dx u x t) + u x t

def datum {N : ℕ} (k : Fin N → ℝ) (a : Fin N → ℂ) (x : ℝ) :=
  ∑ i, a i * Complex.exp (Complex.I * k i * x)

theorem main :
    ∀ (N : ℕ) (k : Fin N → ℝ) (a : Fin N → ℂ) (K A : ℝ),
      1 ≤ K → 1 ≤ A → (∀ i, |k i| ≤ K) → (∑ i, ‖a i‖) ≤ A →
      ∃ (u : ℂ → Wave) (v : ℕ → Wave) (w : Wave),
        u 0 = v 0 ∧
        (∀ x, w x 0 = 0 ∧ v 1 x 0 = 0 ∧ ∀ ε, u ε x 0 = datum k a x) ∧
        ∀ t : ℝ, |t| < 1 / (8 * (1 + 6*K*A)) →
          Airy (v 0) (forcing 0 (v 0)) t ∧
          Airy (v 1) (variation 1 (v 0) (v 1)) t ∧
          Airy w (variation (-1) (v 0) w) t ∧
          (∀ x, Summable (fun j => ‖v j x t‖) ∧ (∑' j, ‖v j x t‖) ≤ 2*A) ∧
          ∀ ε : ℂ, ‖ε‖ ≤ 1 → Airy (u ε) (forcing ε (u ε)) t ∧
            ∀ x, HasSum (fun j : ℕ => ε^j * v j x t) (u ε x t) := by
  sorry

end OMA.S_mo_96651
end
