import OMAStatements.S_mo_187811
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_187811.main := by
  intro α m h ω w hw hw' y z
  dsimp only [y]
  let u : ℂ → ℂ := fun t => Complex.exp (-α * t)
  have hu : ∀ t : ℂ, HasDerivAt u (-α * u t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℂ => -α * s) (-α * 1) t :=
      (hasDerivAt_id t).const_mul (-α)
    have hexp : HasDerivAt (fun s : ℂ => Complex.exp (-α * s))
        (Complex.exp (-α * t) * (-α * 1)) t := hlin.cexp
    have hval : Complex.exp (-α * t) * (-α * 1) = -α * u t := by
      change Complex.exp (-α * t) * (-α * 1) = -α * Complex.exp (-α * t)
      ring
    exact hval ▸ hexp
  have hy1 : ∀ t : ℂ, HasDerivAt (fun s => w (u s)) (deriv w (u t) * (-α * u t)) t :=
    fun t => (hw (u t)).hasDerivAt.comp t (hu t)
  have hdy : deriv (fun s => w (u s)) = fun t => deriv w (u t) * (-α * u t) :=
    funext fun t => (hy1 t).deriv
  have hy2 : HasDerivAt (fun t => deriv w (u t) * (-α * u t))
      ((deriv (deriv w) (u z) * (-α * u z)) * (-α * u z) +
        deriv w (u z) * (-α * (-α * u z))) z := by
    have h1 : HasDerivAt (fun t => deriv w (u t))
        (deriv (deriv w) (u z) * (-α * u z)) z :=
      (hw' (u z)).hasDerivAt.comp z (hu z)
    have h2 : HasDerivAt (fun t => -α * u t) (-α * (-α * u z)) z :=
      (hu z).const_mul (-α)
    exact h1.mul h2
  have hdyz : deriv (fun s => w (u s)) z = deriv w (u z) * (-α * u z) :=
    (hy1 z).deriv
  have hddyz : deriv (deriv (fun s => w (u s))) z =
      (deriv (deriv w) (u z) * (-α * u z)) * (-α * u z) +
        deriv w (u z) * (-α * (-α * u z)) := by
    rw [hdy]
    exact hy2.deriv
  change (1 - m ^ 2 * u z) * deriv (deriv (fun s => w (u s))) z +
      (4 * (Real.pi : ℂ) * Complex.I * m * u z - 1 / h) * deriv (fun s => w (u s)) z +
      (1 / (4 * h ^ 2) + 4 * (Real.pi : ℂ) ^ 2 * ω ^ 2 * u z) * w (u z) = _
  rw [hdyz, hddyz]
  ring
