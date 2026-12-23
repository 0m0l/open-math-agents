import FormalConjectures.Wikipedia.Exponentials
import Mathlib

/-
A second derivative test for a rank-one grid of logarithms.
The motivation for H2 is the algebraic independence of independent
complex logarithms in OpenAI, lean/docs/382.md, commit
0a7d702ba75db81ba09de7600adeefcd637588c1. It suffices to lift rational
linear data at just four logarithms. This file assumes that lifting step.

If w*d = u*v, take a derivation that kills w and is nonzero on u,v.
Its values on all four entries are rational, so applying it twice to
the determinant leaves only 2 D(u) D(v) on the right.
-/

namespace OMA.R_Exponentials_four_exponentials_conjecture_R2

/-- Simultaneous separation of two nonzero classes modulo a rational line. -/
def H1 : Prop :=
  ∀ w u v : ℂ, (∀ q : ℚ, q • w ≠ u) → (∀ q : ℚ, q • w ≠ v) →
    ∃ f : ℂ →ₗ[ℚ] ℚ, f w = 0 ∧ f u ≠ 0 ∧ f v ≠ 0

/-- Derivation interpolation on four logarithms of algebraic numbers. -/
def H2 : Prop :=
  ∀ z : Fin 2 → Fin 2 → ℂ, (∀ i j, IsAlgebraic ℚ (Complex.exp (z i j))) →
    ∀ f : ℂ →ₗ[ℚ] ℚ, ∃ D : Derivation ℚ ℂ ℂ, ∀ i j, D (z i j) = (f (z i j) : ℂ)

lemma second (D : Derivation ℚ ℂ ℂ) (a b : ℂ)
    (ha : D (D a) = 0) (hb : D (D b) = 0) :
    D (D (a * b)) = 2 * D a * D b := by
  simp only [Derivation.leibniz, smul_eq_mul, map_add, ha, hb]
  ring

theorem main : H1 → H2 → type_of% @Exponentials.four_exponentials_conjecture := by
  intro sep liftD x y hx hy
  by_contra! no
  let z := fun i j => x i * y j
  have alg : ∀ i j, IsAlgebraic ℚ (Complex.exp (z i j)) := by
    intro i j
    exact not_not.mp (no i j)
  obtain ⟨nx, ix⟩ := linearIndependent_fin2.mp hx
  obtain ⟨ny, iy⟩ := linearIndependent_fin2.mp hy
  obtain ⟨f, fw, fu, fv⟩ := sep (z 1 1) (z 0 1) (z 1 0)
    (fun q h => ix q (mul_right_cancel₀ ny (by simpa [z, smul_mul_assoc] using h)))
    (fun q h => iy q (mul_left_cancel₀ nx (by simpa [z, mul_smul_comm] using h)))
  obtain ⟨D, hd⟩ := liftD z alg f
  have zero : ∀ i j, D (D (z i j)) = 0 := by
    intro i j
    rw [hd]
    exact D.map_algebraMap (f (z i j))
  have det : z 1 1 * z 0 0 = z 0 1 * z 1 0 := by unfold z; ring
  have eq := congrArg (fun t => D (D t)) det
  rw [second D _ _ (zero 1 1) (zero 0 0), second D _ _ (zero 0 1) (zero 1 0),
    hd, fw, hd, hd, hd] at eq
  have hu : (f (z 0 1) : ℂ) ≠ 0 := by exact_mod_cast fu
  have hv : (f (z 1 0) : ℂ) ≠ 0 := by exact_mod_cast fv
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hu) hv) (by simpa using eq.symm)

end OMA.R_Exponentials_four_exponentials_conjecture_R2
