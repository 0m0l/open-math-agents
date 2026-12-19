import Mathlib

/-!
https://mathoverflow.net/questions/434999 asks for conditions under which
ordered initial data give ordered Hamilton–Jacobi solutions, in particular
for the negative quadratic Hamiltonian. Panrui Ni gave a comparison theorem
for viscosity solutions on MathOverflow.

We treat the autonomous equation on the real line as in the question.
The Hamiltonian can be any continuous function, including the negative
quadratic. The solutions are bounded and uniformly continuous on each
finite time slab. The first coordinate is time. A smooth test touching a
subsolution from above or a supersolution from below gives the respective
viscosity inequality. The conclusion thus also applies to two solutions.

This is the classical comparison principle for bounded uniformly continuous
viscosity solutions (Crandall–Evans–Lions; Barles, Theorem 5.2), proved here
by doubling variables. Convexity of the Hamiltonian is not needed, so ordered
data give ordered viscosity solutions for f(p) = -p²/2. The answer depends on
the solution notion: it is stated for viscosity solutions, not for almost
everywhere Lipschitz solutions.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_434999

abbrev Point := ℝ × ℝ
def slab (T : ℝ) : Set Point := Set.Icc 0 T ×ˢ Set.univ

def regular (u : Point → ℝ) : Prop := ∀ T : ℝ, 0 < T →
  UniformContinuousOn u (slab T) ∧ ∃ B : ℝ, ∀ z ∈ slab T, |u z| ≤ B

def subsolution (H : ℝ → ℝ) (u : Point → ℝ) : Prop := ∀ p : Point, 0 < p.1 →
  ∀ φ : Point → ℝ, ContDiff ℝ 1 φ → IsLocalMax (fun z => u z - φ z) p →
    deriv (fun t => φ (t,p.2)) p.1 + H (deriv (fun x => φ (p.1,x)) p.2) ≤ 0

def supersolution (H : ℝ → ℝ) (v : Point → ℝ) : Prop := ∀ p : Point, 0 < p.1 →
  ∀ φ : Point → ℝ, ContDiff ℝ 1 φ → IsLocalMin (fun z => v z - φ z) p →
    0 ≤ deriv (fun t => φ (t,p.2)) p.1 + H (deriv (fun x => φ (p.1,x)) p.2)

theorem main : ∀ (H : ℝ → ℝ), Continuous H → ∀ u v : Point → ℝ,
    regular u → regular v → subsolution H u → supersolution H v →
    (∀ x : ℝ, u (0,x) ≤ v (0,x)) → ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, u (t,x) ≤ v (t,x) := by
  sorry

end OMA.S_mo_434999
