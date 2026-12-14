import Mathlib

/-!
https://mathoverflow.net/questions/466096 asks for a Hölder estimate on
the entire Lyons signature in terms of the original weakly geometric
rough path. We use the Carnot-Carathéodory distances specified in the
discussion. A ball bound at level N means that all word integrals up to
length N can be realized by horizontal paths with length arbitrarily
close to the bound. Continuous velocities on the unit parameter interval
give the usual distance, equivalently the infimum over piecewise smooth
horizontal paths. Word coordinates are recorded with the last integration
letter first.

We use the smooth approximation description of the canonical lift.
The full family of increments is the coordinatewise limit of signatures
of differentiable paths whose velocities are continuous and whose
base-level Hölder norms are uniformly bounded. In finite dimensions
weakly geometric Hölder rough paths admit these approximations, with
convergence in every smaller Hölder exponent. Passing to each finite
level gives the Lyons lift. The norm at infinite level is the supremum
of the finite-level norms. We time-rescale the interval under comparison
to the unit interval, which scales both Hölder seminorms by the same
factor.

The MathOverflow discussion suggests an affirmative bound but leaves the
passage to Carnot-Carathéodory norms unresolved.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_466096

open Filter Set MeasureTheory
open scoped Topology Interval

abbrev Vel (d : ℕ) := ℝ → Fin d → ℝ
abbrev Family (d : ℕ) := ℝ → ℝ → List (Fin d) → ℝ

noncomputable def signature {d : ℕ} (v : Vel d) (s t : ℝ) : List (Fin d) → ℝ
  | [] => 1
  | i :: w => ∫ r in s..t, signature v s r w * v r i

noncomputable def speed {d : ℕ} (v : Fin d → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

def CCLe {d : ℕ} (N : ℕ) (a : List (Fin d) → ℝ) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ v : Vel d, Continuous v ∧ (∫ r in (0 : ℝ)..1, speed (v r)) ≤ R + ε ∧
    ∀ w, w.length ≤ N → signature v 0 1 w = a w

def HolderBound {d : ℕ} (N : ℕ) (α K : ℝ) (S : Family d) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → CCLe N (S s t) (K * (t-s) ^ α)

def IsLift {d : ℕ} (α : ℝ) (S : Family d) : Prop :=
  ∃ (v : ℕ → Vel d) (B : ℝ), (∀ j, Continuous (v j)) ∧
    (∀ j, HolderBound ⌊α⁻¹⌋₊ α B (signature (v j))) ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ w,
      Tendsto (fun j => signature (v j) s t w) atTop (𝓝 (S s t w))

theorem main : ∀ (d : ℕ) (α : ℝ), 0 < α → α ≤ 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Family d) (K : ℝ), 0 ≤ K → IsLift α S →
      HolderBound ⌊α⁻¹⌋₊ α K S → ∀ N, HolderBound N α (C*K) S := by
  sorry

end OMA.S_mo_466096
