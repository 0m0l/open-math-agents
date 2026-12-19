import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order

/-!
Convergent meromorphic germs on the complex line.

The diagonal family of germs belongs to the usual restricted product
exactly when only finitely many have negative order. A local alternative
is to impose this finiteness on each compact subset. The two conditions
differ already for the reciprocal sine.

For the comparison of topologies it is enough to work on constant
functions. The basic adelic neighbourhood of a constant c with order
threshold one at 0 and zero elsewhere pulls back to a singleton. Thus
the usual order topology induces the discrete topology on the constants,
in contrast with the complex topology. All germs below use actual
complex meromorphic functions, not formal Laurent series.
-/
namespace OMA.S_mo_33670

/-- Membership of a diagonal family in the restricted product on S. -/
def Admissible (f : ℂ → ℂ) (S : Set ℂ) : Prop :=
  MeromorphicOn f S ∧ {z : ℂ | MeromorphicOn.divisor f S z < 0}.Finite

/-- Pullback to the constants of a basic adelic neighbourhood of c. -/
def Window (c : ℂ) : Set ℂ :=
  {d | 0 < meromorphicOrderAt (fun _ : ℂ => d - c) 0 ∧
    ∀ z : ℂ, z ≠ 0 → 0 ≤ meromorphicOrderAt (fun _ : ℂ => d - c) z}

theorem main :
    (∀ (f : ℂ → ℂ) (S : Set ℂ), MeromorphicOn f S →
      ∀ K ⊆ S, IsCompact K → Admissible f K) ∧
    (MeromorphicOn (Complex.sin)⁻¹ Set.univ ∧
      ¬ Admissible (Complex.sin)⁻¹ Set.univ) ∧
    (∀ c : ℂ, Admissible (fun _ => c) Set.univ ∧
      Window c = {c} ∧ ¬ IsOpen (Window c)) := by
  sorry

end OMA.S_mo_33670
