import Mathlib

/-!
# Lima's question about commuting homeomorphisms of the closed disk

Source: R. Kirby, Problems in Low-Dimensional Topology, Problem 2.20 (Lima);
https://aimath.org/~farmer/tmp/kirbyproblems.pdf
MathOverflow discussion by Dejan Govc: https://mathoverflow.net/questions/189236
Credit: @kelanok
-/

namespace OMA.S_mo_189236

/-- The closed unit disk in the complex plane, with its subspace topology. -/
abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)

/-- Do two commuting self-homeomorphisms of the disk exist with no common fixed point? -/
theorem main :
    ∃ f g : Disk ≃ₜ Disk, Function.Commute (f : Disk → Disk) g ∧
      ¬ ∃ x : Disk, f x = x ∧ g x = x := by
  sorry

end OMA.S_mo_189236
