import Mathlib

namespace OMA.S_mo_515454

/-- Canonical representatives of the 2-torsion group `J[2]` of the Jacobian of a genus 3
    hyperelliptic curve: even-cardinality subsets of the 8 Weierstrass points not containing `0`. -/
def J2 : Finset (Finset (Fin 8)) :=
  Finset.univ.filter (fun s : Finset (Fin 8) => Even s.card ∧ (0 : Fin 8) ∉ s)

/-- Membership in the symmetric theta divisor `Θ ∩ J[2]`: represented by a subset of size `≤ 2`
    up to complement (i.e. `s.card ∈ {0, 2, 6}`). -/
abbrev inTheta (s : Finset (Fin 8)) : Prop :=
  s.card ≤ 2 ∨ 6 ≤ s.card

/-- For a genus 3 complex hyperelliptic curve, the maximal number of points of exact order 2
    in `J[2]` lying on a `J[2]`-translate of the theta divisor is 29. -/
theorem main :
    (∀ a ∈ J2, (J2.filter (fun x => x ≠ ∅ ∧ inTheta (symmDiff x a))).card ≤ 29) ∧
    (∃ a ∈ J2, (J2.filter (fun x => x ≠ ∅ ∧ inTheta (symmDiff x a))).card = 29) := by
  sorry

end OMA.S_mo_515454
