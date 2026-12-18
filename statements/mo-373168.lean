import Mathlib

/-!
# Pair of affine curves intersecting in one point

Source: https://mathoverflow.net/questions/373168
Credit: @para1lel

Ben C's first question asks whether a smooth integral affine plane curve admits another
curve meeting it at a single closed point, and whether the second curve can be smooth.
We state the version asking for a smooth second curve. The source works with maximal
ideals, so the closed point can have a residue field extension of the ground field.
Taking the radical allows arbitrary intersection multiplicity. The source also asks
an exploratory question about classifying the possible divisor class groups.
-/

namespace OMA.S_mo_373168

abbrev PlanePoly (k : Type*) [Field k] := MvPolynomial (Fin 2) k

/-- The hypersurface cut out by `f` is a smooth integral plane curve over `k`. -/
def IsSmoothCurve {k : Type*} [Field k] (f : PlanePoly k) : Prop :=
  Irreducible f ∧ Algebra.Smooth k (PlanePoly k ⧸ Ideal.span {f})

theorem main : ∀ (k : Type*) [Field k] (f : PlanePoly k), IsSmoothCurve f →
    ∃ g : PlanePoly k, IsSmoothCurve g ∧ (Ideal.span {f, g}).radical.IsMaximal := by
  sorry

end OMA.S_mo_373168

