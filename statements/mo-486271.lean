import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Group.Basic

/-!
Source: https://mathoverflow.net/questions/486271
Credit: @Kay0k1

An obstruction at every finite level: a nonzero cusp form cannot have
archimedean action through the determinant. We isolate the argument on
the radical of the maximal parabolic of type (1,n-1). A and B stand for
the real and finite adelic general linear groups, R and S for the real
and finite radical parameters, Q for rational parameters. At each base
point the radical restriction has normalized mean zero. Only the value
of this mean on constants matters; it can be taken on representatives
of a fundamental domain. The finite parameters of rational points are
dense. Real radical elements have determinant one.

In fact invariance under just the conjugates of the real radical forces
vanishing. We give both this criterion and the determinant consequence.
The structural inputs (density, rational invariance, normalized constant
term) are explicit hypotheses; no globalization sufficiency is claimed.
-/

namespace OMA.S_mo_486271

theorem main :
    ∀ (A B D R S Q C : Type) [Group A] [Group B] [Group D]
      [TopologicalSpace S] [TopologicalSpace C] [T2Space C] [Zero C]
      (u : R → A) (v : S → B) (i : Q → R) (j : Q → S)
      (det : A →* D) (mean : (R → S → C) → C) (f : A → B → C),
      DenseRange j → (∀ r, det (u r) = 1) →
      (∀ c, mean (fun _ _ => c) = c) →
      (∀ a b, Continuous (fun s => f a (v s * b))) →
      (∀ q a b, f (u (i q) * a) (v (j q) * b) = f a b) →
      (∀ a b, mean (fun r s => f (u r * a) (v s * b)) = 0) →
      (∃ a b, f a b ≠ 0) →
      (∃ a b r, f (a * (a⁻¹ * u r * a)) b ≠ f a b) ∧
      ¬ (∀ a b x, det x = 1 → f (a * x) b = f a b) := by
  sorry

end OMA.S_mo_486271
