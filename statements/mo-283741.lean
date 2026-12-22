import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
Use the differential-character / differential-cocycle model of the
isomorphism class of a circle bundle gerbe with connection.

For the question take C3,C4 to be smooth singular chains, ι the smooth
2-simplices, Z the subgroup of 2-cycles, b and u the boundary maps,
I(c) = ∫_c A ∧ dA. The hypotheses on I are precisely closedness at
chain level (Stokes) and integral periods as in the question. We work for
arbitrary such integration cochains, with no curvature exactness assumption.

The holonomy is integration modulo one on boundaries, extended by
divisibility. Lifting its values on individual 2-simplices to the reals gives
a real cochain r and an integral 3-cocycle w = I - δr. Thus (w,r,A ∧ dA)
is a degree-three differential cocycle. The last assertion identifies the
entire ambiguity in holonomy with characters of H₂. This is a construction
up to isomorphism, not a distinguished choice of local trivializations.
-/
namespace OMA.S_mo_283741
abbrev T := AddCircle (1 : ℝ)

theorem main :
    ∀ (ι C3 C4 : Type) [AddCommGroup C3] [AddCommGroup C4]
      (Z : AddSubgroup (ι →₀ ℤ)) (b : C3 →+ Z) (u : C4 →+ C3) (I : C3 →+ ℝ),
      (∀ y, b (u y) = 0) → (∀ y, I (u y) = 0) →
      (∀ x, b x = 0 → ∃ n : ℤ, (n : ℝ) = I x) →
      ∃ (h : Z →+ T) (r : (ι →₀ ℤ) →+ ℝ) (w : C3 →+ ℤ),
        (∀ x, h (b x) = (I x : T)) ∧
        (∀ z : Z, h z = (r z.val : T)) ∧
        (∀ x, (w x : ℝ) + r (b x).val = I x) ∧
        (∀ y, w (u y) = 0) ∧
        (∀ x, b x = 0 → (w x : ℝ) = I x) ∧
        (∀ k : Z →+ T, (∀ x, k (b x) = (I x : T)) ↔
          ∃! a : (Z ⧸ b.range) →+ T, ∀ z : Z, k z = h z + a (QuotientAddGroup.mk' b.range z)) := by
  sorry
end OMA.S_mo_283741
