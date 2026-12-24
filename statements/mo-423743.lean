import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp

/-!
Source: https://mathoverflow.net/questions/423743
Credit: @Kay0k1

Local smoothness obstruction for flat conic bundle models. Consider
the diagonal equation X² + aY² + bZ² = 0 over a smooth complex base,
with A and B the lists of first partial derivatives of a and b at
the base point. The chart Y or Z nonzero is monic in X and these
charts cover the conic, so this ansatz is flat. We classify exactly
when its total space passes the projective Jacobian test at the fibre.

The two augmented columns (a,0,A) and (0,b,B) must be independent.
In particular along a double line the two coefficient differentials
must be independent, while at a rank-two fibre only the vanishing
coefficient needs nonzero differential. We divide the vertical partials
by two and require square roots in the field. This is a local model
criterion, not a global birational existence theorem.
-/

namespace OMA.S_mo_423743

def RegularFibreLocus {K I : Type} [Field K] (a b : K) (A B : I → K) : Prop :=
  ∀ x y z : K, x^2 + a*y^2 + b*z^2 = 0 →
    x = 0 → a*y = 0 → b*z = 0 → (∀ i, A i*y^2 + B i*z^2 = 0) →
    x = 0 ∧ y = 0 ∧ z = 0

theorem main :
    ∀ (K I : Type) [Field K], (∀ c : K, ∃ t : K, t^2 = c) →
    ∀ (a b : K) (A B : I → K), RegularFibreLocus a b A B ↔
      ∀ u v : K, a*u = 0 → b*v = 0 → (∀ i, A i*u + B i*v = 0) →
        u = 0 ∧ v = 0 := by
  sorry

end OMA.S_mo_423743
