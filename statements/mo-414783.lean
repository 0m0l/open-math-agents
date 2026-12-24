import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/414783
Credit: @Kay0k1

Finite reconstruction of infinite puncture sets with one matched puncture
and finite ambiguity at two others. Put the matched points at infinity in
the two projective lines. Projectivities respecting this mark are exactly
the affine maps with nonzero slope. S and T are the other punctures.

Suppose each pair of finite subconfigurations can be extended to matching
finite configurations, with the images of two fixed distinct punctures
constrained to finite lists. No compatibility of the matches is required.
This is equivalent to global projective equivalence respecting the lists.
In particular the lists can be finite Galois orbits. The result concerns
the geometric gluing step, not extraction of finite matches from etale data.
-/

namespace OMA.S_mo_414783

variable {K : Type} [Field K]

def Match (S T : Set K) (A B : Finset K) (m c : K) : Prop :=
  (∀ x ∈ A, m*x+c ∈ T) ∧ ∀ y ∈ B, ∃ x ∈ S, m*x+c = y

theorem main :
    ∀ (K : Type) [Field K] (S T : Set K) (a b : K), a ∈ S → b ∈ S → a ≠ b →
    ∀ U V : Finset K,
    (∀ A B : Finset K, (∀ x ∈ A, x ∈ S) → (∀ y ∈ B, y ∈ T) →
      ∃ m c : K, m ≠ 0 ∧ m*a+c ∈ U ∧ m*b+c ∈ V ∧ Match S T A B m c) ↔
    ∃ m c : K, m ≠ 0 ∧ m*a+c ∈ U ∧ m*b+c ∈ V ∧
      (∀ x ∈ S, m*x+c ∈ T) ∧ ∀ y ∈ T, ∃ x ∈ S, m*x+c = y := by
  sorry

end OMA.S_mo_414783
