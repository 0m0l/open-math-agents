import Mathlib.Algebra.Group.Hom.Basic

/-!
Source: https://mathoverflow.net/questions/84980
Credit: @Kay0k1

Split Levi case: exact existence criterion and uniqueness for radical-trivial extensions.
Once a Levi representation extending K is fixed, inflate along the
parabolic projection. For a prescribed Levi action this is the unique
extension killing the radical. No differential compatibility with the
given Lie algebra action or comparison of categories is claimed.
-/

namespace OMA.S_mo_84980

def killsRadical {P L A : Type} [Group P] [Group L] [Group A]
    (q : P →* L) (r : P →* A) : Prop :=
  ∀ p, q p = 1 → r p = 1

theorem main :
    ∀ (K L P A : Type) [Group K] [Group L] [Group P] [Group A]
      (j : K →* L) (s : L →* P) (q : P →* L) (ρ : K →* A),
      (∀ l, q (s l) = l) →
      ((∃ r : P →* A, ∀ k, r (s (j k)) = ρ k) ↔
        (∃ τ : L →* A, ∀ k, τ (j k) = ρ k)) ∧
      (∀ τ : L →* A, (∀ k, τ (j k) = ρ k) →
        ∃! r : P →* A, killsRadical q r ∧ (∀ l, r (s l) = τ l) ∧
          (∀ k, r (s (j k)) = ρ k)) := by
  sorry

end OMA.S_mo_84980
