import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# A lower-dimensional algebraic topology problem between homology group and fundamental group

Source: https://mathoverflow.net/questions/198920

The question defines a short sequence of groups `A --α--> B --β--> C` to be *fast* if
`ker (β ∘ α) = ker α` and *slow* if `im (β ∘ α) = im β`, and asks whether fastness on `H₁`
implies fastness on `π₁` when the target `C` is trivial (a ball `Ω` with `H₁(Ω) = π₁(Ω) = 0`).
As observed in the comments and answer:
1. When `C` is trivial, fastness of `A → B → C` is equivalent to `α = 1`; dually, when `A`
   is trivial, slowness is equivalent to `β = 1`.
2. Passing to abelianization `H₁ ≅ π₁^{ab}` does not detect fastness: there exist groups
   `A, B` and a homomorphism `α : A →* B` such that the abelianized sequence
   `A^{ab} → B^{ab} → 1` is fast while `A → B → 1` is not fast.
-/

namespace OMA.S_mo_198920

/-- A short sequence of groups `A --α--> B --β--> C` is *fast* if `ker (β ∘ α) = ker α`. -/
def IsFast {A B C : Type} [Group A] [Group B] [Group C]
    (α : A →* B) (β : B →* C) : Prop :=
  (β.comp α).ker = α.ker

/-- A short sequence of groups `A --α--> B --β--> C` is *slow* if `im (β ∘ α) = im β`. -/
def IsSlow {A B C : Type} [Group A] [Group B] [Group C]
    (α : A →* B) (β : B →* C) : Prop :=
  (β.comp α).range = β.range

/-- Characterization of fast/slow sequences with trivial endpoint, and failure of
abelianization to reflect fastness even when `C` is trivial. -/
theorem main :
    (∀ (A B C : Type) [Group A] [Group B] [Group C] [Subsingleton C]
        (α : A →* B) (β : B →* C),
      IsFast α β ↔ ∀ a : A, α a = 1) ∧
    (∀ (A B C : Type) [Group A] [Group B] [Group C] [Subsingleton A]
        (α : A →* B) (β : B →* C),
      IsSlow α β ↔ ∀ b : B, β b = 1) ∧
    (∃ (A B : Type) (_ : Group A) (_ : Group B) (α : A →* B),
      IsFast (Abelianization.map α) (1 : Abelianization B →* Unit) ∧
      ¬ IsFast α (1 : B →* Unit)) := by
  sorry

end OMA.S_mo_198920
