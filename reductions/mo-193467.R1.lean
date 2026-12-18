import OMAStatements.S_mo_193467

/-!
# Conjunction split of `mo-193467`

The target `main` is a conjunction of 3 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_193467_R1

open Matrix Finset
open OMA.S_mo_193467

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (n : ℕ) (a b c : Vec n), Antitone a → Antitone b → Antitone c →
      (∀ i,0<a i) → (∀ i,0<b i) → (∀ i,0<c i) → strongBounds a b c →
      ((∀ i j,a i=a j) ∨ (∀ i j,b i=b j)) ∧ c=aligned a b ∧ realizes a b c)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (Antitone leftSpec ∧ Antitone rightSpec ∧ Antitone productSpec ∧
      (∀ i,0<leftSpec i) ∧ (∀ i,0<rightSpec i) ∧ (∀ i,0<productSpec i) ∧
      weakBounds leftSpec rightSpec productSpec ∧
      logBounds leftSpec rightSpec productSpec ∧ ¬realizes leftSpec rightSpec productSpec)

/-- The third conjunct of `main`. -/
def H3 : Prop :=
  (∀ (a b c : Vec 2), Antitone a → Antitone b →
      (realizes a b c ↔ c 0*c 1=(a 0*a 1)*(b 0*b 1) ∧
        a 0*b 1+a 1*b 0 ≤ c 0+c 1 ∧ c 0+c 1 ≤ a 0*b 0+a 1*b 1))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_193467.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_mo_193467_R1
