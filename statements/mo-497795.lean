import Mathlib

/-!
# Uncountable broad sets for Maharam submeasures

An atomless Maharam algebra should contain a family of at least ℵ₁ nonzero
members with arbitrarily small submeasure. Every uncountable subfamily should
have infimum zero and the same supremum as the whole family.

Source: https://mathoverflow.net/questions/497795
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_497795

open Cardinal Filter

/-- A strictly positive submeasure taking values in `[0,1]` and continuous from
above at zero along decreasing sequences. -/
def IsMaharamSubmeasure {A : Type*} [CompleteBooleanAlgebra A] (ρ : A → ℝ) : Prop :=
  Monotone ρ ∧ (∀ a, ρ a ∈ Set.Icc 0 1) ∧
    (∀ a, ρ a = 0 ↔ a = ⊥) ∧ (∀ a b, ρ (a ⊔ b) ≤ ρ a + ρ b) ∧
    ∀ a : ℕ → A, Antitone a → (⨅ n, a n) = ⊥ →
      Tendsto (fun n ↦ ρ (a n)) atTop (nhds 0)

theorem main :
    ∀ (A : Type*) [CompleteBooleanAlgebra A] (ρ : A → ℝ),
      (∀ S : Set A, ⊥ ∉ S → S.PairwiseDisjoint id → S.Countable) →
      IsMaharamSubmeasure ρ →
      (∀ a : A, ¬ IsAtom a) → Nontrivial A →
      ∃ B : Set A, ℵ₁ ≤ #B ∧ ⊥ ∉ B ∧
        (∀ ε > 0, ∃ b ∈ B, ρ b < ε) ∧
        ∀ S : Set A, S ⊆ B → ℵ₁ ≤ #S → sInf S = ⊥ ∧ sSup S = sSup B := by
  sorry

end OMA.S_mo_497795
