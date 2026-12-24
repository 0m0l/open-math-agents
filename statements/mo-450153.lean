import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Basic

/-!
# The derivative of the species of cyclic orders is the species of linear orders

Source: https://mathoverflow.net/questions/450153, question body ("The derivative of a
combinatorial species $S : \mathrm{core}(\mathrm{FinSet}) \to \mathrm{core}(\mathrm{FinSet})$
is given by $S'[N] = S[N \sqcup 1]$. ... If one builds a cyclic order with one vertex being
a 'hole', this can be identified with a linear order on the rest of the vertices. One says
that the species of linear orders is the derivative of the species of cyclic orders.").

We represent linear orders on a finite type `α` of cardinality `n` as bijections `α ≃ Fin n`,
and cyclic orders on `Option α` (`α ⊔ 1`) as bijections `Option α ≃ ZMod (n + 1)` modulo
cyclic shifts `e ↦ (x ↦ e x + c)`. Both carry the natural `Equiv.Perm α`-action by
precomposition with `σ⁻¹` (acting as the identity on `none`). We state that there is an
`Equiv.Perm α`-equivariant bijection between `CyclicOrder α n` and `α ≃ Fin n`.

Credit: @yhay81

Not stated here: universal characterizations of the augmented simplex category or Connes'
cycle category `Λ`.
-/

namespace OMA.S_mo_450153

def cyclicRel (α : Type) (n : ℕ) (e₁ e₂ : Option α ≃ ZMod (n + 1)) : Prop :=
  ∃ c : ZMod (n + 1), ∀ x : Option α, e₂ x = e₁ x + c

def cyclicSetoid (α : Type) (n : ℕ) : Setoid (Option α ≃ ZMod (n + 1)) where
  r := cyclicRel α n
  iseqv :=
    { refl := fun e => ⟨0, fun x => (add_zero (e x)).symm⟩
      symm := fun ⟨c, hc⟩ => ⟨-c, fun x => by rw [hc x, add_neg_cancel_right]⟩
      trans := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
        ⟨c₁ + c₂, fun x => by rw [h₂ x, h₁ x, add_assoc]⟩ }

def CyclicOrder (α : Type) (n : ℕ) : Type :=
  Quotient (cyclicSetoid α n)

def actCyclic {α : Type} {n : ℕ} (σ : Equiv.Perm α) :
    CyclicOrder α n → CyclicOrder α n :=
  Quotient.map (fun e => (Equiv.optionCongr σ.symm).trans e)
    (fun _ _ ⟨c, hc⟩ => ⟨c, fun x => hc _⟩)

def actLinear {α : Type} {n : ℕ} (σ : Equiv.Perm α) (f : α ≃ Fin n) : α ≃ Fin n :=
  σ.symm.trans f

theorem main :
    ∀ (α : Type) (n : ℕ),
      ∃ Φ : CyclicOrder α n ≃ (α ≃ Fin n),
        ∀ (σ : Equiv.Perm α) (q : CyclicOrder α n),
          Φ (actCyclic σ q) = actLinear σ (Φ q) := by
  sorry

end OMA.S_mo_450153
