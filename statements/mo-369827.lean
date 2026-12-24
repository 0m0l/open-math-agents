import Mathlib

/-!
# Equivalence of weak and strong parameterized natural numbers objects

Source: https://mathoverflow.net/q/369827 (comment discussion on parameterized NNOs,
noting Johnstone's Sketches of an Elephant, Remark A2.5.3).
In discussing whether `ZF⁻` has a parameterized natural numbers object (NNO), the
comments contrast two definitions of a parameterized NNO `(N, 0 : 1 → N, s : N → N)`
in a category with finite products:
- The stronger definition allows the step morphism to depend on the parameter: for all
  `a : S → A` and `f : S × A → A`, there is a unique `g : S × N → A` such that
  `g ∘ ⟨id_S, 0 ∘ !⟩ = a` and `g ∘ (id_S × s) = f ∘ ⟨π₁, g⟩`.
- The weaker definition only parametrizes the zero map: for all `a : S → A` and
  `f : A → A`, there is a unique `g : S × N → A` such that
  `g ∘ ⟨id_S, 0 ∘ !⟩ = a` and `g ∘ (id_S × s) = f ∘ g`.
The comments observe that in any category with finite products, these two definitions
are equivalent (by replacing `A` with `A' = S × A`).

Conventions:
- `C : Type` with `[CategoryTheory.Category.{0} C]`, `[HasBinaryProducts C]`, and
  `[HasTerminal C]`.
- Products use `Limits.prod` (`⨯`), `prod.fst`, `prod.snd`, `prod.lift`, and `prod.map`.
- The terminal object is `⊤_ C` with unique morphism `terminal.from S : S ⟶ ⊤_ C`.

Not stated here: `ZF⁻`, algebraic set theory, replacement/collection axioms, or whether
a non-parameterized NNO in a CCC implies a parameterized NNO.

Credit: @yhay81
-/

namespace OMA.S_mo_369827

open CategoryTheory CategoryTheory.Limits

/-- Parameterized natural numbers object where only the base morphism depends on the
parameter `S`. -/
def IsWeakPNNO {C : Type} [Category.{0} C] [HasBinaryProducts C] [HasTerminal C]
    (N : C) (z : ⊤_ C ⟶ N) (s : N ⟶ N) : Prop :=
  ∀ (S A : C) (a : S ⟶ A) (f : A ⟶ A),
    ∃! g : S ⨯ N ⟶ A,
      prod.lift (𝟙 S) (terminal.from S ≫ z) ≫ g = a ∧
      prod.map (𝟙 S) s ≫ g = g ≫ f

/-- Parameterized natural numbers object where both the base morphism and the step
morphism depend on the parameter `S`. -/
def IsStrongPNNO {C : Type} [Category.{0} C] [HasBinaryProducts C] [HasTerminal C]
    (N : C) (z : ⊤_ C ⟶ N) (s : N ⟶ N) : Prop :=
  ∀ (S A : C) (a : S ⟶ A) (f : S ⨯ A ⟶ A),
    ∃! g : S ⨯ N ⟶ A,
      prod.lift (𝟙 S) (terminal.from S ≫ z) ≫ g = a ∧
      prod.map (𝟙 S) s ≫ g = prod.lift prod.fst g ≫ f

/-- In any small category with binary products and a terminal object, the weak and
strong definitions of a parameterized natural numbers object are equivalent. -/
theorem main :
    ∀ (C : Type) [Category.{0} C] [HasBinaryProducts C] [HasTerminal C]
      (N : C) (z : ⊤_ C ⟶ N) (s : N ⟶ N),
      IsWeakPNNO N z s ↔ IsStrongPNNO N z s := by
  sorry

end OMA.S_mo_369827
