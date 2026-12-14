import Mathlib.Algebra.Central.Defs
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Maximal subfields with a larger normalizer

Source: https://mathoverflow.net/questions/232975
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This is the normalizer formulation from the edited question for noncommutative
division algebras finite over their center. A maximal subfield is encoded by
an algebra embedding whose image equals its own centralizer.
-/

namespace OMA.S_mo_232975

theorem main :
    ∀ (F D : Type) [Field F] [DivisionRing D] [Algebra F D]
      [Algebra.IsCentral F D] [Module.Finite F D],
      (∃ x y : D, x * y ≠ y * x) →
      ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (ι : K →ₐ[F] D) (u : Dˣ),
        Set.range ι = {x : D | ∀ k : K, x * ι k = ι k * x} ∧
        (u : D) ∉ Set.range ι ∧
        ∀ x : D, x ∈ Set.range ι ↔ (u : D) * x * (↑(u⁻¹) : D) ∈ Set.range ι := by
  sorry

end OMA.S_mo_232975
