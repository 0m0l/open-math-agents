import OMAReductions.R_dales_zelazko_conjecture_R1_H1_R1
import Mathlib

/-!
# Reduction R1.H1.R1.H2.R1 of Dales–Żelazko conjecture (C*-Algebra vs Non-C* Semisimple Split)

Credit: @faddat

Splits `R1.H1.R1.H2` (non-commutative semisimple Dales–Żelazko conjecture) into:
* `H1`: **Unital C*-algebra Dales–Żelazko theorem** (Blecher–Kania 2014) — every unital complex
  C*-algebra in which every maximal left ideal is algebraically finitely generated is
  finite-dimensional over `ℂ`.
* `H2`: Non-commutative semisimple Banach algebras whose norm does not arise from a C*-algebra
  involution (the remaining open semisimple frontier, including weighted Beurling algebras
  `ℓ¹(G, 2^{|g|_S})` on just-infinite branch groups and f.g. infinite simple groups).
-/

namespace OMA.R_dales_zelazko_conjecture_R1_H1_R1_H2_R1

/-- Blecher–Kania theorem (2014): every unital complex C*-algebra in which every maximal left ideal
is algebraically finitely generated is finite-dimensional over `ℂ`. -/
def H1 : Prop :=
  ∀ (A : Type) [CStarAlgebra A],
    (∀ M : Ideal A, M.IsMaximal → M.FG) → Module.Finite ℂ A

/-- Remaining non-C* non-commutative semisimple Dales–Żelazko frontier. -/
def H2 : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    Ring.jacobson A = ⊥ →
    (∃ a b : A, a * b ≠ b * a) →
    (¬ ∃ (s : StarRing A), @CStarRing A _ s ∧ @StarModule ℂ A _ s.toStar _) →
    (∀ M : Ideal A, M.IsMaximal → M.FG) → Module.Finite ℂ A

theorem main : H1 → H2 → OMA.R_dales_zelazko_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 A _ _ _ hss hnc hDZ
  by_cases hcstar : ∃ (s : StarRing A), @CStarRing A _ s ∧ @StarModule ℂ A _ s.toStar _
  · rcases hcstar with ⟨s, hc, hsm⟩
    let _ : StarRing A := s
    let _ : CStarRing A := hc
    let _ : StarModule ℂ A := hsm
    let _ : CStarAlgebra A := CStarAlgebra.mk
    exact h1 A hDZ
  · exact h2 A hss hnc hcstar hDZ

end OMA.R_dales_zelazko_conjecture_R1_H1_R1_H2_R1
