import Mathlib

/-!
# Frobenius characteristic polynomials and Dieudonné modules

Source: https://mathoverflow.net/questions/499072

Over the prime field the two Dieudonné operators on a finite free
ℤp-module are linear, and their product in each order is p. Both
operators in the examples are nilpotent modulo p, so the examples
lie in the connected case of the Dieudonné correspondence.

The first assertion is invariance under isomorphism. The second
exhibits two rank-four modules with the same Frobenius characteristic
polynomial. Frobenius squared is p on the first module and differs
from p by a nonzero off-diagonal block on the second.
-/

namespace OMA.S_mo_499072

abbrev Index := Fin 2 ⊕ Fin 2

def IsDieudonnePair {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (F V : Matrix ι ι ℤ_[p]) : Prop :=
  F * V = (p : ℤ_[p]) • 1 ∧ V * F = (p : ℤ_[p]) • 1 ∧
  ∃ k : ℕ, ∀ i j, (p : ℤ_[p]) ∣ (F ^ k) i j ∧ (p : ℤ_[p]) ∣ (V ^ k) i j

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ (n : ℕ) (F F' : Matrix (Fin n) (Fin n) ℤ_[p])
          (U : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ),
        (U : Matrix (Fin n) (Fin n) ℤ_[p]) * F = F' * (U : Matrix (Fin n) (Fin n) ℤ_[p]) →
        F.charpoly = F'.charpoly) ∧
      (let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := !![0, (p : ℤ_[p]); 1, 0]
       let F₀ : Matrix Index Index ℤ_[p] := Matrix.fromBlocks A 0 0 A
       let F₁ : Matrix Index Index ℤ_[p] := Matrix.fromBlocks A 1 0 A
       let V₁ : Matrix Index Index ℤ_[p] := Matrix.fromBlocks A (-1) 0 A
       IsDieudonnePair F₀ F₀ ∧ IsDieudonnePair F₁ V₁ ∧
       F₀.charpoly = F₁.charpoly ∧
       ¬ ∃ U : (Matrix Index Index ℤ_[p])ˣ,
          (U : Matrix Index Index ℤ_[p]) * F₀ = F₁ * (U : Matrix Index Index ℤ_[p])) := by
  sorry

end OMA.S_mo_499072
