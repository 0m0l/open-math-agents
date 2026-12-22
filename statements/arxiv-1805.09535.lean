import Mathlib

/-!
# Independent systems of three-variable word equations

The Culik–Karhumäki conjecture on systems with a nonperiodic solution, as stated
by Dirk Nowotka and Aleksi Saarela in *An Optimal Bound on the Solution Sets
of One-Variable Word Equations and its Consequences*, §2, after Example 2.
Source: https://arxiv.org/pdf/1805.09535#page=3

The variables generate a free monoid. Each side of an equation uses only those
variables. A substitution into words over the alphabet Γ can assign the empty
word to a variable.
-/

namespace OMA.S_arxiv_1805_09535

/-- A substitution solves an equation when it gives both sides the same word. -/
def Solves {Γ : Type} (h : FreeMonoid (Fin 3) →* FreeMonoid Γ)
    (e : FreeMonoid (Fin 3) × FreeMonoid (Fin 3)) : Prop :=
  h e.1 = h e.2

/-- An independent system on three variables with a common nonperiodic
solution has at most two equations. -/
theorem main :
    ∀ (Γ : Type) (S : Set (FreeMonoid (Fin 3) × FreeMonoid (Fin 3))),
      (∀ e ∈ S, ∃ h : FreeMonoid (Fin 3) →* FreeMonoid Γ,
        (∀ f ∈ S, f ≠ e → Solves h f) ∧ ¬ Solves h e) →
      (∃ h : FreeMonoid (Fin 3) →* FreeMonoid Γ, (∀ e ∈ S, Solves h e) ∧
        ¬ ∃ p : FreeMonoid Γ, ∀ i : Fin 3, ∃ k : ℕ, h (FreeMonoid.of i) = p ^ k) →
      S.encard ≤ 2 := by
  sorry

end OMA.S_arxiv_1805_09535
