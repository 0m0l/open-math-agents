import Mathlib

/-!
# Burnside's fixed systems of solutions

Source: https://mathoverflow.net/questions/436325
Credit: @kent234535

Burnside's §263 treats a system as an orbit of a finite group acting linearly
on affine space. We read his equations for rational invariants in polynomial
form: for a chosen presentation (I_i=P_i/Q_i), the equation with target
value (a_i) is (P_i-a_iQ_i=0). A fixed system is an orbit contained in
every such polynomial solution set. Its modern description is an orbit in
the base locus of these equations, the common zero locus of the numerators
and denominators. This locus refers to the chosen presentations. On the
open set where all those denominators are nonzero, the polynomial equations
are the ordinary rational-map fiber equations and have no fixed system in
positive dimension. Algebraic independence is immaterial to identifying
which orbits persist as the parameters vary.
-/

namespace OMA.S_mo_436325

abbrev Space (n : ℕ) := Fin n → ℂ
abbrev CoordinatePoly (n : ℕ) := MvPolynomial (Fin n) ℂ

def solutionSet {n : ℕ} (P Q : Fin n → CoordinatePoly n) (a : Space n) :
    Set (Space n) :=
  {x | ∀ i, MvPolynomial.eval x (P i) = a i * MvPolynomial.eval x (Q i)}

def baseLocus {n : ℕ} (P Q : Fin n → CoordinatePoly n) : Set (Space n) :=
  {x | ∀ i, MvPolynomial.eval x (P i) = 0 ∧ MvPolynomial.eval x (Q i) = 0}

/-- A parameter-independent orbit lies in the base locus, and conversely. -/
theorem main :
    ∀ (n : ℕ) (G : Type) [Group G] [Finite G]
      (ρ : G →* (Space n ≃ₗ[ℂ] Space n))
      (P Q : Fin n → CoordinatePoly n) (x : Space n),
      (∀ a : Space n, (Set.range fun g : G => ρ g x) ⊆ solutionSet P Q a) ↔
        (Set.range fun g : G => ρ g x) ⊆ baseLocus P Q := by
  sorry

end OMA.S_mo_436325
