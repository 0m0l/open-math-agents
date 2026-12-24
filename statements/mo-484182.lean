import Mathlib

/-!
# Maximum number of connected components of a smooth degree-`d` surface in `ℝℙ³`

Source: https://mathoverflow.net/questions/484182

The question asks what is known about the maximum number of connected components of a
smooth surface of degree `d` in real projective three-space `ℝℙ³` (part of Hilbert's
16th problem), and whether there is a conjectural optimal upper bound.

The answer states the known upper bound obtained by combining the Smith–Thom and
Comessatti inequalities:
```
b₀(ℝX; ℤ/2ℤ) ≤ (1 / 12) (5 d³ - 18 d² + 25 d)
```
for every smooth projective surface `X` of degree `d` (giving 1, 1, 4, 11, 25 for
`d = 1, 2, 3, 4, 5`; sharpness remains open in general).

We formalize `ℝℙ³` as the quotient of `ℝ⁴ \ {0}` by nonzero real scaling with its
quotient topology, define smoothness over `ℂ` by nonvanishing of the gradient at all
nonzero complex points (equivalent to projective nonsingularity for `d ≥ 1` by Euler's
identity), and state that the real zero locus has finitely many connected components
bounded by `12 · b₀(ℝX) ≤ 5 d³ - 18 d² + 25 d`.
-/

namespace OMA.S_mo_484182

/-- Nonzero vectors in `ℝ⁴`. -/
abbrev NZVec := {x : Fin 4 → ℝ // x ≠ 0}

/-- Projective equivalence on `ℝ⁴ \ {0}` by nonzero real scaling. -/
def rpSetoid : Setoid NZVec where
  r x y := ∃ c : ℝ, c ≠ 0 ∧ ∀ i : Fin 4, y.val i = c * x.val i
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ⟨1, one_ne_zero, fun i => by simp⟩
    · intro x y ⟨c, hc, h⟩
      refine ⟨c⁻¹, inv_ne_zero hc, fun i => ?_⟩
      rw [h i, inv_mul_cancel_left₀ hc]
    · intro x y z ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
      refine ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, fun i => ?_⟩
      rw [h₂ i, h₁ i, mul_assoc]

/-- Real projective three-space `ℝℙ³` with the quotient topology. -/
def RP3 : Type := Quotient rpSetoid

instance : TopologicalSpace RP3 := inferInstanceAs (TopologicalSpace (Quotient rpSetoid))

/-- The real projective zero locus of a polynomial `P ∈ ℝ[x₀, x₁, x₂, x₃]`. -/
def realZeroSet (P : MvPolynomial (Fin 4) ℝ) : Set RP3 :=
  {q : RP3 | ∀ x : NZVec, Quotient.mk rpSetoid x = q → MvPolynomial.eval x.val P = 0}

/-- `P` defines a smooth (nonsingular over `ℂ`) projective surface of degree `d`. -/
def IsSmoothHomogSurface (d : ℕ) (P : MvPolynomial (Fin 4) ℝ) : Prop :=
  P.IsHomogeneous d ∧ P ≠ 0 ∧
    ∀ x : Fin 4 → ℂ, x ≠ 0 →
      ¬ ∀ i : Fin 4,
          MvPolynomial.eval x
            (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap ℝ ℂ) P)) = 0

/-- Smith–Thom + Comessatti upper bound on the number of connected components of a
smooth degree-`d` surface in `ℝℙ³`. -/
theorem main :
    ∀ (d : ℕ) (P : MvPolynomial (Fin 4) ℝ),
      1 ≤ d → IsSmoothHomogSurface d P →
        Finite (ConnectedComponents (realZeroSet P)) ∧
        12 * (Nat.card (ConnectedComponents (realZeroSet P)) : ℤ) ≤
          5 * (d : ℤ) ^ 3 - 18 * (d : ℤ) ^ 2 + 25 * (d : ℤ) := by
  sorry

end OMA.S_mo_484182
