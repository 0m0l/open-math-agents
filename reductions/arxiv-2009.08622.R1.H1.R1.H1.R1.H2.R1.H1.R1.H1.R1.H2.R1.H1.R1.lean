import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the ideal class part (finite two-torsion of the Picard group of `O[1/d]`)
by the number of roots of `g = X³ + A X + B` in `K = ℚ(T)`.
H1 (no root): `g` is irreducible, `L = K[θ]/(g)` is a cubic field and `O` is a Dedekind domain.
H2 (one root): `E` has one rational point of order two; `L` is `K` times a quadratic field.
H3 (two or more roots, so three since `Δ ≠ 0`): full rational two-torsion; `L` is `K³`,
`O` is `ℚ[T]³` and every ideal is principal.
The file proves that the three cases give the ideal class part.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- No root of `g` in `K`: the cubic field case. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots = 0 →
    ∀ d : ℚ[X], d ≠ 0 → ∃ S : Finset (Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
      ∀ (z : integralClosure ℚ[X] (AdjoinRoot g)) (a : Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
        IsUnit (z : AdjoinRoot g) →
        (∃ m : ℕ, Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * Ideal.span {z} ≤ a ^ 2 ∧
          Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * a ^ 2 ≤ Ideal.span {z}) →
        ∃ b ∈ S, ∃ f h : integralClosure ℚ[X] (AdjoinRoot g),
          IsUnit (f : AdjoinRoot g) ∧ IsUnit (h : AdjoinRoot g) ∧
          ∃ m : ℕ, Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * (Ideal.span {f} * a) ≤
              Ideal.span {h} * b ∧
            Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * (Ideal.span {h} * b) ≤
              Ideal.span {f} * a

/-- One root of `g` in `K`: one rational point of order two. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    Multiset.card g.roots = 1 →
    ∀ d : ℚ[X], d ≠ 0 → ∃ S : Finset (Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
      ∀ (z : integralClosure ℚ[X] (AdjoinRoot g)) (a : Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
        IsUnit (z : AdjoinRoot g) →
        (∃ m : ℕ, Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * Ideal.span {z} ≤ a ^ 2 ∧
          Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * a ^ 2 ≤ Ideal.span {z}) →
        ∃ b ∈ S, ∃ f h : integralClosure ℚ[X] (AdjoinRoot g),
          IsUnit (f : AdjoinRoot g) ∧ IsUnit (h : AdjoinRoot g) ∧
          ∃ m : ℕ, Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * (Ideal.span {f} * a) ≤
              Ideal.span {h} * b ∧
            Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * (Ideal.span {h} * b) ≤
              Ideal.span {f} * a

/-- Two or more roots of `g` in `K`: full rational two-torsion. -/
def H3 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    2 ≤ Multiset.card g.roots →
    ∀ d : ℚ[X], d ≠ 0 → ∃ S : Finset (Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
      ∀ (z : integralClosure ℚ[X] (AdjoinRoot g)) (a : Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
        IsUnit (z : AdjoinRoot g) →
        (∃ m : ℕ, Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * Ideal.span {z} ≤ a ^ 2 ∧
          Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * a ^ 2 ≤ Ideal.span {z}) →
        ∃ b ∈ S, ∃ f h : integralClosure ℚ[X] (AdjoinRoot g),
          IsUnit (f : AdjoinRoot g) ∧ IsUnit (h : AdjoinRoot g) ∧
          ∃ m : ℕ, Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * (Ideal.span {f} * a) ≤
              Ideal.span {h} * b ∧
            Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * (Ideal.span {h} * b) ≤
              Ideal.span {f} * a

theorem main : H1 → H2 → H3 →
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 P hP g
  by_cases h0 : g.roots = 0
  · exact h1 P hP h0
  · by_cases hc : Multiset.card g.roots = 1
    · exact h2 P hP hc
    · have hpos : 0 < Multiset.card g.roots := Multiset.card_pos.mpr h0
      exact h3 P hP (show 2 ≤ Multiset.card g.roots by omega)

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
