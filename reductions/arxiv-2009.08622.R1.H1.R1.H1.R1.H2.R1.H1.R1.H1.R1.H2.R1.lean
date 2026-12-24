import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the Picard part of the two-descent over `K = ℚ(T)` for `y² = x³ + A x + B`.
Let `g = X³ + A X + B`, `L = K[θ]/(g)` and let `O` be the integral closure of `ℚ[T]` in `L`.
Two ideals of `O` are `d`-equivalent when each contains the other up to a
power of `d`; this is equality in `O[1/d]`.
H1 (ideal classes): the ideals `a` of `O` with `a²` equal to a principal ideal `(z)` up to `d`
(`z` a unit of `L`) lie in finitely many classes modulo principal ideals and `d`:
the two-torsion of the Picard group of `O[1/d]` is finite.
H2 (algebra): a finite set of ideal classes gives a finite set of classes of `z`
modulo `d`-units and squares.
The file proves that the two parts give the Picard part.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Ideal classes: the two-torsion of the Picard group of `O[1/d]` is finite. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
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

/-- Algebra: finitely many ideal classes give finitely many classes of `z`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ d : ℚ[X], d ≠ 0 → ∀ S : Finset (Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
      (∀ (z : integralClosure ℚ[X] (AdjoinRoot g)) (a : Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
        IsUnit (z : AdjoinRoot g) →
        (∃ m : ℕ, Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * Ideal.span {z} ≤ a ^ 2 ∧
          Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * a ^ 2 ≤ Ideal.span {z}) →
        ∃ b ∈ S, ∃ f h : integralClosure ℚ[X] (AdjoinRoot g),
          IsUnit (f : AdjoinRoot g) ∧ IsUnit (h : AdjoinRoot g) ∧
          ∃ m : ℕ, Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * (Ideal.span {f} * a) ≤
              Ideal.span {h} * b ∧
            Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * (Ideal.span {h} * b) ≤
              Ideal.span {f} * a) → ∃ T : Finset (AdjoinRoot g),
      ∀ z : AdjoinRoot g, IsUnit z →
        (∃ (hz : z ∈ integralClosure ℚ[X] (AdjoinRoot g))
            (a : Ideal (integralClosure ℚ[X] (AdjoinRoot g))) (m : ℕ),
            Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} *
                Ideal.span {(⟨z, hz⟩ : integralClosure ℚ[X] (AdjoinRoot g))} ≤ a ^ 2 ∧
            Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * a ^ 2 ≤
                Ideal.span {(⟨z, hz⟩ : integralClosure ℚ[X] (AdjoinRoot g))}) →
        ∃ s ∈ T, ∃ u v w : AdjoinRoot g, u * v = 1 ∧
          (∃ k : ℕ, IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * u) ∧
            IsIntegral ℚ[X] (algebraMap ℚ[X] (AdjoinRoot g) d ^ k * v)) ∧
          z = s * u * w ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 P hP
  have h1' := h1 P hP
  have h2' := h2 P hP
  dsimp only at h1' h2' ⊢
  intro d hd
  obtain ⟨S, hS⟩ := h1' d hd
  exact h2' d hd S hS

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
