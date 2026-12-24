import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the class group part of the two-descent over `K = ℚ(T)` for `y² = x³ + A x + B`.
Let `g = X³ + A X + B`, `L = K[θ]/(g)` and let `O` be the integral closure of `ℚ[T]` in `L`.
H1 (local part): for a suitable nonzero `d ∈ ℚ[T]` (the bad places), every class `x - θ`
of an affine point with `y ≠ 0` is `z w²` with `z` a unit of `L` that is integral over
`ℚ[T]`, and the ideal `z O` is the square of an ideal of `O` up to powers of `d`.
Write `x = a / e²` in lowest terms; then `z = a - e² θ` has even valuation at every
prime of `O` that does not divide `d`, since its norm is `b²` and its conjugates are
coprime outside the discriminant.
H2 (Picard part): for every nonzero `d`, the units `z` of `L` integral over `ℚ[T]` whose
ideal is a square up to powers of `d` lie in finitely many classes modulo `d`-units and
squares (the two-torsion of the Picard group of `O[1/d]` is finite).
The file proves that the two parts give the class group part.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Local part: `x - θ = z w²` with `z` an integral unit whose ideal is a square up to `d`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∃ d : ℚ[X], d ≠ 0 ∧
      ∀ (x y : RatFunc ℚ), (genericCurve P).Nonsingular x y → y ≠ 0 →
        ∃ z w : AdjoinRoot g, IsUnit z ∧
          AdjoinRoot.of g x - AdjoinRoot.root g = z * w ^ 2 ∧
          ∃ (hz : z ∈ integralClosure ℚ[X] (AdjoinRoot g))
            (a : Ideal (integralClosure ℚ[X] (AdjoinRoot g))) (m : ℕ),
            Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} *
                Ideal.span {(⟨z, hz⟩ : integralClosure ℚ[X] (AdjoinRoot g))} ≤ a ^ 2 ∧
            Ideal.span {algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d ^ m} * a ^ 2 ≤
                Ideal.span {(⟨z, hz⟩ : integralClosure ℚ[X] (AdjoinRoot g))}

/-- Picard part: integral units with square ideal up to `d` are finitely many classes
modulo `d`-units and squares. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ d : ℚ[X], d ≠ 0 → ∃ T : Finset (AdjoinRoot g),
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

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 P hP
  have h1' := h1 P hP
  have h2' := h2 P hP
  dsimp only at h1' h2' ⊢
  classical
  obtain ⟨d, hd, hloc⟩ := h1'
  obtain ⟨T, hT⟩ := h2' d hd
  refine ⟨d, hd, T, ?_⟩
  intro x y hxy hy
  obtain ⟨z, w, hzu, hzw, hsq⟩ := hloc x y hxy hy
  obtain ⟨s, hs, u, v, w', huv, hint, hz⟩ := hT z hzu hsq
  refine ⟨s, hs, u, v, w' * w, huv, hint, ?_⟩
  rw [hzw, hz]
  ring

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
