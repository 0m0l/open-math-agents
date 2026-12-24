import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the one root case of the finite two-torsion of the Picard group of `O[1/d]`.
Here `g = X³ + A X + B` has exactly one root `e` in `K = ℚ(T)`, so `g = (X - e) q` with
`q` an irreducible quadratic, `L = K[θ]/(g)` is `K × K[X]/(q)` and the integral closure
`O` of `ℚ[T]` in `L` is `ℚ[T] × O₂` with `O₂` a Dedekind domain (not a domain itself).
H1 (Picard group of `O`): the ideals `a` of `O` with `a²` principal lie in finitely many
classes modulo principal ideals, that is `Pic(O)[2] = Pic(O₂)[2]` is finite.  This is `d = 1`.
H2 (localization): finiteness of `Pic(O)[2]` gives finiteness of `Pic(O[1/d])[2]` for every
nonzero `d`, by the argument of the cubic case applied in each factor.
The file proves that the two parts give the one root case.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Picard group of `O`: in the one root case `Pic(O)[2]` is finite. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    Multiset.card g.roots = 1 →
    ∃ S : Finset (Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
      ∀ (z : integralClosure ℚ[X] (AdjoinRoot g)) (a : Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
        IsUnit (z : AdjoinRoot g) → a ^ 2 = Ideal.span {z} →
        ∃ b ∈ S, ∃ f h : integralClosure ℚ[X] (AdjoinRoot g),
          IsUnit (f : AdjoinRoot g) ∧ IsUnit (h : AdjoinRoot g) ∧
          Ideal.span {f} * a = Ideal.span {h} * b

/-- Localization: finite `Pic(O)[2]` gives finite `Pic(O[1/d])[2]` for every nonzero `d`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    Multiset.card g.roots = 1 →
    ∀ S₀ : Finset (Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
      (∀ (z : integralClosure ℚ[X] (AdjoinRoot g)) (a : Ideal (integralClosure ℚ[X] (AdjoinRoot g))),
        IsUnit (z : AdjoinRoot g) → a ^ 2 = Ideal.span {z} →
        ∃ b ∈ S₀, ∃ f h : integralClosure ℚ[X] (AdjoinRoot g),
          IsUnit (f : AdjoinRoot g) ∧ IsUnit (h : AdjoinRoot g) ∧
          Ideal.span {f} * a = Ideal.span {h} * b) →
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

theorem main : H1 → H2 →
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 P hP g h0 d hd
  obtain ⟨S₀, hS₀⟩ := h1 P hP h0
  exact h2 P hP h0 S₀ hS₀ d hd

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
