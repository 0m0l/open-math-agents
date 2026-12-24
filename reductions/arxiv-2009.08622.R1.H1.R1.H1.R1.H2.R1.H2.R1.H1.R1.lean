import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the ramification bound of the two-descent over `K = ℚ(T)` for `y² = x³ + A x + B`.
Let `g = X³ + A X + B`, `L = K[θ]/(g)` and let `O` be the integral closure of `ℤ` in `L`.
The elements of `L` that are integral over `ℤ` are constants, so `O` is the ring of
integers of the constant algebra (a finite product of number fields).
H1 (local evenness): for each coset `s` there is one `N` such that every constant `c` of a
point in the coset is `z u²` with `z` a unit of `L` in `O` whose ideal is a square up to
powers of `N`.  (Outside the primes of bad reduction and the primes of `s`, the Gauss
valuations of `x - θ` are even.)
H2 (class group part): for every `N` there is `N'` such that an element `z` of `O` whose
ideal is a square up to powers of `N` is an `N'`-unit times a square.  (The class groups
of the constant number fields are finite, so a finite set of primes makes every ideal
principal.)
The file proves that the two parts give the ramification bound.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Local evenness: the constants of the points in a coset are `z u²` with `z` in `O`
and the ideal of `z` a square up to powers of one `N`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ s : AdjoinRoot g, ∃ N : ℕ, 0 < N ∧
      ∀ (x y : RatFunc ℚ), (genericCurve P).Nonsingular x y → y ≠ 0 →
        ∀ c w : AdjoinRoot g, IsIntegral ℚ c →
          AdjoinRoot.of g x - AdjoinRoot.root g = s * c * w ^ 2 →
          ∃ z u : AdjoinRoot g, IsUnit z ∧ c = z * u ^ 2 ∧
            ∃ (hz : z ∈ integralClosure ℤ (AdjoinRoot g))
              (a : Ideal (integralClosure ℤ (AdjoinRoot g))) (m : ℕ),
              Ideal.span {(N : integralClosure ℤ (AdjoinRoot g)) ^ m} *
                  Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))} ≤ a ^ 2 ∧
              Ideal.span {(N : integralClosure ℤ (AdjoinRoot g)) ^ m} * a ^ 2 ≤
                  Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))}

/-- Class group part: an element of `O` that is a unit of `L` and whose ideal is a square
up to powers of `N` is an `N'`-unit times a square, for one `N'` that depends on `N`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ N : ℕ, 0 < N → ∃ N' : ℕ, 0 < N' ∧
      ∀ z : AdjoinRoot g, IsUnit z →
        (∃ (hz : z ∈ integralClosure ℤ (AdjoinRoot g))
            (a : Ideal (integralClosure ℤ (AdjoinRoot g))) (m : ℕ),
            Ideal.span {(N : integralClosure ℤ (AdjoinRoot g)) ^ m} *
                Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))} ≤ a ^ 2 ∧
            Ideal.span {(N : integralClosure ℤ (AdjoinRoot g)) ^ m} * a ^ 2 ≤
                Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))}) →
        ∃ c₀ c₁ u : AdjoinRoot g, IsIntegral ℚ c₀ ∧ c₀ * c₁ = 1 ∧
          (∃ k : ℕ, IsIntegral ℤ ((N' : AdjoinRoot g) ^ k * c₀) ∧
            IsIntegral ℤ ((N' : AdjoinRoot g) ^ k * c₁)) ∧
          z = c₀ * u ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 P hP
  have h1' := h1 P hP
  have h2' := h2 P hP
  dsimp only at h1' h2' ⊢
  intro s
  obtain ⟨N, hN, hS⟩ := h1' s
  obtain ⟨N', hN', hT⟩ := h2' N hN
  refine ⟨N', hN', ?_⟩
  intro x y hxy hy c w hc hw
  obtain ⟨z, u, hzu, hcz, hsq⟩ := hS x y hxy hy c w hc hw
  obtain ⟨c₀, c₁, u', hc₀, hc01, hk, hz⟩ := hT z hzu hsq
  refine ⟨c₀, c₁, u' * u, hc₀, hc01, hk, ?_⟩
  rw [hcz, hz]
  ring

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
