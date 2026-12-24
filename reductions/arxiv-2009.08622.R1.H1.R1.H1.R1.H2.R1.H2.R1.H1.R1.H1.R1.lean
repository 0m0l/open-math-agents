import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the local evenness statement of the two-descent over `K = ℚ(T)` for
`y² = x³ + A x + B`.  Let `g = X³ + A X + B`, `L = K[θ]/(g)` and let `O` be the integral
closure of `ℤ` in `L` (the ring of integers of the constant algebra, a finite product of
rings of integers of number fields).
H1 (evenness at each good prime): for each coset `s` there is one `N` such that for every
constant `c` of a point in the coset and every prime `p` that does not divide `N`, `c` is
`z u²` with `z` in `O` and `z` a unit modulo `p`.  (This is the statement that the valuations
of `c` at the primes of `O` over `p` are even; it comes from the Gauss valuations of `x - θ`
at the places of good reduction.)
H2 (local to global): a constant `c` that is a unit of `L` and is a `p`-unit times a square
for every prime `p` that does not divide `N` is `z u²` with `z` in `O` and the ideal of `z` a
square up to powers of `N`.  (In the Dedekind factors of `O`, take `z = d² c` with `d` an
integer that clears the denominators of `c`; its valuations outside `N` are even.)
The file proves that the two parts give local evenness; the main step is that `c` is a unit
of `L`, because `x - θ` is a unit of `L` for an affine point with `y ≠ 0`.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Evenness at each good prime: the constants of the points in a coset are `p`-units times
squares in `O`, for every prime `p` that does not divide one `N`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ s : AdjoinRoot g, ∃ N : ℕ, 0 < N ∧
      ∀ (x y : RatFunc ℚ), (genericCurve P).Nonsingular x y → y ≠ 0 →
        ∀ c w : AdjoinRoot g, IsIntegral ℚ c →
          AdjoinRoot.of g x - AdjoinRoot.root g = s * c * w ^ 2 →
          ∀ p : ℕ, p.Prime → ¬ p ∣ N →
            ∃ z u : AdjoinRoot g, c = z * u ^ 2 ∧
              ∃ (hz : z ∈ integralClosure ℤ (AdjoinRoot g))
                (t r : integralClosure ℤ (AdjoinRoot g)),
                (⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g)) * t +
                  (p : integralClosure ℤ (AdjoinRoot g)) * r = 1

/-- Local to global: a constant unit that is a `p`-unit times a square for every prime `p`
that does not divide `N` is `z u²` with `z` in `O` and the ideal of `z` a square up to
powers of `N`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ N : ℕ, 0 < N → ∀ c : AdjoinRoot g, IsIntegral ℚ c → IsUnit c →
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        ∃ z u : AdjoinRoot g, c = z * u ^ 2 ∧
          ∃ (hz : z ∈ integralClosure ℤ (AdjoinRoot g))
            (t r : integralClosure ℤ (AdjoinRoot g)),
            (⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g)) * t +
              (p : integralClosure ℤ (AdjoinRoot g)) * r = 1) →
      ∃ z u : AdjoinRoot g, IsUnit z ∧ c = z * u ^ 2 ∧
        ∃ (hz : z ∈ integralClosure ℤ (AdjoinRoot g))
          (a : Ideal (integralClosure ℤ (AdjoinRoot g))) (m : ℕ),
          Ideal.span {(N : integralClosure ℤ (AdjoinRoot g)) ^ m} *
              Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))} ≤ a ^ 2 ∧
          Ideal.span {(N : integralClosure ℤ (AdjoinRoot g)) ^ m} * a ^ 2 ≤
              Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))}

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 P hP
  have h1' := h1 P hP
  have h2' := h2 P hP
  dsimp only at h1' h2' ⊢
  intro s
  obtain ⟨N, hN, hS⟩ := h1' s
  refine ⟨N, hN, ?_⟩
  intro x y hxy hy c w hc hw
  obtain ⟨e, he⟩ := OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1.sub_root_unit P x y hxy hy
  rw [hw] at he
  have hu : IsUnit c := IsUnit.of_mul_eq_one (s * w ^ 2 * e) (by linear_combination he)
  exact h2' N hN c hc hu (hS x y hxy hy c w hc hw)

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
