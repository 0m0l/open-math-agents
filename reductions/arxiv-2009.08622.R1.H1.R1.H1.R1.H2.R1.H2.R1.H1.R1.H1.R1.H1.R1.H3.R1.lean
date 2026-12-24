import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the constants step of the two-descent over `K = ℚ(T)` for `y² = x³ + A x + B`.
Let `g = X³ + A X + B`, `L = K[θ]/(g)`, `O` the integral closure of `ℤ` in `L` (a finite
product of rings of integers of number fields) and `φ : ℤ[T] → L`.
H1 (ramification at the Gauss places): outside one `N₂` (the Gauss places of `L` over `p`
are unramified), a constant unit `c` that is one Gauss `p`-unit times a square is `z u²`
with `z ∈ O` and the ideal of `z` a square up to an integer `d` prime to `p`.  (The Gauss
valuations of `c` are even and equal its valuations at the primes of `O` over `p`.)
H2 (local principal ideals): if the ideal of `z ∈ O` is a square up to an integer `d`
prime to `p`, then `z = z₁ u₁²` with `z₁ ∈ O` a unit modulo `p`.  (The localization of `O`
at `p` is a finite product of semilocal Dedekind domains, so it is a principal ideal ring.)
The file proves that the two parts give the target: the two Gauss units of the target are
combined into one, and `z` is a unit of `L` because `c` is a unit.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Ramification at the Gauss places: outside one `N₂`, a constant unit `c = e v²` with
`e` a Gauss `p`-unit is `z u²` with `z ∈ O` and `(z)` a square up to `d` prime to `p`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∃ N₂ : ℕ, 0 < N₂ ∧
      ∀ c : AdjoinRoot g, IsIntegral ℚ c → IsUnit c →
        ∀ p : ℕ, p.Prime → ¬ p ∣ N₂ →
          ∀ e e' v : AdjoinRoot g, ∀ b : ℤ[X],
            e * e' = 1 → b.map (Int.castRingHom (ZMod p)) ≠ 0 →
            φ.IsIntegralElem (φ b * e) → φ.IsIntegralElem (φ b * e') →
            c = e * v ^ 2 →
            ∃ z u : AdjoinRoot g, c = z * u ^ 2 ∧
              ∃ (hz : z ∈ integralClosure ℤ (AdjoinRoot g))
                (a : Ideal (integralClosure ℤ (AdjoinRoot g))) (d : ℕ), ¬ p ∣ d ∧
                Ideal.span {(d : integralClosure ℤ (AdjoinRoot g))} *
                    Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))} ≤ a ^ 2 ∧
                Ideal.span {(d : integralClosure ℤ (AdjoinRoot g))} * a ^ 2 ≤
                    Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))}

/-- Local principal ideals: if `(z)` is a square up to `d` prime to `p`, then `z = z₁ u₁²`
with `z₁ ∈ O` a unit modulo `p`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    ∀ p : ℕ, p.Prime → ∀ z : AdjoinRoot g, IsUnit z →
      ∀ (hz : z ∈ integralClosure ℤ (AdjoinRoot g))
        (a : Ideal (integralClosure ℤ (AdjoinRoot g))) (d : ℕ), ¬ p ∣ d →
        Ideal.span {(d : integralClosure ℤ (AdjoinRoot g))} *
            Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))} ≤ a ^ 2 →
        Ideal.span {(d : integralClosure ℤ (AdjoinRoot g))} * a ^ 2 ≤
            Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))} →
        ∃ z₁ u₁ : AdjoinRoot g, z = z₁ * u₁ ^ 2 ∧
          ∃ (hz₁ : z₁ ∈ integralClosure ℤ (AdjoinRoot g))
            (t r : integralClosure ℤ (AdjoinRoot g)),
            (⟨z₁, hz₁⟩ : integralClosure ℤ (AdjoinRoot g)) * t +
              (p : integralClosure ℤ (AdjoinRoot g)) * r = 1

theorem main : H1 → H2 →
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 P hP
  have h1' := h1 P hP
  have h2' := h2 P hP
  dsimp only at h1' h2' ⊢
  obtain ⟨N₂, hN₂, hS⟩ := h1'
  refine ⟨N₂, hN₂, ?_⟩
  intro c hc hcu p hp hpN e₁ e₁' e₂ e₂' v₁ v₂ b₁ b₂ h11 hb₁ hi₁ hi₁' h22 hb₂ hi₂ hi₂' hv₁ heq
  haveI := Fact.mk hp
  obtain ⟨w₁, hw₁⟩ := hv₁.exists_right_inv
  obtain ⟨ci, hci⟩ := hcu.exists_right_inv
  have hb : (b₁ * b₂).map (Int.castRingHom (ZMod p)) ≠ 0 := by
    rw [Polynomial.map_mul]
    exact mul_ne_zero hb₁ hb₂
  obtain ⟨z, u, hzu, hz, a, d, hd, ha1, ha2⟩ :=
    hS c hc hcu p hp hpN (e₁' * e₂) (e₁ * e₂') (v₂ * w₁) (b₁ * b₂)
      (by linear_combination (e₂ * e₂') * h11 + h22) hb
      (by
        rw [map_mul, mul_mul_mul_comm]
        exact RingHom.IsIntegralElem.mul _ hi₁' hi₂)
      (by
        rw [map_mul, mul_mul_mul_comm]
        exact RingHom.IsIntegralElem.mul _ hi₁ hi₂')
      (by linear_combination e₁' * w₁ ^ 2 * heq - c * h11 -
        c * e₁ * e₁' * (1 + v₁ * w₁) * hw₁)
  have hzunit : IsUnit z :=
    IsUnit.of_mul_eq_one (u ^ 2 * ci) (by linear_combination -ci * hzu + hci)
  obtain ⟨z₁, u₁, hz₁, hz₁O, t, r, htr⟩ := h2' p hp z hzunit hz a d hd ha1 ha2
  refine ⟨z₁, u₁ * u, ?_, hz₁O, t, r, htr⟩
  rw [hzu, hz₁]
  ring

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
