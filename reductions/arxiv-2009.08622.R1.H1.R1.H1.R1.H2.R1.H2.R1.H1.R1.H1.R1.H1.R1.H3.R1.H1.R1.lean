import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the ramification step (constant unit `c = e v²` with `e` a Gauss `p`-unit gives
`c = z u²` with `(z)` a square in `O` up to an integer `d` prime to `p`) by the number of
roots of `g = X³ + A X + B` in `K = ℚ(T)`.
H1 (no root): `L = K[θ]/(g)` is a cubic field; its constant field is a number field.
H2 (one root): `L ≅ K × K[θ]/(q)` with `q` an irreducible quadratic.
H3 (two or more roots, so three since `Δ ≠ 0`): `L ≅ K³`, the constants of `L` are `ℚ³`,
`O = ℤ³` and every Gauss place is unramified, so the evenness is the Gauss content lemma
in `ℚ(T)` in each coordinate.
The file proves that the three cases give the ramification step.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- No root of `g` in `K`: `L` is a cubic field over `K`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots = 0 →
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

/-- One root of `g` in `K`: `L` is `K` times a quadratic extension of `K`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    Multiset.card g.roots = 1 →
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

/-- Two or more roots of `g` in `K` (so three): `L` is `K³` and `O` is `ℤ³`. -/
def H3 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    2 ≤ Multiset.card g.roots →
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

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 P hP g
  by_cases h0 : g.roots = 0
  · exact h1 P hP h0
  · by_cases hc : Multiset.card g.roots = 1
    · exact h2 P hP hc
    · have hpos : 0 < Multiset.card g.roots := Multiset.card_pos.mpr h0
      exact h3 P hP (show 2 ≤ Multiset.card g.roots by omega)

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
