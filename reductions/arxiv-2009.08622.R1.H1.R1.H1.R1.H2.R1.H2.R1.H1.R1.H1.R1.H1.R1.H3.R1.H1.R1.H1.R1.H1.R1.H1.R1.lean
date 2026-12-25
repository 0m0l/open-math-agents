import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the norm integrality leaf (norms from `L = K[θ]/(g)` to `K = ℚ(T)` of elements
integral over `ℤ[T]` lie in `ℤ[T]`) by the roots of `g` in `K`.
H1 (no root): `L` is a field; `Algebra.isIntegral_norm` and `ℤ[T]` integrally closed in its
fraction field `ℚ(T)`.
H2 (some root): `L` is not a field (`K × K[θ]/(q)` or `K³`); norms factor over the parts.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- No root of `g`: `L` is a cubic field over `K`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots = 0 →
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ x : AdjoinRoot g, φ.IsIntegralElem x →
      ∃ f : ℤ[X], Algebra.norm (RatFunc ℚ) x =
        (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ))

/-- Some root of `g`: `L` splits as a product. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots ≠ 0 →
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ x : AdjoinRoot g, φ.IsIntegralElem x →
      ∃ f : ℤ[X], Algebra.norm (RatFunc ℚ) x =
        (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ))

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 P hP g φ x hx
  by_cases h0 : g.roots = 0
  · exact h1 P hP h0 x hx
  · exact h2 P hP h0 x hx

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
