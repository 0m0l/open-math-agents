import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the rational constants leaf: a rational constant `q = e v²` in `L = K[θ]/(g)` with
`e` a Gauss `p`-unit has even `p`-adic valuation.  Take norms `N = N_{L/K}` (`L` is free of
rank `3` over `K = ℚ(T)`): `q³ = N(e) N(v)²`.
H1 (norm integrality): norms of elements integral over `ℤ[T]` lie in `ℤ[T]`.
H2 (Gauss parity in `ℚ(T)`): `h² b³ = q³ f` with `b, f` nonzero modulo `p` forces
`v_p(q)` even.
The file proves the leaf from the two parts: `b³ N(e) = f₁`, `b³ N(e') = f₂`, so
`b⁶ = f₁ f₂` and `f₂` is nonzero modulo `p`; then `N(v)² b³ = q³ f₂`.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Norm integrality: the norm from `L = K[θ]/(g)` to `K = ℚ(T)` of an element integral
over `ℤ[T]` lies in `ℤ[T]` (`ℤ[T]` is integrally closed with fraction field `K`, and the
eigenvalues of multiplication by an integral element are integral). -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ x : AdjoinRoot g, φ.IsIntegralElem x →
      ∃ f : ℤ[X], Algebra.norm (RatFunc ℚ) x =
        (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ))

/-- Gauss parity in `ℚ(T)`: if `h² b³ = q³ f` with `b, f ∈ ℤ[T]` nonzero modulo `p`, then
the `p`-adic valuation of the rational number `q` is even (Gauss lemma for contents). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ q : ℚ, q ≠ 0 → ∀ f b : ℤ[X],
    f.map (Int.castRingHom (ZMod p)) ≠ 0 → b.map (Int.castRingHom (ZMod p)) ≠ 0 →
    ∀ h : RatFunc ℚ,
      h ^ 2 * (algebraMap ℚ[X] (RatFunc ℚ)) (b.map (Int.castRingHom ℚ)) ^ 3 =
        (q : RatFunc ℚ) ^ 3 * (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ)) →
      Even (padicValRat p q)

theorem main : H1 → H2 →
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 P hP g φ p hp q hq0 e e' v b hee hb hi hi' hcv
  have hn := h1 P hP
  dsimp only at hn
  have hmon : g.Monic := by
    show (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]).Monic
    monicity!
  have hdeg : g.natDegree = 3 := by
    show (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]).natDegree = 3
    compute_degree!
  have := hmon.free_adjoinRoot
  have hfr : Module.finrank (RatFunc ℚ) (AdjoinRoot g) = 3 := by
    rw [(AdjoinRoot.powerBasis' hmon).finrank]
    exact hdeg
  set ι : ℤ[X] →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) with hι
  have hιinj : Function.Injective ι := by
    rw [hι, RingHom.coe_comp]
    exact (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
      (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)
  have hφ : ∀ y : ℤ[X], φ y = algebraMap (RatFunc ℚ) (AdjoinRoot g) (ι y) := fun y => rfl
  obtain ⟨f₁, hf₁⟩ := hn (φ b * e) hi
  obtain ⟨f₂, hf₂⟩ := hn (φ b * e') hi'
  have hNb : Algebra.norm (RatFunc ℚ) (φ b) = ι b ^ 3 := by
    rw [hφ, Algebra.norm_algebraMap, hfr]
  rw [map_mul, hNb] at hf₁ hf₂
  have hee' : Algebra.norm (RatFunc ℚ) e * Algebra.norm (RatFunc ℚ) e' = 1 := by
    rw [← map_mul, hee, map_one]
  have hq : algebraMap ℚ (AdjoinRoot g) q =
      algebraMap (RatFunc ℚ) (AdjoinRoot g) (q : RatFunc ℚ) := by
    rw [← eq_ratCast (algebraMap ℚ (RatFunc ℚ)) q, ← RingHom.comp_apply,
      RingHom.ext_rat ((algebraMap (RatFunc ℚ) (AdjoinRoot g)).comp (algebraMap ℚ (RatFunc ℚ)))
        (algebraMap ℚ (AdjoinRoot g))]
  have hNq : Algebra.norm (RatFunc ℚ) (algebraMap ℚ (AdjoinRoot g) q) = (q : RatFunc ℚ) ^ 3 := by
    rw [hq, Algebra.norm_algebraMap, hfr]
  rw [hcv, map_mul, map_pow] at hNq
  have hprod : ι (b ^ 6) = ι (f₁ * f₂) := by
    rw [map_mul, map_pow]
    change _ = (algebraMap ℚ[X] (RatFunc ℚ)) (f₁.map (Int.castRingHom ℚ)) *
      (algebraMap ℚ[X] (RatFunc ℚ)) (f₂.map (Int.castRingHom ℚ))
    rw [← hf₁, ← hf₂]
    linear_combination (ι b ^ 6) * hee'.symm
  have hprod' := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (hιinj hprod)
  rw [Polynomial.map_mul, Polynomial.map_pow] at hprod'
  have hf₂p : f₂.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    have := Fact.mk hp
    intro h0
    rw [h0, mul_zero] at hprod'
    exact hb (pow_eq_zero_iff (by norm_num) |>.mp hprod')
  apply h2 p hp q hq0 f₂ b hf₂p hb (Algebra.norm (RatFunc ℚ) v)
  change _ = _ * (algebraMap ℚ[X] (RatFunc ℚ)) (f₂.map (Int.castRingHom ℚ))
  rw [← hf₂, ← hNq]
  change Algebra.norm (RatFunc ℚ) v ^ 2 * ι b ^ 3 = _
  linear_combination (Algebra.norm (RatFunc ℚ) v ^ 2 * ι b ^ 3) * hee'.symm

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
