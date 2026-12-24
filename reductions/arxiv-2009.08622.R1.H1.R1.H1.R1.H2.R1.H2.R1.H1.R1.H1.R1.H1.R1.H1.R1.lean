import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the Gauss two-descent at a prime `p` for `y² = x³ + A x + B` over `K = ℚ(T)`.
Write `θ` for the root of `g = X³ + A X + B` in `L = K[θ]/(g)` and `ψ : ℤ[T] → K`.
H1 (normal form at `p`): for every point and prime `p` there are `m`, `X₀, Y₀, d ∈ ℤ[T]`
with `d` not zero modulo `p`, `p^(2m) d x = X₀`, `p^(3m) d y = Y₀`, and `m = 0` or `X₀` not
zero modulo `p` (the Gauss valuation of `x` is `0`, positive, or `-2m`).
H2 (choice of `t`): outside one `N₁` (the content of `4A³ + 27B²`), for such data there is
`t ∈ ℤ` with `n = A d² π⁶ t + d π³ Y₀ + 3 π² t X₀² + 3 π t² X₀ Y₀ + t³ Y₀²` not zero modulo
`p`, where `π = p^m`.
The file proves the target from H1 and H2 by explicit formulas:
`x - θ = e v²` with `e = Q / n²`, `e⁻¹ = Q' / d²` and `v = (π X₀ - d π³ θ + t Y₀) / (d π)`,
where `Q` and `Q'` are explicit polynomials in `X₀, Y₀, d, π, t, A, θ` with integer
coefficients, `Q Q' = n² d²` and `Q v'² = n² d (X₀ - d π² θ)` in `L`.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Normal form of a point at a prime `p`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let ψ : ℤ[X] →+* RatFunc ℚ :=
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    ∀ (x y : RatFunc ℚ), (genericCurve P).Nonsingular x y → y ≠ 0 →
      ∀ p : ℕ, p.Prime →
        ∃ (m : ℕ) (X₀ Y₀ d : ℤ[X]), d.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
          ((p : RatFunc ℚ) ^ m) ^ 2 * ψ d * x = ψ X₀ ∧
          ((p : RatFunc ℚ) ^ m) ^ 3 * ψ d * y = ψ Y₀ ∧
          (m = 0 ∨ X₀.map (Int.castRingHom (ZMod p)) ≠ 0)

/-- Choice of `t`: outside one `N₁`, the element `n` is not zero modulo `p` for one `t`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₁ →
      ∀ (m : ℕ) (X₀ Y₀ d : ℤ[X]), d.map (Int.castRingHom (ZMod p)) ≠ 0 →
        (m = 0 ∨ X₀.map (Int.castRingHom (ZMod p)) ≠ 0) →
        d * Y₀ ^ 2 = X₀ ^ 3 + P.1 * ((p : ℤ[X]) ^ m) ^ 4 * d ^ 2 * X₀ +
          P.2 * ((p : ℤ[X]) ^ m) ^ 6 * d ^ 3 →
        ∃ t : ℤ, (P.1*d^2*((p : ℤ[X]) ^ m)^6*(t : ℤ[X]) + d*((p : ℤ[X]) ^ m)^3*Y₀ + 3*((p : ℤ[X]) ^ m)^2*(t : ℤ[X])*X₀^2 + 3*((p : ℤ[X]) ^ m)*(t : ℤ[X])^2*X₀*Y₀ + (t : ℤ[X])^3*Y₀^2).map (Int.castRingHom (ZMod p)) ≠ 0

theorem alg_QQ {R : Type*} [CommRing R] (X0 Y0 d q t A B w : R)
    (h1 : w ^ 3 + A * w + B = 0)
    (h2 : d * Y0 ^ 2 = X0 ^ 3 + A * q ^ 4 * d ^ 2 * X0 + B * q ^ 6 * d ^ 3) :
    ((A*d^4*q^8 + d^2*q^4*X0^2 + 4*d^2*q^3*t*X0*Y0 + 2*d^2*q^2*t^2*Y0^2 + 4*d*q^2*t^2*X0^3 + 4*d*q*t^3*X0^2*Y0 + d*t^4*X0*Y0^2) + (d^3*q^6*X0 + 2*d^3*q^5*t*Y0 - 2*d^2*q^3*t^3*X0*Y0 - d^2*q^2*t^4*Y0^2)*w + (d^4*q^8 - 3*d^3*q^6*t^2*X0 - 2*d^3*q^5*t^3*Y0)*w*w + (-d^4*q^8*t^2)*w*w*w) * ((A*d^2*q^4*t^2 + d*q^2*X0 + 2*d*q*t*Y0 + t^2*X0^2) + (-d^2*q^4 + d*q^2*t^2*X0)*w + (d^2*q^4*t^2)*w*w) = (A*d^2*q^6*t + d*q^3*Y0 + 3*q^2*t*X0^2 + 3*q*t^2*X0*Y0 + t^3*Y0^2) ^ 2 * d ^ 2 := by
  linear_combination (-d^6*q^12*t^4*w^2 + 2*d^6*q^12*t^2*w - d^6*q^12 - 4*d^5*q^10*t^4*w*X0 + 4*d^5*q^10*t^2*X0 - 2*d^5*q^9*t^5*w*Y0 + 2*d^5*q^9*t^3*Y0 - 4*d^4*q^8*t^4*X0^2 - 4*d^4*q^7*t^5*X0*Y0 - d^4*q^6*t^6*Y0^2) * h1 + (-d^3*q^6*t^4*w^2 + 2*d^3*q^6*t^2*w - d^3*q^6 - 4*d^2*q^4*t^4*w*X0 + 4*d^2*q^4*t^2*X0 - 2*d^2*q^3*t^5*w*Y0 + 2*d^2*q^3*t^3*Y0 - 4*d*q^2*t^4*X0^2 - 4*d*q*t^5*X0*Y0 - d*t^6*Y0^2) * h2

theorem alg_QV {R : Type*} [CommRing R] (X0 Y0 d q t A B w : R)
    (h1 : w ^ 3 + A * w + B = 0)
    (h2 : d * Y0 ^ 2 = X0 ^ 3 + A * q ^ 4 * d ^ 2 * X0 + B * q ^ 6 * d ^ 3) :
    ((A*d^4*q^8 + d^2*q^4*X0^2 + 4*d^2*q^3*t*X0*Y0 + 2*d^2*q^2*t^2*Y0^2 + 4*d*q^2*t^2*X0^3 + 4*d*q*t^3*X0^2*Y0 + d*t^4*X0*Y0^2) + (d^3*q^6*X0 + 2*d^3*q^5*t*Y0 - 2*d^2*q^3*t^3*X0*Y0 - d^2*q^2*t^4*Y0^2)*w + (d^4*q^8 - 3*d^3*q^6*t^2*X0 - 2*d^3*q^5*t^3*Y0)*w*w + (-d^4*q^8*t^2)*w*w*w) * (-d*q^3*w + q*X0 + t*Y0) ^ 2 = (A*d^2*q^6*t + d*q^3*Y0 + 3*q^2*t*X0^2 + 3*q*t^2*X0*Y0 + t^3*Y0^2) ^ 2 * d * (X0 - d * q ^ 2 * w) := by
  linear_combination (A*d^6*q^14*t^2 - d^6*q^14*t^2*w^2 + d^6*q^14*w - d^5*q^12*t^2*w*X0 - d^5*q^12*X0 + 5*d^4*q^10*t^2*X0^2 + 6*d^4*q^9*t^3*X0*Y0 + 2*d^4*q^8*t^4*Y0^2) * h1 + (A*d^3*q^8*t^2 - d^3*q^8*t^2*w^2 + d^3*q^8*w - d^2*q^6*t^2*w*X0 - d^2*q^6*X0 + 5*d*q^4*t^2*X0^2 + 6*d*q^3*t^3*X0*Y0 + 2*d*q^2*t^4*Y0^2) * h2

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 P hP
  obtain ⟨N₁, hN₁, h2'⟩ := h2 P hP
  dsimp only
  refine ⟨N₁, hN₁, ?_⟩
  intro x y hxy hy p hp hpN
  obtain ⟨m, X₀, Y₀, d, hd, hX, hY, hm⟩ := h1 P hP x y hxy hy p hp
  haveI : Fact p.Prime := ⟨hp⟩
  set g : (RatFunc ℚ)[X] := X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ with hg
  set ψ : ℤ[X] →+* RatFunc ℚ :=
    (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) with hψ
  set φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp ψ with hφ
  set θ := AdjoinRoot.root g with hθdef
  have hψinj : Function.Injective ψ := by
    intro a b hab
    have h1 : algebraMap ℚ[X] (RatFunc ℚ) (a.map (Int.castRingHom ℚ)) =
        algebraMap ℚ[X] (RatFunc ℚ) (b.map (Int.castRingHom ℚ)) := hab
    exact Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int
      (IsFractionRing.injective ℚ[X] (RatFunc ℚ) h1)
  have he := (WeierstrassCurve.Affine.equation_iff x y).mp hxy.1
  have ha1 : (genericCurve P).a₁ = 0 := rfl
  have ha2 : (genericCurve P).a₂ = 0 := rfl
  have ha3 : (genericCurve P).a₃ = 0 := rfl
  have ha4 : (genericCurve P).a₄ = ψ P.1 := rfl
  have ha6 : (genericCurve P).a₆ = ψ P.2 := rfl
  rw [ha1, ha2, ha3, ha4, ha6] at he
  have he' : y ^ 2 = x ^ 3 + ψ P.1 * x + ψ P.2 := by linear_combination he
  have hrel : d * Y₀ ^ 2 = X₀ ^ 3 + P.1 * ((p : ℤ[X]) ^ m) ^ 4 * d ^ 2 * X₀ +
      P.2 * ((p : ℤ[X]) ^ m) ^ 6 * d ^ 3 := by
    apply hψinj
    simp only [map_add, map_mul, map_pow, map_natCast]
    rw [← hX, ← hY]
    linear_combination (ψ d) ^ 3 * ((p : RatFunc ℚ) ^ m) ^ 6 * he'
  obtain ⟨t, ht⟩ := h2' p hp hpN m X₀ Y₀ d hd hm hrel
  generalize hπZ : ((p : ℤ[X]) ^ m) = πZ at ht hrel
  generalize htZ : ((t : ℤ[X])) = tZ at ht
  have hπL : AdjoinRoot.of g ((p : RatFunc ℚ) ^ m) = φ πZ := by
    rw [← hπZ]
    simp only [map_pow, map_natCast]
  have hXL : φ πZ ^ 2 * φ d * AdjoinRoot.of g x = φ X₀ := by
    have h := congrArg (AdjoinRoot.of g) hX
    rw [map_mul, map_mul, map_pow, hπL] at h
    exact h
  have hcur : φ d * φ Y₀ ^ 2 = φ X₀ ^ 3 + φ P.1 * φ πZ ^ 4 * φ d ^ 2 * φ X₀ +
      φ P.2 * φ πZ ^ 6 * φ d ^ 3 := by
    have h := congrArg φ hrel
    simpa only [map_add, map_mul, map_pow] using h
  have hθ : θ ^ 3 + φ P.1 * θ + φ P.2 = 0 := by
    have h := AdjoinRoot.eval₂_root g
    rw [hg] at h
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h
    exact h
  have hθi : φ.IsIntegralElem θ := by
    refine ⟨X ^ 3 + C P.1 * X + C P.2, by monicity!, ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    exact hθ
  have hd0 : d ≠ 0 := fun h => hd (by rw [h, Polynomial.map_zero])
  have hn0 : (P.1*d^2*πZ^6*tZ + d*πZ^3*Y₀ + 3*πZ^2*tZ*X₀^2 + 3*πZ*tZ^2*X₀*Y₀ + tZ^3*Y₀^2) ≠ 0 := fun h => ht (by rw [h, Polynomial.map_zero])
  have hψd : ψ d ≠ 0 := fun h => hd0 (hψinj (by rw [h, map_zero]))
  have hψn : ψ (P.1*d^2*πZ^6*tZ + d*πZ^3*Y₀ + 3*πZ^2*tZ*X₀^2 + 3*πZ*tZ^2*X₀*Y₀ + tZ^3*Y₀^2) ≠ 0 := fun h => hn0 (hψinj (by rw [h, map_zero]))
  have hpK0 : ((p : RatFunc ℚ) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hdl : φ d * AdjoinRoot.of g (ψ d)⁻¹ = 1 := by
    rw [show φ d = AdjoinRoot.of g (ψ d) from rfl, ← map_mul, mul_inv_cancel₀ hψd, map_one]
  have hnl0 : φ (P.1*d^2*πZ^6*tZ + d*πZ^3*Y₀ + 3*πZ^2*tZ*X₀^2 + 3*πZ*tZ^2*X₀*Y₀ + tZ^3*Y₀^2) * AdjoinRoot.of g (ψ (P.1*d^2*πZ^6*tZ + d*πZ^3*Y₀ + 3*πZ^2*tZ*X₀^2 + 3*πZ*tZ^2*X₀*Y₀ + tZ^3*Y₀^2))⁻¹ = 1 := by
    rw [show φ (P.1*d^2*πZ^6*tZ + d*πZ^3*Y₀ + 3*πZ^2*tZ*X₀^2 + 3*πZ*tZ^2*X₀*Y₀ + tZ^3*Y₀^2) = AdjoinRoot.of g (ψ (P.1*d^2*πZ^6*tZ + d*πZ^3*Y₀ + 3*πZ^2*tZ*X₀^2 + 3*πZ*tZ^2*X₀*Y₀ + tZ^3*Y₀^2)) from rfl, ← map_mul,
      mul_inv_cancel₀ hψn, map_one]
  have hql : φ πZ * AdjoinRoot.of g ((p : RatFunc ℚ) ^ m)⁻¹ = 1 := by
    rw [← hπL, ← map_mul, mul_inv_cancel₀ hpK0, map_one]
  set iD := AdjoinRoot.of g (ψ d)⁻¹ with hiD
  set iN := AdjoinRoot.of g (ψ (P.1*d^2*πZ^6*tZ + d*πZ^3*Y₀ + 3*πZ^2*tZ*X₀^2 + 3*πZ*tZ^2*X₀*Y₀ + tZ^3*Y₀^2))⁻¹ with hiN
  set iQ := AdjoinRoot.of g ((p : RatFunc ℚ) ^ m)⁻¹ with hiQ
  have hnl : ((φ P.1)*(φ d)^2*(φ πZ)^6*(φ tZ) + (φ d)*(φ πZ)^3*(φ Y₀) + 3*(φ πZ)^2*(φ tZ)*(φ X₀)^2 + 3*(φ πZ)*(φ tZ)^2*(φ X₀)*(φ Y₀) + (φ tZ)^3*(φ Y₀)^2) * iN = 1 := by
    have h := hnl0
    simp only [map_add, map_mul, map_pow, map_ofNat] at h
    linear_combination h
  have hQQ := alg_QQ (φ X₀) (φ Y₀) (φ d) (φ πZ) (φ tZ) (φ P.1) (φ P.2) θ hθ hcur
  have hQV := alg_QV (φ X₀) (φ Y₀) (φ d) (φ πZ) (φ tZ) (φ P.1) (φ P.2) θ hθ hcur
  refine ⟨iN ^ 2 * (((φ P.1)*(φ d)^4*(φ πZ)^8 + (φ d)^2*(φ πZ)^4*(φ X₀)^2 + 4*(φ d)^2*(φ πZ)^3*(φ tZ)*(φ X₀)*(φ Y₀) + 2*(φ d)^2*(φ πZ)^2*(φ tZ)^2*(φ Y₀)^2 + 4*(φ d)*(φ πZ)^2*(φ tZ)^2*(φ X₀)^3 + 4*(φ d)*(φ πZ)*(φ tZ)^3*(φ X₀)^2*(φ Y₀) + (φ d)*(φ tZ)^4*(φ X₀)*(φ Y₀)^2) + ((φ d)^3*(φ πZ)^6*(φ X₀) + 2*(φ d)^3*(φ πZ)^5*(φ tZ)*(φ Y₀) - 2*(φ d)^2*(φ πZ)^3*(φ tZ)^3*(φ X₀)*(φ Y₀) - (φ d)^2*(φ πZ)^2*(φ tZ)^4*(φ Y₀)^2)*θ + ((φ d)^4*(φ πZ)^8 - 3*(φ d)^3*(φ πZ)^6*(φ tZ)^2*(φ X₀) - 2*(φ d)^3*(φ πZ)^5*(φ tZ)^3*(φ Y₀))*θ*θ + (-(φ d)^4*(φ πZ)^8*(φ tZ)^2)*θ*θ*θ), iD ^ 2 * (((φ P.1)*(φ d)^2*(φ πZ)^4*(φ tZ)^2 + (φ d)*(φ πZ)^2*(φ X₀) + 2*(φ d)*(φ πZ)*(φ tZ)*(φ Y₀) + (φ tZ)^2*(φ X₀)^2) + (-(φ d)^2*(φ πZ)^4 + (φ d)*(φ πZ)^2*(φ tZ)^2*(φ X₀))*θ + ((φ d)^2*(φ πZ)^4*(φ tZ)^2)*θ*θ), iD * iQ * (-(φ d)*(φ πZ)^3*θ + (φ πZ)*(φ X₀) + (φ tZ)*(φ Y₀)), (P.1*d^2*πZ^6*tZ + d*πZ^3*Y₀ + 3*πZ^2*tZ*X₀^2 + 3*πZ*tZ^2*X₀*Y₀ + tZ^3*Y₀^2) ^ 2 * d ^ 2,
    ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (iN ^ 2 * iD ^ 2) * hQQ +
      ((((φ P.1)*(φ d)^2*(φ πZ)^6*(φ tZ) + (φ d)*(φ πZ)^3*(φ Y₀) + 3*(φ πZ)^2*(φ tZ)*(φ X₀)^2 + 3*(φ πZ)*(φ tZ)^2*(φ X₀)*(φ Y₀) + (φ tZ)^3*(φ Y₀)^2) * iN + 1) * (φ d * iD) ^ 2) * hnl + (φ d * iD + 1) * hdl
  · rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow]
    exact mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hd)
  · have hbe : φ ((P.1*d^2*πZ^6*tZ + d*πZ^3*Y₀ + 3*πZ^2*tZ*X₀^2 + 3*πZ*tZ^2*X₀*Y₀ + tZ^3*Y₀^2) ^ 2 * d ^ 2) * (iN ^ 2 * (((φ P.1)*(φ d)^4*(φ πZ)^8 + (φ d)^2*(φ πZ)^4*(φ X₀)^2 + 4*(φ d)^2*(φ πZ)^3*(φ tZ)*(φ X₀)*(φ Y₀) + 2*(φ d)^2*(φ πZ)^2*(φ tZ)^2*(φ Y₀)^2 + 4*(φ d)*(φ πZ)^2*(φ tZ)^2*(φ X₀)^3 + 4*(φ d)*(φ πZ)*(φ tZ)^3*(φ X₀)^2*(φ Y₀) + (φ d)*(φ tZ)^4*(φ X₀)*(φ Y₀)^2) + ((φ d)^3*(φ πZ)^6*(φ X₀) + 2*(φ d)^3*(φ πZ)^5*(φ tZ)*(φ Y₀) - 2*(φ d)^2*(φ πZ)^3*(φ tZ)^3*(φ X₀)*(φ Y₀) - (φ d)^2*(φ πZ)^2*(φ tZ)^4*(φ Y₀)^2)*θ + ((φ d)^4*(φ πZ)^8 - 3*(φ d)^3*(φ πZ)^6*(φ tZ)^2*(φ X₀) - 2*(φ d)^3*(φ πZ)^5*(φ tZ)^3*(φ Y₀))*θ*θ + (-(φ d)^4*(φ πZ)^8*(φ tZ)^2)*θ*θ*θ)) =
        φ (d ^ 2 * (P.1*d^4*πZ^8 + d^2*πZ^4*X₀^2 + 4*d^2*πZ^3*tZ*X₀*Y₀ + 2*d^2*πZ^2*tZ^2*Y₀^2 + 4*d*πZ^2*tZ^2*X₀^3 + 4*d*πZ*tZ^3*X₀^2*Y₀ + d*tZ^4*X₀*Y₀^2)) + φ (d ^ 2 * (d^3*πZ^6*X₀ + 2*d^3*πZ^5*tZ*Y₀ - 2*d^2*πZ^3*tZ^3*X₀*Y₀ - d^2*πZ^2*tZ^4*Y₀^2)) * θ + φ (d ^ 2 * (d^4*πZ^8 - 3*d^3*πZ^6*tZ^2*X₀ - 2*d^3*πZ^5*tZ^3*Y₀)) * (θ * θ) + φ (d ^ 2 * (-d^4*πZ^8*tZ^2)) * (θ * θ * θ) := by
      simp only [map_add, map_mul, map_pow, map_ofNat, map_sub, map_neg]
      linear_combination ((φ d) ^ 2 * (((φ P.1)*(φ d)^4*(φ πZ)^8 + (φ d)^2*(φ πZ)^4*(φ X₀)^2 + 4*(φ d)^2*(φ πZ)^3*(φ tZ)*(φ X₀)*(φ Y₀) + 2*(φ d)^2*(φ πZ)^2*(φ tZ)^2*(φ Y₀)^2 + 4*(φ d)*(φ πZ)^2*(φ tZ)^2*(φ X₀)^3 + 4*(φ d)*(φ πZ)*(φ tZ)^3*(φ X₀)^2*(φ Y₀) + (φ d)*(φ tZ)^4*(φ X₀)*(φ Y₀)^2) + ((φ d)^3*(φ πZ)^6*(φ X₀) + 2*(φ d)^3*(φ πZ)^5*(φ tZ)*(φ Y₀) - 2*(φ d)^2*(φ πZ)^3*(φ tZ)^3*(φ X₀)*(φ Y₀) - (φ d)^2*(φ πZ)^2*(φ tZ)^4*(φ Y₀)^2)*θ + ((φ d)^4*(φ πZ)^8 - 3*(φ d)^3*(φ πZ)^6*(φ tZ)^2*(φ X₀) - 2*(φ d)^3*(φ πZ)^5*(φ tZ)^3*(φ Y₀))*θ*θ + (-(φ d)^4*(φ πZ)^8*(φ tZ)^2)*θ*θ*θ) * (((φ P.1)*(φ d)^2*(φ πZ)^6*(φ tZ) + (φ d)*(φ πZ)^3*(φ Y₀) + 3*(φ πZ)^2*(φ tZ)*(φ X₀)^2 + 3*(φ πZ)*(φ tZ)^2*(φ X₀)*(φ Y₀) + (φ tZ)^3*(φ Y₀)^2) * iN + 1)) * hnl
    rw [hbe]
    exact ((φ.isIntegralElem_map.add φ (φ.isIntegralElem_map.mul φ hθi)).add φ
      (φ.isIntegralElem_map.mul φ (hθi.mul φ hθi))).add φ
      (φ.isIntegralElem_map.mul φ ((hθi.mul φ hθi).mul φ hθi))
  · have hbe : φ ((P.1*d^2*πZ^6*tZ + d*πZ^3*Y₀ + 3*πZ^2*tZ*X₀^2 + 3*πZ*tZ^2*X₀*Y₀ + tZ^3*Y₀^2) ^ 2 * d ^ 2) * (iD ^ 2 * (((φ P.1)*(φ d)^2*(φ πZ)^4*(φ tZ)^2 + (φ d)*(φ πZ)^2*(φ X₀) + 2*(φ d)*(φ πZ)*(φ tZ)*(φ Y₀) + (φ tZ)^2*(φ X₀)^2) + (-(φ d)^2*(φ πZ)^4 + (φ d)*(φ πZ)^2*(φ tZ)^2*(φ X₀))*θ + ((φ d)^2*(φ πZ)^4*(φ tZ)^2)*θ*θ)) =
        φ ((P.1*d^2*πZ^6*tZ + d*πZ^3*Y₀ + 3*πZ^2*tZ*X₀^2 + 3*πZ*tZ^2*X₀*Y₀ + tZ^3*Y₀^2) ^ 2 * (P.1*d^2*πZ^4*tZ^2 + d*πZ^2*X₀ + 2*d*πZ*tZ*Y₀ + tZ^2*X₀^2)) + φ ((P.1*d^2*πZ^6*tZ + d*πZ^3*Y₀ + 3*πZ^2*tZ*X₀^2 + 3*πZ*tZ^2*X₀*Y₀ + tZ^3*Y₀^2) ^ 2 * (-d^2*πZ^4 + d*πZ^2*tZ^2*X₀)) * θ + φ ((P.1*d^2*πZ^6*tZ + d*πZ^3*Y₀ + 3*πZ^2*tZ*X₀^2 + 3*πZ*tZ^2*X₀*Y₀ + tZ^3*Y₀^2) ^ 2 * (d^2*πZ^4*tZ^2)) * (θ * θ) := by
      simp only [map_add, map_mul, map_pow, map_ofNat, map_sub, map_neg]
      linear_combination ((((φ P.1)*(φ d)^2*(φ πZ)^6*(φ tZ) + (φ d)*(φ πZ)^3*(φ Y₀) + 3*(φ πZ)^2*(φ tZ)*(φ X₀)^2 + 3*(φ πZ)*(φ tZ)^2*(φ X₀)*(φ Y₀) + (φ tZ)^3*(φ Y₀)^2)) ^ 2 * (((φ P.1)*(φ d)^2*(φ πZ)^4*(φ tZ)^2 + (φ d)*(φ πZ)^2*(φ X₀) + 2*(φ d)*(φ πZ)*(φ tZ)*(φ Y₀) + (φ tZ)^2*(φ X₀)^2) + (-(φ d)^2*(φ πZ)^4 + (φ d)*(φ πZ)^2*(φ tZ)^2*(φ X₀))*θ + ((φ d)^2*(φ πZ)^4*(φ tZ)^2)*θ*θ) * (φ d * iD + 1)) * hdl
    rw [hbe]
    exact (φ.isIntegralElem_map.add φ (φ.isIntegralElem_map.mul φ hθi)).add φ
      (φ.isIntegralElem_map.mul φ (hθi.mul φ hθi))
  · have hE : iN ^ 2 * (((φ P.1)*(φ d)^4*(φ πZ)^8 + (φ d)^2*(φ πZ)^4*(φ X₀)^2 + 4*(φ d)^2*(φ πZ)^3*(φ tZ)*(φ X₀)*(φ Y₀) + 2*(φ d)^2*(φ πZ)^2*(φ tZ)^2*(φ Y₀)^2 + 4*(φ d)*(φ πZ)^2*(φ tZ)^2*(φ X₀)^3 + 4*(φ d)*(φ πZ)*(φ tZ)^3*(φ X₀)^2*(φ Y₀) + (φ d)*(φ tZ)^4*(φ X₀)*(φ Y₀)^2) + ((φ d)^3*(φ πZ)^6*(φ X₀) + 2*(φ d)^3*(φ πZ)^5*(φ tZ)*(φ Y₀) - 2*(φ d)^2*(φ πZ)^3*(φ tZ)^3*(φ X₀)*(φ Y₀) - (φ d)^2*(φ πZ)^2*(φ tZ)^4*(φ Y₀)^2)*θ + ((φ d)^4*(φ πZ)^8 - 3*(φ d)^3*(φ πZ)^6*(φ tZ)^2*(φ X₀) - 2*(φ d)^3*(φ πZ)^5*(φ tZ)^3*(φ Y₀))*θ*θ + (-(φ d)^4*(φ πZ)^8*(φ tZ)^2)*θ*θ*θ) * (iD * iQ * (-(φ d)*(φ πZ)^3*θ + (φ πZ)*(φ X₀) + (φ tZ)*(φ Y₀))) ^ 2 = iD * iQ ^ 2 * φ X₀ - θ := by
      linear_combination (iN ^ 2 * iD ^ 2 * iQ ^ 2) * hQV +
        ((((φ P.1)*(φ d)^2*(φ πZ)^6*(φ tZ) + (φ d)*(φ πZ)^3*(φ Y₀) + 3*(φ πZ)^2*(φ tZ)*(φ X₀)^2 + 3*(φ πZ)*(φ tZ)^2*(φ X₀)*(φ Y₀) + (φ tZ)^3*(φ Y₀)^2) * iN + 1) * φ d * iD ^ 2 * iQ ^ 2 * (φ X₀ - φ d * φ πZ ^ 2 * θ)) * hnl +
        (iD * iQ ^ 2 * φ X₀ - (φ d * iD + 1) * (φ πZ * iQ) ^ 2 * θ) * hdl -
        ((φ πZ * iQ + 1) * θ) * hql
    linear_combination (-1 : AdjoinRoot g) * hE + (iD * iQ ^ 2) * hXL -
      (AdjoinRoot.of g x * (φ πZ * iQ) ^ 2) * hdl -
      (AdjoinRoot.of g x * (φ πZ * iQ + 1)) * hql

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
