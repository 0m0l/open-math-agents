import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the evenness at each good prime for the two-descent over `K = ℚ(T)` for
`y² = x³ + A x + B`.  Let `g = X³ + A X + B`, `L = K[θ]/(g)`, `O` the integral closure of `ℤ`
in `L`, and `φ : ℤ[T] → L`.  A Gauss `p`-unit is a unit `e` of `L` with `b e` and `b e⁻¹`
integral over `ℤ[T]` for one `b ∈ ℤ[T]` that is not zero modulo `p`; these are the units of
the integral closure of the Gauss DVR `ℤ[T]_(p)` in `L`.
H1 (Gauss two-descent): outside one `N₀`, `x - θ` is a Gauss `p`-unit times a square
(good reduction at the Gauss place, residue characteristic not two).
H2 (a fixed unit): a unit `s` of `L` is a Gauss `p`-unit for all `p` outside one `N₁`.
H3 (constants): outside one `N₂` (the Gauss places of `L` over `p` are unramified), a constant
unit that is a Gauss `p`-unit times a square is `z u²` with `z ∈ O` a unit modulo `p`.
The file proves that the three parts give the target: `c`, `s` and `w` are units of `L`
because `x - θ` is a unit for an affine point with `y ≠ 0`.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Gauss two-descent: for all primes `p` outside one `N₀`, `x - θ` is a Gauss `p`-unit
times a square.  A Gauss `p`-unit is a unit `e` of `L` such that `b e` and `b e⁻¹` are
integral over `ℤ[T]` for one `b ∈ ℤ[T]` that is not zero modulo `p` (so `e` and `e⁻¹` are
integral over the Gauss DVR `ℤ[T]_(p)`). -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∃ N₀ : ℕ, 0 < N₀ ∧
      ∀ (x y : RatFunc ℚ), (genericCurve P).Nonsingular x y → y ≠ 0 →
        ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ →
          ∃ e e' v : AdjoinRoot g, ∃ b : ℤ[X], e * e' = 1 ∧
            b.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
            φ.IsIntegralElem (φ b * e) ∧ φ.IsIntegralElem (φ b * e') ∧
            AdjoinRoot.of g x - AdjoinRoot.root g = e * v ^ 2

/-- A unit `s` of `L` is a Gauss `p`-unit for all primes `p` outside one `N₁`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ s : AdjoinRoot g, IsUnit s → ∃ N₁ : ℕ, 0 < N₁ ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N₁ →
        ∃ s' : AdjoinRoot g, ∃ b : ℤ[X], s * s' = 1 ∧
          b.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
          φ.IsIntegralElem (φ b * s) ∧ φ.IsIntegralElem (φ b * s')

/-- Constants: outside one `N₂` (the primes that ramify at the Gauss places of `L`), a
constant unit `c` with `c e₁ v₁² = e₂ v₂²` for Gauss `p`-units `e₁, e₂` is `z u²` with `z`
in `O` and `z` a unit modulo `p`. -/
def H3 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∃ N₂ : ℕ, 0 < N₂ ∧
      ∀ c : AdjoinRoot g, IsIntegral ℚ c → IsUnit c →
        ∀ p : ℕ, p.Prime → ¬ p ∣ N₂ →
          ∀ e₁ e₁' e₂ e₂' v₁ v₂ : AdjoinRoot g, ∀ b₁ b₂ : ℤ[X],
            e₁ * e₁' = 1 → b₁.map (Int.castRingHom (ZMod p)) ≠ 0 →
            φ.IsIntegralElem (φ b₁ * e₁) → φ.IsIntegralElem (φ b₁ * e₁') →
            e₂ * e₂' = 1 → b₂.map (Int.castRingHom (ZMod p)) ≠ 0 →
            φ.IsIntegralElem (φ b₂ * e₂) → φ.IsIntegralElem (φ b₂ * e₂') →
            IsUnit v₁ → c * e₁ * v₁ ^ 2 = e₂ * v₂ ^ 2 →
            ∃ z u : AdjoinRoot g, c = z * u ^ 2 ∧
              ∃ (hz : z ∈ integralClosure ℤ (AdjoinRoot g))
                (t r : integralClosure ℤ (AdjoinRoot g)),
                (⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g)) * t +
                  (p : integralClosure ℤ (AdjoinRoot g)) * r = 1

theorem main : H1 → H2 → H3 →
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 P hP
  have h1' := h1 P hP
  have h2' := h2 P hP
  have h3' := h3 P hP
  dsimp only at h1' h2' h3' ⊢
  intro s
  obtain ⟨N₀, hN₀, hS₁⟩ := h1'
  obtain ⟨N₂, hN₂, hS₃⟩ := h3'
  by_cases hs : IsUnit s
  · obtain ⟨N₁, hN₁, hS₂⟩ := h2' s hs
    refine ⟨N₀ * N₁ * N₂, by positivity, ?_⟩
    intro x y hxy hy c w hc hw p hp hpN
    have hp0 : ¬ p ∣ N₀ := fun h => hpN (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
    have hp1 : ¬ p ∣ N₁ := fun h => hpN (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    have hp2 : ¬ p ∣ N₂ := fun h => hpN (dvd_mul_of_dvd_right h _)
    obtain ⟨E, hE⟩ :=
      OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1.sub_root_unit P x y hxy hy
    rw [hw] at hE
    have hcu : IsUnit c := IsUnit.of_mul_eq_one (s * w ^ 2 * E) (by linear_combination hE)
    have hwu : IsUnit w := IsUnit.of_mul_eq_one (s * c * w * E) (by linear_combination hE)
    obtain ⟨e, e', v, b, hee, hb, hbe, hbe', hev⟩ := hS₁ x y hxy hy p hp hp0
    obtain ⟨s', b', hss, hb', hbs, hbs'⟩ := hS₂ p hp hp1
    exact hS₃ c hc hcu p hp hp2 s s' e e' w v b' b hss hb' hbs hbs' hee hb hbe hbe' hwu
      (by rw [← hev, hw]; ring)
  · refine ⟨1, one_pos, ?_⟩
    intro x y hxy hy c w hc hw p hp hpN
    exfalso
    obtain ⟨E, hE⟩ :=
      OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1.sub_root_unit P x y hxy hy
    rw [hw] at hE
    exact hs (IsUnit.of_mul_eq_one (c * w ^ 2 * E) (by linear_combination hE))

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
