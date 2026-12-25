import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Split of the rational constants parity step (one root case, `L = K[θ]/(g) ≅ K × M`) by
the factor that the idempotent `ε` cuts out.
H1 (rank one factor): `x ε ∈ K ε` for every `x ∈ L` (so `ε L = K ε ≅ K`).  Then
`q₁ = e₁ v₁²` in `K`, with `b e₁, b e₁⁻¹` integral over `ℤ[T]`, so in `ℤ[T]`; Gauss lemma.
No bound on `p` is needed.
H2 (quadratic factor): `ε L` is not `K ε` (so `ε L ≅ M`, `M` quadratic over `K`).  Then
`p ∤ N₂` must exclude the primes where the Gauss place ramifies in `M` (example
`M = K(√(pT))`, `p = T⁻¹ (√(pT))²`).  Proof idea: trace and norm of `M / K`, reduce modulo `p`.
The file proves the target: apply the two cases to `ε` (for `q₁`) and to `1 - ε` (for `q₂`).
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

/-- Rank one factor: if `x ε ∈ K ε` for all `x`, the coefficient `q₁` on `ε` has even
`p`-adic valuation, for every prime `p`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    Multiset.card g.roots = 1 →
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ p : ℕ, p.Prime →
      ∀ ε : AdjoinRoot g, ε * ε = ε → ε ≠ 0 → ε ≠ 1 →
        (∀ x : AdjoinRoot g, ∃ a : RatFunc ℚ, x * ε = algebraMap (RatFunc ℚ) (AdjoinRoot g) a * ε) →
        ∀ q₁ q₂ : ℚ, q₁ ≠ 0 → q₂ ≠ 0 →
          ∀ e e' v : AdjoinRoot g, ∀ b : ℤ[X],
            e * e' = 1 → b.map (Int.castRingHom (ZMod p)) ≠ 0 →
            φ.IsIntegralElem (φ b * e) → φ.IsIntegralElem (φ b * e') →
            algebraMap ℚ (AdjoinRoot g) q₁ * ε + algebraMap ℚ (AdjoinRoot g) q₂ * (1 - ε) =
              e * v ^ 2 →
            Even (padicValRat p q₁)

/-- Quadratic factor: if `ε L` is not `K ε`, the coefficient `q₁` on `ε` has even
`p`-adic valuation for `p ∤ N₂` (the Gauss place `p` is unramified in `M`). -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    Multiset.card g.roots = 1 →
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∃ N₂ : ℕ, 0 < N₂ ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N₂ →
        ∀ ε : AdjoinRoot g, ε * ε = ε → ε ≠ 0 → ε ≠ 1 →
          ¬ (∀ x : AdjoinRoot g, ∃ a : RatFunc ℚ,
              x * ε = algebraMap (RatFunc ℚ) (AdjoinRoot g) a * ε) →
          ∀ q₁ q₂ : ℚ, q₁ ≠ 0 → q₂ ≠ 0 →
            ∀ e e' v : AdjoinRoot g, ∀ b : ℤ[X],
              e * e' = 1 → b.map (Int.castRingHom (ZMod p)) ≠ 0 →
              φ.IsIntegralElem (φ b * e) → φ.IsIntegralElem (φ b * e') →
              algebraMap ℚ (AdjoinRoot g) q₁ * ε + algebraMap ℚ (AdjoinRoot g) q₂ * (1 - ε) =
                e * v ^ 2 →
              Even (padicValRat p q₁)

theorem main : H1 → H2 →
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 P hP g hcard φ
  obtain ⟨N₂, hN, hq⟩ := h2 P hP hcard
  refine ⟨N₂, hN, ?_⟩
  intro p hp hpN ε hε hε0 hε1 q₁ q₂ hq₁ hq₂ e e' v b hee hb hi hi' hc
  have hf : ∀ (δ : AdjoinRoot g), δ * δ = δ → δ ≠ 0 → δ ≠ 1 → ∀ r₁ r₂ : ℚ, r₁ ≠ 0 → r₂ ≠ 0 →
      algebraMap ℚ (AdjoinRoot g) r₁ * δ + algebraMap ℚ (AdjoinRoot g) r₂ * (1 - δ) =
        e * v ^ 2 → Even (padicValRat p r₁) := by
    intro δ hδ hδ0 hδ1 r₁ r₂ hr₁ hr₂ hcr
    by_cases hk : ∀ x : AdjoinRoot g, ∃ a : RatFunc ℚ,
        x * δ = algebraMap (RatFunc ℚ) (AdjoinRoot g) a * δ
    · exact h1 P hP hcard p hp δ hδ hδ0 hδ1 hk r₁ r₂ hr₁ hr₂ e e' v b hee hb hi hi' hcr
    · exact hq p hp hpN δ hδ hδ0 hδ1 hk r₁ r₂ hr₁ hr₂ e e' v b hee hb hi hi' hcr
  refine ⟨hf ε hε hε0 hε1 q₁ q₂ hq₁ hq₂ hc, ?_⟩
  refine hf (1 - ε) (by linear_combination hε)
    (fun h => hε1 (by linear_combination -h)) (fun h => hε0 (by linear_combination -h))
    q₂ q₁ hq₂ hq₁ ?_
  rw [← hc]
  ring

end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
