import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Whitney sum formula for the Euler class via the Gysin sequence

Source: https://mathoverflow.net/questions/383949 (CC BY-SA 4.0).

Given a short exact sequence (hence direct sum) `E ≅ E₁ ⊕ E₂` of complex vector
bundles of ranks `r₁, r₂` over `X`, the Euler class `e(E) ∈ H^{2 rk E}(X)` is
characterized by the Gysin exact sequence
  `⋯ → H^{* - 2 rk E}(X) —(· e(E))→ H^*(X) —(p_E^*)→ H^*(SE) → ⋯`.

This formalization captures the direct proof of the Whitney sum formula from the
Gysin sequence without using the splitting principle:
1. On the open cover `SE = U₁ ∪ U₂` (`U₁ ≃ SE₁`, `U₂ ≃ SE₂`), `p_E^*(e(E₁))`
   restricts to zero on `U₁` and `p_E^*(e(E₂))` restricts to zero on `U₂`, so
   relative cup-product vanishing yields `p_E^*(e(E₁) · e(E₂)) = 0`, and Gysin
   exactness in degree `2(r₁ + r₂)` gives `e(E₁) · e(E₂) = c · e(E)` for some
   `c ∈ H^0(X)`.
2. Whenever `p_E^*` admits a section (e.g. `E` has a nowhere-vanishing section),
   Gysin exactness forces `e(E) = 0`.
3. Applying (1) to a universal pair over a connected classifying space `B`
   (where `H^0(B) = ℤ`) and pulling back along a test map `f : T → B` where the
   product formula holds on a `ℤ`-torsion-free Euler class pins down `c = 1`,
   yielding `e(g^* E) = e(g^* E₁) · e(g^* E₂)` for every pullback `g : X → B`.
-/

namespace OMA.S_mo_383949

/-- A degree grading on a commutative cohomology ring `R` compatible with
cup-product multiplication. -/
structure CohomGrading (R : Type) [CommRing R] where
  deg : R → ℕ → Prop
  deg_mul : ∀ {x y d₁ d₂}, deg x d₁ → deg y d₂ → deg (x * y) (d₁ + d₂)

/-- Gysin-sequence data for a complex vector bundle of rank `rank` over a space
with graded cohomology ring `(R, H)`: the sphere-bundle pullback `pull : R →+* S`
and the Euler class `euler ∈ H^{2 * rank}` whose principal ideal equals `ker pull`
in degree `2 * rank` and vanishes under `pull`. -/
structure GysinData {R : Type} [CommRing R] (H : CohomGrading R)
    (S : Type) [CommRing S] where
  rank : ℕ
  euler : R
  euler_deg : H.deg euler (2 * rank)
  pull : R →+* S
  pull_euler : pull euler = 0
  gysin_exact : ∀ x, H.deg x (2 * rank) → pull x = 0 →
    ∃ c, H.deg c 0 ∧ x = c * euler

/-- Open-cover cup-product compatibility for a direct sum `E ≅ E₁ ⊕ E₂`:
restrictions `res₁ : S(E) →+* S(E₁)` and `res₂ : S(E) →+* S(E₂)` compatible with
the sphere-bundle pullbacks, such that any two classes vanishing on `U₁` and `U₂`
have zero cup product in `H^*(SE)`. -/
structure GysinSumCover {R : Type} [CommRing R] {H : CohomGrading R}
    {S₁ S₂ S : Type} [CommRing S₁] [CommRing S₂] [CommRing S]
    (G₁ : GysinData H S₁) (G₂ : GysinData H S₂) (G : GysinData H S) where
  rank_eq : G.rank = G₁.rank + G₂.rank
  res₁ : S →+* S₁
  res₂ : S →+* S₂
  res₁_comp : ∀ x, res₁ (G.pull x) = G₁.pull x
  res₂_comp : ∀ x, res₂ (G.pull x) = G₂.pull x
  cup_vanish : ∀ u v : S, res₁ u = 0 → res₂ v = 0 → u * v = 0

theorem main :
    (∀ (R : Type) [CommRing R] (H : CohomGrading R)
        (S₁ S₂ S : Type) [CommRing S₁] [CommRing S₂] [CommRing S]
        (G₁ : GysinData H S₁) (G₂ : GysinData H S₂) (G : GysinData H S),
      GysinSumCover G₁ G₂ G →
      ∃ c : R, H.deg c 0 ∧ G₁.euler * G₂.euler = c * G.euler) ∧
    (∀ (R : Type) [CommRing R] (H : CohomGrading R)
        (S : Type) [CommRing S] (G : GysinData H S) (sec : S →+* R),
      (∀ x, sec (G.pull x) = x) →
      G.euler = 0) ∧
    (∀ (RB : Type) [CommRing RB] (HB : CohomGrading RB)
        (S₁ S₂ S : Type) [CommRing S₁] [CommRing S₂] [CommRing S]
        (G₁ : GysinData HB S₁) (G₂ : GysinData HB S₂) (G : GysinData HB S),
      GysinSumCover G₁ G₂ G →
      (∀ c : RB, HB.deg c 0 → ∃ k : ℤ, c = (k : RB)) →
      ∀ (RT : Type) [CommRing RT] (fStar : RB →+* RT),
        fStar G.euler = fStar G₁.euler * fStar G₂.euler →
        (∀ n : ℤ, (n : RT) * fStar G.euler = 0 → n = 0) →
        ∀ (RX : Type) [CommRing RX] (gStar : RB →+* RX),
          gStar G.euler = gStar G₁.euler * gStar G₂.euler) := by
  sorry

end OMA.S_mo_383949
