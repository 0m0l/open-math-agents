import Mathlib

/-!
# Curve Semistable Higgs Bundles and Simpson Systems: Algebraic and Chern-Class Identities

Source: https://arxiv.org/abs/2508.12062
(Armando Capasso, "Curve semistable Higgs bundles and smooth projective varieties whose canonical
bundle is ample": Introduction eq. (eqMY), Remarks 1.1(a), Proposition 2.3, Theorem 3.1,
Corollaries 3.1(b) and 3.2, Theorem 4.1 and its remark, Corollary 4.1, the fake complex
projective plane example, and the n = 2 remark following the Conjecture in Section 5.)

Conventions mapped to Mathlib:
- Algebraic stalk-level Higgs operators on a direct sum `M × N` over a commutative ring `R` are
  represented as `R`-linear maps `φ : (L₁ × L₂) →ₗ[R] (L₁ × L₂)` with `φ (x, y) = (0, c x)`.
- Elementary symmetric Chern classes `e₁(x)` and `e₂(x)` of a rank-`r` bundle with Chern roots
  `x : Fin r → A` in a commutative ring `A` are summed over `Finset.univ` and pairs `i < j`.
- The Bogomolov discriminant is `bogomolov r c₁ c₂ = 2 * r * c₂ - (r - 1) * c₁ ^ 2` (note:
  Remark 1.1(a) in the source writes `2r c₂(E ⊗ E^∨)` as a typo for `c₂(E ⊗ E^∨) / (2r)`, whereas
  eq. (eqMY) gives the correct factor `1 / (2(n+1))`).

Not stated:
- Scheme-theoretic Higgs sheaves, Bertini complete-intersection curves, Maruyama-Ramanan
  restriction, Hard Lefschetz/Miyaoka-Yau positivity (`MY(X) ≥ 0`), curve semistability from
  Langer/Simpson stability, nefness/ampleness of vector bundles, curve normalizations, and Yau's
  ball uniformization theorem. Where those geometric facts feed into the slope and genus arguments
  (Theorem 3.1, Theorem 4.1, Corollary 4.1, the fake projective plane example, and the `n = 2`
  remark), the corresponding inequalities are taken as explicit hypotheses.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2508_12062

def e1 {A : Type*} [CommRing A] {r : ℕ} (x : Fin r → A) : A :=
  ∑ i : Fin r, x i

def e2 {A : Type*} [CommRing A] {r : ℕ} (x : Fin r → A) : A :=
  ∑ i : Fin r, ∑ j : Fin r, if i < j then x i * x j else 0

def bogomolov {A : Type*} [CommRing A] (r : ℕ) (c1 c2 : A) : A :=
  2 * (r : A) * c2 - ((r : A) - 1) * c1 ^ 2

def twist {A : Type*} [CommRing A] {r : ℕ} (x : Fin r → A) (t : A) : Fin r → A :=
  fun i => x i + t

def higgsOp {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] (c : L₁ →ₗ[R] L₂) :
    (L₁ × L₂) →ₗ[R] (L₁ × L₂) where
  toFun p := (0, c p.1)
  map_add' p q := by simp
  map_smul' r p := by simp

def MainClaim : Prop :=
  (∀ (R L₁ L₂ : Type) [CommRing R] [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] (c : L₁ →ₗ[R] L₂),
    higgsOp c ∘ₗ higgsOp c = 0 ∧
    (∀ y : L₂, higgsOp c (0, y) = 0) ∧
    (∀ ψ : L₁ →ₗ[R] L₁,
      (∀ p : L₁ × L₂, ψ p.1 = (higgsOp c p).1) → ψ = 0) ∧
    (Function.Injective c →
      LinearMap.ker (higgsOp c) = LinearMap.range (LinearMap.inr R L₁ L₂))) ∧
  (∀ (A : Type) [CommRing A] (r : ℕ) (x : Fin r → A) (t : A),
    e1 (twist x t) = e1 x + (r : A) * t ∧
    2 * e2 (twist x t) =
      2 * e2 x + 2 * ((r : A) - 1) * t * e1 x + (r : A) * ((r : A) - 1) * t ^ 2 ∧
    bogomolov r (e1 (twist x t)) (e2 (twist x t)) = bogomolov r (e1 x) (e2 x)) ∧
  (∀ (n : ℕ) (c1 c2 : ℚ),
    bogomolov (n + 1) c1 c2 / (2 * ((n : ℚ) + 1)) =
      c2 - (n : ℚ) / (2 * ((n : ℚ) + 1)) * c1 ^ 2 ∧
    (c2 - (n : ℚ) / (2 * ((n : ℚ) + 1)) * c1 ^ 2 = 0 ↔ bogomolov (n + 1) c1 c2 = 0)) ∧
  (∀ (n s : ℕ) (degK degQ : ℚ),
    2 ≤ n → 0 < degK →
    (0 < degK / ((n : ℚ) + 1) ∧ degK / ((n : ℚ) + 1) < degK / (n : ℚ)) ∧
    (2 ≤ s → s ≤ n → 0 < degQ →
      (-degK) / (n : ℚ) + degQ / (s : ℚ) ≥ 0 →
      (s : ℚ) * (-degK) + (n : ℚ) * degQ ≥ 0 ∧
      (s : ℚ) * (-degK) + ((n : ℚ) + 1) * degQ > 0 ∧
      degK / ((n : ℚ) + 1) < degQ / (s : ℚ)) ∧
    (1 ≤ s → degK / (n : ℚ) ≤ degQ / (s : ℚ) →
      degK / ((n : ℚ) + 1) < degQ / (s : ℚ))) ∧
  (∀ (n : ℕ) (β degK : ℚ),
    2 ≤ n → 0 < degK →
    let μβ : ℚ := (1 / ((n : ℚ) + 1) - β) * degK
    let detβ : ℚ := (1 - ((n : ℚ) + 1) * β) * degK
    detβ = ((n : ℚ) + 1) * μβ ∧
    (0 ≤ μβ ↔ β ≤ 1 / ((n : ℚ) + 1)) ∧
    (0 < μβ ↔ β < 1 / ((n : ℚ) + 1)) ∧
    (0 ≤ detβ ↔ β ≤ 1 / ((n : ℚ) + 1)) ∧
    (0 < detβ ↔ β < 1 / ((n : ℚ) + 1)) ∧
    (0 < β → β ≤ 1 / ((n : ℚ) + 1) → 0 ≤ μβ ∧ -β * degK < 0)) ∧
  (∀ (n : ℕ) (pa paNorm degD : ℤ) (degKC : ℚ),
    2 ≤ n → paNorm ≤ pa → 0 ≤ degD → 0 < degKC →
    2 * (paNorm : ℚ) - 2 ≥ (1 / ((n : ℚ) + 1)) * degKC + (degD : ℚ) →
    2 * (pa : ℚ) - 2 ≥ (1 / ((n : ℚ) + 1)) * degKC + (degD : ℚ) ∧
    0 < 2 * pa - 2 ∧ 2 ≤ pa ∧ pa ≠ 0 ∧ pa ≠ 1) ∧
  (∀ (g degOC : ℤ), 0 < degOC →
    (1 / ((2 : ℚ) + 1)) * (3 * (degOC : ℚ)) = (degOC : ℚ) ∧
    (2 * (g : ℚ) - 2 ≥ (degOC : ℚ) → 1 < g)) ∧
  (∀ (c1sq c2 : ℚ), 0 < c1sq →
    c2 - (2 : ℚ) / (2 * ((2 : ℚ) + 1)) * c1sq ≥ 0 →
    1 / 3 ≤ c2 / c1sq ∧
    1 - 2 * (c2 / c1sq) ≤ 1 / 3 ∧
    (1 - 2 * (c2 / c1sq) = 1 / 3 ↔ c2 - (2 : ℚ) / (2 * ((2 : ℚ) + 1)) * c1sq = 0)) ∧
  (∀ (paNorm degD : ℤ) (degKC α : ℚ),
    0 ≤ degD → 0 < degKC → α < 1 / 2 →
    2 * (paNorm : ℚ) - 2 ≥ (1 - 2 * α) * degKC + (degD : ℚ) →
    2 ≤ paNorm)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2508_12062
