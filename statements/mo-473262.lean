import Mathlib

/-!
# Symplectic `PSL(2, 𝔽₁₁)` Action on `V(t₀¹² + t₁¹² + x³ + y²) ⊂ ℙ(1, 1, 4, 6)` in Characteristic 11

Source: https://mathoverflow.net/questions/473262 (question body and comments, recalling Lemma 3.5 of
Dolgachev–Keum on the supersingular K3 surface `X₀ = V(t₀¹² + t₁¹² + x³ + y²) ⊂ ℙ(1, 1, 4, 6)` in
characteristic `11` and Remark 3.6 comparing `X₀` to the Fermat quartic
`Y = V(x₀⁴ + x₁⁴ + x₂⁴ + x₃⁴) ⊂ ℙ³`).

This statement formalizes the algebraic core stated in the thread over characteristic `11`:
1. There exists a finite field `K` of cardinality `121` and characteristic `11` containing an element
   `i` with `i ^ 2 = -1`.
2. Over any field `K` of characteristic `11`:
   - Both the weighted hypersurface `X₀ : t₀¹² + t₁¹² + x³ + y² = 0` in `ℙ(1, 1, 4, 6)` and the
     Fermat quartic `Y : x₀⁴ + x₁⁴ + x₂⁴ + x₃⁴ = 0` in `ℙ³` are smooth (their Jacobian gradients
     vanish only at the origin).
   - `|SL(2, 𝔽₁₁)| = 1320` and `|PSL(2, 𝔽₁₁)| = 660`, where
     `PSL(2, 𝔽₁₁) = SL(2, 𝔽₁₁) / Z(SL(2, 𝔽₁₁))`.
   - For any `i : K` with `i ^ 2 = -1`, there is an explicit injective group homomorphism
     `Φ : SL(2, 𝔽₁₁) →* GL(2, K)` landing in the special unitary group
     `SU(2, K) = {g | g^* g = 1, det g = 1}` (with Frobenius conjugate transpose `x ↦ x^11`),
     mapping the center `{±1}` onto `{±1}`, and thus yielding an injective action of
     `PSL(2, 𝔽₁₁)` (order `660`) on the weighted projective points `X₀(K)` (with weights `(1, 1, 4, 6)`
     acting trivially on `(x, y)`) that:
     - preserves the defining equation `t₀¹² + t₁¹² + x³ + y² = 0` and weighted equivalence,
     - preserves the elliptic fibration `[t₀ : t₁ : x : y] ↦ [t₀ : t₁]`,
     - preserves the holomorphic 2-form differential `t₀ dt₁ - t₁ dt₀` (since `det g = 1`) and fixes
       `(x, y)` (hence is symplectic), and
     - acts faithfully on `X₀(K)` (even on `[1:0:-1:0]`, `[0:1:-1:0]`, `[1:1:2:1]`),
     - and includes an explicit order-11 matrix `U ∈ SU(2, K)` with `U ≠ 1` and `U ≠ -1`.

Conventions:
- `X₀(K)` is represented by the quotient of nonzero 4-tuples `(t₀, t₁, x, y)` satisfying
  `t₀¹² + t₁¹² + x³ + y² = 0` by the weighted scaling
  `(t₀, t₁, x, y) ~ (λ t₀, λ t₁, λ⁴ x, λ⁶ y)` for `λ ∈ Kˣ`.
- `PSL(2, 𝔽₁₁)` is `Matrix.SpecialLinearGroup (Fin 2) (ZMod 11) ⧸ Subgroup.center _`.

Not stated:
- The explicit isomorphism between `X₀` and the Fermat quartic `Y` (and the resulting explicit
  symplectic action of `PSL(2, 𝔽₁₁)` on `Y`) asked in the open questions is not formalized here.
- Supersingularity and Artin invariant `1` of `X₀` are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_473262

/-- Weighted defining equation of `X₀ ⊂ ℙ(1, 1, 4, 6)`. -/
def onX0 {K : Type*} [CommRing K] (p : K × K × K × K) : Prop :=
  p.1 ^ 12 + p.2.1 ^ 12 + p.2.2.1 ^ 3 + p.2.2.2 ^ 2 = 0

/-- Weighted scaling equivalence on `ℙ(1, 1, 4, 6)`. -/
def wEquiv {K : Type*} [CommRing K] (p q : K × K × K × K) : Prop :=
  ∃ u : Kˣ,
    q.1 = (u : K) * p.1 ∧
    q.2.1 = (u : K) * p.2.1 ∧
    q.2.2.1 = (u : K) ^ 4 * p.2.2.1 ∧
    q.2.2.2 = (u : K) ^ 6 * p.2.2.2

/-- Frobenius conjugate transpose `M ↦ (Mᵀ)⁽¹¹⁾` on `2 × 2` matrices in characteristic `11`. -/
def froConjTranspose {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => (M j i) ^ 11

/-- Action of a `2 × 2` matrix on the `(t₀, t₁)` coordinates, fixing `(x, y)`. -/
def actTuple {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) (p : K × K × K × K) :
    K × K × K × K :=
  (M 0 0 * p.1 + M 0 1 * p.2.1, M 1 0 * p.1 + M 1 1 * p.2.1, p.2.2.1, p.2.2.2)

/-- `PSL(2, 𝔽₁₁) = SL(2, 𝔽₁₁) / Z(SL(2, 𝔽₁₁))`. -/
abbrev PSL2F11 : Type :=
  Matrix.SpecialLinearGroup (Fin 2) (ZMod 11) ⧸
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 11))

/-- Smoothness, group order, and explicit faithful symplectic `PSL(2, 𝔽₁₁) ↪ PSU(2, K)` action
    on `X₀ = V(t₀¹² + t₁¹² + x³ + y²) ⊂ ℙ(1, 1, 4, 6)` in characteristic `11`. -/
theorem main :
    (∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 11),
      Fintype.card K = 121 ∧ ∃ i : K, i ^ 2 = -1) ∧
    (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 11)) = 1320 ∧
     Fintype.card PSL2F11 = 660) ∧
    (∀ (K : Type*) [Field K] [CharP K 11] (i : K), i ^ 2 = -1 →
      -- Smoothness of X₀ and the Fermat quartic Y
      (∀ t0 t1 x y : K,
        12 * t0 ^ 11 = 0 → 12 * t1 ^ 11 = 0 → 3 * x ^ 2 = 0 → 2 * y = 0 →
        t0 = 0 ∧ t1 = 0 ∧ x = 0 ∧ y = 0) ∧
      (∀ v : Fin 4 → K, (∀ j : Fin 4, 4 * v j ^ 3 = 0) → v = 0) ∧
      -- Explicit faithful symplectic PSL(2, 𝔽₁₁) action via SU(2, K)
      (∃ Φ : Matrix.SpecialLinearGroup (Fin 2) (ZMod 11) →* Matrix.GeneralLinearGroup (Fin 2) K,
        Function.Injective Φ ∧
        (∀ g, froConjTranspose (Φ g).1 * (Φ g).1 = 1) ∧
        (∀ g, (Φ g).1.det = 1) ∧
        (∀ g, (Φ g).1 = 1 ∨ (Φ g).1 = -1 ↔
          g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 11))) ∧
        (∀ g p, onX0 (actTuple (Φ g).1 p) ↔ onX0 p) ∧
        (∀ g p q, wEquiv p q → wEquiv (actTuple (Φ g).1 p) (actTuple (Φ g).1 q)) ∧
        (∀ p, wEquiv (actTuple (-1 : Matrix (Fin 2) (Fin 2) K) p) p) ∧
        (∀ (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 11)) (a b c d : K),
          (actTuple (Φ g).1 (a, b, 0, 0)).1 * (actTuple (Φ g).1 (c, d, 0, 0)).2.1 -
          (actTuple (Φ g).1 (a, b, 0, 0)).2.1 * (actTuple (Φ g).1 (c, d, 0, 0)).1 =
            a * d - b * c) ∧
        (∀ g, (∀ j : K × K × K × K, onX0 j → wEquiv j (actTuple (Φ g).1 j)) →
          g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (ZMod 11))) ∧
        (∃ U : Matrix.GeneralLinearGroup (Fin 2) K,
          froConjTranspose U.1 * U.1 = 1 ∧
          U.1.det = 1 ∧
          U ^ 11 = 1 ∧
          U.1 ≠ 1 ∧
          U.1 ≠ -1 ∧
          (∀ p, onX0 (actTuple U.1 p) ↔ onX0 p)))) := by
  sorry

end OMA.S_mo_473262
