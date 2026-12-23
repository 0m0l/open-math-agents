import Mathlib.Data.ZMod.Basic

/-!
# Orientation-preserving homeomorphism of oriented h-cobordant 3D lens spaces

Source: https://mathoverflow.net/questions/468409 (CC BY-SA 4.0).

For three-dimensional lens spaces `L(p, q₁)` and `L(p, q₂)` with `p ≥ 2` and `gcd(qᵢ, p) = 1`:
* By Reidemeister-Brody, `L(p, q₁)` and `L(p, q₂)` are homeomorphic iff `q₂ ≡ ± q₁^(± 1) (mod p)`,
  and orientation-preservingly homeomorphic iff `q₂ ≡ q₁^(± 1) (mod p)`.
* By Whitehead, they are oriented homotopy equivalent iff `q₁ q₂ ≡ u² (mod p)` for a unit `u`.
* An oriented h-cobordism preserves the Atiyah-Singer G-signature invariant, whose sum over
  nonzero elements of `ℤ/pℤ` is proportional to the Dedekind sum `s(q, p)`, represented here
  as the integer `dedekindSumScaled q p = 4 p² s(q, p)`.

We prove that:
1. Homeomorphic lens spaces with equal Dedekind sum invariants are orientation-preservingly
   homeomorphic (and conversely); the proof uses Dedekind reciprocity and integrality to show
   that `s(q, p) = 0 ↔ q² ≡ -1 (mod p)` (amphicheirality).
2. Oriented homotopy equivalence alone forces orientation-preserving homeomorphism whenever
   `-1` is not a square modulo `p`, whereas for `p ≥ 5` with `-1` a square modulo `p`,
   `L(p, 1)` and `L(p, p - 1)` are homeomorphic and oriented homotopy equivalent yet not
   orientation-preservingly homeomorphic, and are separated by `dedekindSumScaled`.
-/

namespace OMA.S_mo_468409

/-- Reidemeister-Brody unoriented homeomorphism criterion for `L(p, q₁)` and `L(p, q₂)`. -/
def lensHomeo (p : ℕ) (q₁ q₂ : ZMod p) : Prop :=
  q₂ = q₁ ∨ q₂ = -q₁ ∨ q₁ * q₂ = 1 ∨ q₁ * q₂ = -1

/-- Reidemeister-Brody orientation-preserving homeomorphism criterion for `L(p, q₁)` and
`L(p, q₂)`. -/
def lensOrientHomeo (p : ℕ) (q₁ q₂ : ZMod p) : Prop :=
  q₂ = q₁ ∨ q₁ * q₂ = 1

/-- Whitehead oriented homotopy equivalence criterion for `L(p, q₁)` and `L(p, q₂)`. -/
def lensOrientHomotopy (p : ℕ) (q₁ q₂ : ZMod p) : Prop :=
  ∃ u : (ZMod p)ˣ, q₁ * q₂ = (u : ZMod p) ^ 2

/-- Integer-scaled Dedekind sum `4 p² s(q, p) = ∑_{b=1}^{p-1} (2b - p)(2(bq mod p) - p)`,
the summed Atiyah-Singer G-signature invariant of the lens space `L(p, q)`. -/
def dedekindSumScaled (q p : ℕ) : ℤ :=
  ∑ b ∈ Finset.Ico 1 p,
    (2 * (b : ℤ) - (p : ℤ)) * (2 * ((b * q % p : ℕ) : ℤ) - (p : ℤ))

theorem main :
    (∀ (p q₁ q₂ : ℕ), 2 ≤ p → Nat.Coprime q₁ p → Nat.Coprime q₂ p →
      ((lensHomeo p (q₁ : ZMod p) (q₂ : ZMod p) ∧
          dedekindSumScaled q₁ p = dedekindSumScaled q₂ p) ↔
        lensOrientHomeo p (q₁ : ZMod p) (q₂ : ZMod p))) ∧
    (∀ (p q : ℕ), 1 ≤ p → 1 ≤ q → Nat.Coprime q p →
      3 * (q : ℤ) ^ 2 * dedekindSumScaled q p + 3 * (p : ℤ) ^ 2 * dedekindSumScaled p q =
        (p : ℤ) * (q : ℤ) * ((p : ℤ) ^ 2 + (q : ℤ) ^ 2 + 1 - 3 * (p : ℤ) * (q : ℤ)) ∧
      (p : ℤ) ∣ 3 * dedekindSumScaled q p ∧
      (2 ≤ p → (dedekindSumScaled q p = 0 ↔ (q : ZMod p) ^ 2 = -1))) ∧
    (∀ (p : ℕ) (q₁ q₂ : (ZMod p)ˣ),
      (¬ ∃ u : ZMod p, u ^ 2 = -1) →
      lensHomeo p (q₁ : ZMod p) (q₂ : ZMod p) →
      lensOrientHomotopy p (q₁ : ZMod p) (q₂ : ZMod p) →
      lensOrientHomeo p (q₁ : ZMod p) (q₂ : ZMod p)) ∧
    (∀ (p : ℕ), 5 ≤ p → (∃ u : (ZMod p)ˣ, (u : ZMod p) ^ 2 = -1) →
      lensHomeo p (1 : ZMod p) ((p - 1 : ℕ) : ZMod p) ∧
      lensOrientHomotopy p (1 : ZMod p) ((p - 1 : ℕ) : ZMod p) ∧
      ¬ lensOrientHomeo p (1 : ZMod p) ((p - 1 : ℕ) : ZMod p) ∧
      dedekindSumScaled (p - 1) p < 0 ∧ 0 < dedekindSumScaled 1 p) := by
  sorry

end OMA.S_mo_468409
