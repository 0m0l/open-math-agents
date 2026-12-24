import Mathlib

/-!
# Quaternion Algebras: Reduced Norm Multiplicativity, Splitting Criterion, and `M_2(K)` vs `ℍ`

Source: https://mathoverflow.net/questions/167877 (question body on a
quaternion algebra `B` over a totally real number field `F`, split at one
infinite place, contrasting the split case `B = M_2(ℚ)` with division algebras
and Shimura curves `M_{n,H}(B)`).

This statement formalizes four exact algebraic pillars of the quaternion
algebra `B = (a, b)_K` with basis `1, i, j, k` (`i^2 = a, j^2 = b, ij = -ji = k`):

1. **Exact multiplicativity of the reduced norm (Euler's four-square identity):**
   with `qmul a b p q` and `nrd a b (t, x, y, z) = t^2 - a x^2 - b y^2 + a b z^2`
   over any commutative ring `R`, `nrd a b (qmul a b p q) = nrd a b p * nrd a b q`,
   and `qmul a b p (qconj p) = (nrd a b p, 0, 0, 0)`!
2. **Exact invertibility criterion over any field `K`:**
   `nrd a b p ≠ 0` gives an explicit two-sided inverse `p⁻¹` (`qmul a b p p⁻¹ = 1`
   and `qmul a b p⁻¹ p = 1`); in particular, `(a, b)_K` has no nonzero zero
   divisors iff `nrd a b` represents `0` only trivially!
3. **Explicit splitting isomorphism `(1, 1)_K ≃ M_2(K)` (`Char ≠ 2`):**
   the linear map `(t, x, y, z) ↦ !![t + x, y + z; y - z, t - x]` is a
   multiplicative **bijection** (for `(2 : K) ≠ 0`) intertwining `nrd 1 1` with
   `Matrix.det` — exhibiting `M_2(ℚ)` as the split quaternion algebra `(1, 1)_ℚ`
   with explicit nonzero zero-norm element `(1, 1, 0, 0)`!
4. **Ramified division-algebra obstruction `(-1, -1)_ℝ`:**
   for Hamilton's quaternions over `ℝ`, `nrd (-1) (-1) p = 0 ↔ p = (0, 0, 0, 0)`,
   so every nonzero quaternion has a two-sided inverse (no splitting over `ℝ`!).

What is not formalized: Carayol's bad/good reduction theory for Shimura
curves or integral pairings between quaternionic Hecke algebras and cusp forms.

Credit: @yhay81
-/

namespace OMA.S_mo_167877

/-- Quaternion multiplication on `R⁴` for the algebra `(a, b)_R`. -/
def qmul {R : Type} [CommRing R] (a b : R) (p q : R × R × R × R) : R × R × R × R :=
  let t₁ := p.1; let x₁ := p.2.1; let y₁ := p.2.2.1; let z₁ := p.2.2.2
  let t₂ := q.1; let x₂ := q.2.1; let y₂ := q.2.2.1; let z₂ := q.2.2.2
  (t₁ * t₂ + a * x₁ * x₂ + b * y₁ * y₂ - a * b * z₁ * z₂,
   t₁ * x₂ + x₁ * t₂ - b * y₁ * z₂ + b * z₁ * y₂,
   t₁ * y₂ + a * x₁ * z₂ + y₁ * t₂ - a * z₁ * x₂,
   t₁ * z₂ + x₁ * y₂ - y₁ * x₂ + z₁ * t₂)

/-- Quaternion conjugation `(t, x, y, z) ↦ (t, -x, -y, -z)`. -/
def qconj {R : Type} [CommRing R] (p : R × R × R × R) : R × R × R × R :=
  (p.1, -p.2.1, -p.2.2.1, -p.2.2.2)

/-- Reduced norm `t^2 - a x^2 - b y^2 + a b z^2`. -/
def nrd {R : Type} [CommRing R] (a b : R) (p : R × R × R × R) : R :=
  p.1 ^ 2 - a * p.2.1 ^ 2 - b * p.2.2.1 ^ 2 + a * b * p.2.2.2 ^ 2

theorem main :
    (∀ (R : Type) [CommRing R] (a b : R) (p q : R × R × R × R),
      nrd a b (qmul a b p q) = nrd a b p * nrd a b q ∧
      qmul a b p (qconj p) = (nrd a b p, 0, 0, 0) ∧
      qmul a b (qconj p) p = (nrd a b p, 0, 0, 0)) ∧
    (∀ (K : Type) [Field K] (a b : K) (p : K × K × K × K),
      nrd a b p ≠ 0 →
      ∃ r : K × K × K × K, qmul a b p r = (1, 0, 0, 0) ∧ qmul a b r p = (1, 0, 0, 0)) ∧
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      let φ : K × K × K × K → Matrix (Fin 2) (Fin 2) K :=
        fun p ↦ !![p.1 + p.2.1, p.2.2.1 + p.2.2.2; p.2.2.1 - p.2.2.2, p.1 - p.2.1];
      Function.Bijective φ ∧
      (∀ p q : K × K × K × K, φ (qmul 1 1 p q) = φ p * φ q) ∧
      (∀ p : K × K × K × K, (φ p).det = nrd 1 1 p) ∧
      ((1, 1, 0, 0) ≠ ((0 : K), 0, 0, 0) ∧ nrd (1 : K) 1 (1, 1, 0, 0) = 0)) ∧
    (∀ p : ℝ × ℝ × ℝ × ℝ,
      nrd (-1 : ℝ) (-1) p = 0 ↔ p = (0, 0, 0, 0)) := by
  sorry

end OMA.S_mo_167877
