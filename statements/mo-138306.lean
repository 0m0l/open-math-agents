import Mathlib.Tactic.Ring

/-!
# Explicit Parshin construction for an elliptic curve over ℚ (mo-138306)

First-principles formalization of the explicit Parshin covering `p : C → E` associated
to a rational point `P ∈ E(ℚ)` on a smooth elliptic curve `E / ℚ : y² = x³ + A x + B`:

1. **Universal Weierstrass duplication, smoothness, and group-law closure**:
   - Exact degree-12 polynomial identity verifying that the duplication polynomials
     `(φ₂, ω₂)` satisfy the Weierstrass equation identically.
   - Exact discriminant Bézout identity `(27 B - 18 A x) f(x) + (6 A x² - 9 B x + 4 A²) f'(x) = 4 A³ + 27 B²`.
   - Smoothness of the plane quartic `C_{A,B} : z⁴ = x³ + A x + B` whenever `Δ(A, B) ≠ 0`.
   - Closure of the affine/projective chord-and-tangent addition law `ecAdd` on `E_{A,B}(ℚ)`.
2. **Exact branching of `π : C_{A,B} → E_{A,B}`, `(x, z) ↦ (x, z²)`**:
   - Unique preimage `(x, 0)` over every affine 2-torsion point `(x, 0) ∈ E_{A,B}[2]` (ramification `e = 2`).
   - Exact two-element fibre `{(x, z₀), (x, -z₀)}` over every non-2-torsion point `(x, z₀²)` (`z₀ ≠ 0`).
3. **Exact 2-torsion group and Parshin zero-sum on `E : y² = x³ - 25 x`**:
   - Complete classification `E[2](ℚ) = {O, (0, 0), (5, 0), (-5, 0)}` and exact Klein-four
     zero-sum `(0, 0) + (5, 0) + (-5, 0) = O`.
4. **Explicit degree-8 Parshin covering `p_{Q₀} : C_{-25, 0} → E_{-25, 0}` over `ℚ`**:
   - For the non-torsion rational point `P₀ = [2] Q₀ = (1681/144, -62279/1728)` with
     `Q₀ = (-4, 6)`, the covering `p_{Q₀}(R) = [2](π(R) + Q₀)` maps all four branch points
     `{∞, (0, 0), (5, 0), (-5, 0)} ⊂ C_{-25, 0}(ℚ)` through the four pairwise distinct
     rational preimages `[2]⁻¹(P₀) = {(-4, 6), (25/4, 75/8), (-5/9, -100/27), (45, -300)}`
     to the single rational point `P₀ ∈ E(ℚ)`.
5. **Riemann–Hurwitz genus**: `2 g - 2 = 8 (2·1 - 2) + 4 (2 - 1) ↔ g = 3`, matching the
   smooth plane quartic genus `(4 - 1)(4 - 2)/2 = 3 ≥ 2`.
-/

namespace OMA.S_mo_138306

/-- Discriminant `Δ(A, B) = -16 (4 A³ + 27 B²)` of the short Weierstrass curve `y² = x³ + A x + B`. -/
def weierstrassDisc (A B : ℚ) : ℚ :=
  -16 * (4 * A ^ 3 + 27 * B ^ 2)

/-- Numerator polynomial `φ₂(x) = x⁴ - 2 A x² - 8 B x + A²` of the duplication `x`-coordinate. -/
def phi2 (A B x : ℚ) : ℚ :=
  x ^ 4 - 2 * A * x ^ 2 - 8 * B * x + A ^ 2

/-- Numerator polynomial `ω₂(x)` of the duplication `y`-coordinate. -/
def omega2 (A B x : ℚ) : ℚ :=
  x ^ 6 + 5 * A * x ^ 4 + 20 * B * x ^ 3 - 5 * A ^ 2 * x ^ 2 - 4 * A * B * x - 8 * B ^ 2 - A ^ 3

/-- Membership of a projective point (`none` = point at infinity `O`, `some (x, y)` = affine point)
on the short Weierstrass elliptic curve `E_{A, B} : y² = x³ + A x + B`. -/
def OnEC (A B : ℚ) : Option (ℚ × ℚ) → Prop
  | none => True
  | some (x, y) => y ^ 2 = x ^ 3 + A * x + B

/-- Chord-and-tangent addition law on `E_{A, B} : y² = x³ + A x + B`. -/
def ecAdd (A : ℚ) : Option (ℚ × ℚ) → Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | none, Q => Q
  | P, none => P
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ = x₂ then
      if y₁ + y₂ = 0 then none
      else
        let lam := (3 * x₁ ^ 2 + A) / (2 * y₁)
        let x₃ := lam ^ 2 - 2 * x₁
        some (x₃, lam * (x₁ - x₃) - y₁)
    else
      let lam := (y₂ - y₁) / (x₂ - x₁)
      let x₃ := lam ^ 2 - x₁ - x₂
      some (x₃, lam * (x₁ - x₃) - y₁)

/-- Multiplication-by-2 map `[2] : E_{A, B} → E_{A, B}`. -/
def ecDouble (A : ℚ) (P : Option (ℚ × ℚ)) : Option (ℚ × ℚ) :=
  ecAdd A P P

/-- Membership of a point (`none` = `∞`, `some (x, z)` = affine point) on the
Parshin smooth plane quartic `C_{A, B} : z⁴ = x³ + A x + B`. -/
def OnParshin (A B : ℚ) : Option (ℚ × ℚ) → Prop
  | none => True
  | some (x, z) => z ^ 4 = x ^ 3 + A * x + B

/-- Degree-2 cover `π : C_{A, B} → E_{A, B}` sending `(x, z) ↦ (x, z²)` and `∞ ↦ O`. -/
def parshinPi : Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | none => none
  | some (x, z) => some (x, z ^ 2)

/-- Explicit degree-8 Parshin covering `p_{Q₀} = [2] ∘ τ_{+Q₀} ∘ π : C_{A, B} → E_{A, B}`
associated to the point `P = [2] Q₀ ∈ E_{A, B}(ℚ)`. -/
def parshinCover (A : ℚ) (Q₀ R : Option (ℚ × ℚ)) : Option (ℚ × ℚ) :=
  ecDouble A (ecAdd A (parshinPi R) Q₀)

/-- Explicit basepoint `Q₀ = (-4, 6)` on the congruent-number elliptic curve `E : y² = x³ - 25 x`. -/
def baseQ0 : Option (ℚ × ℚ) :=
  some (-4, 6)

/-- Target non-torsion rational point `P₀ = [2] Q₀ = (1681/144, -62279/1728)` on `E : y² = x³ - 25 x`. -/
def targetP0 : Option (ℚ × ℚ) :=
  some (1681 / 144, -62279 / 1728)

/-- Main theorem for `mo-138306`: universal Weierstrass duplication, smoothness, and
group-law closure; exact branching of `π : C_{A,B} → E_{A,B}`; exact 2-torsion group and
zero-sum on `y² = x³ - 25 x`; explicit degree-8 rational Parshin covering `p_{Q₀}`
branched exclusively over `P₀ = (1681/144, -62279/1728)`; and Riemann–Hurwitz genus `g = 3`. -/
theorem main :
    -- 1. Universal Weierstrass duplication identity, discriminant Bézout identity, smoothness, and group-law closure
    (∀ A B x : ℚ,
      omega2 A B x ^ 2 =
        phi2 A B x ^ 3 +
        16 * A * (x ^ 3 + A * x + B) ^ 2 * phi2 A B x +
        64 * B * (x ^ 3 + A * x + B) ^ 3) ∧
    (∀ A B x : ℚ,
      (27 * B - 18 * A * x) * (x ^ 3 + A * x + B) +
      (6 * A * x ^ 2 - 9 * B * x + 4 * A ^ 2) * (3 * x ^ 2 + A) =
        4 * A ^ 3 + 27 * B ^ 2) ∧
    (∀ A B x z : ℚ,
      weierstrassDisc A B ≠ 0 →
      z ^ 4 = x ^ 3 + A * x + B →
      3 * x ^ 2 + A = 0 →
      -4 * z ^ 3 = 0 → False) ∧
    (∀ A B : ℚ, ∀ P Q : Option (ℚ × ℚ),
      OnEC A B P → OnEC A B Q → OnEC A B (ecAdd A P Q)) ∧
    -- 2. Exact branching of `π : C_{A, B} → E_{A, B}`
    (∀ A B : ℚ, ∀ R : Option (ℚ × ℚ),
      OnParshin A B R → OnEC A B (parshinPi R)) ∧
    (∀ A B x : ℚ, x ^ 3 + A * x + B = 0 →
      ∀ R : Option (ℚ × ℚ),
        (OnParshin A B R ∧ parshinPi R = some (x, 0)) ↔ R = some (x, 0)) ∧
    (∀ A B x z₀ : ℚ, z₀ ≠ 0 → z₀ ^ 4 = x ^ 3 + A * x + B →
      some (x, z₀) ≠ some (x, -z₀) ∧
      ∀ R : Option (ℚ × ℚ),
        (OnParshin A B R ∧ parshinPi R = some (x, z₀ ^ 2)) ↔
          (R = some (x, z₀) ∨ R = some (x, -z₀))) ∧
    -- 3. Exact 2-torsion group and Parshin zero-sum on `E : y² = x³ - 25 x`
    (weierstrassDisc (-25) 0 = 1000000 ∧
     (∀ R : Option (ℚ × ℚ), OnEC (-25) 0 R →
       (ecDouble (-25) R = none ↔
         R = none ∨ R = some (0, 0) ∨ R = some (5, 0) ∨ R = some (-5, 0))) ∧
     ecAdd (-25) (some (0, 0)) (some (5, 0)) = some (-5, 0) ∧
     ecAdd (-25) (ecAdd (-25) (some (0, 0)) (some (5, 0))) (some (-5, 0)) = none) ∧
    -- 4. Explicit degree-8 rational Parshin covering `p_{Q₀}` for `P₀ = (1681/144, -62279/1728)`
    (OnEC (-25) 0 baseQ0 ∧
     OnEC (-25) 0 targetP0 ∧
     ecDouble (-25) baseQ0 = targetP0 ∧
     (∀ R : Option (ℚ × ℚ), OnParshin (-25) 0 R →
       OnEC (-25) 0 (parshinCover (-25) baseQ0 R)) ∧
     OnParshin (-25) 0 none ∧
     OnParshin (-25) 0 (some (0, 0)) ∧
     OnParshin (-25) 0 (some (5, 0)) ∧
     OnParshin (-25) 0 (some (-5, 0)) ∧
     ecAdd (-25) (parshinPi none) baseQ0 = some (-4, 6) ∧
     ecAdd (-25) (parshinPi (some (0, 0))) baseQ0 = some (25 / 4, 75 / 8) ∧
     ecAdd (-25) (parshinPi (some (5, 0))) baseQ0 = some (-5 / 9, -100 / 27) ∧
     ecAdd (-25) (parshinPi (some (-5, 0))) baseQ0 = some (45, -300) ∧
     parshinCover (-25) baseQ0 none = targetP0 ∧
     parshinCover (-25) baseQ0 (some (0, 0)) = targetP0 ∧
     parshinCover (-25) baseQ0 (some (5, 0)) = targetP0 ∧
     parshinCover (-25) baseQ0 (some (-5, 0)) = targetP0) ∧
    -- 5. Riemann–Hurwitz genus `g = 3` (matching the smooth plane quartic genus `(4 - 1)(4 - 2)/2 = 3`)
    (∀ g : Nat, (2 * g - 2 = 8 * (2 * 1 - 2) + 4 * (2 - 1) ∧ 1 ≤ g) ↔ g = 3) := by
  sorry

end OMA.S_mo_138306
