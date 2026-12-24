import Mathlib

/-!
# Weighted `S¹`-actions on `S³` producing weighted projective lines `ℙ¹_{m,n}`

Source: https://mathoverflow.net/q/203363 (comment [1] on the question, first comment
in chronological order).

In discussing the distinction between spaces that are locally quotients by a finite
group and those that are globally quotients by a compact group with finite stabilizers,
the comment observes that one can define actions of `S¹` on `S³` whose quotient is the
weighted projective line `ℙ¹_{m,n}` (an inadmissible orbifold when `m ≠ n` with coprime
`m, n ≥ 1`).

For any coprime positive integers `m, n : ℕ`, we equip the unit 3-sphere
`S³ = {p : ℂ × ℂ // ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}` with the weighted `Circle`-action
`z • (w₁, w₂) = (z ^ m * w₁, z ^ n * w₂)`. We state:
1. This defines a continuous, effective `Circle`-action on `S³` whose stabilizers are
   finite at every point: trivial when `w₁ ≠ 0` and `w₂ ≠ 0`, equal to the cyclic group
   `μ_m = {z ∈ S¹ | z ^ m = 1}` (of cardinality `m`) when `w₂ = 0`, and equal to `μ_n`
   (of cardinality `n`) when `w₁ = 0`.
2. There is a homeomorphism `π : S³ / S¹ ≃ₜ OnePoint ℂ` sending the orbit of `(w₁, w₂)`
   to `w₂ ^ m / w₁ ^ n` when `w₁ ≠ 0` and to `∞` when `w₁ = 0`.
3. The two affine open sets `{q | π q ≠ ∞}` and `{q | π q ≠ 0}` covering `S³ / S¹`
   are homeomorphic to the finite cyclic disk quotients `D / μ_m` (with action
   `ζ • z = ζ ^ n * z`) and `D / μ_n` (with action `ζ • z = ζ ^ m * z`), respectively,
   where `D = {z : ℂ // ‖z‖ < 1}` and both finite actions are continuous and effective,
   sending `0 ∈ D` to `π⁻¹(0)` and `π⁻¹(∞)` respectively.
4. When `m ≠ n`, the isotropy groups at `(1, 0)` and `(0, 1)` have distinct finite
   cardinalities `m ≠ n` (hence are non-isomorphic).

Not stated: the smooth orbifold atlas compatibility / manifold-branched-covering
question in the question body, the general global Lie group quotient theorem
(mentioned in a later comment), and the proof of inadmissibility via the orbifold
fundamental group / universal covering theorem.

Conventions: `Circle` is Mathlib's unit circle group in `ℂ`, `OnePoint ℂ` is the
one-point compactification of `ℂ` (`ℙ¹(ℂ) ≅ S²`), and `MulAction.orbitRel` gives the
orbit space quotient with the quotient topology.

Credit: @yhay81
-/

namespace OMA.S_mo_203363

open scoped OnePoint

/-- The unit 3-sphere in `ℂ × ℂ`. -/
abbrev S3 : Type := {p : ℂ × ℂ // ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

/-- The open unit disk in `ℂ`. -/
abbrev UnitDisk : Type := {z : ℂ // ‖z‖ < 1}

/-- The group of `k`-th roots of unity in `Circle`. -/
def rootsOfUnityCircle (k : ℕ) : Subgroup Circle where
  carrier := {z : Circle | (z : ℂ) ^ k = 1}
  mul_mem' {a b} ha hb := by
    change ((a * b : Circle) : ℂ) ^ k = 1
    rw [Circle.coe_mul, mul_pow, ha, hb, one_mul]
  one_mem' := by change ((1 : Circle) : ℂ) ^ k = 1; simp
  inv_mem' {a} ha := by
    change ((a⁻¹ : Circle) : ℂ) ^ k = 1
    rw [Circle.coe_inv_eq_conj, ← map_pow, ha, map_one]

/-- The weighted `Circle`-action `z • (w₁, w₂) = (z^m w₁, z^n w₂)` on `S³`. -/
def weightedAction (m n : ℕ) : MulAction Circle S3 where
  smul z p := ⟨((z : ℂ) ^ m * p.1.1, (z : ℂ) ^ n * p.1.2), by
    have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    simp only [norm_mul, norm_pow, hz, one_pow, one_mul]
    exact p.2⟩
  one_smul p := by
    apply Subtype.ext; apply Prod.ext
    · change ((1 : Circle) : ℂ) ^ m * p.1.1 = p.1.1; simp
    · change ((1 : Circle) : ℂ) ^ n * p.1.2 = p.1.2; simp
  mul_smul z₁ z₂ p := by
    apply Subtype.ext; apply Prod.ext
    · change (((z₁ * z₂ : Circle) : ℂ) ^ m) * p.1.1 = (z₁ : ℂ) ^ m * ((z₂ : ℂ) ^ m * p.1.1)
      rw [Circle.coe_mul, mul_pow, mul_assoc]
    · change (((z₁ * z₂ : Circle) : ℂ) ^ n) * p.1.2 = (z₁ : ℂ) ^ n * ((z₂ : ℂ) ^ n * p.1.2)
      rw [Circle.coe_mul, mul_pow, mul_assoc]

/-- The rotation action `ζ • z = ζ^k * z` of `μ_r` on the open unit disk. -/
def diskAction (r k : ℕ) : MulAction (rootsOfUnityCircle r) UnitDisk where
  smul ζ z := ⟨((ζ : Circle) : ℂ) ^ k * z.1, by
    have hζ : ‖((ζ : Circle) : ℂ)‖ = 1 := Circle.norm_coe ζ.1
    rw [norm_mul, norm_pow, hζ, one_pow, one_mul]
    exact z.2⟩
  one_smul z := by
    apply Subtype.ext
    change ((1 : Circle) : ℂ) ^ k * z.1 = z.1; simp
  mul_smul ζ₁ ζ₂ z := by
    apply Subtype.ext
    change (((ζ₁.1 * ζ₂.1 : Circle) : ℂ) ^ k) * z.1 =
      (ζ₁.1 : ℂ) ^ k * ((ζ₂.1 : ℂ) ^ k * z.1)
    rw [Circle.coe_mul, mul_pow, mul_assoc]

theorem main :
    ∀ (m n : ℕ), 0 < m → 0 < n → Nat.Coprime m n →
      letI : MulAction Circle S3 := weightedAction m n
      letI : MulAction (rootsOfUnityCircle m) UnitDisk := diskAction m n
      letI : MulAction (rootsOfUnityCircle n) UnitDisk := diskAction n m
      ContinuousSMul Circle S3 ∧
      (∀ z : Circle, (∀ p : S3, z • p = p) → z = 1) ∧
      (∀ p : S3, Finite (MulAction.stabilizer Circle p)) ∧
      (∀ p : S3, p.1.1 ≠ 0 → p.1.2 ≠ 0 → MulAction.stabilizer Circle p = ⊥) ∧
      (∀ p : S3, p.1.2 = 0 →
        MulAction.stabilizer Circle p = rootsOfUnityCircle m ∧
        Nat.card (MulAction.stabilizer Circle p) = m) ∧
      (∀ p : S3, p.1.1 = 0 →
        MulAction.stabilizer Circle p = rootsOfUnityCircle n ∧
        Nat.card (MulAction.stabilizer Circle p) = n) ∧
      ContinuousSMul (rootsOfUnityCircle m) UnitDisk ∧
      ContinuousSMul (rootsOfUnityCircle n) UnitDisk ∧
      (∀ ζ : rootsOfUnityCircle m, (∀ z : UnitDisk, ζ • z = z) → ζ = 1) ∧
      (∀ ζ : rootsOfUnityCircle n, (∀ z : UnitDisk, ζ • z = z) → ζ = 1) ∧
      (∃ (π : Quotient (MulAction.orbitRel Circle S3) ≃ₜ OnePoint ℂ),
        (∀ p : S3, π (Quotient.mk _ p) =
          if p.1.1 = 0 then (∞ : OnePoint ℂ) else ((p.1.2 ^ m / p.1.1 ^ n : ℂ) : OnePoint ℂ)) ∧
        (∃ (φ₁ : Quotient (MulAction.orbitRel (rootsOfUnityCircle m) UnitDisk) ≃ₜ
              {q : Quotient (MulAction.orbitRel Circle S3) // π q ≠ (∞ : OnePoint ℂ)}),
          (φ₁ (Quotient.mk _ ⟨0, by simp⟩)).1 =
            Quotient.mk _ ⟨(1, 0), by simp⟩) ∧
        (∃ (φ₂ : Quotient (MulAction.orbitRel (rootsOfUnityCircle n) UnitDisk) ≃ₜ
              {q : Quotient (MulAction.orbitRel Circle S3) // π q ≠ ((0 : ℂ) : OnePoint ℂ)}),
          (φ₂ (Quotient.mk _ ⟨0, by simp⟩)).1 =
            Quotient.mk _ ⟨(0, 1), by simp⟩)) ∧
      (m ≠ n →
        IsEmpty ((MulAction.stabilizer Circle (⟨(1, 0), by simp⟩ : S3)) ≃*
          (MulAction.stabilizer Circle (⟨(0, 1), by simp⟩ : S3)))) := by
  sorry

end OMA.S_mo_203363
