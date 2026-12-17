import Mathlib.Algebra.Field.Basic

namespace OMA.S_mo_173556

/-- A field `E` equipped with an involutive field automorphism `conj` (modeling `ℂ / ℝ`). -/
structure FieldInvolution (E : Type*) [Field E] where
  conj : E → E
  map_one : conj 1 = 1
  map_add : ∀ x y : E, conj (x + y) = conj x + conj y
  map_mul : ∀ x y : E, conj (x * y) = conj x * conj y
  invol : ∀ x : E, conj (conj x) = x

/-- A `2 × 2` matrix over a field `F`. -/
structure Mat2 (F : Type*) where
  a : F
  b : F
  c : F
  d : F

/-- Multiplication of `2 × 2` matrices. -/
def mat2Mul {F : Type*} [Field F] (M N : Mat2 F) : Mat2 F where
  a := M.a * N.a + M.b * N.c
  b := M.a * N.b + M.b * N.d
  c := M.c * N.a + M.d * N.c
  d := M.c * N.b + M.d * N.d

/-- Action of a `2 × 2` matrix on `F × F`. -/
def mat2Apply {F : Type*} [Field F] (M : Mat2 F) (v : F × F) : F × F :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

/-- Scalar multiplication on `2 × 2` matrices. -/
def mat2Scale {F : Type*} [Field F] (s : F) (M : Mat2 F) : Mat2 F :=
  ⟨s * M.a, s * M.b, s * M.c, s * M.d⟩

/-- The real Weil group `W_ℝ = Eˣ ⊔ j · Eˣ` attached to a field with involution `(E, conj)`.
`(false, z)` represents `z ∈ Eˣ` and `(true, z)` represents `j · z` with `j² = -1` and `j z j⁻¹ = conj z`. -/
abbrev WeilR (E : Type*) [Field E] : Type _ := Bool × { z : E // z ≠ 0 }

/-- Group multiplication in `W_ℝ = Eˣ ⊔ j · Eˣ`. -/
def weilMul {E : Type*} [Field E] (σ : FieldInvolution E) (g h : WeilR E) : WeilR E :=
  match g, h with
  | (false, z1), (false, z2) =>
      (false, ⟨z1.1 * z2.1, mul_ne_zero z1.2 z2.2⟩)
  | (false, z1), (true, z2) =>
      (true, ⟨σ.conj z1.1 * z2.1,
        mul_ne_zero (fun h0 => z1.2 (by
          have h1 := congrArg σ.conj h0
          rw [σ.invol] at h1
          have hz0 : σ.conj 0 = 0 := by
            have hadd := σ.map_add 0 0
            rw [add_zero] at hadd
            exact add_left_cancel (hadd.symm.trans (add_zero _).symm)
          rw [hz0] at h1
          exact h1)) z2.2⟩)
  | (true, z1), (false, z2) =>
      (true, ⟨z1.1 * z2.1, mul_ne_zero z1.2 z2.2⟩)
  | (true, z1), (true, z2) =>
      (false, ⟨-(σ.conj z1.1 * z2.1),
        neg_ne_zero.mpr (mul_ne_zero (fun h0 => z1.2 (by
          have h1 := congrArg σ.conj h0
          rw [σ.invol] at h1
          have hz0 : σ.conj 0 = 0 := by
            have hadd := σ.map_add 0 0
            rw [add_zero] at hadd
            exact add_left_cancel (hadd.symm.trans (add_zero _).symm)
          rw [hz0] at h1
          exact h1)) z2.2)⟩)

/-- A multiplicative character `χ : Eˣ → Fˣ`. -/
structure MultChar (E F : Type*) [Field E] [Field F] where
  toFun : { z : E // z ≠ 0 } → F
  map_one : toFun ⟨1, one_ne_zero⟩ = 1
  map_mul : ∀ u v : { z : E // z ≠ 0 },
    toFun ⟨u.1 * v.1, mul_ne_zero u.2 v.2⟩ = toFun u * toFun v
  ne_zero : ∀ u : { z : E // z ≠ 0 }, toFun u ≠ 0

/-- The conjugate of a nonzero element under `σ : FieldInvolution E`. -/
def conjUnit {E : Type*} [Field E] (σ : FieldInvolution E) (u : { z : E // z ≠ 0 }) :
    { z : E // z ≠ 0 } :=
  ⟨σ.conj u.1, fun h0 => u.2 (by
    have h1 := congrArg σ.conj h0
    rw [σ.invol] at h1
    have hz0 : σ.conj 0 = 0 := by
      have hadd := σ.map_add 0 0
      rw [add_zero] at hadd
      exact add_left_cancel (hadd.symm.trans (add_zero _).symm)
    rw [hz0] at h1
    exact h1)⟩

/-- The induced `2`-dimensional Weil-group parameter `φ_χ = Ind_{W_ℂ}^{W_ℝ}(χ) : W_ℝ → GL₂(F)`. -/
def indWeilParam {E F : Type*} [Field E] [Field F]
    (σ : FieldInvolution E) (χ : MultChar E F) (g : WeilR E) : Mat2 F :=
  match g with
  | (false, z) => ⟨χ.toFun z, 0, 0, χ.toFun (conjUnit σ z)⟩
  | (true, z) => ⟨0, χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ * χ.toFun (conjUnit σ z), χ.toFun z, 0⟩

/-- A `2`-dimensional representation `ρ : WeilR E → Mat2 F` is irreducible if no nonzero vector
in `F × F` spans a `W_ℝ`-invariant line. -/
def IsIrredWeilParam {E F : Type*} [Field E] [Field F] (ρ : WeilR E → Mat2 F) : Prop :=
  ∀ v : F × F, v ≠ (0, 0) →
    ¬ ∀ g : WeilR E, v.1 * (mat2Apply (ρ g) v).2 = v.2 * (mat2Apply (ρ g) v).1

/-- Quadratic sign character `sgn : W_ℝ / W_ℂ → {±1}`. -/
def weilSgn {E F : Type*} [Field E] [Field F] (g : WeilR E) : F :=
  if g.1 then -1 else 1

/-- Multiplication in the Gaussian integers `ℤ[i]`. -/
def gaussMul (u v : ℤ × ℤ) : ℤ × ℤ :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- Complex conjugation in `ℤ[i]`. -/
def gaussConj (u : ℤ × ℤ) : ℤ × ℤ :=
  (u.1, -u.2)

/-- Natural-number power in `ℤ[i]`. -/
def gaussPow (u : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => gaussMul u (gaussPow u n)

/--
Archimedean Local Langlands Base Change (`ℂ / ℝ`) for discrete series of `GL₂(ℝ)`:

1. **Weil-group parameter & homomorphism**: `φ_χ = Ind_{W_ℂ}^{W_ℝ}(χ) : W_ℝ → GL₂(F)` is a
   group homomorphism (`φ_χ(g · h) = φ_χ(g) · φ_χ(h)` and `φ_χ(1) = I₂`), and `weilMul` is
   associative.
2. **Discrete series irreducibility criterion**:
   - Whenever `χ ≠ χ ∘ conj`, `φ_χ` is irreducible on `W_ℝ` (a discrete series parameter).
   - Conversely, if `χ = χ ∘ conj` and `χ(-1)` has a square root in `F`, then `φ_χ` is reducible.
3. **Base change restriction to `W_ℂ` (conjugate principal series) & quadratic-twist invariance**:
   - Restricting `φ_χ` to `W_ℂ` splits into the direct sum `χ ⊕ (χ ∘ conj)` on `F e₁ ⊕ F e₂`
     (a reducible principal series parameter, since `GL₂(ℂ)` has no discrete series), which is
     Galois-invariant via conjugation by `φ_χ(j)`.
   - Twisting `φ_χ` by the quadratic character `sgn : W_ℝ / W_ℂ → {±1}` yields an isomorphic
     representation via `S = diag(1, -1)`: `S · φ_χ(g) · S = sgn(g) · φ_χ(g)` (fixed point of
     quadratic twist, so the base-change fiber over a discrete series lift is a singleton).
4. **Separation of algebraic discrete-series characters `z^p z̄^q`**:
   For all `p, q : ℕ`, `z^p z̄^q = z^q z̄^p` holds for all nonzero `z ∈ ℤ[i]` if and only if
   `p = q` (witnessed by `z = 3 + 4i`), confirming that every weight `p ≠ q` yields an
   irreducible discrete series parameter whose base change to `GL₂(ℂ)` is the conjugate
   principal series `z^p z̄^q ⊕ z^q z̄^p`.
-/
theorem main :
    (∀ (E F : Type) [Field E] [Field F] (σ : FieldInvolution E) (χ : MultChar E F),
      (∀ g h k : WeilR E, weilMul σ (weilMul σ g h) k = weilMul σ g (weilMul σ h k)) ∧
      indWeilParam σ χ (false, ⟨1, one_ne_zero⟩) = ⟨1, 0, 0, 1⟩ ∧
      (∀ g h : WeilR E,
        indWeilParam σ χ (weilMul σ g h) =
          mat2Mul (indWeilParam σ χ g) (indWeilParam σ χ h))) ∧
    (∀ (E F : Type) [Field E] [Field F] (σ : FieldInvolution E) (χ : MultChar E F),
      ((∃ z : { z : E // z ≠ 0 }, χ.toFun z ≠ χ.toFun (conjUnit σ z)) →
        IsIrredWeilParam (indWeilParam σ χ)) ∧
      ((∀ z : { z : E // z ≠ 0 }, χ.toFun z = χ.toFun (conjUnit σ z)) →
        (∃ s : F, s * s = χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩) →
        ¬ IsIrredWeilParam (indWeilParam σ χ))) ∧
    (∀ (E F : Type) [Field E] [Field F] (σ : FieldInvolution E) (χ : MultChar E F),
      (∀ z : { z : E // z ≠ 0 },
        mat2Apply (indWeilParam σ χ (false, z)) (1, 0) = (χ.toFun z, 0) ∧
        mat2Apply (indWeilParam σ χ (false, z)) (0, 1) = (0, χ.toFun (conjUnit σ z))) ∧
      (∀ z : { z : E // z ≠ 0 },
        mat2Mul (indWeilParam σ χ (true, ⟨1, one_ne_zero⟩)) (indWeilParam σ χ (false, z)) =
        mat2Mul (indWeilParam σ χ (false, conjUnit σ z)) (indWeilParam σ χ (true, ⟨1, one_ne_zero⟩))) ∧
      (∀ g : WeilR E,
        mat2Mul (mat2Mul ⟨1, 0, 0, -1⟩ (indWeilParam σ χ g)) ⟨1, 0, 0, -1⟩ =
        mat2Scale (weilSgn g) (indWeilParam σ χ g))) ∧
    (∀ p q : ℕ,
      (∀ z : ℤ × ℤ, z ≠ (0, 0) →
        gaussMul (gaussPow z p) (gaussPow (gaussConj z) q) =
        gaussMul (gaussPow z q) (gaussPow (gaussConj z) p)) ↔ p = q) := by
  sorry

end OMA.S_mo_173556
