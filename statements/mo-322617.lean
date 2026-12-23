import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# MathOverflow 322617 — Torsor Descriptions of `Bun_G`

This file formalizes the algebraic-group torsor, normality, and central-stabilizer (gerbe)
structure underlying the stack morphisms `Bun_G X → Bun_{GL_m} X` for `G ∈ {SL_n, Sp_{2n}, O_n}`:

1. **`SL_n ◁ GL_n` as a `𝔾_m`-torsor with `μ_n` central stabilizer**:
   - For any commutative ring `R` and `n ≥ 1`, `SL_n(R) = ker(det)` is normal in `GL_n(R)`,
     the quotient `GL_n(R) ⧸ SL_n(R)` is canonically isomorphic to `Rˣ` (explaining why
     `Bun_{SL_n}` is a `𝔾_m`-torsor over the determinant-trivial locus of `Bun_{GL_n}`), and the
     scalar matrices in `SL_n(R)` are precisely `μ_n(R) · I_n`.
2. **`Sp_{2n}` dichotomy and the `GSp_{2n}` `𝔾_m`-torsor**:
   - For `n = 1`, `Sp_2(R) = SL_2(R) = ker(det)` is normal in `GL_2(R)`.
   - For every `n ≥ 2` and every nontrivial commutative ring `R`, `Sp_{2n}(R)` is NOT normal in
     `GL_{2n}(R)` (obstructing a normal-quotient torsor description directly inside `GL_{2n}`).
   - However, for every `n ≥ 1`, `Sp_{2n}(R)` is normal in the symplectic similitude group
     `GSp_{2n}(R)` as the kernel of the surjective similitude character `μ : GSp_{2n}(R) →* Rˣ`,
     giving `GSp_{2n}(R) ⧸ ker(μ) ≃* Rˣ` (`Bun_{Sp_{2n}}` as a `𝔾_m`-torsor over the
     similitude-trivial locus of `Bun_{GSp_{2n}}`).
3. **`O_n` non-normality in `GL_n`, `μ_2`-torsor `O_n / SO_n ≃* μ_2`, and `μ_2`-gerbe center**:
   - For every `n ≥ 2` and every nontrivial commutative ring `R`, `O_n(R)` is NOT normal in
     `GL_n(R)`.
   - For every `n ≥ 1`, `det` restricts to a surjective homomorphism `O_n(R) →* μ_2(R)` with kernel
     `SO_n(R) = O_n(R) ∩ SL_n(R)`, giving `O_n(R) ⧸ SO_n(R) ≃* μ_2(R)`, and the scalar matrices
     in `O_n(R)` are precisely `μ_2(R) · I_n` (capturing the `μ_2`-gerbe stabilizer).
4. **Split orthogonal similitude `𝔾_m`-torsor `GO(H_{2m}) / O(H_{2m}) ≃* Rˣ`**:
   - For the split hyperbolic symmetric form `H_{2m} = [[0, I_m], [I_m, 0]]` and every `m ≥ 1`,
     the orthogonal group `O(H_{2m})` is the kernel of the surjective similitude character
     `μ : GO(H_{2m}) →* Rˣ`, yielding `GO(H_{2m}) ⧸ ker(μ) ≃* Rˣ`.
-/

namespace OMA.S_mo_322617

open Matrix

/-- The special linear subgroup `SL_n(R) = ker(det) ≤ GL_n(R)`. -/
abbrev slSubgroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) :=
  (Matrix.GeneralLinearGroup.det : GL (Fin n) R →* Rˣ).ker

/-- The `2`-torsion unit subgroup `μ_2(R) = {u ∈ Rˣ | u ^ 2 = 1} ≤ Rˣ`. -/
def mu2Subgroup (R : Type*) [CommRing R] : Subgroup Rˣ where
  carrier := { u : Rˣ | u ^ 2 = 1 }
  mul_mem' {a b} ha hb := by
    change (a * b) ^ 2 = 1
    rw [mul_pow, ha, hb, one_mul]
  one_mem' := one_pow 2
  inv_mem' {a} ha := by
    change a⁻¹ ^ 2 = 1
    rw [inv_pow, ha, inv_one]

/-- The symplectic subgroup `Sp_{2n}(R) ≤ GL_{2n}(R)` preserving Mathlib's canonical form `J`. -/
def spSubgroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n ⊕ Fin n) R) where
  carrier := { g : GL (Fin n ⊕ Fin n) R | g.1 ∈ Matrix.symplecticGroup (Fin n) R }
  mul_mem' {a b} ha hb := (Matrix.symplecticGroup (Fin n) R).mul_mem ha hb
  one_mem' := (Matrix.symplecticGroup (Fin n) R).one_mem
  inv_mem' {g} hg := by
    change (g⁻¹).1 * Matrix.J (Fin n) R * ((g⁻¹).1)ᵀ = Matrix.J (Fin n) R
    have hmul : g.1 * Matrix.J (Fin n) R * g.1ᵀ = Matrix.J (Fin n) R := hg
    calc
      (g⁻¹).1 * Matrix.J (Fin n) R * ((g⁻¹).1)ᵀ
          = (g⁻¹).1 * (g.1 * Matrix.J (Fin n) R * g.1ᵀ) * ((g⁻¹).1)ᵀ := by rw [hmul]
      _ = ((g⁻¹).1 * g.1) * Matrix.J (Fin n) R * (g.1ᵀ * ((g⁻¹).1)ᵀ) := by simp [Matrix.mul_assoc]
      _ = 1 * Matrix.J (Fin n) R * 1ᵀ := by rw [← Matrix.transpose_mul, Units.inv_mul]
      _ = Matrix.J (Fin n) R := by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- The symplectic similitude subgroup `GSp_{2n}(R) ≤ GL_{2n}(R)`. -/
def gspSubgroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n ⊕ Fin n) R) where
  carrier := { g : GL (Fin n ⊕ Fin n) R |
    ∃ μ : Rˣ, g.1 * Matrix.J (Fin n) R * g.1ᵀ = (μ : R) • Matrix.J (Fin n) R }
  mul_mem' := by
    rintro a b ⟨μa, ha⟩ ⟨μb, hb⟩
    refine ⟨μa * μb, ?_⟩
    calc
      (a * b).1 * Matrix.J (Fin n) R * (a * b).1ᵀ
          = a.1 * (b.1 * Matrix.J (Fin n) R * b.1ᵀ) * a.1ᵀ := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = a.1 * ((μb : R) • Matrix.J (Fin n) R) * a.1ᵀ := by rw [hb]
      _ = (μb : R) • (a.1 * Matrix.J (Fin n) R * a.1ᵀ) := by
            simp
      _ = (μb : R) • ((μa : R) • Matrix.J (Fin n) R) := by rw [ha]
      _ = ((μa * μb : Rˣ) : R) • Matrix.J (Fin n) R := by
            rw [smul_smul, Units.val_mul, mul_comm]
  one_mem' := ⟨1, by simp⟩
  inv_mem' := by
    rintro g ⟨μ, hg⟩
    refine ⟨μ⁻¹, ?_⟩
    have h1 : (g⁻¹).1 * (g.1 * Matrix.J (Fin n) R * g.1ᵀ) * ((g⁻¹).1)ᵀ =
        (g⁻¹).1 * ((μ : R) • Matrix.J (Fin n) R) * ((g⁻¹).1)ᵀ := by rw [hg]
    have hlhs : (g⁻¹).1 * (g.1 * Matrix.J (Fin n) R * g.1ᵀ) * ((g⁻¹).1)ᵀ = Matrix.J (Fin n) R := by
      calc
        (g⁻¹).1 * (g.1 * Matrix.J (Fin n) R * g.1ᵀ) * ((g⁻¹).1)ᵀ
            = ((g⁻¹).1 * g.1) * Matrix.J (Fin n) R * (g.1ᵀ * ((g⁻¹).1)ᵀ) := by
              simp [Matrix.mul_assoc]
        _ = 1 * Matrix.J (Fin n) R * 1ᵀ := by
              rw [← Matrix.transpose_mul, Units.inv_mul]
        _ = Matrix.J (Fin n) R := by
              rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hlhs, Matrix.mul_smul, Matrix.smul_mul] at h1
    calc
      (g⁻¹).1 * Matrix.J (Fin n) R * ((g⁻¹).1)ᵀ
          = ((μ⁻¹ : Rˣ) : R) • ((μ : R) • ((g⁻¹).1 * Matrix.J (Fin n) R * ((g⁻¹).1)ᵀ)) := by
            rw [smul_smul, Units.inv_mul, one_smul]
      _ = ((μ⁻¹ : Rˣ) : R) • Matrix.J (Fin n) R := by rw [← h1]

/-- The standard orthogonal subgroup `O_n(R) = {g ∈ GL_n(R) | g * gᵀ = 1}`. -/
def orthSubgroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := { g : GL (Fin n) R | g.1 * g.1ᵀ = 1 }
  mul_mem' {a b} ha hb := by
    change (a * b).1 * (a * b).1ᵀ = 1
    calc
      (a * b).1 * (a * b).1ᵀ = a.1 * (b.1 * b.1ᵀ) * a.1ᵀ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = a.1 * 1 * a.1ᵀ := by rw [hb]
      _ = 1 := by rw [Matrix.mul_one]; exact ha
  one_mem' := by simp
  inv_mem' {g} hg := by
    change (g⁻¹).1 * ((g⁻¹).1)ᵀ = 1
    have h : g.1 * g.1ᵀ = 1 := hg
    calc
      (g⁻¹).1 * ((g⁻¹).1)ᵀ = (g⁻¹).1 * (g.1 * g.1ᵀ) * ((g⁻¹).1)ᵀ := by
        rw [h, Matrix.mul_one]
      _ = ((g⁻¹).1 * g.1) * (g.1ᵀ * ((g⁻¹).1)ᵀ) := by simp
      _ = 1 * 1ᵀ := by rw [← Matrix.transpose_mul, Units.inv_mul]
      _ = 1 := by rw [Matrix.transpose_one, Matrix.one_mul]

/-- The split hyperbolic symmetric bilinear form `H_{2m} = [[0, I_m], [I_m, 0]]`. -/
def splitForm (m : ℕ) (R : Type*) [CommRing R] : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
  Matrix.fromBlocks 0 1 1 0

/-- The split orthogonal subgroup `O(H_{2m})(R) ≤ GL_{2m}(R)`. -/
def splitOrthSubgroup (m : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin m ⊕ Fin m) R) where
  carrier := { g : GL (Fin m ⊕ Fin m) R | g.1 * splitForm m R * g.1ᵀ = splitForm m R }
  mul_mem' {a b} ha hb := by
    change (a * b).1 * splitForm m R * (a * b).1ᵀ = splitForm m R
    calc
      (a * b).1 * splitForm m R * (a * b).1ᵀ
          = a.1 * (b.1 * splitForm m R * b.1ᵀ) * a.1ᵀ := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = a.1 * splitForm m R * a.1ᵀ := by rw [hb]
      _ = splitForm m R := ha
  one_mem' := by simp
  inv_mem' {g} hg := by
    change (g⁻¹).1 * splitForm m R * ((g⁻¹).1)ᵀ = splitForm m R
    have hmul : g.1 * splitForm m R * g.1ᵀ = splitForm m R := hg
    calc
      (g⁻¹).1 * splitForm m R * ((g⁻¹).1)ᵀ
          = (g⁻¹).1 * (g.1 * splitForm m R * g.1ᵀ) * ((g⁻¹).1)ᵀ := by rw [hmul]
      _ = ((g⁻¹).1 * g.1) * splitForm m R * (g.1ᵀ * ((g⁻¹).1)ᵀ) := by simp [Matrix.mul_assoc]
      _ = 1 * splitForm m R * 1ᵀ := by rw [← Matrix.transpose_mul, Units.inv_mul]
      _ = splitForm m R := by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- The split orthogonal similitude subgroup `GO(H_{2m})(R) ≤ GL_{2m}(R)`. -/
def splitOrthSimSubgroup (m : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin m ⊕ Fin m) R) where
  carrier := { g : GL (Fin m ⊕ Fin m) R |
    ∃ μ : Rˣ, g.1 * splitForm m R * g.1ᵀ = (μ : R) • splitForm m R }
  mul_mem' := by
    rintro a b ⟨μa, ha⟩ ⟨μb, hb⟩
    refine ⟨μa * μb, ?_⟩
    calc
      (a * b).1 * splitForm m R * (a * b).1ᵀ
          = a.1 * (b.1 * splitForm m R * b.1ᵀ) * a.1ᵀ := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = a.1 * ((μb : R) • splitForm m R) * a.1ᵀ := by rw [hb]
      _ = (μb : R) • (a.1 * splitForm m R * a.1ᵀ) := by
            simp
      _ = (μb : R) • ((μa : R) • splitForm m R) := by rw [ha]
      _ = ((μa * μb : Rˣ) : R) • splitForm m R := by
            rw [smul_smul, Units.val_mul, mul_comm]
  one_mem' := ⟨1, by simp⟩
  inv_mem' := by
    rintro g ⟨μ, hg⟩
    refine ⟨μ⁻¹, ?_⟩
    have h1 : (g⁻¹).1 * (g.1 * splitForm m R * g.1ᵀ) * ((g⁻¹).1)ᵀ =
        (g⁻¹).1 * ((μ : R) • splitForm m R) * ((g⁻¹).1)ᵀ := by rw [hg]
    have hlhs : (g⁻¹).1 * (g.1 * splitForm m R * g.1ᵀ) * ((g⁻¹).1)ᵀ = splitForm m R := by
      calc
        (g⁻¹).1 * (g.1 * splitForm m R * g.1ᵀ) * ((g⁻¹).1)ᵀ
            = ((g⁻¹).1 * g.1) * splitForm m R * (g.1ᵀ * ((g⁻¹).1)ᵀ) := by
              simp [Matrix.mul_assoc]
        _ = 1 * splitForm m R * 1ᵀ := by
              rw [← Matrix.transpose_mul, Units.inv_mul]
        _ = splitForm m R := by
              rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hlhs, Matrix.mul_smul, Matrix.smul_mul] at h1
    calc
      (g⁻¹).1 * splitForm m R * ((g⁻¹).1)ᵀ
          = ((μ⁻¹ : Rˣ) : R) • ((μ : R) • ((g⁻¹).1 * splitForm m R * ((g⁻¹).1)ᵀ)) := by
            rw [smul_smul, Units.inv_mul, one_smul]
      _ = ((μ⁻¹ : Rˣ) : R) • splitForm m R := by rw [← h1]

/-- Main theorem for MathOverflow 322617: torsor and normal-quotient structure for `SL_n`,
`Sp_{2n}`, `O_n`, and their similitude groups `GSp_{2n}` and `GO(H_{2m})`. -/
theorem main :
    (∀ (R : Type) [CommRing R] (n : ℕ), 0 < n →
      (slSubgroup n R).Normal ∧
      Nonempty ((GL (Fin n) R ⧸ slSubgroup n R) ≃* Rˣ) ∧
      ∀ g : GL (Fin n) R,
        (g ∈ slSubgroup n R ∧ ∃ c : Rˣ, g.1 = (c : R) • 1) ↔
        ∃ c : Rˣ, c ^ n = 1 ∧ g.1 = (c : R) • 1) ∧
    ((∀ (R : Type) [CommRing R],
        spSubgroup 1 R = (Matrix.GeneralLinearGroup.det : GL (Fin 1 ⊕ Fin 1) R →* Rˣ).ker) ∧
      (∀ (R : Type) [CommRing R] [Nontrivial R] (n : ℕ), 2 ≤ n →
        ¬ (spSubgroup n R).Normal) ∧
      (∀ (R : Type) [CommRing R] (n : ℕ), 0 < n →
        ∃ μ : gspSubgroup n R →* Rˣ,
          (∀ g : gspSubgroup n R,
            g.1.1 * Matrix.J (Fin n) R * g.1.1ᵀ = (μ g : R) • Matrix.J (Fin n) R) ∧
          (∀ g : gspSubgroup n R, g ∈ μ.ker ↔ g.1 ∈ spSubgroup n R) ∧
          Nonempty ((gspSubgroup n R ⧸ μ.ker) ≃* Rˣ))) ∧
    ((∀ (R : Type) [CommRing R] [Nontrivial R] (n : ℕ), 2 ≤ n →
        ¬ (orthSubgroup n R).Normal) ∧
      (∀ (R : Type) [CommRing R] (n : ℕ), 0 < n →
        (∃ d : orthSubgroup n R →* mu2Subgroup R,
          (∀ g : orthSubgroup n R, (d g : Rˣ) = Matrix.GeneralLinearGroup.det g.1) ∧
          (∀ g : orthSubgroup n R, g ∈ d.ker ↔ g.1 ∈ slSubgroup n R) ∧
          Nonempty ((orthSubgroup n R ⧸ d.ker) ≃* mu2Subgroup R)) ∧
        (∀ g : GL (Fin n) R,
          (g ∈ orthSubgroup n R ∧ ∃ c : Rˣ, g.1 = (c : R) • 1) ↔
          ∃ c : Rˣ, c ∈ mu2Subgroup R ∧ g.1 = (c : R) • 1))) ∧
    (∀ (R : Type) [CommRing R] (m : ℕ), 0 < m →
      ∃ μ : splitOrthSimSubgroup m R →* Rˣ,
        (∀ g : splitOrthSimSubgroup m R,
          g.1.1 * splitForm m R * g.1.1ᵀ = (μ g : R) • splitForm m R) ∧
        (∀ g : splitOrthSimSubgroup m R, g ∈ μ.ker ↔ g.1 ∈ splitOrthSubgroup m R) ∧
        Nonempty ((splitOrthSimSubgroup m R ⧸ μ.ker) ≃* Rˣ)) := by
  sorry

end OMA.S_mo_322617
