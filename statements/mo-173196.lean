import Mathlib

/-!
# Galois cohomology H^1(R, SO(p,q)) and H^1(R, SU(p,q))

Source: https://mathoverflow.net/questions/173196

Both H^1(R, SO(p,q)) and H^1(R, SU(p,q)) are canonically in bijection with the set of
isomorphism classes of nondegenerate forms of n = p + q variables with the same determinant
as F_{p,q}, modulo squares for SO(p,q) and modulo norms for SU(p,q).
-/

namespace OMA.S_mo_173196

open Matrix

/-- The standard signature `(p, q)` diagonal matrix over `ℂ`. -/
def J (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
  Matrix.diagonal fun i => if i.1 < p then 1 else -1

/-- The standard signature `(p, q)` diagonal matrix over `ℝ`. -/
def JR (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ :=
  Matrix.diagonal fun i => if i.1 < p then 1 else -1

/-- `J p q` as a unit in the matrix ring. -/
def JUnit (p q : ℕ) : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ :=
  have hJ : J p q * J p q = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hp : i.1 < p <;> simp [J, hp]
    · simp [J, hij]
  ⟨J p q, J p q, hJ, hJ⟩

/-- The complex points `SO(p, q)(ℂ)` as a subgroup of `GL_{p+q}(ℂ)`. -/
def SO_C (p q : ℕ) : Subgroup (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ where
  carrier := { A | A.val.det = 1 ∧ A.valᵀ * J p q * A.val = J p q }
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    refine ⟨by simp [hA.1, hB.1], ?_⟩
    calc
      (A * B).valᵀ * J p q * (A * B).val
          = B.valᵀ * (A.valᵀ * J p q * A.val) * B.val := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B.valᵀ * J p q * B.val := by rw [hA.2]
      _ = J p q := hB.2
  inv_mem' {A} hA := by
    have hmul : A.val * (A⁻¹).val = 1 := A.mul_inv
    have hdet : (A⁻¹).val.det = 1 := by
      have h := congrArg Matrix.det hmul
      rw [Matrix.det_mul, hA.1, one_mul, Matrix.det_one] at h
      exact h
    refine ⟨hdet, ?_⟩
    calc
      ((A⁻¹).val)ᵀ * J p q * (A⁻¹).val
          = ((A⁻¹).val)ᵀ * (A.valᵀ * J p q * A.val) * (A⁻¹).val := by rw [hA.2]
      _ = (A.val * (A⁻¹).val)ᵀ * J p q * (A.val * (A⁻¹).val) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = J p q := by rw [hmul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Complex conjugation on `GL_n(ℂ)`. -/
noncomputable def conjGL (n : ℕ) :
    (Matrix (Fin n) (Fin n) ℂ)ˣ →* (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  Units.map (RingHom.mapMatrix (starRingEnd ℂ)).toMonoidHom

/-- The Galois action of `Gal(ℂ/ℝ)` on `SO(p, q)(ℂ)`. -/
noncomputable def σ_SO (p q : ℕ) : SO_C p q →* SO_C p q where
  toFun A := ⟨conjGL (p + q) A.1, by
    have hJ : (J p q).map (starRingEnd ℂ) = J p q := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hp : i.1 < p <;> simp [J, hp]
      · simp [J, hij]
    have hdet : (A.1.val.map (starRingEnd ℂ)).det = 1 := by
      change ((RingHom.mapMatrix (starRingEnd ℂ)) A.1.val).det = 1
      rw [← RingHom.map_det, A.2.1, map_one]
    have hform : (A.1.val.map (starRingEnd ℂ))ᵀ * J p q * (A.1.val.map (starRingEnd ℂ)) =
        J p q := by
      have hmap := congrArg (fun M => M.map (starRingEnd ℂ)) A.2.2
      simpa [RingHom.mapMatrix_apply, Matrix.transpose_map, hJ] using hmap
    exact ⟨hdet, hform⟩⟩
  map_one' := by ext; simp [conjGL]
  map_mul' A B := by ext; simp [conjGL]

/-- The complex points `SU(p, q)(ℂ) = SL_{p+q}(ℂ)` as a subgroup of `GL_{p+q}(ℂ)`. -/
def SU_C (p q : ℕ) : Subgroup (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ where
  carrier := { A | A.val.det = 1 }
  one_mem' := by simp
  mul_mem' {A B} hA hB := by
    change (A * B).val.det = 1
    rw [Units.val_mul, Matrix.det_mul, hA, hB, one_mul]
  inv_mem' {A} hA := by
    change (A⁻¹).val.det = 1
    have h := congrArg Matrix.det (show A.val * (A⁻¹).val = 1 from A.mul_inv)
    rw [Matrix.det_mul, hA, one_mul, Matrix.det_one] at h
    exact h

/-- The outer involution `A ↦ J * (A⁻¹)ᴴ * J` on `GL_{p+q}(ℂ)`. -/
def invConjT (p q : ℕ) :
    (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ →* (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ where
  toFun A :=
    let AinvH : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ :=
      ⟨(A⁻¹).valᴴ, A.valᴴ,
        by rw [← Matrix.conjTranspose_mul, A.mul_inv, Matrix.conjTranspose_one],
        by rw [← Matrix.conjTranspose_mul, A.inv_mul, Matrix.conjTranspose_one]⟩
    JUnit p q * AinvH * JUnit p q
  map_one' := by
    ext
    have hJ : J p q * J p q = 1 := (JUnit p q).mul_inv
    simp [JUnit, hJ]
  map_mul' A B := by
    apply Units.ext
    simp only [Units.val_mul, JUnit, Matrix.mul_assoc]
    have hJ : J p q * J p q = 1 := (JUnit p q).mul_inv
    have hinv : ((A * B)⁻¹).valᴴ = (A⁻¹).valᴴ * (B⁻¹).valᴴ := by
      rw [_root_.mul_inv_rev, Units.val_mul, Matrix.conjTranspose_mul]
    rw [hinv]
    calc
      J p q * ((A⁻¹).valᴴ * (B⁻¹).valᴴ * J p q)
          = J p q * ((A⁻¹).valᴴ * (J p q * J p q) * (B⁻¹).valᴴ * J p q) := by
              rw [hJ, Matrix.mul_one]
      _ = J p q * ((A⁻¹).valᴴ * (J p q * (J p q * ((B⁻¹).valᴴ * J p q)))) := by
              simp only [Matrix.mul_assoc]

/-- The Galois action of `Gal(ℂ/ℝ)` on `SU(p, q)(ℂ)`. -/
def σ_SU (p q : ℕ) : SU_C p q →* SU_C p q where
  toFun A := ⟨invConjT p q A.1, by
    change (J p q * (A.1⁻¹).valᴴ * J p q).det = 1
    have hdetinv : (A.1⁻¹).val.det = 1 := by
      have h := congrArg Matrix.det (show A.1.val * (A.1⁻¹).val = 1 from A.1.mul_inv)
      rw [Matrix.det_mul, A.2, one_mul, Matrix.det_one] at h
      exact h
    have hJ : J p q * J p q = 1 := (JUnit p q).mul_inv
    have hdetJ : (J p q).det * (J p q).det = 1 := by
      rw [← Matrix.det_mul, hJ, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hdetinv, star_one, mul_one,
      mul_comm, hdetJ]⟩
  map_one' := by ext; simp [map_one]
  map_mul' A B := by ext; simp [map_mul]

/-- A 1-cocycle for `Gal(ℂ/ℝ) = {1, σ}` with values in `G`. -/
def Cocycle (G : Type*) [Group G] (σ : G →* G) : Type _ :=
  { a : G // a * σ a = 1 }

/-- Cohomologous 1-cocycles. -/
def Cohomologous {G : Type*} [Group G] (σ : G →* G) (a b : Cocycle G σ) : Prop :=
  ∃ g : G, b.1 = g⁻¹ * a.1 * σ g

/-- Equivalence relation of being cohomologous. -/
def cohomologousSetoid (G : Type*) [Group G] (σ : G →* G) : Setoid (Cocycle G σ) where
  r := Cohomologous σ
  iseqv :=
    { refl := fun a => ⟨1, by simp⟩
      symm := fun {a b} ⟨g, hg⟩ => ⟨g⁻¹, by
        rw [hg, inv_inv, map_inv]
        group⟩
      trans := fun {a b c} ⟨g, hg⟩ ⟨h, hh⟩ => ⟨g * h, by
        rw [hh, hg, _root_.mul_inv_rev, map_mul]
        group⟩ }

/-- First Galois cohomology `H^1(ℝ, G)` for the `Gal(ℂ/ℝ)` action `σ`. -/
def H1 (G : Type*) [Group G] (σ : G →* G) : Type _ :=
  Quotient (cohomologousSetoid G σ)

/-- Nondegenerate `n × n` real symmetric matrices with determinant equal to `(JR p q).det`
modulo nonzero real squares. -/
def RealForm (p q : ℕ) : Type :=
  { M : Matrix (Fin (p + q)) (Fin (p + q)) ℝ //
      Mᵀ = M ∧ M.det ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ M.det = c ^ 2 * (JR p q).det }

/-- Congruence of real symmetric matrices over `GL_{p+q}(ℝ)`. -/
def RealCongruent (p q : ℕ) (M₁ M₂ : RealForm p q) : Prop :=
  ∃ P : (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ˣ, M₂.1 = P.valᵀ * M₁.1 * P.val

/-- Congruence setoid on `RealForm p q`. -/
def realFormSetoid (p q : ℕ) : Setoid (RealForm p q) where
  r := RealCongruent p q
  iseqv :=
    { refl := fun M => ⟨1, by simp⟩
      symm := fun {M₁ M₂} ⟨P, hP⟩ => ⟨P⁻¹, by
        have hmul : P.val * (P⁻¹).val = 1 := P.mul_inv
        calc
          M₁.1 = 1ᵀ * M₁.1 * 1 := by simp
          _ = (P.val * (P⁻¹).val)ᵀ * M₁.1 * (P.val * (P⁻¹).val) := by rw [hmul]
          _ = (P⁻¹).valᵀ * (P.valᵀ * M₁.1 * P.val) * (P⁻¹).val := by
                simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (P⁻¹).valᵀ * M₂.1 * (P⁻¹).val := by rw [← hP]⟩
      trans := fun {M₁ M₂ M₃} ⟨P, hP⟩ ⟨Q, hQ⟩ => ⟨P * Q, by
        rw [hQ, hP]
        simp [Matrix.transpose_mul, Matrix.mul_assoc]⟩ }

/-- Isomorphism classes of nondegenerate real quadratic forms of `p + q` variables with the
same determinant as `F^ℝ_{p,q}` modulo squares. -/
def RealFormClass (p q : ℕ) : Type :=
  Quotient (realFormSetoid p q)

/-- Nondegenerate `n × n` complex Hermitian matrices with determinant equal to `(J p q).det`
modulo norms of `ℂ/ℝ`. -/
def HermForm (p q : ℕ) : Type :=
  { M : Matrix (Fin (p + q)) (Fin (p + q)) ℂ //
      M.IsHermitian ∧ M.det ≠ 0 ∧
        ∃ z : ℂ, z ≠ 0 ∧ M.det = (Complex.normSq z : ℂ) * (J p q).det }

/-- Congruence of Hermitian matrices over `GL_{p+q}(ℂ)`. -/
def HermCongruent (p q : ℕ) (M₁ M₂ : HermForm p q) : Prop :=
  ∃ P : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ, M₂.1 = P.valᴴ * M₁.1 * P.val

/-- Congruence setoid on `HermForm p q`. -/
def hermFormSetoid (p q : ℕ) : Setoid (HermForm p q) where
  r := HermCongruent p q
  iseqv :=
    { refl := fun M => ⟨1, by simp⟩
      symm := fun {M₁ M₂} ⟨P, hP⟩ => ⟨P⁻¹, by
        have hmul : P.val * (P⁻¹).val = 1 := P.mul_inv
        calc
          M₁.1 = 1ᴴ * M₁.1 * 1 := by simp
          _ = (P.val * (P⁻¹).val)ᴴ * M₁.1 * (P.val * (P⁻¹).val) := by rw [hmul]
          _ = (P⁻¹).valᴴ * (P.valᴴ * M₁.1 * P.val) * (P⁻¹).val := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (P⁻¹).valᴴ * M₂.1 * (P⁻¹).val := by rw [← hP]⟩
      trans := fun {M₁ M₂ M₃} ⟨P, hP⟩ ⟨Q, hQ⟩ => ⟨P * Q, by
        rw [hQ, hP]
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩ }

/-- Isomorphism classes of nondegenerate Hermitian `ℂ/ℝ` forms of `p + q` variables with the
same determinant as `F^ℂ_{p,q}` modulo norms. -/
def HermFormClass (p q : ℕ) : Type :=
  Quotient (hermFormSetoid p q)

/-- For all `p, q : ℕ`, `H^1(ℝ, SO(p, q))` canonically classifies nondegenerate real quadratic
forms in `p + q` variables with the same determinant as `F^ℝ_{p,q}` modulo squares, and
`H^1(ℝ, SU(p, q))` canonically classifies nondegenerate Hermitian `ℂ/ℝ` forms in `p + q`
variables with the same determinant as `F^ℂ_{p,q}` modulo norms. -/
theorem main :
    ∀ p q : ℕ,
      (∃ eSO : H1 (SO_C p q) (σ_SO p q) ≃ RealFormClass p q,
        ∀ (a : Cocycle (SO_C p q) (σ_SO p q)) (M : RealForm p q),
          eSO ⟦a⟧ = ⟦M⟧ ↔
            ∃ g : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ,
              a.1.1.val = (g⁻¹).val * g.val.map (starRingEnd ℂ) ∧
                M.1.map Complex.ofReal = (g⁻¹).valᵀ * J p q * (g⁻¹).val) ∧
      (∃ eSU : H1 (SU_C p q) (σ_SU p q) ≃ HermFormClass p q,
        ∀ (a : Cocycle (SU_C p q) (σ_SU p q)) (M : HermForm p q),
          eSU ⟦a⟧ = ⟦M⟧ ↔
            ∃ P : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ,
              M.1 = P.valᴴ * (a.1.1.val * J p q) * P.val) := by
  sorry

end OMA.S_mo_173196
