import Mathlib

namespace OMA.S_mo_73606

/-- Diagonal Hermitian form `∑ i, u i * σ (v i)` on `E^n` for a quadratic extension `E / F` with
involution `σ`. -/
def hermForm {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (n : ℕ) (u v : Fin n → E) : E :=
  ∑ i : Fin n, u i * σ (v i)

/-- Standard `O_E`-lattice spanned by the canonical basis of `E^n`. -/
noncomputable def stdLattice (p : ℕ) [Fact p.Prime] (E : Type)
    [Field E] [Algebra ℤ_[p] E] (n : ℕ) :
    Submodule (integralClosure ℤ_[p] E) (Fin n → E) :=
  Submodule.span (integralClosure ℤ_[p] E) (Set.range fun i : Fin n => Pi.single i (1 : E))

/-- An `O_E`-submodule of `E^n` is a full-rank lattice if it is finitely generated and spans
`E^n` over `E`. -/
def IsFullLattice {R E : Type} [CommRing R] [Field E] [Algebra R E] {n : ℕ}
    (L' : Submodule R (Fin n → E)) : Prop :=
  L'.FG ∧ Submodule.span E (L' : Set (Fin n → E)) = ⊤

/-- A full-rank `O_E`-lattice `L'` is Hermitian integral if `⟨x, x⟩ ∈ O_F` for every `x ∈ L'`. -/
def IsHermitianIntegralLattice (p : ℕ) [Fact p.Prime] (F E : Type)
    [Field F] [Field E] [Algebra ℤ_[p] F] [Algebra ℤ_[p] E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (n : ℕ) (L' : Submodule (integralClosure ℤ_[p] E) (Fin n → E)) : Prop :=
  IsFullLattice L' ∧
    ∀ x ∈ L', ∃ a : integralClosure ℤ_[p] F, algebraMap F E (a : F) = hermForm σ n x x

/-- A Hermitian integral lattice `L'` is maximal if it is not properly contained in any other
Hermitian integral lattice. -/
def IsMaximalIntegralLattice (p : ℕ) [Fact p.Prime] (F E : Type)
    [Field F] [Field E] [Algebra ℤ_[p] F] [Algebra ℤ_[p] E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (n : ℕ) (L' : Submodule (integralClosure ℤ_[p] E) (Fin n → E)) : Prop :=
  IsHermitianIntegralLattice p F E σ n L' ∧
    ∀ L'' : Submodule (integralClosure ℤ_[p] E) (Fin n → E),
      L' ≤ L'' → IsHermitianIntegralLattice p F E σ n L'' → L'' = L'

/-- Unitary group `U(V)` of `(E^n, hermForm σ n)` realized as invertible `n × n` matrices
preserving `hermForm σ n`. -/
structure UnitaryMat {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (n : ℕ) where
  val : Matrix (Fin n) (Fin n) E
  inv : Matrix (Fin n) (Fin n) E
  mul_inv : val * inv = 1
  inv_mul : inv * val = 1
  preserves_form : ∀ u v : Fin n → E,
    hermForm σ n (Matrix.mulVec val u) (Matrix.mulVec val v) = hermForm σ n u v

instance {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) (n : ℕ) :
    Group (UnitaryMat σ n) where
  one := ⟨1, 1, Matrix.one_mul 1, Matrix.one_mul 1, fun u v => by simp⟩
  mul g h :=
    ⟨g.val * h.val, h.inv * g.inv,
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc h.val, h.mul_inv, Matrix.one_mul, g.mul_inv],
      by rw [Matrix.mul_assoc, ← Matrix.mul_assoc g.inv, g.inv_mul, Matrix.one_mul, h.inv_mul],
      fun u v => by
        simp only [← Matrix.mulVec_mulVec]
        rw [g.preserves_form, h.preserves_form]⟩
  inv g :=
    ⟨g.inv, g.val, g.inv_mul, g.mul_inv, fun u v => by
      have hu : Matrix.mulVec g.val (Matrix.mulVec g.inv u) = u := by
        rw [Matrix.mulVec_mulVec, g.mul_inv, Matrix.one_mulVec]
      have hv : Matrix.mulVec g.val (Matrix.mulVec g.inv v) = v := by
        rw [Matrix.mulVec_mulVec, g.mul_inv, Matrix.one_mulVec]
      conv_rhs => rw [← hu, ← hv, g.preserves_form]⟩
  mul_assoc a b c := by
    cases a; cases b; cases c
    change UnitaryMat.mk _ _ _ _ _ = UnitaryMat.mk _ _ _ _ _
    rw [UnitaryMat.mk.injEq]
    exact ⟨Matrix.mul_assoc _ _ _, (Matrix.mul_assoc _ _ _).symm⟩
  one_mul a := by
    cases a
    change UnitaryMat.mk _ _ _ _ _ = UnitaryMat.mk _ _ _ _ _
    rw [UnitaryMat.mk.injEq]
    exact ⟨Matrix.one_mul _, Matrix.mul_one _⟩
  mul_one a := by
    cases a
    change UnitaryMat.mk _ _ _ _ _ = UnitaryMat.mk _ _ _ _ _
    rw [UnitaryMat.mk.injEq]
    exact ⟨Matrix.mul_one _, Matrix.one_mul _⟩
  inv_mul_cancel a := by
    cases a with
    | mk _ _ _ ha2 _ =>
      change UnitaryMat.mk _ _ _ _ _ = UnitaryMat.mk _ _ _ _ _
      rw [UnitaryMat.mk.injEq]
      exact ⟨ha2, ha2⟩

instance {F E : Type} [Field F] [Field E] [Algebra F E] [TopologicalSpace E]
    (σ : E ≃ₐ[F] E) (n : ℕ) : TopologicalSpace (UnitaryMat σ n) :=
  TopologicalSpace.induced (fun g => (g.val, g.inv)) inferInstance

/-- Setwise stabiliser `{ g ∈ U(V) | g(L') = L' }` of an `O_E`-lattice `L'` in `U(V)`. -/
def stabilizer {p : ℕ} [Fact p.Prime] {F E : Type} [Field F] [Field E]
    [Algebra ℤ_[p] E] [Algebra F E] (σ : E ≃ₐ[F] E) (n : ℕ)
    (L' : Submodule (integralClosure ℤ_[p] E) (Fin n → E)) : Set (UnitaryMat σ n) :=
  { g | ∀ x ∈ L', Matrix.mulVec g.val x ∈ L' ∧ Matrix.mulVec (g⁻¹).val x ∈ L' }

/-- First sub-question of https://mathoverflow.net/questions/73606: whether for every `p`-adic
field `F`, quadratic extension `E/F`, `n ≥ 1`, and maximal Hermitian integral lattice `L' ⊇ L`,
the stabilisers of `L` and `L'` in `U(V)` coincide. -/
def StabilizersEqualClaim : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] [Algebra ℤ_[p] F]
    [IsScalarTower ℤ_[p] ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (E : Type) [Field E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] E] [Algebra F E]
    [IsScalarTower ℤ_[p] ℚ_[p] E] [IsScalarTower ℚ_[p] F E] [IsScalarTower ℤ_[p] F E]
    [FiniteDimensional F E],
    Module.finrank F E = 2 →
    ∀ (σ : E ≃ₐ[F] E), σ ≠ AlgEquiv.refl →
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (L' : Submodule (integralClosure ℤ_[p] E) (Fin n → E)),
      stdLattice p E n ≤ L' →
      IsMaximalIntegralLattice p F E σ n L' →
      stabilizer σ n (stdLattice p E n) = stabilizer σ n L'

/-- Second sub-question of https://mathoverflow.net/questions/73606: whether whenever the
stabilisers of `L` and `L'` differ, they still have the same Haar measure in `U(V)`. -/
def StabilizerVolumesEqualClaim : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] [Algebra ℤ_[p] F]
    [IsScalarTower ℤ_[p] ℚ_[p] F] [FiniteDimensional ℚ_[p] F]
    (E : Type) [Field E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] E] [Algebra F E]
    [IsScalarTower ℤ_[p] ℚ_[p] E] [IsScalarTower ℚ_[p] F E] [IsScalarTower ℤ_[p] F E]
    [FiniteDimensional F E],
    Module.finrank F E = 2 →
    ∀ (σ : E ≃ₐ[F] E), σ ≠ AlgEquiv.refl →
    ∀ [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] [ContinuousSMul ℚ_[p] E]
      [LocallyCompactSpace E],
    (∃ (d : ℕ) (e : E ≃ₗ[ℚ_[p]] (Fin d → ℚ_[p])), Continuous e ∧ Continuous e.symm) →
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (L' : Submodule (integralClosure ℤ_[p] E) (Fin n → E)),
      stdLattice p E n ≤ L' →
      IsMaximalIntegralLattice p F E σ n L' →
      stabilizer σ n (stdLattice p E n) ≠ stabilizer σ n L' →
      ∀ (μ : @MeasureTheory.Measure (UnitaryMat σ n) (borel (UnitaryMat σ n))),
        @MeasureTheory.Measure.IsHaarMeasure (UnitaryMat σ n) _ _ (borel (UnitaryMat σ n)) μ →
        μ (stabilizer σ n (stdLattice p E n)) = μ (stabilizer σ n L')

/-- Disjunction of the two sub-questions of https://mathoverflow.net/questions/73606 (both are false,
so `OMA.disproof : ¬ OMA.S_mo_73606.main` disproves both parts). -/
theorem main : StabilizersEqualClaim ∨ StabilizerVolumesEqualClaim := by sorry

end OMA.S_mo_73606
