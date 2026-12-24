import Mathlib.Algebra.Central.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.UniformRing

/-!
# Filtration of norm-one elements of a quaternion algebra with respect to an involution

Source: https://mathoverflow.net/questions/415881

Let `K` be a non-archimedean local field with ring of integers `𝒪_K`, uniformizer `ϖ_K`,
finite residue field `𝒪_K / ϖ_K 𝒪_K ≅ 𝔽_q` of odd characteristic `p ≠ 2`, and normalized
discrete valuation `val : Kˣ → ℤ`. Let `D` be a quaternion division algebra over `K` with
extended valuation `val : Dˣ → (1/2) ℤ`, maximal order `𝒪_D`, uniformizer `ϖ_D` satisfying
`ϖ_D^2 = ϖ_K`, residue field `𝒪_D / ϖ_D 𝒪_D ≅ 𝔽_{q^2}`, and unramified quadratic splitting
subfield `L = K[u]` such that `1, u, ϖ_D, u ϖ_D` is a `K`-basis of `D` and `u ϖ_D = -ϖ_D u`.

For the involution `σ` of `D` of the first kind and first type defined by
`σ(k₁ + k₂ u + k₃ ϖ_D + k₄ u ϖ_D) = k₁ - k₂ u + k₃ ϖ_D + k₄ u ϖ_D`, let
`T = {d ∈ Dˣ : σ(d) · d = 1}` and define its filtration subgroups
`T₀ = {d ∈ T ∩ 𝒪_Dˣ : val(d) ≥ 0}` and `T_r = {d ∈ T ∩ 𝒪_Dˣ : val(d - 1) ≥ r}` for `r > 0`.
This file formalizes the conjecture in the post that `T₀ / T_{1/2} ≅ {±1}` and
`T_r / T_{r + 1/2} ≅ 𝔽_q` for all positive half-integers `r ∈ (1/2) ℤ`.
-/

namespace OMA.S_mo_415881

/-- The ring of integers `𝒪_K = {x ∈ K | 0 ≤ val x}` of an additive valuation on a field. -/
def intSubring {K : Type} [Field K] (valK : AddValuation K (WithTop ℤ)) : Subring K :=
  Valuation.integer valK

/-- The quotient `𝒪_K / ϖ_K 𝒪_K` serving as the residue field of `(K, valK, ϖK)`. -/
abbrev ResidueQuot {K : Type} [Field K]
    (valK : AddValuation K (WithTop ℤ)) (ϖK : intSubring valK) : Type :=
  intSubring valK ⧸ Ideal.span ({ϖK} : Set (intSubring valK))

/-- The cardinality `q` of the residue field `𝒪_K / ϖ_K 𝒪_K`. -/
noncomputable def residueCard {K : Type} [Field K]
    (valK : AddValuation K (WithTop ℤ)) (ϖK : intSubring valK) : ℕ :=
  Nat.card (ResidueQuot valK ϖK)

/-- `K` is a non-archimedean local field with normalized discrete valuation `val(Kˣ) = ℤ`,
discrete valuation ring `𝒪_K`, uniformizer `ϖ_K`, and finite residue field `𝒪_K / ϖ_K 𝒪_K`
of odd characteristic `p ≠ 2`. -/
def IsOddNonarchLocalField {K : Type} [Field K] [UniformSpace K]
    (valK : AddValuation K (WithTop ℤ)) (ϖK : intSubring valK) : Prop :=
  IsUniformAddGroup K ∧
    IsTopologicalDivisionRing K ∧
    CompleteSpace K ∧
    (∀ s : Set K,
      s ∈ nhds (0 : K) ↔ ∃ n : ℤ, {x : K | (n : WithTop ℤ) ≤ valK x} ⊆ s) ∧
    (∀ x : K, valK x = ⊤ → x = 0) ∧
    (∀ n : ℤ, ∃ x : K, x ≠ 0 ∧ valK x = (n : WithTop ℤ)) ∧
    IsDiscreteValuationRing (intSubring valK) ∧
    valK (ϖK : K) = ((1 : ℤ) : WithTop ℤ) ∧
    Finite (ResidueQuot valK ϖK) ∧
    ringChar (ResidueQuot valK ϖK) ≠ 2

/-- The maximal order `𝒪_D = {d ∈ D | 0 ≤ val d}` of the extended valuation on `D`. -/
def divIntSubring {D : Type} [DivisionRing D]
    (valD : AddValuation D (WithTop ℚ)) : Subring D :=
  Valuation.integer valD

/-- `valD` is a separated additive valuation on `D` extending `valK` with `valD(Dˣ) = (1/2) ℤ`. -/
def IsHalfIntValuationExtension {K D : Type} [Field K] [DivisionRing D] [Algebra K D]
    (valK : AddValuation K (WithTop ℤ)) (valD : AddValuation D (WithTop ℚ)) : Prop :=
  (∀ d : D, valD d = ⊤ → d = 0) ∧
    (∀ c : K, valD (algebraMap K D c) = (valK c).map Int.cast) ∧
    (∀ d : D, d ≠ 0 → ∃ m : ℤ, valD d = (((m : ℚ) / 2 : ℚ) : WithTop ℚ)) ∧
    (∀ m : ℤ, ∃ d : D, d ≠ 0 ∧ valD d = (((m : ℚ) / 2 : ℚ) : WithTop ℚ))

/-- `ϖ_D` is a uniformizer of `𝒪_D` (of valuation `1/2`) generating the two-sided maximal ideal
`ϖ_D 𝒪_D = 𝒪_D ϖ_D`, with residue field `𝒪_D / ϖ_D 𝒪_D ≅ 𝔽_{q^2}`. -/
def HasQuadraticResidueField {K D : Type} [Field K] [DivisionRing D]
    (valK : AddValuation K (WithTop ℤ)) (ϖK : intSubring valK)
    (valD : AddValuation D (WithTop ℚ)) (ϖD : divIntSubring valD) : Prop :=
  valD (ϖD : D) = ((1 / 2 : ℚ) : WithTop ℚ) ∧
    (∀ x : divIntSubring valD,
      x ∈ TwoSidedIdeal.span ({ϖD} : Set (divIntSubring valD)) ↔
        ∃ y : divIntSubring valD, x = ϖD * y) ∧
    (∀ x : divIntSubring valD,
      x ∈ TwoSidedIdeal.span ({ϖD} : Set (divIntSubring valD)) ↔
        ∃ y : divIntSubring valD, x = y * ϖD) ∧
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = residueCard valK ϖK ^ 2 ∧
        Nonempty
          ((TwoSidedIdeal.span ({ϖD} : Set (divIntSubring valD))).ringCon.Quotient ≃+* F)

/-- `u ∈ D` generates an unramified quadratic field extension `L = K[u]` inside `D` that splits
`D`, in the sense that `L ⊗_K D ≅ M₂(L)` as `L`-algebras. -/
def GeneratesUnramifiedQuadraticSplitting {K D : Type} [Field K] [DivisionRing D] [Algebra K D]
    (valK : AddValuation K (WithTop ℤ)) (ϖK : intSubring valK)
    (valD : AddValuation D (WithTop ℚ)) (u : D) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (ι : L →ₐ[K] D) (uL : L),
    ι uL = u ∧
      Algebra.adjoin K ({uL} : Set L) = ⊤ ∧
      Module.finrank K L = 2 ∧
      (∀ x : L, x ≠ 0 → ∃ n : ℤ, valD (ι x) = ((n : ℚ) : WithTop ℚ)) ∧
      (let intL : Subring L := (divIntSubring valD).comap ι.toRingHom
        let maxL : Ideal intL :=
          Ideal.span ({x : intL | (x : L) = algebraMap K L (ϖK : K)})
        IsDiscreteValuationRing intL ∧
          IsField (intL ⧸ maxL) ∧
          Nat.card (intL ⧸ maxL) = residueCard valK ϖK ^ 2) ∧
      Nonempty (TensorProduct K L D ≃ₐ[L] Matrix (Fin 2) (Fin 2) L)

/-- Linear combination `k₁ + k₂ u + k₃ ϖ_D + k₄ u ϖ_D` in `D`. -/
def quatBasisComb {K D : Type} [Field K] [DivisionRing D] [Algebra K D]
    (u ϖD : D) (k : Fin 4 → K) : D :=
  algebraMap K D (k 0) + algebraMap K D (k 1) * u +
    algebraMap K D (k 2) * ϖD + algebraMap K D (k 3) * (u * ϖD)

/-- Local quaternion algebra datum `(D, valD, u, ϖ_D)` over `(K, valK, ϖ_K)` with basis
`1, u, ϖ_D, u ϖ_D` and relations `u ϖ_D = -ϖ_D u` and `ϖ_D^2 = ϖ_K`. -/
def IsLocalQuaternionDatum {K D : Type} [Field K] [DivisionRing D] [Algebra K D]
    (valK : AddValuation K (WithTop ℤ)) (ϖK : intSubring valK)
    (valD : AddValuation D (WithTop ℚ)) (u : D) (ϖD : divIntSubring valD) : Prop :=
  Algebra.IsCentral K D ∧
    Module.finrank K D = 4 ∧
    IsHalfIntValuationExtension valK valD ∧
    HasQuadraticResidueField valK ϖK valD ϖD ∧
    GeneratesUnramifiedQuadraticSplitting valK ϖK valD u ∧
    (∀ d : D, ∃! k : Fin 4 → K, d = quatBasisComb u (ϖD : D) k) ∧
    u * (ϖD : D) = -((ϖD : D) * u) ∧
    (ϖD : D) ^ 2 = algebraMap K D (ϖK : K)

/-- `σ` is an involution of `D` of the first kind and first type (orthogonal involution): an
order-two `K`-trivial ring anti-automorphism whose fixed `K`-subspace has dimension `3`. -/
def IsFirstKindFirstTypeInvolution (K D : Type) [Field K] [DivisionRing D] [Algebra K D]
    (σ : D → D) : Prop :=
  (∀ x y : D, σ (x + y) = σ x + σ y) ∧
    (∀ x y : D, σ (x * y) = σ y * σ x) ∧
    (∀ x : D, σ (σ x) = x) ∧
    (∀ c : K, σ (algebraMap K D c) = algebraMap K D c) ∧
    ∃ S : Submodule K D, (S : Set D) = {d : D | σ d = d} ∧ Module.finrank K S = 3

/-- The explicit orthogonal involution
`σ(k₁ + k₂ u + k₃ ϖ_D + k₄ u ϖ_D) = k₁ - k₂ u + k₃ ϖ_D + k₄ u ϖ_D`. -/
def IsStandardOrthogonalInvolution {K D : Type} [Field K] [DivisionRing D] [Algebra K D]
    (u ϖD : D) (σ : D → D) : Prop :=
  IsFirstKindFirstTypeInvolution K D σ ∧
    ∀ k : Fin 4 → K,
      σ (quatBasisComb u ϖD k) =
        algebraMap K D (k 0) - algebraMap K D (k 1) * u +
          algebraMap K D (k 2) * ϖD + algebraMap K D (k 3) * (u * ϖD)

/-- The norm-one set `T = {d ∈ Dˣ : σ(d) · d = 1}` with respect to `σ`. -/
def normOneSet {D : Type} [DivisionRing D] (σ : D → D) : Set Dˣ :=
  {d : Dˣ | σ (d : D) * (d : D) = 1}

/-- The integral units `𝒪_Dˣ = {d ∈ Dˣ : 0 ≤ val(d) ∧ 0 ≤ val(d⁻¹)}` inside `Dˣ`. -/
def intUnitSet {D : Type} [DivisionRing D]
    (valD : AddValuation D (WithTop ℚ)) : Set Dˣ :=
  {d : Dˣ | (0 : WithTop ℚ) ≤ valD (d : D) ∧ (0 : WithTop ℚ) ≤ valD ((d⁻¹ : Dˣ) : D)}

/-- The filtration subset `T_r` of `T` for `r ≥ 0`:
`T₀ = {d ∈ T ∩ 𝒪_Dˣ : val(d) ≥ 0}` and `T_r = {d ∈ T ∩ 𝒪_Dˣ : val(d - 1) ≥ r}` for `r > 0`. -/
def filtrationSet {D : Type} [DivisionRing D]
    (valD : AddValuation D (WithTop ℚ)) (σ : D → D) (r : ℚ) : Set Dˣ :=
  if r = 0 then
    {d : Dˣ | d ∈ normOneSet σ ∧ d ∈ intUnitSet valD ∧ (0 : WithTop ℚ) ≤ valD (d : D)}
  else
    {d : Dˣ | d ∈ normOneSet σ ∧ d ∈ intUnitSet valD ∧ (r : WithTop ℚ) ≤ valD ((d : D) - 1)}

/-- `B ◁ A` are subgroups of `G` with quotient group `A / B` isomorphic to `Q`. -/
def HasGroupQuotientIso {G : Type} [Group G] (A B : Set G) (Q : Type) [Group Q] : Prop :=
  ∃ HA HB : Subgroup G,
    (HA : Set G) = A ∧
      (HB : Set G) = B ∧
      HB ≤ HA ∧
      ∃ _ : (HB.subgroupOf HA).Normal, Nonempty ((HA ⧸ HB.subgroupOf HA) ≃* Q)

/-- Conjectured structure of the half-integer filtration quotients `T_r / T_{r + 1/2}`:
`T₀ / T_{1/2} ≅ {±1}` and `T_r / T_{r + 1/2} ≅ (𝔽_q, +)` for all `r ∈ (1/2) ℤ_{>0}`. -/
theorem main :
    ∀ (K : Type) [Field K] [UniformSpace K]
      (valK : AddValuation K (WithTop ℤ)) (ϖK : intSubring valK),
      IsOddNonarchLocalField valK ϖK →
      ∀ (D : Type) [DivisionRing D] [Algebra K D]
        (valD : AddValuation D (WithTop ℚ)) (u : D) (ϖD : divIntSubring valD),
        IsLocalQuaternionDatum valK ϖK valD u ϖD →
        ∀ σ : D → D,
          IsStandardOrthogonalInvolution (K := K) u (ϖD : D) σ →
          HasGroupQuotientIso (filtrationSet valD σ 0) (filtrationSet valD σ (1 / 2)) ℤˣ ∧
            ∀ n : ℕ, 0 < n →
              HasGroupQuotientIso
                (filtrationSet valD σ ((n : ℚ) / 2))
                (filtrationSet valD σ ((n : ℚ) / 2 + 1 / 2))
                (Multiplicative (ResidueQuot valK ϖK)) := by
  sorry

end OMA.S_mo_415881
