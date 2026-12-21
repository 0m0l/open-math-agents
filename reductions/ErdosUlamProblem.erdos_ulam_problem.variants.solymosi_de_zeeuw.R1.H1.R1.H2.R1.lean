import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R1
import Mathlib

/-!
The principal-parts formulation for a quadratic function field follows from
finiteness of poles and the degree-one-place formulation of Faltings' theorem.
The proof constructs the function-field structure and identifies both the genus
and the degree condition. Compare AxiomMath/Mordell, Mordell/LeanEval/Faltings.lean,
commit 82a30cb7857f6e3cfdb1be91f5533c0ccb57d493. Credit: @er3s56.
-/

namespace OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R1_H2_R1

open Polynomial
open scoped nonZeroDivisors

/-- A function in a one-variable function field has only finitely many poles. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [Algebra (RatFunc ℚ) K] [FunctionField ℚ K],
    algebraMap ℚ K = (algebraMap (RatFunc ℚ) K).comp (algebraMap ℚ (RatFunc ℚ)) →
    let P := {v : ValuationSubring K // v ≠ ⊤ ∧ ∀ c : ℚ, algebraMap ℚ K c ∈ v}
    ∀ x : K, {v : P | x ∉ v.val}.Finite

/-- Degree-one places of a function field of adelic genus at least two are
finite. The restricted families are characterized by integrality off a finite
set. The residue-field condition uses its intrinsic degree over the rationals. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] [Algebra (RatFunc ℚ) K] [FunctionField ℚ K],
    algebraMap ℚ K = (algebraMap (RatFunc ℚ) K).comp (algebraMap ℚ (RatFunc ℚ)) →
    let P := {v : ValuationSubring K // v ≠ ⊤ ∧ ∀ c : ℚ, algebraMap ℚ K c ∈ v}
    let I : Submodule ℚ (P → K) :=
      ⨅ v : P, (Submodule.span ℚ (v.val : Set K)).comap (LinearMap.proj v)
    let D : K →ₗ[ℚ] (P → K) := LinearMap.pi fun _ => LinearMap.id
    ∀ A : Submodule ℚ (P → K),
      (∀ f : P → K, f ∈ A ↔ {v : P | f v ∉ v.val}.Finite) →
      2 ≤ Module.finrank ℚ (A ⧸ I.comap A.subtype ⊔ D.range.comap A.subtype) →
      {v : P | ∃ alg : Algebra ℚ (IsLocalRing.ResidueField v.val), letI := alg
        Module.rank ℚ (IsLocalRing.ResidueField v.val) = 1}.Finite

section Families

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem mem_integral_iff (L : ι → Submodule k V) (f : ι → V) :
    f ∈ (⨅ i, (L i).comap (LinearMap.proj i) : Submodule k (ι → V)) ↔ ∀ i, f i ∈ L i := by
  simp [Submodule.mem_iInf]

/-- A family is restricted exactly when it is integral away from a finite set. -/
theorem mem_restricted_iff (L : ι → Submodule k V) (f : ι → V) :
    f ∈ (⨅ i, (L i).comap (LinearMap.proj i) : Submodule k (ι → V)) ⊔
      (Finsupp.lcoeFun (R := k) (α := ι) (M := V)).range ↔ {i | f i ∉ L i}.Finite := by
  classical
  constructor
  · intro hf
    obtain ⟨g, hg, _, ⟨s, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hf
    apply s.support.finite_toSet.subset
    intro i hi
    by_contra hn
    have hs : s i = 0 := Finsupp.notMem_support_iff.mp hn
    apply hi
    simpa [hs] using (mem_integral_iff L g).mp hg i
  · intro h
    let P := h.toFinset
    let part (i : ι) := if i ∈ P then f i else 0
    let s := Finsupp.onFinset P part (by
      intro i hi
      by_contra hn
      simp [part, hn] at hi)
    have hs (i : ι) : s i = (if i ∈ P then f i else 0) := Finsupp.onFinset_apply
    refine Submodule.mem_sup.mpr ⟨f - (s : ι → V), ?_, (s : ι → V), ⟨s, rfl⟩, sub_add_cancel ..⟩
    apply (mem_integral_iff L _).mpr
    intro i
    by_cases hi : i ∈ P
    · simp [Pi.sub_apply, hs, hi]
    · have hgood : f i ∈ L i := by
        by_contra hbad
        exact hi (h.mem_toFinset.mpr hbad)
      simpa [Pi.sub_apply, hs, hi] using hgood

end Families

section Quotient

variable {k U W : Type*} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]

/-- In an ambient vector space, quotienting the restricted subspace by its
integral and diagonal subspaces gives exactly the image of the principal parts. -/
theorem quotient_finrank (I D : Submodule k W) (f : U →ₗ[k] W)
    (hD : D ≤ I ⊔ f.range) :
    let A := I ⊔ f.range
    Module.finrank k ((I ⊔ D).mkQ.comp f).range =
      Module.finrank k (A ⧸ I.comap A.subtype ⊔ D.comap A.subtype) := by
  intro A
  let q := (I ⊔ D).mkQ
  let g := q.comp A.subtype
  have hbot : I.map q = ⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨v, hv, rfl⟩
    change (I ⊔ D).mkQ v = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((show I ≤ I ⊔ D from le_sup_left) hv)
  have hr : g.range = (q.comp f).range := by
    dsimp only [g]
    rw [LinearMap.range_comp, Submodule.range_subtype]
    dsimp only [A]
    rw [Submodule.map_sup, hbot, bot_sup_eq, LinearMap.range_comp]
  have hi : I ≤ A := le_sup_left
  have hk : g.ker = I.comap A.subtype ⊔ D.comap A.subtype := by
    rw [show g.ker = (I ⊔ D).comap A.subtype by
      dsimp only [g, q]; rw [LinearMap.ker_comp, Submodule.ker_mkQ]]
    ext a
    constructor
    · intro h
      obtain ⟨x, hx, y, hy, eqn⟩ := Submodule.mem_sup.mp h
      exact Submodule.mem_sup.mpr ⟨⟨x, hi hx⟩, hx, ⟨y, hD hy⟩, hy, Subtype.ext eqn⟩
    · intro h
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp h
      exact Submodule.mem_sup.mpr ⟨x.val, hx, y.val, hy, rfl⟩
  change Module.finrank k (q.comp f).range = _
  rw [← hr, ← hk]
  exact g.quotKerEquivRange.finrank_eq.symm

end Quotient

section FunctionField

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- For valuation rings containing the rational scalars, taking the rational
linear span does not change membership. -/
theorem mem_valuation_span_iff (v : ValuationSubring K)
    (hv : ∀ c : ℚ, algebraMap ℚ K c ∈ v) (x : K) :
    x ∈ Submodule.span ℚ (v : Set K) ↔ x ∈ v := by
  let L : Submodule ℚ K :=
    { carrier := (v : Set K)
      zero_mem' := v.zero_mem
      add_mem' := fun hx hy => v.add_mem _ _ hx hy
      smul_mem' := fun c _ h => by rw [Algebra.smul_def]; exact v.mul_mem _ _ (hv c) h }
  change x ∈ Submodule.span ℚ (L : Set K) ↔ x ∈ L
  rw [Submodule.span_eq]

/-- Over the rationals a ring-isomorphic residue field is exactly a residue
field of module rank one. -/
theorem rat_ringEquiv_iff_rank_one (E : Type*) [Field E] [Algebra ℚ E] :
    Nonempty (E ≃+* ℚ) ↔ Module.rank ℚ E = 1 := by
  rw [Module.rank_eq_one_iff_finrank_eq_one, ← Module.nonempty_algEquiv_iff_finrank_eq_one]
  exact ⟨fun ⟨e⟩ => ⟨e.symm.toRatAlgEquiv⟩, fun ⟨e⟩ => ⟨e.symm.toRingEquiv⟩⟩

end FunctionField

/-- The fraction field of a domain model `Y² = p(X)` has the function-field
structure required by Faltings. This uses finite generation over the polynomial
ring and localization; the coefficient polynomial need not be squarefree here. -/
theorem double_cover_function_field (p : ℚ[X])
    [IsDomain (AdjoinRoot ((X : Polynomial (ℚ[X])) ^ 2 - C p))] :
    let F := FractionRing (AdjoinRoot ((X : Polynomial (ℚ[X])) ^ 2 - C p))
    ∃ alg : Algebra (RatFunc ℚ) F, letI := alg
      algebraMap ℚ F = (algebraMap (RatFunc ℚ) F).comp (algebraMap ℚ (RatFunc ℚ)) ∧
        FunctionField ℚ F := by
  let A := AdjoinRoot ((X : Polynomial (ℚ[X])) ^ 2 - C p)
  intro F
  have hmon : ((X : Polynomial (ℚ[X])) ^ 2 - C p).Monic :=
    Polynomial.monic_X_pow_sub_C p (by decide)
  let : Module.Free ℚ[X] A := hmon.free_adjoinRoot
  let : Module.Finite ℚ[X] A := hmon.finite_adjoinRoot
  let : FaithfulSMul ℚ[X] A := inferInstance
  have hinj : Function.Injective (algebraMap ℚ[X] F) := by
    rw [IsScalarTower.algebraMap_eq ℚ[X] A F]
    exact (IsFractionRing.injective A F).comp (FaithfulSMul.algebraMap_injective ℚ[X] A)
  let φ : RatFunc ℚ →+* F := IsFractionRing.lift hinj
  let alg : Algebra (RatFunc ℚ) F := φ.toAlgebra
  let : IsScalarTower ℚ[X] (RatFunc ℚ) F := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap hinj x).symm
  refine ⟨alg, Subsingleton.elim _ _, ?_⟩
  exact Module.Finite.of_isLocalization ℚ[X] A (nonZeroDivisors ℚ[X])

theorem main : H1 → H2 → OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R1.H2 := by
  intro poles degreeOne
  dsimp only [OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R1.H2]
  intro p hp
  obtain ⟨dom, hgenus⟩ := hp
  let B := AdjoinRoot ((X : Polynomial (ℚ[X])) ^ 2 - C p)
  let : IsDomain B := dom
  let K := FractionRing B
  obtain ⟨alg, tower, finite⟩ := double_cover_function_field p
  let : Algebra (RatFunc ℚ) K := alg
  let : FunctionField ℚ K := finite
  let P := {v : ValuationSubring K // v ≠ ⊤ ∧ ∀ c : ℚ, algebraMap ℚ K c ∈ v}
  let L (v : P) := Submodule.span ℚ (v.val : Set K)
  let I : Submodule ℚ (P → K) := ⨅ v : P, (L v).comap (LinearMap.proj v)
  let D : K →ₗ[ℚ] (P → K) := LinearMap.pi fun _ => LinearMap.id
  let f := Finsupp.lcoeFun (R := ℚ) (α := P) (M := K)
  let A := I ⊔ f.range
  have restrictedFamilies (x : P → K) : x ∈ A ↔ {v : P | x v ∉ v.val}.Finite := by
    have eqn : {v : P | x v ∉ L v} = {v : P | x v ∉ v.val} := by
      ext v
      exact not_congr (mem_valuation_span_iff v.val v.property.2 (x v))
    rw [← eqn]
    exact mem_restricted_iff L x
  have diag : D.range ≤ A := by
    rintro _ ⟨x, rfl⟩
    exact (restrictedFamilies _).mpr (poles K tower x)
  have genus : 2 ≤ Module.finrank ℚ (A ⧸ I.comap A.subtype ⊔ D.range.comap A.subtype) := by
    rw [← quotient_finrank I D.range f diag]
    exact hgenus
  have places := degreeOne K tower A restrictedFamilies genus
  refine ⟨dom, (places.image (Subtype.val : P → ValuationSubring K)).subset ?_⟩
  rintro v ⟨vproper, vconst, ⟨e⟩⟩
  let w : P := ⟨v, vproper, vconst⟩
  refine ⟨w, ?_, rfl⟩
  let algE : Algebra ℚ (IsLocalRing.ResidueField v) := e.symm.toRingHom.toAlgebra
  exact ⟨algE, (rat_ringEquiv_iff_rank_one _).mp ⟨e⟩⟩

end OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R1_H1_R1_H2_R1
