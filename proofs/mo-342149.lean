import OMAStatements.S_mo_342149
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Descent
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Division

open AlgebraicGeometry CategoryTheory MvPolynomial

noncomputable section

namespace Line

abbrev A := MvPolynomial Bool ℚ
abbrev G := homogeneousSubmodule Bool ℚ

end Line

open Line

local instance : GradedAlgebra G := MvPolynomial.gradedAlgebra

local instance : IsScalarTower ℚ (G 0) A := by
  exact IsScalarTower.of_algebraMap_eq (R := ℚ) (S := G 0) (A := A) fun _ => rfl

local instance : Algebra.FiniteType (G 0) A :=
  Algebra.FiniteType.of_restrictScalars_finiteType ℚ (G 0) A

namespace Line

lemma spec_subsingleton : Subsingleton (PrimeSpectrum (G 0)) := by
  have hs : Function.Surjective (algebraMap ℚ (G 0)) := by
    rintro ⟨x, hx⟩
    change x ∈ homogeneousSubmodule Bool ℚ 0 at hx
    rw [homogeneousSubmodule_zero, Submodule.mem_one] at hx
    obtain ⟨r, rfl⟩ := hx
    exact ⟨r, Subtype.ext rfl⟩
  exact (PrimeSpectrum.comap_injective_of_surjective _ hs).subsingleton

lemma nondiscrete : ¬ DiscreteTopology (ProjectiveSpectrum G) := by
  intro hd
  have ht : (X true : A) ∈ HomogeneousIdeal.irrelevant G :=
    HomogeneousIdeal.mem_irrelevant_of_mem G (Nat.zero_lt_succ 0) (isHomogeneous_X ℚ true)
  let p : ProjectiveSpectrum G := ⟨⊥, Ideal.isPrime_bot, fun h =>
    X_ne_zero true (show (X true : A) = 0 from h ht)⟩
  let I : HomogeneousIdeal G :=
    ⟨Ideal.span {X false}, Ideal.homogeneous_span G _ (by
      rintro x (rfl : x = X false)
      exact ⟨1, isHomogeneous_X ℚ false⟩)⟩
  let q : ProjectiveSpectrum G := ⟨I, (Ideal.span_singleton_prime (X_ne_zero false)).mpr X_prime,
    fun h => Bool.false_ne_true (X_dvd_X.mp (Ideal.mem_span_singleton.mp (h ht)))⟩
  obtain ⟨s, hs⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus G {p}).mp (isClosed_discrete _)
  have hp : p ∈ ProjectiveSpectrum.zeroLocus G s := hs ▸ Set.mem_singleton p
  have hq : q ∈ ({p} : Set (ProjectiveSpectrum G)) := by
    rw [hs, ProjectiveSpectrum.mem_zeroLocus]
    exact ((ProjectiveSpectrum.mem_zeroLocus G p s).mp hp).trans
      (show p.asHomogeneousIdeal ≤ q.asHomogeneousIdeal from bot_le)
  have hm : (X false : A) ∈ q.asHomogeneousIdeal :=
    Ideal.subset_span (Set.mem_singleton _)
  rw [Set.mem_singleton_iff.mp hq] at hm
  exact X_ne_zero false hm

end Line

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342149.main) := by
  intro h
  let g := Proj.toSpecZero G
  have : CompactSpace (Proj G) := QuasiCompact.compactSpace_of_compactSpace g
  obtain ⟨X, f, hf, _, hX⟩ :=
    (Proj G).exists_hom_isAffine_of_isZariskiLocalAtSource ⊤
  have : IsAffine (Proj G) :=
    h X (Proj G) f hX inferInstance (IsAffineHom.of_comp f g) f.surjective
  have : IsFinite g :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  let y : Spec (CommRingCat.of (G 0)) :=
    PrimeSpectrum.comap (algebraMap (G 0) A) ⟨⊥, Ideal.isPrime_bot⟩
  have hd := g.isDiscrete_preimage_singleton y
  have he : g ⁻¹' {y} = Set.univ :=
    Set.eq_univ_of_forall fun x => spec_subsingleton.elim (g x) y
  rw [he] at hd
  exact nondiscrete (isDiscrete_univ_iff.mp hd)
