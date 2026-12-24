import OMAStatements.S_mo_357060
import Mathlib
-- Credit: @pankajarm

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_357060

open DualNumber TrivSqZeroExt

lemma ann_eps {k : Type} [Field k] (a : DualNumber k) (h : ε * a = 0) :
    a = TrivSqZeroExt.inl a.snd * ε := by
  have h1 : a.fst = 0 := by
    have := congrArg TrivSqZeroExt.snd h
    simpa using this
  ext <;> simp [h1]

lemma not_flat_alg {k : Type} [Field k] {A : Type} [CommRing A] [Nontrivial A]
    [Algebra (DualNumber k) A] [Module.Flat (DualNumber k) A]
    (hφ : algebraMap (DualNumber k) A ε = 0) : False := by
  have hsum : ∑ _i : Unit, (ε : DualNumber k) • (1 : A) = 0 := by
    rw [Finset.univ_unique, Finset.sum_singleton, Algebra.smul_def, hφ, zero_mul]
  obtain ⟨n, a, y, hx, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := DualNumber k) (M := A)
    (ι := Unit) (f := fun _ => ε) (x := fun _ => 1) hsum
  have h1 := hx ()
  have h0 : ∀ j, a () j • y j = 0 := by
    intro j
    have := ha j
    rw [Finset.univ_unique, Finset.sum_singleton] at this
    rw [ann_eps _ this, Algebra.smul_def, map_mul, hφ, mul_zero, zero_mul]
  simp only [h0, Finset.sum_const_zero] at h1
  exact one_ne_zero h1

lemma not_flat {k : Type} [Field k] {A : Type} [CommRing A] [Nontrivial A]
    (φ : DualNumber k →+* A) (hφ : φ ε = 0) : ¬ φ.Flat := by
  intro hfl
  let _ : Algebra (DualNumber k) A := φ.toAlgebra
  rw [← φ.algebraMap_toAlgebra, RingHom.flat_algebraMap_iff] at hfl
  exact not_flat_alg (k := k) (A := A) hφ

lemma prime_eq {k : Type} [Field k] (p : PrimeSpectrum (DualNumber k)) :
    p.asIdeal = IsLocalRing.maximalIdeal (DualNumber k) := by
  apply le_antisymm (IsLocalRing.le_maximalIdeal p.isPrime.ne_top)
  rw [maximalIdeal_eq_span_singleton_eps, Ideal.span_le, Set.singleton_subset_iff]
  apply p.isPrime.mem_of_pow_mem 2
  rw [pow_two, eps_mul_eps]
  exact p.asIdeal.zero_mem

theorem solution_aux : type_of% @main := by
  intro k _
  let π : CommRingCat.of (DualNumber k) ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom
  refine ⟨Spec.map π, ⟨fun z => ?_⟩, ?_⟩
  · obtain ⟨w⟩ : Nonempty (PrimeSpectrum k) := inferInstance
    refine ⟨show Spec (CommRingCat.of k) from w, ?_⟩
    apply PrimeSpectrum.ext
    exact (prime_eq _).trans (prime_eq _).symm
  · intro ι X g hflat hsurj
    obtain ⟨z⟩ : Nonempty (PrimeSpectrum (DualNumber k)) := inferInstance
    obtain ⟨i, x, -⟩ := hsurj z
    let 𝒰 := (X i).affineOpenCover
    obtain ⟨y, -⟩ := 𝒰.covers x
    have : IsOpenImmersion (𝒰.f (𝒰.idx x)) := 𝒰.map_prop _
    have := hflat i
    have hfl : Flat (𝒰.f (𝒰.idx x) ≫ g i ≫ Spec.map π) := inferInstance
    have e : 𝒰.f (𝒰.idx x) ≫ g i ≫ Spec.map π =
        Spec.map (π ≫ Spec.preimage (𝒰.f (𝒰.idx x) ≫ g i)) := by
      rw [Spec.map_comp, Spec.map_preimage, Category.assoc]
    rw [e, Flat.SpecMap_iff] at hfl
    have : Nontrivial (𝒰.X (𝒰.idx x)) := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨y⟩
    refine not_flat (π ≫ Spec.preimage (𝒰.f (𝒰.idx x) ≫ g i)).hom ?_ hfl
    simp [π]

end OMA.S_mo_357060

theorem OMA.solution : type_of% @OMA.S_mo_357060.main := OMA.S_mo_357060.solution_aux
