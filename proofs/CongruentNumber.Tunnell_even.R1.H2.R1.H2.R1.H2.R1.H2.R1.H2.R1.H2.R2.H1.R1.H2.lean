import OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/- Product decomposition and product norm adapted from merged proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.lean.
   Apache-2.0. The completion evaluation uses the same merged source. -/

noncomputable section

namespace NormApproxAux
namespace Completion

universe u v w

open Module

/-- Multiplication on a binary product is the product of the two
multiplication endomorphisms. -/
theorem algebra_lmul_prod_eq_prodMap
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (x : S × T) :
    Algebra.lmul R (S × T) x =
      (Algebra.lmul R S x.1).prodMap (Algebra.lmul R T x.2) := by
  apply LinearMap.ext
  intro y
  rcases y with ⟨y, z⟩
  rfl

/-- The algebra norm on a binary product is the product of the component
norms. -/
theorem algebra_norm_prod_apply
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T]
    [Module.Free R S] [Module.Finite R S]
    [Module.Free R T] [Module.Finite R T]
    (x : S × T) :
    Algebra.norm R x = Algebra.norm R x.1 * Algebra.norm R x.2 := by
  rw [Algebra.norm_apply, algebra_lmul_prod_eq_prodMap,
    LinearMap.det_prodMap, ← Algebra.norm_apply, ← Algebra.norm_apply]

/-- Reindexing a dependent product is an algebra equivalence. -/
noncomputable def piCongrLeftAlgEquiv
    {R : Type*} [CommSemiring R]
    {ι ι' : Type*} (A : ι' → Type*) [∀ i, Semiring (A i)]
    [∀ i, Algebra R (A i)] (e : ι ≃ ι') :
    ((i : ι) → A (e i)) ≃ₐ[R] ((i' : ι') → A i') where
  __ := RingEquiv.piCongrLeft A e
  commutes' r := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    change (Equiv.piCongrLeft A e
      (fun i => algebraMap R (A (e i)) r)) (e i) =
        algebraMap R (A (e i)) r
    exact Equiv.piCongrLeft_apply_apply A e _ i

/-- Splitting the `none` coordinate from an `Option`-indexed dependent
product is an algebra equivalence. -/
noncomputable def piOptionEquivProdAlgEquiv
    {R : Type*} [CommSemiring R]
    {ι : Type*} (A : Option ι → Type*) [∀ i, Semiring (A i)]
    [∀ i, Algebra R (A i)] :
    ((i : Option ι) → A i) ≃ₐ[R] (A none × ((i : ι) → A (some i))) where
  __ := RingEquiv.piOptionEquivProd
  commutes' _ := rfl

/-- The algebra norm of an element of a finite dependent product is the
product of its component norms. -/
theorem algebra_norm_pi_apply
    {R : Type u} [CommRing R]
    {ι : Type v} [Fintype ι]
    (A : ι → Type w) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)]
    (x : ∀ i, A i) :
    Algebra.norm R x = ∏ i, Algebra.norm R (x i) := by
  classical
  let P : ∀ (ι : Type v) [Fintype ι], Prop :=
    fun ι _ =>
      ∀ (A : ι → Type w) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
        [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)]
        (x : ∀ i, A i),
        Algebra.norm R x = ∏ i, Algebra.norm R (x i)
  apply Fintype.induction_empty_option (P := P)
  · intro α β _ e h A _ _ _ _ x
    let : Fintype α := Fintype.ofEquiv β e.symm
    let E := piCongrLeftAlgEquiv (R := R) A e
    let x' : ∀ i : α, A (e i) := fun i => x (e i)
    have hEx : E x' = x := by
      apply E.symm.injective
      rw [E.symm_apply_apply]
      funext i
      rfl
    calc
      Algebra.norm R x = Algebra.norm R (E x') := congrArg _ hEx.symm
      _ = Algebra.norm R x' := Algebra.norm_eq_of_algEquiv E x'
      _ = ∏ i : α, Algebra.norm R (x' i) := h _ _
      _ = ∏ j : β, Algebra.norm R (x j) := by
        exact Fintype.prod_equiv e _ _ (fun i => rfl)
  · intro A _ _ _ _ x
    simp only [Fintype.prod_empty]
    rw [Algebra.norm_apply]
    exact LinearMap.det_eq_one_of_subsingleton _
  · intro α _ h A _ _ _ _ x
    let E := piOptionEquivProdAlgEquiv (R := R) A
    let y : A none × ((i : α) → A (some i)) := E x
    calc
      Algebra.norm R x = Algebra.norm R y :=
        (Algebra.norm_eq_of_algEquiv E x).symm
      _ = Algebra.norm R y.1 * Algebra.norm R y.2 :=
        algebra_norm_prod_apply y
      _ = Algebra.norm R (x none) *
          ∏ i : α, Algebra.norm R (x (some i)) := by
        rw [h]
        rfl
      _ = ∏ i : Option α, Algebra.norm R (x i) := by
        rw [Fintype.prod_option]

end Completion
end NormApproxAux

end

section
/-! After a base change, a finite Galois extension becomes a product of copies of each of its field factors. -/
namespace NormApproxFactors
open Polynomial TensorProduct
open scoped Classical TensorProduct NumberField WithZero

variable {D N K : Type} [Field D] [Field N] [Algebra D N] [FiniteDimensional D N] [IsGalois D N]
  [Field K] [Algebra D K]

theorem splits_factor (p : D[X]) [p.IsSplittingField D N] {Y : Type} [Field Y] [Algebra K Y]
    (e : K ⊗[D] N →ₐ[K] Y) (he : Function.Surjective e) :
    (p.map (algebraMap D K)).IsSplittingField K Y := by
  letI : Algebra D Y := ((algebraMap K Y).comp (algebraMap D K)).toAlgebra
  letI : IsScalarTower D K Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : N →ₐ[D] Y := (e.restrictScalars D).comp Algebra.TensorProduct.includeRight
  let q := p.map (algebraMap D K)
  have hroot : q.rootSet Y = p.rootSet Y := by
    simp only [q, Polynomial.rootSet, Polynomial.aroots, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  let E := Algebra.adjoin K (q.rootSet Y : Set Y)
  have hsub : j.range ≤ E.restrictScalars D := by
    rw [← Polynomial.IsSplittingField.adjoin_rootSet_eq_range N p j, Algebra.adjoin_le_iff]
    intro x hx
    change x ∈ Algebra.adjoin K (q.rootSet Y : Set Y)
    apply Algebra.subset_adjoin
    rwa [hroot]
  constructor
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact Polynomial.Splits.of_algHom (Polynomial.IsSplittingField.splits N p) j
  · apply top_unique
    intro x hx
    clear hx
    obtain ⟨z,rfl⟩ := he x
    change e z ∈ E
    induction z using TensorProduct.induction_on with
    | zero => simpa using E.zero_mem
    | tmul a b =>
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul]
      exact E.toSubmodule.smul_mem a (hsub ⟨b,rfl⟩)
    | add a b ha hb =>
      rw [map_add]
      exact E.add_mem ha hb

theorem product {W : Type} [Field W] [Algebra K W] (f : K ⊗[D] N →ₐ[K] W)
    (hf : Function.Surjective f) :
    ∃ I : Type, Finite I ∧ Nonempty I ∧ Nonempty ((K ⊗[D] N) ≃ₐ[K] (I → W)) := by
  classical
  let T := K ⊗[D] N
  letI : Algebra.FormallyEtale D N := Algebra.FormallyEtale.of_isSeparable D N
  obtain ⟨I, hI, F, hF, hA, e, _⟩ := (Algebra.FormallyEtale.iff_exists_algEquiv_prod K T).mp inferInstance
  letI : Finite I := hI
  letI (i:I) : Field (F i) := hF i
  letI (i:I) : Algebra K (F i) := hA i
  obtain ⟨p, _, hsp⟩ := IsGalois.is_separable_splitting_field D N
  haveI hW := splits_factor p f hf
  let q := p.map (algebraMap D K)
  have hblocks (i:I) : q.IsSplittingField K (F i) :=
    splits_factor p ((Pi.evalAlgHom K F i).comp e.toAlgHom) ((Function.surjective_eval i).comp e.surjective)
  let z (i:I) : F i ≃ₐ[K] W := (Polynomial.IsSplittingField.algEquiv (F i) q).trans
    (Polynomial.IsSplittingField.algEquiv W q).symm
  have hn : Nonempty I := by
    by_contra h
    letI : IsEmpty I := not_nonempty_iff.mp h
    exact zero_ne_one (α:=T) (e.injective (Subsingleton.elim _ _))
  exact ⟨I,hI,hn,⟨e.trans (AlgEquiv.piCongrRight z)⟩⟩

open IsDedekindDomain NumberField

theorem actual_eval {D N : Type} [Field D] [NumberField D] [Field N] [NumberField N]
    [Algebra D N] [FiniteDimensional D N]
    (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N))
    (f : v.adicCompletion D →+* t.adicCompletion N) (hf : Continuous f)
    (hc : ∀ c : D, f (algebraMap D _ c) = algebraMap N _ (algebraMap D N c)) :
    letI : Algebra (v.adicCompletion D) (t.adicCompletion N) := f.toAlgebra
    ∃ e : v.adicCompletion D ⊗[D] N →ₐ[v.adicCompletion D] t.adicCompletion N, Function.Surjective e := by
  let K := v.adicCompletion D
  let W := t.adicCompletion N
  letI : NontriviallyNormedField K := Valued.toNontriviallyNormedField K ℤᵐ⁰
  letI : Algebra K W := f.toAlgebra
  letI : Algebra D W := ((algebraMap N W).comp (algebraMap D N)).toAlgebra
  letI : IsScalarTower D K W := IsScalarTower.of_algebraMap_eq fun x => (hc x).symm
  letI : ContinuousSMul K W := continuousSMul_of_algebraMap K W hf
  let j : N →ₐ[D] W := ⟨algebraMap N W,fun _ => rfl⟩
  let e : K ⊗[D] N →ₐ[K] W := Algebra.TensorProduct.lift (Algebra.ofId K W) j (fun _ _ => Commute.all ..)
  refine ⟨e,fun y => ?_⟩
  haveI : FiniteDimensional K e.range := Module.Finite.of_surjective e.rangeRestrict.toLinearMap e.rangeRestrict_surjective
  have h : IsClosed (e.range : Set W) := e.range.toSubmodule.closed_of_finiteDimensional
  apply (t.denseRange_algebraMap N).induction_on (p:=fun y => y ∈ e.range) y h
  intro x
  refine ⟨1 ⊗ₜ[D] x,?_⟩
  simp [e, j]
  rfl

end NormApproxFactors
end

open NumberField IsDedekindDomain
open scoped Classical TensorProduct NumberField ValuativeRel WithZero WithZeroTopology

private theorem normCoordinates {K A J : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [CommRing A] [Algebra K A] [Fintype J] (b : Module.Basis J K A) :
    Continuous (fun c : J → K => Algebra.norm K (b.equivFun.symm c)) := by
  let L := (Algebra.leftMulMatrix b).toLinearMap.comp b.equivFun.symm.toLinearMap
  exact Continuous.congr (L.continuous_of_finiteDimensional.matrix_det) fun c =>
    (Algebra.norm_eq_matrix_det b _).symm

private theorem baseNorm {D N K : Type} [Field D] [Field N] [Field K]
    [Algebra D N] [FiniteDimensional D N] [Algebra D K] (x : N) :
    Algebra.norm K ((1 : K) ⊗ₜ[D] x) = algebraMap D K (Algebra.norm D x) := by
  simp only [Algebra.norm_apply, ← Algebra.baseChange_lmul, LinearMap.det_baseChange]

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro D N _ _ _ _ _ _ _ v t _ f hf hc V W alg norms x hx
  obtain ⟨w, rfl⟩ := hx
  obtain ⟨fT, hs⟩ := NormApproxFactors.actual_eval v t f hf hc
  obtain ⟨I, hI, hne, ⟨e⟩⟩ := NormApproxFactors.product fT hs
  classical
  letI : NontriviallyNormedField V := Valued.toNontriviallyNormedField V ℤᵐ⁰
  letI : Fintype I := Fintype.ofFinite I
  haveI : FiniteDimensional V W := Module.Finite.of_surjective fT.toLinearMap hs
  let i₀ : I := Classical.choice hne
  let a : I → W := fun i => if i = i₀ then w.val else 1
  let z : V ⊗[D] N := e.symm a
  have hz : Algebra.norm V z = Algebra.norm V w.val := by
    rw [← Algebra.norm_eq_of_algEquiv e z, show e z = a from e.apply_symm_apply a,
      NormApproxAux.Completion.algebra_norm_pi_apply (fun _ : I => W)]
    simp [a, apply_ite] <;> rfl
  let J := Module.Free.ChooseBasisIndex D N
  let b : Module.Basis J D N := Module.Free.chooseBasis D N
  let B := b.baseChange V
  let F (c : J → V) := Algebra.norm V (B.equivFun.symm c)
  let g (d : J → D) (i : J) : V := algebraMap D V (d i)
  have hd : DenseRange g := DenseRange.piMap fun _ => v.denseRange_algebraMap D
  have hlim := mem_closure_image (normCoordinates B).continuousAt (hd (B.equivFun z))
  change F (B.equivFun z) ∈ closure (F '' Set.range g) at hlim
  have hz' : F (B.equivFun z) = Algebra.norm V w.val := by simpa [F] using hz
  rw [hz'] at hlim
  let S := Units.val '' Set.range norms
  have hsub : F '' Set.range g ⊆ insert 0 S := by
    rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
    let n := b.equivFun.symm d
    have hc' : B.equivFun ((1 : V) ⊗ₜ[D] n) = g d := by
      funext i
      simp only [Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul, B]
      have hi := congrFun (b.equivFun.apply_symm_apply d) i
      simpa [g, Algebra.smul_def, n, Module.Basis.equivFun_apply] using
        congrArg (algebraMap D V) hi
    change Algebra.norm V (B.equivFun.symm (g d)) ∈ _
    rw [← hc', B.equivFun.symm_apply_apply, baseNorm]
    by_cases h : n = 0
    · simp [h]
    · exact Or.inr ⟨norms (Units.mk0 n h), ⟨_, rfl⟩, rfl⟩
  have H := closure_mono hsub hlim
  rw [Set.insert_eq, closure_union, isClosed_singleton.closure_eq] at H
  rw [Units.isEmbedding_val₀.closure_eq_preimage_closure_image]
  exact H.resolve_left ((Units.map (Algebra.norm V (S := W)) w).ne_zero)
