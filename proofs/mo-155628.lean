import OMAStatements.S_mo_155628
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Regular

/-!
Crux.

hyperplane_dim_lower {k : Type u} [Field k] {n : ℕ}
    {X B : Scheme.{u}} (s : B ⟶ Spec (CommRingCat.of k))
    (i : X ⟶ pullback (projectiveStructureMap k n) s) [IsClosedImmersion i]
    (L : MvPolynomial (Fin (n + 1)) k) (hL : L.IsHomogeneous 1) (hL₀ : L ≠ 0) (b : B)
    (hb : 1 ≤ topologicalKrullDim ((i ≫ pullback.snd (projectiveStructureMap k n) s).fiber b)) :
    let f := i ≫ pullback.snd (projectiveStructureMap k n) s
    let p := i ≫ pullback.fst (projectiveStructureMap k n) s
    topologicalKrullDim (f.fiber b) ≤
      topologicalKrullDim {x : f.fiber b // p (f.fiberι b x) ∈ hyperplaneSupport L} + 1
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Order
open OMA.S_mo_155628

universe u

private theorem dim_le_of_open_cover {Y : Type*} [TopologicalSpace Y] [T0Space Y] [QuasiSober Y]
    {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, T0Space (X i)]
    [∀ i, QuasiSober (X i)] (f : ∀ i, X i → Y) (hf : ∀ i, IsOpenEmbedding (f i))
    (hs : ∀ y, ∃ i x, f i x = y) (d : WithBot ℕ∞) (hd : ∀ i, topologicalKrullDim (X i) ≤ d) :
    topologicalKrullDim Y ≤ d := by
  letI : PartialOrder Y := specializationOrder Y
  let eY : IrreducibleCloseds Y ≃o Y := irreducibleSetEquivPoints
  rw [topologicalKrullDim, krullDim_eq_of_orderIso eY, krullDim_eq_iSup_coheight]
  apply iSup_le
  intro y
  obtain ⟨i, x, rfl⟩ := hs y
  letI : PartialOrder (X i) := specializationOrder (X i)
  let eX : IrreducibleCloseds (X i) ≃o X i := irreducibleSetEquivPoints
  rw [IsOpenEmbedding.coheight_eq (f i) (hf i)]
  apply (coheight_le_krullDim x).trans
  rw [← krullDim_eq_of_orderIso eX]
  exact hd i

private theorem dim_le_of_discrete_fibers {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space X] [T0Space Y] [QuasiSober X] [QuasiSober Y]
    (f : X → Y) (hf : Continuous f) (hd : ∀ y, IsDiscrete (f ⁻¹' {y})) :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  letI : PartialOrder X := specializationOrder X
  letI : PartialOrder Y := specializationOrder Y
  let eX : IrreducibleCloseds X ≃o X := irreducibleSetEquivPoints
  let eY : IrreducibleCloseds Y ≃o Y := irreducibleSetEquivPoints
  rw [topologicalKrullDim, topologicalKrullDim, krullDim_eq_of_orderIso eX, krullDim_eq_of_orderIso eY]
  apply krullDim_le_of_strictMono f
  intro x y hxy
  have he : y ⤳ x := hxy.le
  refine lt_of_le_of_ne (he.map hf) fun h ↦ hxy.ne ?_
  exact ((hd (f x)).eq_of_specializes he h.symm rfl).symm

private theorem ring_dim_integral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (hi : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  letI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hi
  apply le_antisymm
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      (fun a b hab ↦ Ideal.IsIntegral.comap_lt_comap (R := R) hab)
  · apply iSup_le
    intro l
    obtain ⟨P, hP⟩ := Algebra.IsIntegral.comap_surjective R S l.head
    letI : P.asIdeal.LiesOver l.head.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hP.symm⟩
    obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
    exact hL ▸ L.length_le_krullDim

private theorem ring_dim_polynomial (K : Type*) [Field K] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) K) = n := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    (ringKrullDimZero_iff_ringKrullDim_eq_zero).mp (inferInstance : Ring.KrullDimLE 0 K)]
  simp

open scoped TensorProduct

private theorem fiber_normalization {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] (p : PrimeSpectrum R) [Nontrivial (p.asIdeal.Fiber S)] :
    ∃ (r : ℕ) (v : Fin r → S),
      ringKrullDim (p.asIdeal.Fiber S) = r ∧
      let ev : MvPolynomial (Fin r) p.asIdeal.ResidueField →ₐ[p.asIdeal.ResidueField] p.asIdeal.Fiber S :=
        MvPolynomial.aeval (fun j ↦ 1 ⊗ₜ[R] v j)
      Function.Injective ev ∧ ev.Finite := by
  classical
  haveI := p.isPrime
  let K := p.asIdeal.ResidueField
  let A := p.asIdeal.Fiber S
  obtain ⟨r, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg K A
  letI : Algebra (MvPolynomial (Fin r) K) A := g.toRingHom.toAlgebra
  haveI : Module.Finite (MvPolynomial (Fin r) K) A := hfin
  haveI : Algebra.IsIntegral (MvPolynomial (Fin r) K) A := inferInstance
  have hd : ringKrullDim A = r :=
    (ring_dim_integral (R := MvPolynomial (Fin r) K) (S := A) hg).trans (ring_dim_polynomial K r)
  choose a ha v hv using fun j : Fin r ↦ Ideal.Fiber.exists_smul_eq_one_tmul p.asIdeal (g (MvPolynomial.X j))
  let c (j : Fin r) : K := algebraMap R K (a j)
  have hc (j) : c j ≠ 0 := by
    intro e
    exact ha j (Ideal.algebraMap_residueField_eq_zero.mp e)
  let s₁ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin r) K :=
    MvPolynomial.aeval (fun j ↦ c j • MvPolynomial.X j)
  let s₂ : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin r) K :=
    MvPolynomial.aeval (fun j ↦ (c j)⁻¹ • MvPolynomial.X j)
  have h₁ : s₁.comp s₂ = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [s₁, s₂, AlgHom.comp_apply, MvPolynomial.aeval_X, map_smul, AlgHom.id_apply,
      smul_smul, inv_mul_cancel₀ (hc j), mul_inv_cancel₀ (hc j), one_smul]
  have h₂ : s₂.comp s₁ = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [s₁, s₂, AlgHom.comp_apply, MvPolynomial.aeval_X, map_smul, AlgHom.id_apply,
      smul_smul, inv_mul_cancel₀ (hc j), mul_inv_cancel₀ (hc j), one_smul]
  let e := AlgEquiv.ofAlgHom s₁ s₂ h₁ h₂
  refine ⟨r, v, hd, ?_⟩
  have he : MvPolynomial.aeval (R := K) (fun j ↦ (1 ⊗ₜ[R] v j : A)) = g.comp s₁ := by
    ext j
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, s₁, map_smul]
    rw [← hv j]
    exact (IsScalarTower.algebraMap_smul K (a j) (g (MvPolynomial.X j))).symm
  change Function.Injective (MvPolynomial.aeval (R := K) (fun j ↦ (1 ⊗ₜ[R] v j : A))) ∧ _
  rw [he]
  exact ⟨hg.comp e.injective, hfin.comp (RingHom.Finite.of_surjective _ e.surjective)⟩

private theorem dim_fiber_spec (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (p : PrimeSpectrum R) :
    topologicalKrullDim ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p) =
      ringKrullDim (p.asIdeal.Fiber S) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let e := (f.fiberHomeo p).trans (PrimeSpectrum.preimageHomeomorphFiber R S p)
  exact (e.isHomeomorph.topologicalKrullDim_eq _).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

private theorem finite_tensor_aeval {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (p : PrimeSpectrum R) {r : ℕ} (v : Fin r → S)
    (H : (MvPolynomial.aeval (R := p.asIdeal.ResidueField)
      (fun j ↦ (1 ⊗ₜ[R] v j : p.asIdeal.Fiber S))).Finite) :
    (Algebra.TensorProduct.map (AlgHom.id p.asIdeal.ResidueField p.asIdeal.ResidueField)
      (MvPolynomial.aeval (R := R) v)).Finite := by
  let K := p.asIdeal.ResidueField
  let T := MvPolynomial (Fin r) R
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin r) R K
  let ē := Algebra.TensorProduct.map (AlgHom.id K K) (MvPolynomial.aeval (R := R) v)
  have he : ē.comp e.symm.toAlgHom = MvPolynomial.aeval (fun j ↦ (1 ⊗ₜ[R] v j : p.asIdeal.Fiber S)) := by
    ext j
    simp [ē, e]
  have he' : ē = (MvPolynomial.aeval (fun j ↦ (1 ⊗ₜ[R] v j : p.asIdeal.Fiber S))).comp e.toAlgHom := by
    rw [← he]
    ext x
    simp
  change ē.Finite
  rw [he']
  exact H.comp (RingHom.Finite.of_surjective _ e.surjective)
private noncomputable def fiberMapOfSquare {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (i : X' ⟶ X) (j : Y' ⟶ Y)
    (h : i ≫ f = g ≫ j) (y : Y') : g.fiber y → f.fiber (j y) :=
  fun z ↦ (f.fiberHomeo (j y)).symm ⟨i (g.fiberι y z), by
    have hz : g (g.fiberι y z) = y := (g.fiberHomeo y z).property
    change f (i (g.fiberι y z)) = j y
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, hz]⟩

private theorem fiberMapOfSquare_isOpenEmbedding {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (i : X' ⟶ X) (j : Y' ⟶ Y)
    (h : i ≫ f = g ≫ j) (y : Y') [IsOpenImmersion i] (hj : Function.Injective j) :
    IsOpenEmbedding (fiberMapOfSquare i j h y) := by
  have he : g ⁻¹' {y} = i ⁻¹' (f ⁻¹' {j y}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, hj.eq_iff]
  let t := (g.fiberHomeo y).trans (Homeomorph.setCongr he)
  exact (f.fiberHomeo (j y)).symm.isOpenEmbedding.comp
    (((f ⁻¹' {j y}).restrictPreimage_isOpenEmbedding i.isOpenEmbedding).comp t.isOpenEmbedding)

private theorem fiberMapOfSquare_surj {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y}
    (h : IsPullback i g f j) (y : Y') :
    Function.Surjective (fiberMapOfSquare i j h.w y) := by
  intro z
  obtain ⟨x, hxi, hxg⟩ := Scheme.exists_preimage_of_isPullback h (f.fiberι (j y) z) y
    (f.fiberHomeo (j y) z).property
  refine ⟨(g.fiberHomeo y).symm ⟨x, hxg⟩, ?_⟩
  apply (f.fiberHomeo (j y)).injective
  apply Subtype.ext
  simpa [fiberMapOfSquare] using hxi

private theorem dim_upper_of_source_neighborhoods {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (y₀ : Y) (d : WithBot ℕ∞)
    (H : ∀ x : X, f x = y₀ →
      ∃ (W : Scheme.{u}) (j : W ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧
        ∀ y : Y, topologicalKrullDim ((j ≫ f).fiber y) ≤ d) :
    ∃ U : Y.Opens, y₀ ∈ U ∧ ∀ y ∈ U, topologicalKrullDim (f.fiber y) ≤ d := by
  classical
  let I := {x : X // f x = y₀}
  choose W j hj hcov hd using fun x : I ↦ H x.val x.property
  let V : Set X := ⋃ x, Set.range (j x)
  have hV : IsOpen V := isOpen_iUnion fun x ↦ by
    letI := hj x
    exact (j x).isOpenEmbedding.isOpen_range
  let U : Y.Opens := ⟨(f '' Vᶜ)ᶜ, (f.isClosedMap _ hV.isClosed_compl).isOpen_compl⟩
  refine ⟨U, ?_, fun y hy ↦ ?_⟩
  · rintro ⟨x, hx, he⟩
    exact hx (Set.mem_iUnion.mpr ⟨⟨x, he⟩, hcov ⟨x, he⟩⟩)
  let F (x : I) := (j x ≫ f).fiber y
  let m (x : I) : F x → f.fiber y :=
    fiberMapOfSquare (j x) (𝟙 Y) (Category.comp_id _).symm y
  have hm (x : I) : IsOpenEmbedding (m x) := by
    letI := hj x
    exact fiberMapOfSquare_isOpenEmbedding (j x) (𝟙 Y) _ y Function.injective_id
  refine dim_le_of_open_cover m hm ?_ d fun x ↦ hd x y
  intro z
  have hz : f (f.fiberι y z) = y := (f.fiberHomeo y z).property
  have hv : f.fiberι y z ∈ V := by
    by_contra hh
    exact hy ⟨f.fiberι y z, hh, hz⟩
  obtain ⟨x, w, hw⟩ := Set.mem_iUnion.mp hv
  refine ⟨x, ((j x ≫ f).fiberHomeo y).symm ⟨w, ?_⟩, ?_⟩
  · change f (j x w) = y
    rw [hw, hz]
  · apply (f.fiberHomeo ((𝟙 Y) y)).injective
    apply Subtype.ext
    dsimp only [m, fiberMapOfSquare]
    rw [Homeomorph.apply_symm_apply]
    change j x ((j x ≫ f).fiberι y _) = f.fiberι y z
    rw [Scheme.Hom.fiberι_fiberHomeo_symm]
    exact hw

private theorem quasiFiniteAt_of_fiber_surj {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (i : X' ⟶ X) (j : Y' ⟶ Y)
    (h : i ≫ f = g ≫ j) [LocallyOfFiniteType f] [LocallyOfFiniteType g] [LocallyQuasiFinite g]
    (hi : IsEmbedding i) (hj : Function.Injective j) (x : X')
    (hs : f ⁻¹' {f (i x)} ⊆ Set.range i) : f.QuasiFiniteAt (i x) := by
  have he : g ⁻¹' {g x} = i ⁻¹' (f ⁻¹' {j (g x)}) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply, hj.eq_iff]
  have hbase : f (i x) = j (g x) :=
    congrArg (fun a : X' ⟶ Y ↦ a x) h
  let t := (g.fiberHomeo (g x)).trans (Homeomorph.setCongr he)
  let m := fiberMapOfSquare i j h (g x)
  have hm : IsEmbedding m := (f.fiberHomeo (j (g x))).symm.isEmbedding.comp
    (((f ⁻¹' {j (g x)}).restrictPreimage_isEmbedding hi).comp t.isEmbedding)
  have hms : Function.Surjective m := by
    intro z
    have hz : f (f.fiberι (j (g x)) z) = f (i x) :=
      ((f.fiberHomeo (j (g x)) z).property : f (f.fiberι (j (g x)) z) = j (g x)).trans hbase.symm
    obtain ⟨z', hz'⟩ := hs hz
    have hz'g : g z' = g x := by
      apply hj
      change (g ≫ j) z' = j (g x)
      rw [← h, Scheme.Hom.comp_apply, hz']
      exact (f.fiberHomeo (j (g x)) z).property
    refine ⟨(g.fiberHomeo (g x)).symm ⟨z', hz'g⟩, ?_⟩
    apply (f.fiberHomeo (j (g x))).injective
    apply Subtype.ext
    simpa only [m, fiberMapOfSquare, Scheme.Hom.fiberHomeo_apply,
      Scheme.Hom.fiberι_fiberHomeo_symm] using hz'
  let e := hm.toHomeomorphOfSurjective hms
  let e' := (e.trans (f.fiberHomeo (j (g x)))).trans
    (Homeomorph.setCongr (congrArg (fun y : Y ↦ f ⁻¹' {y}) hbase.symm))
  apply Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr
  rw [← (f.fiberHomeo _).isOpen_image, Set.image_singleton]
  have ho := Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp (g.quasiFiniteAt x)
  have hei : e' (g.asFiber x) = f.fiberHomeo _ (f.asFiber (i x)) := by
    apply Subtype.ext
    simp only [e', e, m, Homeomorph.trans_apply,
      IsEmbedding.toHomeomorphOfSurjective_apply, fiberMapOfSquare,
      Homeomorph.apply_symm_apply, Scheme.Hom.fiberHomeo_apply, Scheme.Hom.fiberι_asFiber]
    rfl
  simpa only [Set.image_singleton, hei] using e'.isOpenMap _ ho

private theorem affine_source_neighborhood (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] (x : Spec (CommRingCat.of S)) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
    ∃ W : (Spec (CommRingCat.of S)).Opens, x ∈ W ∧
      ∀ y : Spec (CommRingCat.of R),
        topologicalKrullDim ((W.ι ≫ f).fiber y) ≤ topologicalKrullDim (f.fiber (f x)) := by
  classical
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let p : PrimeSpectrum R := f x
  let K := p.asIdeal.ResidueField
  let A := p.asIdeal.Fiber S
  let eS := PrimeSpectrum.preimageHomeomorphFiber R S p
  let x' := eS ⟨x, rfl⟩
  letI : Nontrivial A := x'.nontrivial
  obtain ⟨r, v, hd, hvi, hvf⟩ := fiber_normalization (R := R) (S := S) p
  let T := MvPolynomial (Fin r) R
  let a : T →ₐ[R] S := MvPolynomial.aeval v
  let q := Spec.map (CommRingCat.ofHom a.toRingHom)
  let t := Spec.map (CommRingCat.ofHom (algebraMap R T))
  have hqt : q ≫ t = f := by
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact a.commutes c
  letI : LocallyOfFiniteType q := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap R T) ?_
    have ha : a.toRingHom.comp (algebraMap R T) = algebraMap R S := RingHom.ext a.commutes
    change (a.toRingHom.comp (algebraMap R T)).FiniteType
    rw [ha, RingHom.finiteType_algebraMap]
    infer_instance
  let ak : p.asIdeal.Fiber T →ₐ[K] A :=
    Algebra.TensorProduct.map (AlgHom.id K K) a
  let qk := Spec.map (CommRingCat.ofHom ak.toRingHom)
  letI : IsFinite qk := (IsFinite.SpecMap_iff _).mpr (finite_tensor_aeval p v hvf)
  let iS := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : S →ₐ[R] A).toRingHom)
  let iT := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : T →ₐ[R] p.asIdeal.Fiber T).toRingHom)
  let eT := PrimeSpectrum.preimageHomeomorphFiber R T p
  have hiS : IsEmbedding iS := IsEmbedding.subtypeVal.comp eS.symm.isEmbedding
  have hiT : IsEmbedding iT := IsEmbedding.subtypeVal.comp eT.symm.isEmbedding
  have hiSx : iS x' = x := congrArg Subtype.val (eS.symm_apply_apply ⟨x, rfl⟩)
  have hcomm : iS ≫ q = qk ≫ iT := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  have hqfx : q.QuasiFiniteAt x := by
    rw [← hiSx]
    apply quasiFiniteAt_of_fiber_surj iS iT hcomm hiS hiT.injective
    intro z hz
    have hp : f z = p := by
      change q z = q (iS x') at hz
      change f z = f x
      rw [← hqt, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz, hiSx]
    exact ⟨eS ⟨z, hp⟩, congrArg Subtype.val (eS.symm_apply_apply ⟨z, hp⟩)⟩
  let W := q.quasiFiniteLocus
  refine ⟨W, hqfx, fun y ↦ ?_⟩
  let g := W.ι ≫ f
  let j := W.ι ≫ q
  letI : LocallyQuasiFinite j := inferInstanceAs (LocallyQuasiFinite (q.quasiFiniteLocus.ι ≫ q))
  have hjt : j ≫ t = g := by rw [Category.assoc, hqt]
  change PrimeSpectrum R at y
  let eTy := PrimeSpectrum.preimageHomeomorphFiber R T y
  let m : g.fiber y → t ⁻¹' {y} := fun z ↦
    ⟨j (g.fiberι y z), by
      change (j ≫ t) (g.fiberι y z) = y
      rw [hjt]
      exact (g.fiberHomeo y z).property⟩
  have hm : Continuous m := (j.continuous.comp (g.fiberι y).continuous).subtype_mk _
  have hdm : topologicalKrullDim (g.fiber y) ≤ topologicalKrullDim (PrimeSpectrum (y.asIdeal.Fiber T)) := by
    apply dim_le_of_discrete_fibers (eTy ∘ m) (eTy.continuous.comp hm)
    intro z
    let z' := (eTy.symm z).val
    apply IsDiscrete.mono (s := (g.fiberι y) ⁻¹' (j ⁻¹' {z'}))
      ((j.isDiscrete_preimage_singleton z').preimage (g.fiberι y).continuous.continuousOn
        (Subtype.val_injective.comp (g.fiberHomeo y).injective))
    intro w hw
    change eTy (m w) = z at hw
    change (m w).val = z'
    exact congrArg Subtype.val ((eTy.symm_apply_apply (m w)).symm.trans (congrArg eTy.symm hw))
  have hpoly (y : PrimeSpectrum R) : ringKrullDim (y.asIdeal.Fiber T) = r :=
    (ringKrullDim_eq_of_ringEquiv
      (MvPolynomial.algebraTensorAlgEquiv (σ := Fin r) R y.asIdeal.ResidueField).toRingEquiv).trans
      (ring_dim_polynomial y.asIdeal.ResidueField r)
  change topologicalKrullDim (g.fiber y) ≤ topologicalKrullDim (f.fiber p)
  rw [dim_fiber_spec, hd]
  rwa [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, hpoly] at hdm

private theorem fiber_dim_upper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (y₀ : Y) (d : WithBot ℕ∞) (h : topologicalKrullDim (f.fiber y₀) ≤ d) :
    ∃ U : Y.Opens, y₀ ∈ U ∧ ∀ y ∈ U, topologicalKrullDim (f.fiber y) ≤ d := by
  wlog hY : ∃ R, Y = Spec R generalizing X Y with ih
  · obtain ⟨c, y', rfl⟩ := Y.affineCover.exists_eq y₀
    let j := Y.affineCover.f c
    let i := pullback.fst f j
    let g := pullback.snd f j
    let H : IsPullback i g f j := IsPullback.of_hasPullback f j
    letI : IsProper g := inferInstanceAs (IsProper (pullback.snd f j))
    letI : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (pullback.fst f j))
    have he (y : Y.affineCover.X c) :
        topologicalKrullDim (g.fiber y) = topologicalKrullDim (f.fiber (j y)) := by
      let m := fiberMapOfSquare i j H.w y
      have hm := fiberMapOfSquare_isOpenEmbedding i j H.w y j.injective
      let e := hm.isEmbedding.toHomeomorphOfSurjective (fiberMapOfSquare_surj H y)
      exact e.isHomeomorph.topologicalKrullDim_eq _
    obtain ⟨U, hy', hU⟩ := ih g y' (by rwa [he]) ⟨_, rfl⟩
    refine ⟨⟨j '' (U : Set _), j.isOpenEmbedding.isOpenMap _ U.isOpen⟩,
      ⟨y', hy', rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← he]
    exact hU _ hy
  obtain ⟨R, rfl⟩ := hY
  refine dim_upper_of_source_neighborhoods f y₀ d fun x hx ↦ ?_
  have local_chart (T : Scheme.{u}) (j : T ⟶ X) [IsOpenImmersion j] (z : T)
      (hz : j z = x) (hT : ∃ S, T = Spec S) :
      ∃ (W : Scheme.{u}) (q : W ⟶ X), IsOpenImmersion q ∧ x ∈ Set.range q ∧
        ∀ y : Spec R, topologicalKrullDim ((q ≫ f).fiber y) ≤ d := by
    obtain ⟨S, rfl⟩ := hT
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ f)
    letI : Algebra R S := φ.hom.toAlgebra
    have hφ' : Spec.map (CommRingCat.ofHom (algebraMap R S)) = j ≫ f := hφ
    have hft : LocallyOfFiniteType (Spec.map φ) := hφ.symm ▸ inferInstanceAs (LocallyOfFiniteType (j ≫ f))
    letI : Algebra.FiniteType R S :=
      (RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft))
    obtain ⟨W, hW, hd⟩ := affine_source_neighborhood (R := R) (S := S) z
    have hd' (y : Spec R) : topologicalKrullDim ((W.ι ≫ j ≫ f).fiber y) ≤
        topologicalKrullDim ((j ≫ f).fiber ((j ≫ f) z)) := by
      exact congrArg (fun q : Spec S ⟶ Spec R ↦
        topologicalKrullDim ((W.ι ≫ q).fiber y) ≤ topologicalKrullDim (q.fiber (q z))) hφ' ▸ hd y
    have hm := fiberMapOfSquare_isOpenEmbedding j (𝟙 (Spec R))
      (Category.comp_id (j ≫ f)).symm y₀ Function.injective_id
    refine ⟨_, W.ι ≫ j, inferInstance, ?_, fun y ↦ ?_⟩
    · exact ⟨⟨z, hW⟩, hz⟩
    · rw [Category.assoc]
      apply (hd' y).trans
      rw [Scheme.Hom.comp_apply, hz, hx]
      exact hm.isInducing.topologicalKrullDim_le.trans h
  obtain ⟨c, z, hz⟩ := X.affineCover.exists_eq x
  exact local_chart _ (X.affineCover.f c) z hz ⟨_, rfl⟩

private theorem finiteType_domain_dimension (K A : Type u) [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ n : ℕ, ringKrullDim A = n ∧ Algebra.trdeg K A = n := by
  obtain ⟨n, g, hgi, hgf⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin n) K
  letI : Algebra P A := g.toRingHom.toAlgebra
  letI : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq fun c ↦ (g.commutes c).symm
  letI : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hgi
  letI : Algebra.IsIntegral P A := ⟨hgf⟩
  have hB := (IsTranscendenceBasis.mvPolynomial (Fin n) K).algebraMap_comp (A := A)
  refine ⟨n, (ring_dim_integral (R := P) (S := A) hgi).trans (ring_dim_polynomial K n), ?_⟩
  simpa using hB.lift_cardinalMk_eq_trdeg.symm

private theorem affine_dim_ge_of_polynomial_injection {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (n : ℕ) (v : Fin n → A)
    (h : Function.Injective (MvPolynomial.aeval (R := K) v)) :
    (n : WithBot ℕ∞) ≤ ringKrullDim A := by
  let a := MvPolynomial.aeval (R := K) v
  have he : (⊥ : Ideal A).comap a ≤ ⊥ := by
    intro x hx
    simpa only [Ideal.mem_bot] using h (by simpa only [map_zero] using (Ideal.mem_bot.mp hx))
  obtain ⟨q, _, hq, hqa⟩ := Ideal.exists_ideal_comap_le_prime (f := a) ⊥ ⊥ he
  letI : q.IsPrime := hq
  let B := A ⧸ q
  have hi : Function.Injective ((Ideal.Quotient.mkₐ K q).comp a) := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply le_antisymm _ bot_le
    intro x hx
    apply hqa
    exact Ideal.Quotient.eq_zero_iff_mem (I := q).mp hx
  have had : AlgebraicIndependent K (fun i ↦ Ideal.Quotient.mk q (v i)) := by
    apply algebraicIndependent_iff_injective_aeval.mpr
    have H : MvPolynomial.aeval (R := K) (fun i ↦ Ideal.Quotient.mk q (v i)) =
        (Ideal.Quotient.mkₐ K q).comp a := by ext i; simp [a]
    rwa [H]
  obtain ⟨m, hm, ht⟩ := finiteType_domain_dimension K B
  have hnm : n ≤ m := by
    change Algebra.trdeg K (A ⧸ q) = (m : Cardinal) at ht
    have hc := had.lift_cardinalMk_le_trdeg
    rw [ht] at hc
    have hcard : (n : Cardinal.{u}) ≤ (m : Cardinal.{u}) := by simpa using hc
    exact_mod_cast hcard
  have hdim := Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (Ideal.Quotient.mk q))
    (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
  exact (by exact_mod_cast hnm : (n : WithBot ℕ∞) ≤ m).trans (hm ▸ hdim)

private theorem flat_lift_polynomial_injection {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] [Module.Flat R S] (p : PrimeSpectrum R) {n : ℕ}
    (v : Fin n → S)
    (h : Function.Injective (MvPolynomial.aeval (R := p.asIdeal.ResidueField)
      (fun i ↦ (1 ⊗ₜ[R] v i : p.asIdeal.Fiber S)))) :
    Function.Injective (MvPolynomial.aeval (R := R) v) := by
  classical
  letI := p.isPrime
  let T := Localization.AtPrime p.asIdeal
  let S' := T ⊗[R] S
  let K := p.asIdeal.ResidueField
  let e := Algebra.TensorProduct.cancelBaseChange R T K K S
  let w (d : Fin n →₀ ℕ) : S := d.prod fun i k ↦ v i ^ k
  let a := MvPolynomial.aeval (R := K) (fun i ↦ (1 ⊗ₜ[R] v i : p.asIdeal.Fiber S))
  have hk := (MvPolynomial.basisMonomials (Fin n) K).linearIndependent.map'
    a.toLinearMap (LinearMap.ker_eq_bot.mpr h)
  have hk' : LinearIndependent K (fun d ↦ (1 ⊗ₜ[R] w d : p.asIdeal.Fiber S)) := by
    have heq : (a.toLinearMap ∘ (MvPolynomial.basisMonomials (Fin n) K)) =
        fun d ↦ (1 ⊗ₜ[R] w d : p.asIdeal.Fiber S) := by
      funext d
      simp only [Function.comp_apply, AlgHom.toLinearMap_apply, MvPolynomial.coe_basisMonomials,
        a, MvPolynomial.aeval_monomial, map_one, one_mul]
      let incl : S →ₐ[R] p.asIdeal.Fiber S := Algebra.TensorProduct.includeRight
      exact ((map_finsuppProd incl d (fun i k ↦ v i ^ k)).trans
        (by simp only [map_pow]; rfl)).symm
    rwa [← heq]
  have hT : LinearIndependent T (fun d ↦ (1 ⊗ₜ[R] w d : S')) := by
    apply Module.IsLocalRing.linearIndependent_of_flat
    have heq : (e.symm.toLinearMap ∘ fun d ↦ (1 ⊗ₜ[R] w d : p.asIdeal.Fiber S)) =
        TensorProduct.mk T K S' 1 ∘ (fun d ↦ (1 ⊗ₜ[R] w d : S')) := by
      funext d
      simp [e, TensorProduct.mk_apply]
    rw [← heq]
    exact hk'.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
  let b := MvPolynomial.aeval (R := T) (fun i ↦ (1 ⊗ₜ[R] v i : S'))
  have hbi : Function.Injective b := by
    apply LinearMap.injective_of_linearIndependent
      (f := b.toLinearMap) (MvPolynomial.basisMonomials (Fin n) T).span_eq
    have heq : (b.toLinearMap ∘ (MvPolynomial.basisMonomials (Fin n) T)) =
        fun d ↦ (1 ⊗ₜ[R] w d : S') := by
      funext d
      simp only [Function.comp_apply, AlgHom.toLinearMap_apply, MvPolynomial.coe_basisMonomials,
        b, MvPolynomial.aeval_monomial, map_one, one_mul]
      let incl : S →ₐ[R] S' := Algebra.TensorProduct.includeRight
      exact ((map_finsuppProd incl d (fun i k ↦ v i ^ k)).trans
        (by simp only [map_pow]; rfl)).symm
    rwa [heq]
  let c : R →+* T := algebraMap R T
  have hc : Function.Injective c := FaithfulSMul.algebraMap_injective R T
  have he : b.toRingHom.comp (MvPolynomial.map c) =
      (Algebra.TensorProduct.includeRight : S →ₐ[R] S').toRingHom.comp
        (MvPolynomial.aeval (R := R) v).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, MvPolynomial.map_C, b, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, MvPolynomial.aeval_C]
      exact (IsScalarTower.algebraMap_apply R T S' r).symm.trans
        (AlgHom.commutes (Algebra.TensorProduct.includeRight : S →ₐ[R] S') r).symm
    · intro i
      simp [b]
  have hbc : Function.Injective (b.toRingHom.comp (MvPolynomial.map c)) :=
    hbi.comp (MvPolynomial.map_injective _ hc)
  rw [he] at hbc
  exact Function.Injective.of_comp (f := (Algebra.TensorProduct.includeRight : S →ₐ[R] S').toRingHom)
    (show Function.Injective (⇑(Algebra.TensorProduct.includeRight : S →ₐ[R] S') ∘
      ⇑(MvPolynomial.aeval (R := R) v)) from hbc)

private theorem affine_fiber_dim_le_generic {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] [Algebra.FiniteType R S] [Module.Flat R S]
    (p : PrimeSpectrum R) :
    ringKrullDim (p.asIdeal.Fiber S) ≤ ringKrullDim ((⊥ : Ideal R).Fiber S) := by
  classical
  by_cases H : Nontrivial (p.asIdeal.Fiber S)
  · letI := H
    obtain ⟨n, v, hd, hv, _⟩ := fiber_normalization (S := S) p
    rw [hd]
    apply affine_dim_ge_of_polynomial_injection (K := (⊥ : Ideal R).ResidueField) n (fun i ↦ 1 ⊗ₜ[R] v i)
    let K := (⊥ : Ideal R).ResidueField
    letI : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    let a := MvPolynomial.aeval (R := R) v
    let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) R K
    let b := Algebra.TensorProduct.map (AlgHom.id K K) a
    have hb : Function.Injective b := by
      change Function.Injective (a.toLinearMap.lTensor K)
      exact Module.Flat.lTensor_preserves_injective_linearMap _ (flat_lift_polynomial_injection p v hv)
    have he : b.comp e.symm.toAlgHom =
        MvPolynomial.aeval (R := K) (fun i ↦ (1 ⊗ₜ[R] v i : (⊥ : Ideal R).Fiber S)) := by
      ext i
      simp [b, a, e]
    exact he ▸ hb.comp e.symm.injective
  · letI : Subsingleton (p.asIdeal.Fiber S) := not_nontrivial_iff_subsingleton.mp H
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, topologicalKrullDim]
    letI : IsEmpty (IrreducibleCloseds (PrimeSpectrum (p.asIdeal.Fiber S))) :=
      ⟨fun z ↦ z.isIrreducible.nonempty.elim fun x _ ↦ isEmptyElim x⟩
    rw [Order.krullDim_eq_bot]
    exact bot_le

private theorem fiber_dim_le_generic {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsReduced Y] [IrreducibleSpace Y] [LocallyOfFiniteType f] [Flat f] (y : Y) :
    topologicalKrullDim (f.fiber y) ≤ topologicalKrullDim (f.fiber (genericPoint Y)) := by
  wlog hY : ∃ R, Y = Spec R generalizing X Y with ih
  · obtain ⟨c, y', rfl⟩ := Y.affineCover.exists_eq y
    let j := Y.affineCover.f c
    let i := pullback.fst f j
    let g := pullback.snd f j
    let H : IsPullback i g f j := IsPullback.of_hasPullback f j
    letI : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (pullback.fst f j))
    letI : Flat g := inferInstanceAs (Flat (pullback.snd f j))
    letI : LocallyOfFiniteType g := inferInstanceAs (LocallyOfFiniteType (pullback.snd f j))
    letI : IsReduced (Y.affineCover.X c) := isReduced_of_isOpenImmersion j
    letI : Nonempty (Y.affineCover.X c) := ⟨y'⟩
    letI : IrreducibleSpace (Y.affineCover.X c) := j.isOpenEmbedding.irreducibleSpace
    have he (z : Y.affineCover.X c) :
        topologicalKrullDim (g.fiber z) = topologicalKrullDim (f.fiber (j z)) := by
      let m := fiberMapOfSquare i j H.w z
      have hm := fiberMapOfSquare_isOpenEmbedding i j H.w z j.injective
      let e := hm.isEmbedding.toHomeomorphOfSurjective (fiberMapOfSquare_surj H z)
      exact e.isHomeomorph.topologicalKrullDim_eq _
    have heta : j (genericPoint (Y.affineCover.X c)) = genericPoint Y := by
      obtain ⟨z, hz⟩ := (genericPoint_specializes (j y')).mem_open
        j.isOpenEmbedding.isOpen_range (Set.mem_range_self y')
      have hh := (genericPoint_specializes z).map j.continuous
      rw [hz] at hh
      exact (hh.antisymm (genericPoint_specializes _)).eq
    rw [← he y', ← heta, ← he]
    exact ih g y' ⟨_, rfl⟩
  obtain ⟨R, rfl⟩ := hY
  letI : IsDomain R := (affine_isIntegral_iff R).mp (isIntegral_of_irreducibleSpace_of_isReduced _)
  let η : Spec R := (⊥ : PrimeSpectrum R)
  rw [genericPoint_eq_bot_of_affine]
  let C := X.affineCover
  let F (c : C.I₀) := (C.f c ≫ f).fiber y
  let m (c : C.I₀) : F c → f.fiber y :=
    fiberMapOfSquare (C.f c) (𝟙 (Spec R)) (Category.comp_id (C.f c ≫ f)).symm y
  have hm (c : C.I₀) : IsOpenEmbedding (m c) :=
    fiberMapOfSquare_isOpenEmbedding (C.f c) (𝟙 (Spec R)) _ y Function.injective_id
  apply dim_le_of_open_cover m hm
  · intro z
    obtain ⟨c, x, hx⟩ := C.exists_eq (f.fiberι y z)
    have hy : (C.f c ≫ f) x = y := by
      rw [Scheme.Hom.comp_apply, hx]
      exact (f.fiberHomeo y z).property
    refine ⟨c, ((C.f c ≫ f).fiberHomeo y).symm ⟨x, hy⟩, ?_⟩
    apply (f.fiberHomeo ((𝟙 (Spec R)) y)).injective
    apply Subtype.ext
    dsimp only [m, fiberMapOfSquare]
    rw [Homeomorph.apply_symm_apply]
    change C.f c ((C.f c ≫ f).fiberι y _) = f.fiberι y z
    rwa [Scheme.Hom.fiberι_fiberHomeo_symm]
  · intro c
    have hι := fiberMapOfSquare_isOpenEmbedding (C.f c) (𝟙 (Spec R))
      (Category.comp_id (C.f c ≫ f)).symm η Function.injective_id
    apply le_trans _ hι.isInducing.topologicalKrullDim_le
    change topologicalKrullDim ((C.f c ≫ f).fiber y) ≤ topologicalKrullDim ((C.f c ≫ f).fiber η)
    have chart (T : Scheme.{u}) (g : T ⟶ Spec R) [Flat g] [LocallyOfFiniteType g]
        (hT : ∃ S, T = Spec S) :
        topologicalKrullDim (g.fiber y) ≤ topologicalKrullDim (g.fiber η) := by
      obtain ⟨S, rfl⟩ := hT
      obtain ⟨φ, rfl⟩ := Spec.map_surjective g
      letI : Algebra R S := φ.hom.toAlgebra
      letI : Algebra.FiniteType R S := RingHom.finiteType_algebraMap.mp
        ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ‹_›)
      letI : Module.Flat R S := (HasRingHomProperty.Spec_iff (P := @Flat)).mp ‹_›
      let ψ := Spec.map (CommRingCat.ofHom (algebraMap R S))
      change topologicalKrullDim (ψ.fiber y) ≤ topologicalKrullDim (ψ.fiber η)
      exact (dim_fiber_spec R S y).le.trans ((affine_fiber_dim_le_generic (S := S) y).trans
        (dim_fiber_spec R S (⊥ : PrimeSpectrum R)).ge)
    exact chart _ _ ⟨_, rfl⟩

private theorem projective_proper (k : Type u) [Field k] (n : ℕ) :
    IsProper (projectiveStructureMap k n) := by
  have h : Function.Surjective (algebraMap k (projectiveGrading k n 0)) := by
    intro x
    have hx : (x : MvPolynomial (Fin (n + 1)) k).totalDegree = 0 :=
      (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr x.property
    refine ⟨MvPolynomial.coeff 0 x.val, Subtype.ext ?_⟩
    exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hx).symm
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (projectiveGrading k n 0)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.Finite.of_surjective _ h)
  letI : IsScalarTower k (projectiveGrading k n 0) (MvPolynomial (Fin (n + 1)) k) :=
    ⟨fun a b c ↦ by
      change (a • (b : MvPolynomial (Fin (n + 1)) k)) * c = a • ((b : MvPolynomial (Fin (n + 1)) k) * c)
      exact smul_mul_assoc a (b : MvPolynomial (Fin (n + 1)) k) c⟩
  letI : Algebra.FiniteType (projectiveGrading k n 0) (MvPolynomial (Fin (n + 1)) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  unfold projectiveStructureMap
  infer_instance

private noncomputable def supportSubscheme (X : Scheme.{u}) (Z : Closeds X) : Scheme.{u} :=
  (Scheme.IdealSheafData.vanishingIdeal Z).subscheme

private noncomputable def supportι (X : Scheme.{u}) (Z : Closeds X) : supportSubscheme X Z ⟶ X :=
  (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι

private instance (X : Scheme.{u}) (Z : Closeds X) : IsClosedImmersion (supportι X Z) :=
  inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι)

private theorem range_supportι (X : Scheme.{u}) (Z : Closeds X) :
    Set.range (supportι X Z) = Z := by
  exact (Scheme.IdealSheafData.vanishingIdeal Z).range_subschemeι

private theorem support_fiber_dim {X Y : Scheme.{u}} (f : X ⟶ Y) (Z : Closeds X) (y : Y) :
    topologicalKrullDim ((supportι X Z ≫ f).fiber y) =
      topologicalKrullDim {x : f.fiber y // f.fiberι y x ∈ Z} := by
  let g : (supportι X Z ≫ f).fiber y ⟶ f.fiber y :=
    pullback.lift (((supportι X Z ≫ f).fiberι y) ≫ supportι X Z)
      ((supportι X Z ≫ f).fiberToSpecResidueField y)
      (by rw [Category.assoc, Scheme.Hom.fiber_fac])
  have hgs : g ≫ f.fiberToSpecResidueField y = (supportι X Z ≫ f).fiberToSpecResidueField y := by
    exact pullback.lift_snd _ _ _
  have hgf : g ≫ f.fiberι y = (supportι X Z ≫ f).fiberι y ≫ supportι X Z := by
    exact pullback.lift_fst _ _ _
  have h : IsPullback g ((supportι X Z ≫ f).fiberι y) (f.fiberι y) (supportι X Z) := by
    refine IsPullback.of_right (h₁₂ := f.fiberToSpecResidueField y) (h₂₂ := f)
      (v₁₃ := Y.fromSpecResidueField y) ?_ ?_ (IsPullback.of_hasPullback f _).flip
    · rw [hgs]
      exact (IsPullback.of_hasPullback (supportι X Z ≫ f) (Y.fromSpecResidueField y)).flip
    · exact hgf
  have hg : IsClosedImmersion g := MorphismProperty.of_isPullback h.flip inferInstance
  have hr : Set.range g = {x : f.fiber y | f.fiberι y x ∈ Z} := by
    change Set.range g = (f.fiberι y) ⁻¹' (Z : Set X)
    simpa only [Set.preimage_univ, Set.image_univ, range_supportι] using
      Scheme.image_preimage_eq_of_isPullback h.flip (Set.univ : Set (supportSubscheme X Z))
  let e := g.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  exact e.isHomeomorph.topologicalKrullDim_eq _

private theorem proper_affine_dim_zero {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f] [IsAffine X] :
    topologicalKrullDim X ≤ 0 := by
  letI : IsFinite f := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.isoSpec.inv ≫ f)
  have hfin : IsFinite (Spec.map φ) :=
    hφ.symm ▸ inferInstanceAs (IsFinite (X.isoSpec.inv ≫ f))
  letI : Algebra K (Γ(X, ⊤)) := φ.hom.toAlgebra
  letI : Module.Finite K (Γ(X, ⊤)) := (IsFinite.SpecMap_iff φ).mp hfin
  letI : Algebra.IsIntegral K (Γ(X, ⊤)) := inferInstance
  have h := Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap K (Γ(X, ⊤))))
    (fun a b hab ↦ Ideal.IsIntegral.comap_lt_comap (R := K) hab)
  have hzero : ringKrullDim K = 0 := (ringKrullDimZero_iff_ringKrullDim_eq_zero).mp inferInstance
  rw [← hzero, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (X.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).le.trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).le.trans
      (h.trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).ge))

-- On the chart of a degree-d homogeneous element g, the cut is defined by L^d / g.
private theorem projective_open_cut_chart {k : Type u} [Field k] (n : ℕ)
    (L : MvPolynomial (Fin (n + 1)) k) (hL : L.IsHomogeneous 1)
    (x : Proj (projectiveGrading k n)) :
    ∃ (A : CommRingCat.{u}) (r : A) (j : Spec A ⟶ Proj (projectiveGrading k n)),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧
      (j ⁻¹' (hyperplaneSupport L)) = PrimeSpectrum.zeroLocus ({r} : Set A) := by
  let 𝒜 := projectiveGrading k n
  let C := Proj.affineOpenCover 𝒜
  obtain ⟨i, y, rfl⟩ := C.openCover.exists_eq x
  let g : MvPolynomial (Fin (n + 1)) k := i.2
  let d : ℕ := i.1
  have hg : g ∈ 𝒜 d := i.2.property
  have hd : 0 < d := i.1.property
  let j := Proj.awayι 𝒜 g hg hd
  let r := HomogeneousLocalization.Away.isLocalizationElem hg (show L ∈ 𝒜 1 from hL)
  refine ⟨_, r, j, inferInstance, ⟨y, rfl⟩, ?_⟩
  have h := Proj.awayι_preimage_basicOpen 𝒜 hg hd (show L ∈ 𝒜 1 from hL) (by decide : 0 < 1)
  have he : (j ⁻¹' ((Proj.basicOpen 𝒜 L : (Proj 𝒜).Opens) : Set (Proj 𝒜))) =
      (PrimeSpectrum.basicOpen r).carrier := by
    change (j ⁻¹ᵁ Proj.basicOpen 𝒜 L).carrier = (PrimeSpectrum.basicOpen r).carrier
    change j ⁻¹ᵁ Proj.basicOpen 𝒜 L = PrimeSpectrum.basicOpen r at h
    exact congrArg TopologicalSpace.Opens.carrier h
  change j ⁻¹' ProjectiveSpectrum.zeroLocus 𝒜 {L} = PrimeSpectrum.zeroLocus {r}
  exact compl_injective (by
    change (j ⁻¹' (ProjectiveSpectrum.zeroLocus 𝒜 {L})ᶜ :
      Set (PrimeSpectrum (HomogeneousLocalization.Away 𝒜 g))) = (PrimeSpectrum.zeroLocus {r})ᶜ
    rw [show ((Proj.basicOpen 𝒜 L : (Proj 𝒜).Opens) : Set (Proj 𝒜)) =
      (hyperplaneSupport L)ᶜ from ProjectiveSpectrum.basicOpen_eq_zeroLocus_compl 𝒜 L,
      show (PrimeSpectrum.basicOpen r).carrier = (PrimeSpectrum.zeroLocus {r})ᶜ from
        PrimeSpectrum.basicOpen_eq_zeroLocus_compl r] at he
    exact he)

private theorem projective_fiber_embedding {k : Type u} [Field k] {n : ℕ}
    {X B : Scheme.{u}} (s : B ⟶ Spec (CommRingCat.of k))
    (i : X ⟶ pullback (projectiveStructureMap k n) s) [IsClosedImmersion i] (b : B) :
    let f := i ≫ pullback.snd (projectiveStructureMap k n) s
    let p := i ≫ pullback.fst (projectiveStructureMap k n) s
    let sb := B.fromSpecResidueField b ≫ s
    ∃ j : f.fiber b ⟶ pullback (projectiveStructureMap k n) sb,
      IsClosedImmersion j ∧
        j ≫ pullback.fst _ _ = f.fiberι b ≫ p ∧
        j ≫ pullback.snd _ _ = f.fiberToSpecResidueField b := by
  intro f p sb
  let a := projectiveStructureMap k n
  let α := pullback.fst a s
  let β := pullback.snd a s
  let l := B.fromSpecResidueField b
  let t := pullback.lift (pullback.fst a sb) (pullback.snd a sb ≫ l) (by
    rw [Category.assoc]; exact pullback.condition)
  have H : IsPullback t (pullback.snd a sb) β l := by
    refine IsPullback.of_right (h₁₂ := α) (h₂₂ := s) (v₁₃ := a) ?_ ?_
      (IsPullback.of_hasPullback a s)
    · rw [show t ≫ α = pullback.fst a sb from pullback.lift_fst _ _ _]
      exact (IsPullback.of_hasPullback a sb)
    · exact pullback.lift_snd _ _ _
  have h : (f.fiberι b ≫ i) ≫ β = f.fiberToSpecResidueField b ≫ l := by
    rw [Category.assoc]
    exact f.fiber_fac b
  let j := H.lift (f.fiberι b ≫ i) (f.fiberToSpecResidueField b) h
  have hjt : j ≫ t = f.fiberι b ≫ i := H.lift_fst _ _ _
  have hjb : j ≫ pullback.snd a sb = f.fiberToSpecResidueField b := H.lift_snd _ _ _
  have Hj : IsPullback j (f.fiberι b) t i := by
    refine IsPullback.of_right (h₁₂ := pullback.snd a sb) (h₂₂ := β)
      (v₁₃ := l) ?_ hjt H.flip
    rw [hjb]
    exact (IsPullback.of_hasPullback f l).flip
  exact ⟨j, MorphismProperty.of_isPullback Hj.flip inferInstance, by
    calc
      j ≫ pullback.fst a sb = j ≫ t ≫ α := by rw [pullback.lift_fst]
      _ = f.fiberι b ≫ p := by rw [← Category.assoc, hjt, Category.assoc], hjb⟩


private theorem projective_chart_pullback {Y P : Scheme.{u}} (q : Y ⟶ P) [IsAffineHom q]
    {A : CommRingCat.{u}} (j : Spec A ⟶ P) [IsOpenImmersion j] :
    ∃ (D : CommRingCat.{u}) (φ : A ⟶ D) (t : Spec D ⟶ Y),
      IsOpenImmersion t ∧ t ≫ q = Spec.map φ ≫ j ∧
        Set.range t = q ⁻¹' Set.range j := by
  let W := pullback q j
  let a : W ⟶ Y := pullback.fst q j
  let b : W ⟶ Spec A := pullback.snd q j
  haveI : IsAffine W := inferInstanceAs (IsAffine (pullback q j))
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (W.isoSpec.inv ≫ b)
  let t := W.isoSpec.inv ≫ a
  refine ⟨_, φ, t, inferInstanceAs (IsOpenImmersion (W.isoSpec.inv ≫ pullback.fst q j)), ?_, ?_⟩
  · rw [hφ, Category.assoc, Category.assoc, pullback.condition]
  · have hs : Function.Surjective (⇑W.isoSpec.inv) := W.isoSpec.inv.homeomorph.surjective
    rw [show ⇑t = a ∘ W.isoSpec.inv from rfl, Set.range_comp,
      Set.range_eq_univ.mpr hs, Set.image_univ]
    exact IsOpenImmersion.range_pullbackFst j q

private theorem projective_affine_projection {k K : Type u} [Field k] [Field K] {n : ℕ}
    {Y : Scheme.{u}} (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
    (i : Y ⟶ pullback (projectiveStructureMap k n) s) [IsClosedImmersion i] :
    IsAffineHom (i ≫ pullback.fst (projectiveStructureMap k n) s) := by
  haveI : IsAffineHom s := isAffineHom_of_isAffine s
  haveI : IsAffineHom (pullback.fst (projectiveStructureMap k n) s) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback (projectiveStructureMap k n) s).flip (inferInstanceAs (IsAffineHom s))
  infer_instance

private theorem projective_dim_zero_of_avoids {k K : Type u} [Field k] [Field K] {n : ℕ}
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of K)) [IsProper f]
    (q : Y ⟶ Proj (projectiveGrading k n)) [IsAffineHom q]
    (L : MvPolynomial (Fin (n + 1)) k) (hL : L.IsHomogeneous 1)
    (H : ∀ y : Y, q y ∉ hyperplaneSupport L) : topologicalKrullDim Y ≤ 0 := by
  let 𝒜 := projectiveGrading k n
  let j := Proj.awayι 𝒜 L (show L ∈ 𝒜 1 from hL) (by decide : 0 < 1)
  obtain ⟨D, φ, t, ht, _, hr⟩ := projective_chart_pullback q j
  haveI : Surjective t := by
    constructor
    intro y
    change y ∈ Set.range t
    rw [hr]
    change q y ∈ Set.range j
    rw [← show (j.opensRange : Set (Proj 𝒜)) = Set.range j from rfl,
      Proj.opensRange_awayι, show ((Proj.basicOpen 𝒜 L : (Proj 𝒜).Opens) : Set (Proj 𝒜)) =
        (hyperplaneSupport L)ᶜ from ProjectiveSpectrum.basicOpen_eq_zeroLocus_compl 𝒜 L]
    exact H y
  haveI : IsIso t := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨ht, inferInstance⟩
  letI : IsAffine Y := IsAffine.of_isIso (inv t)
  exact proper_affine_dim_zero f

private theorem supportSubscheme_reduced (X : Scheme.{u}) (Z : Closeds X) :
    AlgebraicGeometry.IsReduced (supportSubscheme X Z) := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let C := I.subschemeCover
  apply (IsReduced.iff_of_openCover _ C.openCover).mpr
  intro U
  change X.affineOpens at U
  change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Γ(X, U.1) ⧸ I.ideal U)))
  apply (affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  rw [show I.ideal U = _ from Scheme.IdealSheafData.vanishingIdeal_ideal Z U]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

private theorem dim_le_of_irreducible_closed_supports {Y : Scheme.{u}} (d : WithBot ℕ∞)
    (H : ∀ Z : IrreducibleCloseds Y,
      topologicalKrullDim (supportSubscheme Y ⟨Z, Z.isClosed⟩) ≤ d) :
    topologicalKrullDim Y ≤ d := by
  letI : PartialOrder Y := specializationOrder Y
  rw [topologicalKrullDim, krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y)),
    krullDim_eq_iSup_height]
  apply iSup_le
  intro y
  let Z : IrreducibleCloseds Y := (irreducibleSetEquivPoints (α := Y)).symm y
  let C : Closeds Y := ⟨Z, Z.isClosed⟩
  let W := supportSubscheme Y C
  let j := supportι Y C
  have hC : (C : Set Y) = closure {y} := rfl
  have hr : Set.range j = closure {y} := (range_supportι Y C).trans hC
  obtain ⟨w, hw⟩ : y ∈ Set.range j := hr.symm ▸ subset_closure (Set.mem_singleton y)
  letI : PartialOrder W := specializationOrder W
  have hm : ∀ a b : W, j a ≤ j b ↔ a ≤ b :=
    fun a b ↦ j.isEmbedding.isInducing.specializes_iff
  have hs : StrictMono (⇑j) := fun a b hab ↦ lt_iff_le_not_ge.mpr
    ⟨(hm a b).mpr hab.le, fun h ↦ hab.not_ge ((hm b a).mp h)⟩
  have hh := Order.height_eq_of_strictMono j hs (fun a b h ↦ by
    have hb : b ∈ Set.range j := by
      apply j.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr (Set.mem_range_self a))
      exact specializes_iff_mem_closure.mp (show j a ⤳ b from h.le)
    obtain ⟨a', rfl⟩ := hb
    exact ⟨a', lt_iff_le_not_ge.mpr ⟨(hm _ _).mp h.le,
      fun h' ↦ h.not_ge ((hm _ _).mpr h')⟩, rfl⟩) w
  rw [hw] at hh
  rw [← hh]
  apply (height_le_krullDim w).trans
  rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := W))]
  exact H Z

private theorem polynomial_maximal_height (K : Type*) [Field K] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)) [p.IsMaximal] : p.height = n := by
  induction n with
  | zero =>
    have h : p.height ≤ 0 := by
      have h := Ideal.height_le_ringKrullDim_of_ne_top (I := p) Ideal.IsPrime.ne_top'
      rw [ring_dim_polynomial] at h
      exact WithBot.coe_le_coe.mp h
    exact le_antisymm h bot_le
  | succ n ih =>
    let R := MvPolynomial (Fin n) K
    let e := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let q : Ideal (Polynomial R) := p.comap e.symm
    haveI : q.IsMaximal := Ideal.comap_isMaximal_of_surjective e.symm.toRingHom e.symm.surjective
    let r : Ideal R := q.comap Polynomial.C
    haveI : r.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing q
    haveI : q.LiesOver r := ⟨rfl⟩
    rw [← e.symm.height_comap p]
    change q.height = _
    rw [Polynomial.height_eq_height_add_one r q, ih r, Nat.cast_succ]

private theorem finiteType_domain_maximal_height (K A : Type u) [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (q : Ideal A) [q.IsMaximal] :
    (q.height : WithBot ℕ∞) = ringKrullDim A := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨n, g, hgi, hgf⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin n) K
  letI : Algebra P A := g.toRingHom.toAlgebra
  letI : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hgi
  letI : Algebra.IsIntegral P A := ⟨hgf⟩
  let p : Ideal P := q.under P
  haveI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
  haveI : q.LiesOver p := ⟨rfl⟩
  apply le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top') ?_
  rw [ring_dim_integral hgi, ring_dim_polynomial, ← WithBot.coe_natCast,
    ← polynomial_maximal_height K n p, WithBot.coe_le_coe]
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q]
  exact le_self_add

private theorem affine_chart_closedPoint_height {K : Type u} [Field K] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsReduced Y] [IrreducibleSpace Y]
    (f : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    {A : CommRingCat.{u}} (j : Spec A ⟶ Y) [IsOpenImmersion j] (x : Spec A)
    (hx : j x ∈ closedPoints Y) :
    (x.asIdeal.height : WithBot ℕ∞) = topologicalKrullDim (Spec A) ∧ IsNoetherianRing A := by
  haveI : Nonempty (Spec A) := ⟨x⟩
  haveI : IrreducibleSpace (PrimeSpectrum A) := j.isOpenEmbedding.irreducibleSpace
  haveI : AlgebraicGeometry.IsReduced (Spec A) := isReduced_of_isOpenImmersion j
  haveI : _root_.IsReduced A := (affine_isReduced_iff A).mp inferInstance
  haveI : (⊥ : Ideal A).IsPrime := by
    have h := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
      (inferInstance : IrreducibleSpace (PrimeSpectrum A))
    simpa [nilradical, Ideal.radical_bot_of_isReduced] using h
  haveI : IsDomain A := IsDomain.of_bot_isPrime A
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ f)
  have hft : LocallyOfFiniteType (Spec.map φ) :=
    hφ.symm ▸ inferInstanceAs (LocallyOfFiniteType (j ≫ f))
  letI : Algebra K A := φ.hom.toAlgebra
  haveI : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft)
  let p : PrimeSpectrum A := x
  have hp : p ∈ closedPoints (Spec A) :=
    preimage_closedPoints_subset j.isOpenEmbedding.injective j.continuous (show x ∈ j ⁻¹' closedPoints Y from hx)
  haveI : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hp
  exact ⟨(finiteType_domain_maximal_height K A p.asIdeal).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).symm,
    Algebra.FiniteType.isNoetherianRing K A⟩

private theorem affine_chart_closedPoint_coheight {K : Type u} [Field K] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsReduced Y] [IrreducibleSpace Y]
    (f : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    {A : CommRingCat.{u}} (j : Spec A ⟶ Y) [IsOpenImmersion j] (x : Spec A)
    (hx : j x ∈ closedPoints Y) :
    (@Order.coheight Y (specializationOrder Y).toPreorder (j x) : WithBot ℕ∞) =
      topologicalKrullDim (Spec A) := by
  letI : PartialOrder Y := specializationOrder Y
  let p : PrimeSpectrum A := x
  let T := @specializationOrder (Spec A) _ _
  let e : @OrderIso (Spec A) (PrimeSpectrum A)ᵒᵈ T.toLE inferInstance :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by intro p q; exact PrimeSpectrum.le_iff_specializes q p }
  rw [show @Order.coheight Y (specializationOrder Y).toPreorder (j x) =
      @Order.coheight (Spec A) T.toPreorder x from
    Topology.IsOpenEmbedding.coheight_eq j j.isOpenEmbedding]
  have he := (Order.coheight_orderIso e x).symm
  change @Order.coheight (Spec A) T.toPreorder x = Order.height p at he
  rw [he, ← p.height_eq_orderHeight]
  exact (affine_chart_closedPoint_height f j x hx).1

-- Any two nonempty affine charts share a closed point. Its coheight computes both dimensions.
private theorem dim_le_of_nonempty_affine_chart {K : Type u} [Field K] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsReduced Y] [IrreducibleSpace Y]
    (f : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    {A : CommRingCat.{u}} (j : Spec A ⟶ Y) [IsOpenImmersion j] [Nonempty (Spec A)] :
    topologicalKrullDim Y ≤ topologicalKrullDim (Spec A) := by
  haveI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace f
  let C := Y.affineOpenCover
  apply dim_le_of_open_cover (fun i ↦ ⇑(C.f i)) (fun i ↦ (C.f i).isOpenEmbedding)
    C.openCover.exists_eq
  intro i
  by_cases h : Nonempty (Spec (C.X i))
  · let g := C.f i
    have hg : IsOpen (Set.range g) := g.isOpenEmbedding.isOpen_range
    have hj : IsOpen (Set.range j) := j.isOpenEmbedding.isOpen_range
    have hne : (Set.range g ∩ Set.range j).Nonempty :=
      hj.dense (Set.range_nonempty j) |>.inter_open_nonempty _ hg (Set.range_nonempty g)
    obtain ⟨y, ⟨⟨x, rfl⟩, ⟨z, hz⟩⟩, hy⟩ :=
      nonempty_inter_closedPoints hne (hg.inter hj).isLocallyClosed
    have hz' : j z ∈ closedPoints Y := hz.symm ▸ hy
    rw [← affine_chart_closedPoint_coheight f g x hy,
      ← affine_chart_closedPoint_coheight f j z hz', hz]
  · letI : IsEmpty (Spec (C.X i)) := not_nonempty_iff.mp h
    haveI : IsEmpty (IrreducibleCloseds (Spec (C.X i))) :=
      ⟨fun Z ↦ h (Z.isIrreducible.nonempty.elim fun x _ ↦ ⟨x⟩)⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot_iff.mpr inferInstance]
    exact bot_le

private theorem projective_cut_bound {k K : Type u} [Field k] [Field K] {n : ℕ}
    {Y : Scheme.{u}} [AlgebraicGeometry.IsReduced Y] [IrreducibleSpace Y]
    (f : Y ⟶ Spec (CommRingCat.of K)) [IsProper f]
    (q : Y ⟶ projectiveSpace k n) [IsAffineHom q]
    (L : MvPolynomial (Fin (n + 1)) k) (hL : L.IsHomogeneous 1)
    (hne : (q ⁻¹' hyperplaneSupport L).Nonempty) :
    topologicalKrullDim Y ≤ topologicalKrullDim {y : Y // q y ∈ hyperplaneSupport L} + 1 := by
  haveI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace f
  have hc : IsClosed (q ⁻¹' hyperplaneSupport L) :=
    (ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage q.continuous
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hne hc.isLocallyClosed
  obtain ⟨A, r, j, hj, hqr, hcut⟩ := projective_open_cut_chart n L hL (q y)
  letI : IsOpenImmersion j := hj
  obtain ⟨D, φ, t, ht, he, hr⟩ := projective_chart_pullback q j
  letI : IsOpenImmersion t := ht
  obtain ⟨x, hx⟩ : y ∈ Set.range t := by
    rw [hr]
    exact hqr
  letI : Nonempty (Spec D) := ⟨x⟩
  have hxcl : t x ∈ closedPoints Y := hx.symm ▸ hyc
  have hpre : t ⁻¹' (q ⁻¹' hyperplaneSupport L) =
      PrimeSpectrum.zeroLocus ({φ.hom r} : Set D) := by
    have hcomp : (⇑q) ∘ (⇑t) = (⇑j) ∘ (⇑(Spec.map φ)) := by
      funext z
      simpa only [Function.comp_apply, Scheme.Hom.comp_apply] using
        congrArg (fun f : Spec D ⟶ projectiveSpace k n ↦ f z) he
    rw [← Set.preimage_comp, hcomp, Set.preimage_comp, hcut]
    change PrimeSpectrum.comap φ.hom ⁻¹' PrimeSpectrum.zeroLocus {r} = _
    rw [PrimeSpectrum.preimage_comap_zeroLocus, Set.image_singleton]
  have hmem : φ.hom r ∈ x.asIdeal := by
    have h : x ∈ t ⁻¹' (q ⁻¹' hyperplaneSupport L) := by simpa only [Set.mem_preimage, hx] using hy
    rw [hpre] at h
    exact (Set.singleton_subset_iff.mp h)
  let I : Ideal D := Ideal.span {φ.hom r}
  let m := PrimeSpectrum.comap (Ideal.Quotient.mk I)
  have hm : IsInducing m :=
    (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).isInducing
  have hmap (z : PrimeSpectrum (D ⧸ I)) : (⇑t ∘ m) z ∈ q ⁻¹' hyperplaneSupport L := by
    have hz : m z ∈ Set.range m := Set.mem_range_self z
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.zeroLocus_span, ← hpre] at hz
    exact hz
  have hq := ((t.isOpenEmbedding.isInducing.comp hm).codRestrict hmap).topologicalKrullDim_le
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hq
  obtain ⟨hh, hnoeth⟩ := affine_chart_closedPoint_height f t x hxcl
  letI : IsNoetherianRing D := hnoeth
  apply (dim_le_of_nonempty_affine_chart f t).trans
  rw [← hh]
  letI : x.asIdeal.IsPrime := x.isPrime
  exact (Ideal.height_le_ringKrullDim_quotient_add_one hmem).trans (add_le_add_left hq 1)

set_option maxHeartbeats 800000 in
private theorem hyperplane_dim_lower {k : Type u} [Field k] {n : ℕ}
    {X B : Scheme.{u}} (s : B ⟶ Spec (CommRingCat.of k))
    (i : X ⟶ pullback (projectiveStructureMap k n) s) [IsClosedImmersion i]
    (L : MvPolynomial (Fin (n + 1)) k) (hL : L.IsHomogeneous 1) (hL₀ : L ≠ 0) (b : B)
    (hb : 1 ≤ topologicalKrullDim ((i ≫ pullback.snd (projectiveStructureMap k n) s).fiber b)) :
    let f := i ≫ pullback.snd (projectiveStructureMap k n) s
    let p := i ≫ pullback.fst (projectiveStructureMap k n) s
    topologicalKrullDim (f.fiber b) ≤
      topologicalKrullDim {x : f.fiber b // p (f.fiberι b x) ∈ hyperplaneSupport L} + 1 := by
  intro f p
  let Y := f.fiber b
  let q : Y ⟶ projectiveSpace k n := f.fiberι b ≫ p
  let g : Y ⟶ Spec (CommRingCat.of (B.residueField b)) := f.fiberToSpecResidueField b
  letI : IsProper (projectiveStructureMap k n) := projective_proper k n
  haveI : IsProper f := inferInstanceAs (IsProper (i ≫ pullback.snd (projectiveStructureMap k n) s))
  letI hg : IsProper g :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (B.fromSpecResidueField b)) inferInstance
  obtain ⟨j, hj, hjq, _⟩ := projective_fiber_embedding s i b
  letI hq : IsAffineHom q := by
    change IsAffineHom (f.fiberι b ≫ p)
    rw [← hjq]
    exact @projective_affine_projection k (B.residueField b) _ _ n Y _ j hj
  let T := q ⁻¹' hyperplaneSupport L
  change topologicalKrullDim Y ≤ topologicalKrullDim T + 1
  -- Avoiding the hyperplane would make the proper fiber affine and hence zero dimensional.
  have hT : T.Nonempty := by
    by_contra h
    exact (not_le_of_gt (show (0 : WithBot ℕ∞) < 1 by decide))
      (hb.trans (@projective_dim_zero_of_avoids k (B.residueField b) _ _ n Y g hg q hq L hL
        fun y hy ↦ h ⟨y, hy⟩))
  have hT0 : 0 ≤ topologicalKrullDim T := by
    obtain ⟨x, hx⟩ := hT
    let C : IrreducibleCloseds T := ⟨closure {⟨x, hx⟩}, isIrreducible_singleton.closure, isClosed_closure⟩
    exact Order.krullDim_nonneg_iff.mpr ⟨C⟩
  apply dim_le_of_irreducible_closed_supports
  intro Z
  let C : Closeds Y := ⟨Z, Z.isClosed⟩
  let W := supportSubscheme Y C
  let w := supportι Y C
  haveI : AlgebraicGeometry.IsReduced W := supportSubscheme_reduced Y C
  haveI : IrreducibleSpace W := by
    haveI : IrreducibleSpace (C : Set Y) := Subtype.irreducibleSpace Z.isIrreducible
    let e := w.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_supportι Y C))
    exact e.irreducibleSpace_iff.mpr inferInstance
  let q' := w ≫ q
  let g' := w ≫ g
  letI hq' : IsAffineHom q' := inferInstanceAs (IsAffineHom (w ≫ q))
  letI hg' : IsProper g' := inferInstanceAs (IsProper (w ≫ g))
  by_cases h : (q' ⁻¹' hyperplaneSupport L).Nonempty
  · have H (x : W) (hx : q' x ∈ hyperplaneSupport L) : w x ∈ T := hx
    let m : (q' ⁻¹' hyperplaneSupport L : Set W) → Y := w ∘ Subtype.val
    have hm : IsInducing m := w.isEmbedding.isInducing.comp Topology.IsInducing.subtypeVal
    have hi := hm.codRestrict (s := T) (fun x ↦ H x.1 x.2)
    exact (@projective_cut_bound k (B.residueField b) _ _ n W _ _ g' hg' q' hq' L hL h).trans
      (add_le_add_left hi.topologicalKrullDim_le 1)
  · exact (@projective_dim_zero_of_avoids k (B.residueField b) _ _ n W g' hg' q' hq' L hL
      (fun y hy ↦ h ⟨y, hy⟩)).trans
      (calc
        (0 : WithBot ℕ∞) ≤ 1 := by decide
        _ = 0 + 1 := (zero_add _).symm
        _ ≤ _ := add_le_add_left hT0 1)

theorem OMA.solution : type_of% @OMA.S_mo_155628.main := by
  intro k _ n hn X B _ _ s i hi f p hf hs L hL hL₀ b₀ ht
  letI : IsProper (projectiveStructureMap k n) := projective_proper k n
  letI : IsProper f := inferInstanceAs (IsProper (i ≫ pullback.snd (projectiveStructureMap k n) s))
  let Z : Closeds X := ⟨p ⁻¹' hyperplaneSupport L,
    (ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage p.continuous⟩
  let g := supportι X Z ≫ f
  letI : IsProper g := inferInstanceAs (IsProper (supportι X Z ≫ f))
  change topologicalKrullDim {x : f.fiber b₀ // p (f.fiberι b₀ x) ∈ hyperplaneSupport L} + 1 =
    topologicalKrullDim (f.fiber b₀) at ht
  have hcut (b : B) : topologicalKrullDim (g.fiber b) =
      topologicalKrullDim {x : f.fiber b // p (f.fiberι b x) ∈ hyperplaneSupport L} :=
    support_fiber_dim f Z b
  have hdim (b : B) :
      topologicalKrullDim (f.fiber b) = topologicalKrullDim (f.fiber (genericPoint B)) := by
    refine le_antisymm (fiber_dim_le_generic f b) ?_
    obtain ⟨U, hU, hle⟩ := fiber_dim_upper f b _ le_rfl
    exact hle _ ((genericPoint_specializes b).mem_open U.isOpen hU)
  have hpos : (1 : WithBot ℕ∞) ≤ topologicalKrullDim (f.fiber b₀) := by
    letI : Nonempty (f.fiber b₀) := by
      obtain ⟨x, hx⟩ := f.surjective b₀
      exact ⟨(f.fiberHomeo b₀).symm ⟨x, hx⟩⟩
    have hnne : topologicalKrullDim (f.fiber b₀) ≠ ⊥ :=
      (Order.krullDim_ne_bot_iff).mpr ⟨⟨closure {Classical.choice ‹Nonempty (f.fiber b₀)›},
        isIrreducible_singleton.closure, isClosed_closure⟩⟩
    rw [← ht] at hnne ⊢
    generalize topologicalKrullDim {x : f.fiber b₀ // p (f.fiberι b₀ x) ∈ hyperplaneSupport L} =
      d at hnne ⊢
    cases d with
    | bot => simp at hnne
    | coe d =>
      rw [← zero_add (1 : WithBot ℕ∞)]
      exact add_le_add_left (WithBot.coe_le_coe.mpr zero_le) _
  obtain ⟨U, hb₀, hU⟩ := fiber_dim_upper g b₀ _ le_rfl
  refine ⟨U, hb₀, fun b hb ↦ ?_⟩
  change topologicalKrullDim {x : f.fiber b // p (f.fiberι b x) ∈ hyperplaneSupport L} + 1 =
    topologicalKrullDim (f.fiber b)
  have he : topologicalKrullDim (f.fiber b) = topologicalKrullDim (f.fiber b₀) :=
    (hdim b).trans (hdim b₀).symm
  refine le_antisymm ?_ (hyperplane_dim_lower s i L hL hL₀ b (he ▸ hpos))
  rw [← hcut, he, ← ht, ← hcut]
  exact add_le_add_left (hU b hb) _
