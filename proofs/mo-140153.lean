import OMAStatements.S_mo_140153

open CategoryTheory Limits DerivedCategory OMA.S_mo_140153
universe w v u

namespace Reconstruction
variable {C : Type u} [Category.{v} C] [Abelian C] {H : ℤ → C}

lemma changeRight {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) (k : D ⟶ E)
    [Mono k] (l : B ⟶ E) (e : g ≫ k = l) (w : f ≫ g = 0) (v : f ≫ l = 0) :
    (ShortComplex.mk f g w).Exact ↔ (ShortComplex.mk f l v).Exact := by
  let φ : ShortComplex.mk f g w ⟶ ShortComplex.mk f l v :=
    (ShortComplex.homMk (𝟙 A) (𝟙 B) k (by simp) (by simpa using e.symm))
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 A))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  have : Mono φ.τ₃ := inferInstanceAs (Mono k)
  exact ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ

lemma build (K : CochainComplex C ℤ) (h : ∀ i, Nonempty (K.homology i ≅ H i)) :
    ∃ D : Recipe H, D.splice = K := by
  let e := fun i => (h i).some
  let p := fun i => K.homologyπ i ≫ (e i).hom
  have w (i : ℤ) : K.toCycles i (i+1) ≫ p (i+1) = 0 := by
    simp [p, ← Category.assoc]
  let r := fun i => kernel.lift (p (i+1)) (K.toCycles i (i+1)) (w i)
  have er (i : ℤ) : Epi (r i) := by
    have hex := (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ i (i+1))).exact_of_g_is_cokernel
      (K.homologyIsCokernel i (i+1) (by simp))
    exact ((changeRight _ _ (e (i+1)).hom _ rfl _ (w i)).mp hex).epi_kernelLift
  have fac (i : ℤ) : r i ≫ kernel.ι (p (i+1)) ≫ K.iCycles (i+1) = K.d i (i+1) := by
    rw [← Category.assoc, show r i ≫ _ = _ from kernel.lift_ι _ _ _, K.toCycles_i]
  have z (i : ℤ) : K.iCycles i ≫ r i = 0 := by
    rw [← cancel_mono (kernel.ι (p (i+1)) ≫ K.iCycles (i+1)), Category.assoc,
      fac, K.iCycles_d, zero_comp]
  have sh (i : ℤ) : (ShortComplex.mk _ _ (z i)).ShortExact := by
    have hex := (ShortComplex.mk _ _ (K.iCycles_d i (i+1))).exact_of_f_is_kernel
      (K.cyclesIsKernel i (i+1) (by simp))
    exact { exact := (changeRight _ _ _ _ (fac i) (z i) _).mpr hex
            mono_f := inferInstanceAs (Mono (K.iCycles i))
            epi_g := er i }
  let D : Recipe H := ⟨fun i => K.cycles i, p, fun i => by dsimp [p]; infer_instance, K.X,
    fun i => K.iCycles i, r, z, sh⟩
  refine ⟨D, HomologicalComplex.ext rfl ?_⟩
  intro i j hij
  change i + 1 = j at hij
  subst j
  change CochainComplex.of.d D.T D.delta i (i+1) ≫ 𝟙 _ = 𝟙 _ ≫ _
  rw [Category.comp_id, Category.id_comp, CochainComplex.of_d]
  exact fac i

lemma compute (S : ShortComplex C) {Z Y : C} (i : Z ⟶ S.X₂) (mi : Mono i)
    (p : Z ⟶ Y) [Epi p] (r : S.X₁ ⟶ kernel p) (er : Epi r)
    (hf : S.f = r ≫ kernel.ι p ≫ i) (w : i ≫ S.g = 0)
    (hi : IsLimit (KernelFork.ofι i w)) : Nonempty (S.homology ≅ Y) := by
  have he : hi.lift (KernelFork.ofι S.f S.zero) = r ≫ kernel.ι p := by
    rw [← cancel_mono i, Category.assoc, ← hf]
    exact Fork.IsLimit.lift_ι hi
  have wp : hi.lift (KernelFork.ofι S.f S.zero) ≫ p = 0 := by
    rw [he, Category.assoc, kernel.condition, comp_zero]
  let L : S.LeftHomologyData :=
    ⟨Z, Y, i, p, w, hi, wp,
      isCokernelEpiComp (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel p)) r he⟩
  exact ⟨L.homologyIso⟩

lemma recover (D : Recipe H) (j : ℤ) : Nonempty (D.splice.homology j ≅ H j) := by
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, j = i + 1 := ⟨j-1, by omega⟩
  have m (a : ℤ) : Mono (D.inc a) := (D.short a).mono_f
  have m₁ := m (i+1)
  have m₂ := m (i+1+1)
  have ep : Epi (D.pr i) := (D.short i).epi_g
  have pe := D.epi (i+1)
  let S := D.splice.sc' i (i+1) (i+1+1)
  have hg : S.g = D.pr (i+1) ≫ kernel.ι (D.p (i+1+1)) ≫ D.inc (i+1+1) :=
    CochainComplex.of_d D.T D.delta (i+1)
  have wi : D.inc (i+1) ≫ S.g = 0 := by
    rw [hg]
    exact ((reassoc_of% (D.zero (i+1))) (kernel.ι (D.p (i+1+1)) ≫ D.inc (i+1+1))).trans zero_comp
  have hi : IsLimit (KernelFork.ofι (D.inc (i+1)) wi) :=
    isKernelCompMono (D.short (i+1)).fIsKernel (kernel.ι (D.p (i+1+1)) ≫ D.inc (i+1+1)) hg
  obtain ⟨e⟩ := compute S (D.inc (i+1)) m₁ (D.p (i+1)) (D.pr i) ep
    (CochainComplex.of_d D.T D.delta i) wi hi
  exact ⟨D.splice.homologyIsoSc' i (i+1) (i+1+1) (by simp) (by simp) ≪≫ e⟩

variable [HasDerivedCategory.{w} C]

lemma transfer (K : CochainComplex C ℤ) (X : DerivedCategory C) (e : Q.obj K ≅ X) :
    (∀ i, Nonempty ((homologyFunctor C i).obj X ≅ H i)) ↔
      ∀ i, Nonempty (K.homology i ≅ H i) := by
  have t (i : ℤ) : K.homology i ≅ (homologyFunctor C i).obj X :=
    ((homologyFunctorFactors C i).app K).symm ≪≫ (homologyFunctor C i).mapIso e
  exact ⟨fun h i => ⟨t i ≪≫ (h i).some⟩, fun h i => ⟨(t i).symm ≪≫ (h i).some⟩⟩

end Reconstruction

open Reconstruction

theorem OMA.solution : type_of% @OMA.S_mo_140153.main := by
  intro C _ _ _ H
  refine ⟨fun K => ⟨build K, ?_⟩, fun X => ⟨?_, ?_⟩, fun D E => ⟨?_, ?_⟩⟩
  · rintro ⟨D, rfl⟩
    exact recover D
  · intro h
    let K := Q.objPreimage X
    have e : Q.obj K ≅ X := Q.objObjPreimageIso X
    obtain ⟨D, hd⟩ := build K ((transfer K X e).mp h)
    exact ⟨D, ⟨(Q.mapIso (eqToIso hd)) ≪≫ e⟩⟩
  · rintro ⟨D, ⟨e⟩⟩
    exact (transfer _ _ e).mpr (recover D)
  · rintro ⟨e⟩
    obtain ⟨K, a, ha, b, hb⟩ := right_fac e.hom
    have eb : Q.map b = Q.map a ≫ e.hom := by
      rw [hb, IsIso.hom_inv_id_assoc]
    have ib : IsIso (Q.map b) := by rw [eb]; infer_instance
    have h := (transfer D.splice _ (Iso.refl (Q.obj D.splice)) (H := H)).mpr (recover D)
    obtain ⟨F, rfl⟩ := build K ((transfer K _ (asIso (Q.map a))).mp h)
    exact ⟨F, a, b, (isIso_Q_map_iff_quasiIso C a).mp ha, (isIso_Q_map_iff_quasiIso C b).mp ib⟩
  · rintro ⟨F, a, b, ha, hb⟩
    exact ⟨(asIso (Q.map a)).symm ≪≫ asIso (Q.map b)⟩
