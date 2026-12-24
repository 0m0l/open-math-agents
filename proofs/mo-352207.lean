import OMAStatements.S_mo_352207
import Mathlib

namespace OMA_H_O
open CategoryTheory HomologicalComplex MonoidalCategory
universe u

lemma exact_of_zero {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : K ⟶ L) (hf : f = 0) (h : QuasiIso f) (n : ℤ) : L.ExactAt n := by
  subst hf
  rw [exactAt_iff_isZero_homology]
  have : IsIso (homologyMap (0 : K ⟶ L) n) := inferInstance
  exact Limits.IsZero.of_epi_eq_zero (homologyMap (0 : K ⟶ L) n) (homologyMap_zero _ _ _)

lemma zero_of_exact {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : K ⟶ L) (hK : ∀ n, K.ExactAt n) (hL : ∀ n, L.ExactAt n) : QuasiIso f :=
  ⟨fun n => (quasiIsoAt_iff_exactAt f n (hK n)).2 (hL n)⟩

noncomputable def per {R : Type u} [CommRing R] (P : Type u) [AddCommGroup P] [Module R P]
    (d : P →ₗ[R] P) (hd : ∀ x, d (d x) = 0) : CochainComplex (ModuleCat.{u} R) ℤ where
  X _ := ModuleCat.of R P
  d i j := if i + 1 = j then ModuleCat.ofHom d else 0
  shape i j hij := by
    change i + 1 ≠ j at hij
    simp [hij]
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    simp only [hij, hjk, ↓reduceIte]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact hd x

lemma exactAt_fun {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    K.ExactAt n ↔ ∀ x : K.X n, (K.d n (n+1)).hom x = 0 → ∃ y : K.X (n-1), (K.d (n-1) n).hom y = x := by
  rw [K.exactAt_iff' (n-1) n (n+1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  rfl

lemma flat_pres {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    Module.Flat R M ↔ (MonoidalCategory.tensorLeft M).PreservesHomology := by
  rw [Module.Flat.iff_lTensor_preserves_shortComplex_exact]
  exact (Functor.exact_tfae (MonoidalCategory.tensorLeft M)).out 1 2

lemma flat_of_q {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    (H : ∀ {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L), QuasiIso f →
      QuasiIso (((MonoidalCategory.tensorLeft M).mapHomologicalComplex
              (ComplexShape.up ℤ)).map f)) : Module.Flat R M := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro A B _ _ _ _ f hf
  let C := B ⧸ LinearMap.range f
  let g : B →ₗ[R] C := (LinearMap.range f).mkQ
  let d : (A × B × C) →ₗ[R] (A × B × C) :=
    LinearMap.prod 0 (LinearMap.prod (f ∘ₗ LinearMap.fst R A (B × C))
      (g ∘ₗ LinearMap.fst R B C ∘ₗ LinearMap.snd R A (B × C)))
  have hgf : ∀ a, g (f a) = 0 := fun a => (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩
  have hd : ∀ x, d (d x) = 0 := by
    rintro ⟨a, b, c⟩
    change ((0 : A), f 0, g (f a)) = 0
    rw [map_zero, hgf]; rfl
  let K := per _ d hd
  have hK : ∀ n, K.ExactAt n := by
    intro n
    rw [exactAt_fun]
    rintro ⟨a, b, c⟩ hx
    have e1 : K.d n (n+1) = ModuleCat.ofHom d := by simp [K, per]
    have e2 : K.d (n-1) n = ModuleCat.ofHom d := by simp [K, per]
    rw [e1] at hx
    rw [e2]
    have hx' : d (a, b, c) = 0 := hx
    have h1 : f a = 0 := congrArg (fun t => t.2.1) hx'
    have h2 : g b = 0 := congrArg (fun t => t.2.2) hx'
    obtain ⟨a', rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 h2
    obtain ⟨b', rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have ha : a = 0 := hf (by rw [h1, map_zero])
    subst ha
    refine ⟨(a', b', 0), ?_⟩
    have : d (a', b', 0) = (0, f a', Submodule.Quotient.mk b') := rfl
    exact this
  have hT := exact_of_zero _ (Functor.map_zero _ K K) (H (0 : K ⟶ K) (zero_of_exact _ hK hK)) 0
  rw [exactAt_fun] at hT
  have key : ∀ x : TensorProduct R M (A × B × C), LinearMap.lTensor M d x = 0 →
      ∃ y, LinearMap.lTensor M d y = x := by
    intro x hx
    have e1 : K.d 0 (0+1) = ModuleCat.ofHom d := by simp [K, per]
    have e2 : K.d (0-1) 0 = ModuleCat.ofHom d := by simp [K, per]
    obtain ⟨y, hy⟩ := hT x (by
      change ((MonoidalCategory.tensorLeft M).map (K.d 0 (0+1))).hom x = 0
      rw [e1]; exact hx)
    refine ⟨y, ?_⟩
    change ((MonoidalCategory.tensorLeft M).map (K.d (0-1) 0)).hom y = x at hy
    rw [e2] at hy; exact hy
  rw [injective_iff_map_eq_zero]
  intro x hx
  let i := LinearMap.inl R A (B × C)
  let p := LinearMap.fst R A (B × C)
  have hdi : d ∘ₗ i = (LinearMap.inr R A (B × C) ∘ₗ LinearMap.inl R B C) ∘ₗ f := by
    apply LinearMap.ext; intro a
    change ((0:A), f a, g 0) = (0, f a, 0)
    rw [map_zero]
  obtain ⟨y, hy⟩ := key (LinearMap.lTensor M i x) (by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hdi, LinearMap.lTensor_comp,
      LinearMap.comp_apply, hx, map_zero])
  have h3 := congrArg (LinearMap.lTensor M p) hy
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp] at h3
  have e3 : p ∘ₗ d = 0 := rfl
  have e4 : p ∘ₗ i = LinearMap.id := rfl
  rw [e3, e4] at h3
  simpa using h3.symm

lemma q_of_flat {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (h : Module.Flat R M)
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) (hf : QuasiIso f) :
      QuasiIso (((MonoidalCategory.tensorLeft M).mapHomologicalComplex
              (ComplexShape.up ℤ)).map f) := by
  have := (flat_pres M).1 h
  infer_instance

end OMA_H_O

open CategoryTheory HomologicalComplex MonoidalCategory OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_352207.main := by
  refine ⟨fun M => ⟨flat_pres M, fun h _ _ f hf => q_of_flat M h f hf, fun H => flat_of_q M H⟩,
    fun M => ⟨inferInstance, fun f hf => q_of_flat M inferInstance f hf, fun C hC n => ?_⟩,
    fun n => ?_, ?_, ?_⟩
  · exact Module.Flat.rTensor_shortComplex_exact M (C.sc n) (hC n)
  · change Module.Flat (ZMod 4) (ZMod 4)
    infer_instance
  · apply zero_of_exact
    · intro n
      rw [exactAt_fun]
      intro x _
      exact ⟨0, Subsingleton.elim (α := PUnit) _ _⟩
    · intro n
      rw [exactAt_fun]
      intro x hx
      have e1 : OMA.S_mo_352207.twoComplex.d n (n+1) =
          ModuleCat.ofHom (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)) := by
        simp [OMA.S_mo_352207.twoComplex]
      have e2 : OMA.S_mo_352207.twoComplex.d (n-1) n =
          ModuleCat.ofHom (LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)) := by
        simp [OMA.S_mo_352207.twoComplex]
      rw [e1] at hx
      rw [e2]
      have hx' : (2 : ZMod 4) * (show ZMod 4 from x) = 0 := hx
      have k : ∀ x : ZMod 4, 2 * x = 0 → ∃ y : ZMod 4, 2 * y = x := by decide
      obtain ⟨y, hy⟩ := k x hx'
      exact ⟨y, hy⟩
  · intro H
    have hT := exact_of_zero _ (Functor.map_zero _ _ _) H 0
    rw [exactAt_fun] at hT
    let N := OMA.S_mo_352207.mod2Module
    let d : ZMod 4 →ₗ[ZMod 4] ZMod 4 := LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)
    have h2 : ∀ n : N, (2 : ZMod 4) • n = 0 := by
      intro n
      change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2) * (show ZMod 2 from n) = 0
      have : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 := by decide
      rw [this, zero_mul]
    have hz : LinearMap.rTensor N d = 0 := by
      apply TensorProduct.ext'
      intro a n
      change ((2 : ZMod 4) * a) ⊗ₜ[ZMod 4] n = 0
      rw [← smul_eq_mul, TensorProduct.smul_tmul, h2, TensorProduct.tmul_zero]
    have e1 : OMA.S_mo_352207.twoComplex.d 0 (0+1) = ModuleCat.ofHom d := by
      simp [OMA.S_mo_352207.twoComplex, d]
    have e2 : OMA.S_mo_352207.twoComplex.d (0-1) 0 = ModuleCat.ofHom d := by
      simp [OMA.S_mo_352207.twoComplex, d]
    let one : N := (1 : ZMod 2)
    obtain ⟨y, hy⟩ := hT ((1 : ZMod 4) ⊗ₜ[ZMod 4] one) (by
      change ((MonoidalCategory.tensorRight N).map (OMA.S_mo_352207.twoComplex.d 0 (0+1))).hom _ = 0
      rw [e1]; exact LinearMap.congr_fun hz _)
    change ((MonoidalCategory.tensorRight N).map (OMA.S_mo_352207.twoComplex.d (0-1) 0)).hom y = _ at hy
    rw [e2] at hy
    have h0 : (0 : TensorProduct (ZMod 4) (ZMod 4) N) = (1 : ZMod 4) ⊗ₜ[ZMod 4] one :=
      (LinearMap.congr_fun hz y).symm.trans hy
    have h5 := congrArg (TensorProduct.lid (ZMod 4) N) h0
    rw [map_zero, TensorProduct.lid_tmul, one_smul] at h5
    exact (by decide : (0 : ZMod 2) ≠ 1) h5
