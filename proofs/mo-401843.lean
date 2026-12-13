import OMAStatements.S_mo_401843

/-!
# Proof of mo-401843 (Extension groups in quotient categories)

Let `P` be a Serre class in an abelian category `C`, and `Q : C ⥤ D` an additive
localization functor inverting `P.isoModSerre`.
- `(→)` Any morphism `r : Q.obj S.X₃ ⟶ Q.obj S.X₂` is represented by a right fraction
  `inv (Q.map s) ≫ Q.map f` with `P.isoModSerre s`. Then `r ≫ Q.map S.g = 𝟙 _` implies
  that the right fractions `(s, f ≫ S.g)` and `(s, s)` become equal under `Q`, hence are
  related by `MorphismProperty.RightFractionRel`: there exists `t₁` with `P.isoModSerre (t₁ ≫ s)`
  and `t₁ ≫ (f ≫ S.g - s) = 0`. Two-out-of-three gives `P.isoModSerre t₁`, so `P (cokernel t₁)`.
  Factoring `f ≫ S.g - s` through `cokernel t₁` places `Abelian.image (f ≫ S.g - s)` as a
  subobject of a quotient of `cokernel t₁`, yielding `P (Abelian.image (f ≫ S.g - s))`.
- `(←)` Conversely, any `Z` with `P Z` has `P.isoModSerre (0 : Z ⟶ 0)`, so `Q.obj Z` is zero
  in `D`. Thus `P (Abelian.image (f ≫ S.g - s))` forces `Q.map (f ≫ S.g - s) = 0`, so
  `r := inv (Q.map s) ≫ Q.map f` satisfies `r ≫ Q.map S.g = 𝟙 _`.
-/

namespace OMA.P_mo_401843

open CategoryTheory CategoryTheory.Limits ZeroObject

private theorem isZero_map_of_prop
    {C : Type*} [Category C] [Abelian C]
    {D : Type*} [Category D] [Preadditive D]
    (P : ObjectProperty C) [P.IsSerreClass] (Q : C ⥤ D)
    [Q.IsLocalization P.isoModSerre] [Q.Additive]
    {Z : C} (hZ : P Z) : IsZero (Q.obj Z) := by
  let isoKer : kernel (0 : Z ⟶ 0) ≅ Z :=
    { hom := kernel.ι 0
      inv := kernel.lift 0 (𝟙 Z) (by simp)
      hom_inv_id := by
        rw [← cancel_mono (kernel.ι (0 : Z ⟶ 0))]
        simp
      inv_hom_id := by simp }
  have hzero_cok : IsZero (cokernel (0 : Z ⟶ 0)) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (cokernel.π (0 : Z ⟶ 0))]
    have hπ : cokernel.π (0 : Z ⟶ 0) = 0 := (isZero_zero C).eq_of_src _ _
    simp [hπ]
  let isoCok : cokernel (0 : Z ⟶ 0) ≅ 0 := hzero_cok.isoZero
  have hker : P (kernel (0 : Z ⟶ 0)) := P.prop_of_iso isoKer.symm hZ
  have hcok : P (cokernel (0 : Z ⟶ 0)) := P.prop_of_iso isoCok.symm P.prop_zero
  have hW : P.isoModSerre (0 : Z ⟶ 0) := ⟨hker, hcok⟩
  have : IsIso (Q.map (0 : Z ⟶ 0)) := Localization.inverts Q P.isoModSerre (0 : Z ⟶ 0) hW
  rw [IsZero.iff_id_eq_zero]
  calc
    𝟙 (Q.obj Z) = Q.map (0 : Z ⟶ 0) ≫ inv (Q.map (0 : Z ⟶ 0)) := (IsIso.hom_inv_id _).symm
    _ = (0 : Q.obj Z ⟶ Q.obj 0) ≫ inv (Q.map (0 : Z ⟶ 0)) :=
        congrArg (· ≫ inv (Q.map (0 : Z ⟶ 0))) (Q.map_zero Z (0 : C))
    _ = 0 := zero_comp

private theorem prop_image_of_comp_zero_of_epi_prop
    {C : Type*} [Category C] [Abelian C]
    (P : ObjectProperty C) [P.IsSerreClass]
    {A B E : C} (t : A ⟶ B) (h : B ⟶ E)
    (ht : P (cokernel t)) (hth : t ≫ h = 0) :
    P (Abelian.image h) := by
  let k : cokernel t ⟶ E := cokernel.desc t h hth
  have hk_fac : cokernel.π t ≫ k = h := cokernel.π_desc t h hth
  have hk_comp : h ≫ cokernel.π k = 0 := by
    rw [← hk_fac, Category.assoc, cokernel.condition, comp_zero]
  have him_comp : Abelian.image.ι h ≫ cokernel.π k = 0 := by
    rw [← cancel_epi (Abelian.factorThruImage h), ← Category.assoc, Abelian.image.fac,
      hk_comp, comp_zero]
  let m : Abelian.image h ⟶ Abelian.image k :=
    kernel.lift (cokernel.π k) (Abelian.image.ι h) him_comp
  have hm_fac : m ≫ Abelian.image.ι k = Abelian.image.ι h :=
    kernel.lift_ι (cokernel.π k) (Abelian.image.ι h) him_comp
  have hm_mono : Mono m := mono_of_mono_fac hm_fac
  have hP_im_k : P (Abelian.image k) := P.prop_of_epi (Abelian.factorThruImage k) ht
  exact P.prop_of_mono m hP_im_k

theorem main_proof : type_of% @OMA.S_mo_401843.main := by
  intro C _ _ D _ _ P _ Q _ _ S _
  have hinv := Localization.inverts Q P.isoModSerre
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨φ, rfl⟩ := Localization.exists_rightFraction Q P.isoModSerre r
    let ψ₁ : P.isoModSerre.RightFraction S.X₃ S.X₃ := ⟨φ.s, φ.hs, φ.f ≫ S.g⟩
    let ψ₂ : P.isoModSerre.RightFraction S.X₃ S.X₃ := ⟨φ.s, φ.hs, φ.s⟩
    have hψ_eq : ψ₁.map Q hinv = ψ₂.map Q hinv := by
      have : IsIso (Q.map φ.s) := hinv φ.s φ.hs
      have h1 : ψ₁.map Q hinv = φ.map Q hinv ≫ Q.map S.g := by
        change inv (Q.map φ.s) ≫ Q.map (φ.f ≫ S.g) = (inv (Q.map φ.s) ≫ Q.map φ.f) ≫ Q.map S.g
        rw [Q.map_comp, Category.assoc]
      have h2 : ψ₂.map Q hinv = 𝟙 (Q.obj S.X₃) := by
        change inv (Q.map φ.s) ≫ Q.map φ.s = 𝟙 (Q.obj S.X₃)
        exact IsIso.inv_hom_id _
      rw [h1, hr, h2]
    obtain ⟨Z, t₁, t₂, ht_s, ht_f, hts⟩ :=
      (MorphismProperty.RightFraction.map_eq_iff Q P.isoModSerre ψ₁ ψ₂).mp hψ_eq
    have ht1_zero : t₁ ≫ (φ.f ≫ S.g - φ.s) = 0 := by
      rw [Preadditive.comp_sub]
      dsimp [ψ₁, ψ₂] at ht_s ht_f
      rw [ht_f, ht_s, sub_self]
    have ht1W : P.isoModSerre t₁ :=
      MorphismProperty.of_postcomp P.isoModSerre t₁ φ.s φ.hs hts
    exact ⟨φ.X', φ.s, φ.f, φ.hs,
      prop_image_of_comp_zero_of_epi_prop P t₁ (φ.f ≫ S.g - φ.s) ht1W.2 ht1_zero⟩
  · rintro ⟨X', s, f, hs, him⟩
    have : IsIso (Q.map s) := hinv s hs
    have hZ : IsZero (Q.obj (Abelian.image (f ≫ S.g - s))) := isZero_map_of_prop P Q him
    have hsub_zero : Q.map (f ≫ S.g - s) = 0 := by
      rw [← Abelian.image.fac (f ≫ S.g - s), Q.map_comp]
      have h0 : Q.map (Abelian.image.ι (f ≫ S.g - s)) = 0 := hZ.eq_of_src _ _
      rw [h0, comp_zero]
    rw [Q.map_sub, Q.map_comp, sub_eq_zero] at hsub_zero
    refine ⟨inv (Q.map s) ≫ Q.map f, ?_⟩
    rw [Category.assoc, hsub_zero, IsIso.inv_hom_id]

end OMA.P_mo_401843

theorem OMA.solution : type_of% @OMA.S_mo_401843.main :=
  OMA.P_mo_401843.main_proof
