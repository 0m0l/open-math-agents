import OMAStatements.S_mo_203919
import Mathlib

open CategoryTheory Limits Pretriangulated Triangulated
open scoped ZeroObject

universe w u

namespace OMA_mo_203919_proof

variable {R : Type u} [CommRing R]

lemma isZero_iff_subsingleton {M : ModuleCat.{u} R} : IsZero M ↔ Subsingleton M :=
  ModuleCat.isZero_iff_subsingleton

lemma isZero_homology_of_isZero_X (K : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ)
    (h : IsZero (K.X i)) : IsZero (K.homology i) := by
  have hcyc : IsZero (K.cycles i) := by
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (K.iCycles i)).mp
    have hi0 : K.iCycles i = 0 := h.eq_of_tgt (K.iCycles i) 0
    rw [Category.id_comp, zero_comp, hi0]
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi (K.homologyπ i)).mp
  have hp0 : K.homologyπ i = 0 := hcyc.eq_of_src (K.homologyπ i) 0
  rw [Category.comp_id, comp_zero, hp0]

lemma exact_isZero_X₂_of_eq_zero {S : ShortComplex (ModuleCat.{u} R)} (hS : S.Exact)
    (hf0 : S.f = 0) (hg0 : S.g = 0) : IsZero S.X₂ := by
  rw [ModuleCat.isZero_iff_subsingleton]
  rw [ShortComplex.moduleCat_exact_iff] at hS
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, ha⟩ := hS x (by simp [hg0])
  obtain ⟨b, hb⟩ := hS y (by simp [hg0])
  rw [← ha, ← hb, hf0]
  simp

lemma exact_isZero_X₂ {S : ShortComplex (ModuleCat.{u} R)} (hS : S.Exact)
    (h₁ : IsZero S.X₁) (h₃ : IsZero S.X₃) : IsZero S.X₂ :=
  exact_isZero_X₂_of_eq_zero hS (h₁.eq_of_src S.f 0) (h₃.eq_of_tgt S.g 0)

lemma isZero_of_retract {C : Type*} [Category* C] [HasZeroMorphisms C]
    {X Y : C} (r : Retract X Y) (hY : IsZero Y) : IsZero X := by
  rw [IsZero.iff_id_eq_zero, ← r.retract, hY.eq_of_tgt r.i 0, zero_comp]

lemma iso_of_comm_distTriang {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {T T' : Triangle C} (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C)
    (e₁ : T.obj₁ ≅ T'.obj₁) (e₂ : T.obj₂ ≅ T'.obj₂)
    (comm : T.mor₁ ≫ e₂.hom = e₁.hom ≫ T'.mor₁) :
    Nonempty (T.obj₃ ≅ T'.obj₃) := by
  obtain ⟨c, h₂, h₃⟩ := complete_distinguished_triangle_morphism T T' hT hT' e₁.hom e₂.hom comm
  let φ : T ⟶ T' := { hom₁ := e₁.hom, hom₂ := e₂.hom, hom₃ := c, comm₁ := comm, comm₂ := h₂, comm₃ := h₃ }
  have : IsIso φ.hom₃ := isIso₃_of_isIso₁₂ φ hT hT' inferInstance inferInstance
  exact ⟨asIso c⟩

noncomputable def zeroComplex : CochainComplex (ModuleCat.{u} R) ℤ where
  X _ := 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

lemma isZero_zeroComplex : IsZero (zeroComplex (R := R)) := by
  rw [IsZero.iff_id_eq_zero]
  exact HomologicalComplex.hom_ext _ _ fun i => (isZero_zero (ModuleCat.{u} R)).eq_of_src _ _

lemma isStrictlyLE_of_bound (K : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ)
    (hb : ∀ i : ℤ, b < i → IsZero (K.X i)) : K.IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  exact hb

lemma isStrictlyGE_of_bound (K : CochainComplex (ModuleCat.{u} R) ℤ) (a : ℤ)
    (ha : ∀ i : ℤ, i < a → IsZero (K.X i)) : K.IsStrictlyGE a := by
  rw [CochainComplex.isStrictlyGE_iff]
  exact ha

lemma isKProjective_of_strictlyPerfect {K : CochainComplex (ModuleCat.{u} R) ℤ}
    (hK : OMA.S_mo_203919.IsStrictlyPerfect R K) : K.IsKProjective := by
  obtain ⟨⟨_, b, hab⟩, hfree⟩ := hK
  have : K.IsStrictlyLE b := isStrictlyLE_of_bound K b (fun i hi => hab i (Or.inr hi))
  have : ∀ n : ℤ, Projective (K.X n) := fun n => by
    have : Module.Free R (K.X n) := (hfree n).1
    infer_instance
  exact CochainComplex.isKProjective_of_projective K b

lemma isStrictlyPerfect_zeroComplex :
    OMA.S_mo_203919.IsStrictlyPerfect R (zeroComplex (R := R)) := by
  refine ⟨⟨0, -1, fun _ _ => isZero_zero _⟩, fun i => ?_⟩
  haveI : Subsingleton ((zeroComplex (R := R)).X i) := isZero_iff_subsingleton.mp (isZero_zero _)
  exact ⟨inferInstance, inferInstance⟩

lemma isStrictlyPerfect_shift {K : CochainComplex (ModuleCat.{u} R) ℤ}
    (hK : OMA.S_mo_203919.IsStrictlyPerfect R K) (n : ℤ) :
    OMA.S_mo_203919.IsStrictlyPerfect R (K⟦n⟧) := by
  obtain ⟨⟨a, b, hab⟩, hfree⟩ := hK
  refine ⟨⟨a - n, b - n, fun i hi => ?_⟩, fun i => ?_⟩
  · exact hab (i + n) (by rcases hi with h | h <;> [left; right] <;> omega)
  · exact hfree (i + n)

lemma isStrictlyPerfect_single_free_finite (a : ℤ) (F : ModuleCat.{u} R)
    [Module.Free R F] [Module.Finite R F] :
    OMA.S_mo_203919.IsStrictlyPerfect R
      ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) a).obj F) := by
  refine ⟨⟨a, a, fun i hi => ?_⟩, fun i => ?_⟩
  · exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ (by omega)
  · by_cases h : i = a
    · subst h
      let e : ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) i).obj F).X i ≃ₗ[R] F :=
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i F).toLinearEquiv
      exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
    · have hZ : IsZero (((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) a).obj F).X i) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ h
      haveI : Subsingleton (((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) a).obj F).X i) :=
        isZero_iff_subsingleton.mp hZ
      exact ⟨inferInstance, inferInstance⟩

lemma isStrictlyPerfect_mappingCone {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (hK : OMA.S_mo_203919.IsStrictlyPerfect R K)
    (hL : OMA.S_mo_203919.IsStrictlyPerfect R L)
    (f : K ⟶ L) :
    OMA.S_mo_203919.IsStrictlyPerfect R (CochainComplex.mappingCone f) := by
  obtain ⟨⟨a₁, b₁, hab₁⟩, hfree₁⟩ := hK
  obtain ⟨⟨a₂, b₂, hab₂⟩, hfree₂⟩ := hL
  refine ⟨⟨min (a₁ - 1) a₂, max (b₁ - 1) b₂, fun i hi => ?_⟩, fun i => ?_⟩
  · rw [CochainComplex.mappingCone.isZero_X_iff f i]
    refine ⟨hab₁ (i + 1) ?_, hab₂ i ?_⟩
    · rcases hi with h | h <;> [left; right] <;> omega
    · rcases hi with h | h <;> [left; right] <;> omega
  · let e : (CochainComplex.mappingCone f).X i ≅ K.X (i + 1) ⊞ L.X i :=
      HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) rfl
    let eLin : (CochainComplex.mappingCone f).X i ≃ₗ[R] (K.X (i + 1) × L.X i) :=
      (e ≪≫ ModuleCat.biprodIsoProd (K.X (i + 1)) (L.X i)).toLinearEquiv
    have : Module.Free R (K.X (i + 1)) := (hfree₁ (i + 1)).1
    have : Module.Finite R (K.X (i + 1)) := (hfree₁ (i + 1)).2
    have : Module.Free R (L.X i) := (hfree₂ i).1
    have : Module.Finite R (L.X i) := (hfree₂ i).2
    exact ⟨Module.Free.of_equiv eLin.symm, Module.Finite.equiv eLin.symm⟩

lemma isPerfect_of_distTriang_cone [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {T : Triangle (DerivedCategory.{w} (ModuleCat.{u} R))} (hT : T ∈ distTriang _)
    (h₁ : OMA.S_mo_203919.isPerfect.{w, u} R T.obj₁)
    (h₂ : OMA.S_mo_203919.isPerfect.{w, u} R T.obj₂) :
    OMA.S_mo_203919.isPerfect.{w, u} R T.obj₃ := by
  obtain ⟨K, hK, ⟨e₁⟩⟩ := h₁
  obtain ⟨L, hL, ⟨e₂⟩⟩ := h₂
  have : K.IsKProjective := isKProjective_of_strictlyPerfect hK
  let φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L := e₁.inv ≫ T.mor₁ ≫ e₂.hom
  have hbij := CochainComplex.IsKProjective.Qh_map_bijective (K := K)
    (L := (HomotopyCategory.quotient _ _).obj L)
  obtain ⟨fh, hfh⟩ := hbij.2 φ
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective fh
  have hQ : DerivedCategory.Q.map f = φ := by
    rw [← hfh]
    rfl
  let T' : Triangle (DerivedCategory.{w} (ModuleCat.{u} R)) :=
    DerivedCategory.Qh.mapTriangle.obj (CochainComplex.mappingCone.triangleh f)
  have hT' : T' ∈ distTriang _ :=
    DerivedCategory.Qh.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished f)
  have hcomm : T.mor₁ ≫ e₂.hom = e₁.hom ≫ T'.mor₁ := by
    change T.mor₁ ≫ e₂.hom = e₁.hom ≫ DerivedCategory.Q.map f
    rw [hQ]
    dsimp only [φ]
    simp
  obtain ⟨e₃⟩ := iso_of_comm_distTriang hT hT' e₁ e₂ hcomm
  exact ⟨CochainComplex.mappingCone f, isStrictlyPerfect_mappingCone hK hL f, ⟨e₃⟩⟩

lemma isTriangulated_isPerfect [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    (OMA.S_mo_203919.isPerfect.{w, u} R).IsTriangulated := by
  have : (OMA.S_mo_203919.isPerfect.{w, u} R).IsClosedUnderIsomorphisms :=
    ⟨fun e ⟨K, hK, ⟨eK⟩⟩ => ⟨K, hK, ⟨e.symm ≪≫ eK⟩⟩⟩
  have : (OMA.S_mo_203919.isPerfect.{w, u} R).ContainsZero := by
    refine ⟨DerivedCategory.Q.obj (zeroComplex (R := R)), ?_,
      ⟨zeroComplex (R := R), isStrictlyPerfect_zeroComplex, ⟨Iso.refl _⟩⟩⟩
    rw [IsZero.iff_id_eq_zero, ← DerivedCategory.Q.map_id,
      (isZero_zeroComplex (R := R)).eq_of_src (𝟙 _) 0, DerivedCategory.Q.map_zero]
  have : (OMA.S_mo_203919.isPerfect.{w, u} R).IsStableUnderShift ℤ :=
    ⟨fun n => ⟨fun X ⟨K, hK, ⟨eK⟩⟩ =>
      ⟨K⟦n⟧, isStrictlyPerfect_shift hK n,
        ⟨(shiftFunctor _ n).mapIso eK ≪≫ ((DerivedCategory.Q.commShiftIso n).app K).symm⟩⟩⟩⟩
  have : (OMA.S_mo_203919.isPerfect.{w, u} R).IsTriangulatedClosed₃ :=
    ObjectProperty.IsTriangulatedClosed₃.mk' (fun _ hT h₁ h₂ =>
      isPerfect_of_distTriang_cone hT h₁ h₂)
  have : (OMA.S_mo_203919.isPerfect.{w, u} R).IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃
  exact ⟨⟩

section Retracts

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

lemma subsingleton_hom_single_shift_of_strictlyGE
    {K : CochainComplex (ModuleCat.{u} R) ℤ} {a : ℤ} (hK : ∀ i : ℤ, i < a → IsZero (K.X i))
    [K.IsKProjective] (N : ModuleCat.{u} R) (k : ℤ) (hk : -a < k) :
    Subsingleton (DerivedCategory.Q.obj K ⟶
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)⟦k⟧) := by
  let S₀ : CochainComplex (ModuleCat.{u} R) ℤ :=
    (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj N
  let S : CochainComplex (ModuleCat.{u} R) ℤ := S₀⟦k⟧
  let eS : ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)⟦k⟧ ≅
      DerivedCategory.Q.obj S :=
    (shiftFunctor _ k).mapIso ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) 0).app N) ≪≫
      ((DerivedCategory.Q.commShiftIso k).app S₀).symm
  have hzero : ∀ i : ℤ, IsZero (S.X i) ∨ IsZero (K.X i) := fun i => by
    by_cases hi : i < a
    · exact Or.inr (hK i hi)
    · left
      exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ (by dsimp; omega)
  have hKsub : Subsingleton (K ⟶ S) :=
    ⟨fun f g => HomologicalComplex.hom_ext f g fun i => by
      rcases hzero i with hS | hKi
      · exact hS.eq_of_tgt _ _
      · exact hKi.eq_of_src _ _⟩
  refine ⟨fun u v => ?_⟩
  have hbij := CochainComplex.IsKProjective.Qh_map_bijective (K := K)
    (L := (HomotopyCategory.quotient _ _).obj S)
  obtain ⟨uh, huh⟩ := hbij.2 (u ≫ eS.hom)
  obtain ⟨vh, hvh⟩ := hbij.2 (v ≫ eS.hom)
  obtain ⟨uf, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective uh
  obtain ⟨vf, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective vh
  have heq : uf = vf := hKsub.elim uf vf
  have : u ≫ eS.hom = v ≫ eS.hom :=
    huh.symm.trans (by rw [heq]; exact hvh)
  exact (cancel_mono eS.hom).mp this

lemma finite_of_epi {M N : ModuleCat.{u} R} (f : M ⟶ N) [Epi f] [Module.Finite R M] :
    Module.Finite R N := by
  have hsurj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp inferInstance
  exact Module.Finite.of_surjective f.hom hsurj

/-- Construct a chain map `single b F ⟶ C` from a morphism `ψ : F ⟶ C.X b` when `C.X (b + 1)` is zero. -/
noncomputable def fromSingle (C : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ)
    (hZ : IsZero (C.X (b + 1))) (F : ModuleCat.{u} R) (ψ : F ⟶ C.X b) :
    (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) b).obj F ⟶ C where
  f i :=
    if h : i = b then
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) b F).hom |> fun s =>
        eqToHom (by rw [h]) ≫ s ≫ ψ ≫ eqToHom (by rw [h])
    else 0
  comm' i j hij := by
    change i + 1 = j at hij
    by_cases hi : i = b
    · subst hi
      have hj : j = i + 1 := hij.symm
      subst hj
      simp only [dite_true, show ¬(i + 1 = i) by omega, dite_false, comp_zero]
      exact hZ.eq_of_tgt _ _
    · by_cases hj : j = b
      · subst hj
        simp only [hi, dite_false, dite_true, zero_comp]
        have hZs : IsZero (((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) j).obj F).X i) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ hi
        exact hZs.eq_of_src _ _
      · simp [hi, hj]

lemma fromSingle_f_self (C : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ)
    (hZ : IsZero (C.X (b + 1))) (F : ModuleCat.{u} R) (ψ : F ⟶ C.X b) :
    (fromSingle C b hZ F ψ).f b =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) b F).hom ≫ ψ := by
  simp [fromSingle]

variable [IsNoetherianRing R] [IsLocalRing R]

lemma finite_of_mono {M N : ModuleCat.{u} R} (f : M ⟶ N) [Mono f] [Module.Finite R N] :
    Module.Finite R M := by
  have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp inferInstance
  have : IsNoetherian R M := isNoetherian_of_injective f.hom hinj
  exact inferInstance

lemma finite_middle_of_exact {A B C : ModuleCat.{u} R} (f : A ⟶ B) (g : B ⟶ C)
    (w : f ≫ g = 0) (hex : (ShortComplex.mk f g w).Exact)
    [Module.Finite R A] [Module.Finite R C] : Module.Finite R B := by
  have hex' : Function.Exact f.hom g.hom := by
    rw [ShortComplex.moduleCat_exact_iff] at hex
    intro x
    exact ⟨fun hx => hex x hx, by
      rintro ⟨y, rfl⟩
      have := congrArg (fun k : A ⟶ C => k.hom y) w
      simpa using this⟩
  have hker : Module.Finite R (LinearMap.ker g.hom) := by
    have hrange : LinearMap.range f.hom = LinearMap.ker g.hom := hex'.linearMap_ker_eq.symm
    rw [← hrange]
    exact Module.Finite.range f.hom
  have hquot : Module.Finite R (B ⧸ LinearMap.ker g.hom) := by
    let e : (B ⧸ LinearMap.ker g.hom) ≃ₗ[R] LinearMap.range g.hom :=
      g.hom.quotKerEquivRange
    have : IsNoetherian R (LinearMap.range g.hom) :=
      isNoetherian_of_injective (LinearMap.range g.hom).subtype Subtype.val_injective
    have : Module.Finite R (LinearMap.range g.hom) := inferInstance
    exact Module.Finite.equiv e.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker g.hom)

lemma finite_homology_of_strictlyPerfect {K : CochainComplex (ModuleCat.{u} R) ℤ}
    (hK : OMA.S_mo_203919.IsStrictlyPerfect R K) (i : ℤ) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
      (DerivedCategory.Q.obj K)) := by
  have e : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj (DerivedCategory.Q.obj K) ≅
      K.homology i :=
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app K
  have : Module.Finite R (K.X i) := (hK.2 i).2
  have : Module.Finite R (K.cycles i) := finite_of_mono (K.iCycles i)
  have : Module.Finite R (K.homology i) := finite_of_epi (K.homologyπ i)
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-- Main induction (on `n ≥ b - a`): if `X ∈ D^{[a, b]}` has finitely generated cohomology
in all degrees and `Hom_{D(R)}(X, N⟦k⟧) = 0` for all `N` and `k > -a`, then `X` is isomorphic
to `Q.obj K` with `K` strictly perfect supported in `[a, b]`. -/
lemma exists_strictlyPerfect_aux (n : ℕ) :
    ∀ (a b : ℤ) (_ : b - a ≤ n) (X : DerivedCategory.{w} (ModuleCat.{u} R)),
      X.IsGE a → X.IsLE b →
      (∀ i : ℤ, Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj X)) →
      (∀ (N : ModuleCat.{u} R) (k : ℤ), -a < k →
        Subsingleton (X ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)⟦k⟧)) →
      ∃ K : CochainComplex (ModuleCat.{u} R) ℤ,
        (∀ i : ℤ, (i < a ∨ b < i) → IsZero (K.X i)) ∧
        (∀ i : ℤ, Module.Free R (K.X i) ∧ Module.Finite R (K.X i)) ∧
        Nonempty (X ≅ DerivedCategory.Q.obj K) := by
  induction n with
  | zero =>
    intro a b hba X hge hle hfin hhom
    by_cases hlt : b < a
    · have hZ : IsZero X :=
        (IsZero.iff_id_eq_zero X).mpr
          ((DerivedCategory.TStructure.t).zero_of_isLE_of_isGE (𝟙 X) b a (by omega) hle hge)
      have hZQ : IsZero (DerivedCategory.Q.obj (zeroComplex (R := R))) := by
        rw [IsZero.iff_id_eq_zero, ← DerivedCategory.Q.map_id,
          (isZero_zeroComplex (R := R)).eq_of_src (𝟙 _) 0, DerivedCategory.Q.map_zero]
      exact ⟨zeroComplex (R := R), fun _ _ => isZero_zero _, isStrictlyPerfect_zeroComplex.2,
        ⟨hZ.iso hZQ⟩⟩
    · have hab : b = a := by omega
      subst b
      have : X.IsGE a := hge
      have : X.IsLE a := hle
      obtain ⟨M, ⟨eM⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X a
      let Sa : CochainComplex (ModuleCat.{u} R) ℤ :=
        (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) a).obj M
      let eMQ : X ≅ DerivedCategory.Q.obj Sa :=
        eM ≪≫ (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) a).app M
      let eH : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) a).obj X ≅ M :=
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) a).mapIso eMQ ≪≫
          (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) a).app Sa ≪≫
          HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) a M
      have : Module.Finite R M := Module.Finite.equiv eH.toLinearEquiv
      obtain ⟨m, πlin, hπsurj⟩ := Module.Finite.exists_fin' R M
      let F : ModuleCat.{u} R := ModuleCat.of R (Fin m → R)
      let π : F ⟶ M := ModuleCat.ofHom πlin
      have : Epi π := (ModuleCat.epi_iff_surjective π).mpr hπsurj
      let S : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
      have hS : S.ShortExact := { exact := S.exact_of_f_is_kernel (kernelIsKernel π), mono_f := inferInstance, epi_g := inferInstance }
      let T0 := hS.singleTriangle
      have hT0 : T0 ∈ distTriang _ := hS.singleTriangle_distinguished
      have eX0 : X ≅ (T0.obj₃)⟦-a⟧ :=
        eM ≪≫ ((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso (-a) a 0 (by omega)).symm.app M
      have hsub : Subsingleton (T0.obj₃ ⟶ T0.obj₁⟦(1 : ℤ)⟧) := by
        have hs := hhom S.X₁ (1 - a) (by omega)
        let e1 : (T0.obj₁⟦(1 : ℤ)⟧)⟦-a⟧ ≅
            ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj S.X₁)⟦1 - a⟧ :=
          (shiftFunctorAdd' _ 1 (-a) (1 - a) (by omega)).symm.app _
        refine ⟨fun u v => (shiftFunctor _ (-a)).map_injective ?_⟩
        apply (cancel_epi eX0.hom).mp
        apply (cancel_mono e1.hom).mp
        exact hs.elim _ _
      have hδ0 : T0.mor₃ = 0 := hsub.elim _ _
      obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ T0 hT0 (𝟙 T0.obj₃) (by rw [Category.id_comp, hδ0])
      let sM : M ⟶ F := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).preimage s
      have hs' : sM ≫ π = 𝟙 M := by
        apply (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map_injective
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
        have hsM : (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map sM = s :=
          (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).map_preimage s
        rw [hsM]
        exact hs.symm
      haveI : Module.Projective R M :=
        Module.Projective.of_split sM.hom π.hom (by ext x; exact congrArg (fun f : M ⟶ M => f.hom x) hs')
      haveI : Module.Free R M := Module.free_of_flat_of_isLocalRing
      refine ⟨Sa, fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ (by omega),
        (isStrictlyPerfect_single_free_finite a M).2, ⟨eMQ⟩⟩
  | succ n ih =>
    intro a b hba X hge hle hfin hhom
    by_cases hle' : b - a ≤ n
    · exact ih a b hle' X hge hle hfin hhom
    have : X.IsGE a := hge
    have : X.IsLE b := hle
    obtain ⟨C, hCle, ⟨eC⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE X b
    let eH : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) b).obj X ≅ C.homology b :=
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) b).mapIso eC ≪≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) b).app C
    have : Module.Finite R (C.homology b) := Module.Finite.equiv eH.toLinearEquiv
    obtain ⟨m, πlin, hπsurj⟩ := Module.Finite.exists_fin' R (C.homology b)
    let F : ModuleCat.{u} R := ModuleCat.of R (Fin m → R)
    let π : F ⟶ C.homology b := ModuleCat.ofHom πlin
    have : Epi π := (ModuleCat.epi_iff_surjective π).mpr hπsurj
    have hZCb1 : IsZero (C.X (b + 1)) :=
      (CochainComplex.isStrictlyLE_iff C b).mp hCle (b + 1) (by omega)
    have : IsIso (C.iCycles b) := by
      have hg0 : (C.sc b).g = 0 := by
        change C.d b (ComplexShape.up ℤ |>.next b) = 0
        have hnext : (ComplexShape.up ℤ).next b = b + 1 := (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel b (b + 1) from rfl)
        rw [hnext]
        exact hZCb1.eq_of_tgt _ _
      exact (C.sc b).isIso_iCycles hg0
    let pH : C.X b ⟶ C.homology b := inv (C.iCycles b) ≫ C.homologyπ b
    have : Epi pH := epi_comp _ _
    let ψ : F ⟶ C.X b := Projective.factorThru π pH
    have hψ : ψ ≫ pH = π := Projective.factorThru_comp π pH
    let Kb : CochainComplex (ModuleCat.{u} R) ℤ :=
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) b).obj F
    let φ₀ : Kb ⟶ C := fromSingle C b hZCb1 F ψ
    let φ : DerivedCategory.Q.obj Kb ⟶ X := DerivedCategory.Q.map φ₀ ≫ eC.inv
    obtain ⟨W, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle φ
    let T := Triangle.mk φ g h
    have hT' : T ∈ distTriang _ := hT
    have hKb_perf : OMA.S_mo_203919.IsStrictlyPerfect R Kb :=
      isStrictlyPerfect_single_free_finite b F
    have hHφ_epi : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) b).map φ) := by
      have hπ_eq : (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) b F).inv ≫
          HomologicalComplex.homologyMap φ₀ b = π := by
        have hcyc : (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) b F).inv ≫
            HomologicalComplex.cyclesMap φ₀ b = ψ ≫ inv (C.iCycles b) := by
          apply (cancel_mono (C.iCycles b)).mp
          rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
            HomologicalComplex.cyclesMap_i, ← Category.assoc,
            HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles, fromSingle_f_self,
            ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        have hinv : (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) b F).inv =
            (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) b F).inv ≫
              Kb.homologyπ b := by
          apply (cancel_mono (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) b F).hom).mp
          rw [Iso.inv_hom_id, Category.assoc, HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
            Iso.inv_hom_id]
        rw [hinv, Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc, hcyc,
          Category.assoc]
        exact hψ
      have hEpi₀ : Epi (HomologicalComplex.homologyMap φ₀ b) := by
        have : Epi ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) b F).inv ≫
            HomologicalComplex.homologyMap φ₀ b) := by rw [hπ_eq]; infer_instance
        exact epi_of_epi (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) b F).inv _
      have hnat := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) b).inv.naturality φ₀
      have hEpi0' : Epi ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) b).map φ₀) := hEpi₀
      have hEpiC : Epi ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) b).inv.app C) :=
        ⟨fun g₁ g₂ hg => by
          have := congrArg (fun f => ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) b).app C).hom ≫ f) hg
          simpa [← Category.assoc] using this⟩
      have hEpiRHS : Epi ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) b).map φ₀ ≫
          (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) b).inv.app C) :=
        ⟨fun g₁ g₂ hg => by
          rw [Category.assoc, Category.assoc] at hg
          exact hEpiC.1 g₁ g₂ (hEpi0'.1 _ _ hg)⟩
      have hEpiLHS : Epi ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) b).inv.app Kb ≫
          (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} R) b).map φ₀) := by
        rw [← hnat]; exact hEpiRHS
      have : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) b).map (DerivedCategory.Q.map φ₀)) :=
        ⟨fun g₁ g₂ hg => by
          apply hEpiLHS.1 g₁ g₂
          change _ ≫ ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) b).map (DerivedCategory.Q.map φ₀) ≫ g₁) =
            _ ≫ ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) b).map (DerivedCategory.Q.map φ₀) ≫ g₂)
          rw [hg]⟩
      rw [show φ = DerivedCategory.Q.map φ₀ ≫ eC.inv from rfl, Functor.map_comp]
      exact epi_comp _ _
    have hW_ge : W.IsGE a := by
      rw [DerivedCategory.isGE_iff]
      intro i hi
      have h1 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj X) :=
        DerivedCategory.isZero_of_isGE X a i hi
      have h2 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + 1)).obj
          (DerivedCategory.Q.obj Kb)) :=
        ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (i + 1)).app Kb).isZero_iff.mpr
          (isZero_homology_of_isZero_X Kb (i + 1)
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ (by omega)))
      exact exact_isZero_X₂ (DerivedCategory.HomologySequence.exact₃ T hT' i (i + 1) rfl) h1 h2
    have hW_le : W.IsLE (b - 1) := by
      rw [DerivedCategory.isLE_iff]
      intro i hi
      by_cases hbi : i = b
      · subst i
        have hg0 : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) b).map g = 0 :=
          (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT' b).mp hHφ_epi
        have hKb1 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) (b + 1)).obj
            (DerivedCategory.Q.obj Kb)) :=
          ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (b + 1)).app Kb).isZero_iff.mpr
            (isZero_homology_of_isZero_X Kb (b + 1)
              (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ (by omega)))
        have hex := DerivedCategory.HomologySequence.exact₃ T hT' b (b + 1) rfl
        exact exact_isZero_X₂_of_eq_zero hex hg0 (hKb1.eq_of_tgt _ _)
      · have hgt : b < i := by omega
        have h1 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj X) :=
          DerivedCategory.isZero_of_isLE X b i hgt
        have h2 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + 1)).obj
            (DerivedCategory.Q.obj Kb)) :=
          ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) (i + 1)).app Kb).isZero_iff.mpr
            (isZero_homology_of_isZero_X Kb (i + 1)
              (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ (by omega)))
        exact exact_isZero_X₂ (DerivedCategory.HomologySequence.exact₃ T hT' i (i + 1) rfl) h1 h2
    have hW_fin : ∀ i : ℤ,
        Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj W) := by
      intro i
      have : Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj T.obj₂) := hfin i
      have : Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + 1)).obj T.obj₁) :=
        finite_homology_of_strictlyPerfect hKb_perf (i + 1)
      have hex := DerivedCategory.HomologySequence.exact₃ T hT' i (i + 1) rfl
      exact finite_middle_of_exact _ _ _ hex
    have hW_hom : ∀ (N : ModuleCat.{u} R) (k : ℤ), -a < k →
        Subsingleton (W ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)⟦k⟧) := by
      intro N k hk
      haveI : Subsingleton (X ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)⟦k⟧) :=
        hhom N k hk
      have : (Kb⟦(1 : ℤ)⟧).IsKProjective := by
        have := isKProjective_of_strictlyPerfect hKb_perf
        infer_instance
      have hKb1_sub : Subsingleton ((DerivedCategory.Q.obj Kb)⟦(1 : ℤ)⟧ ⟶
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)⟦k⟧) := by
        let e1 : (DerivedCategory.Q.obj Kb)⟦(1 : ℤ)⟧ ≅ DerivedCategory.Q.obj (Kb⟦(1 : ℤ)⟧) :=
          ((DerivedCategory.Q.commShiftIso (1 : ℤ)).app Kb).symm
        have hs := subsingleton_hom_single_shift_of_strictlyGE (K := Kb⟦(1 : ℤ)⟧) (a := b - 1)
          (fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ (by dsimp; omega)) N k (by omega)
        exact Equiv.subsingleton
          { toFun := fun u => e1.inv ≫ u
            invFun := fun v => e1.hom ≫ v
            left_inv := fun u => by simp
            right_inv := fun v => by simp }
      refine ⟨fun u v => ?_⟩
      have hgu : g ≫ u = 0 := Subsingleton.elim _ _
      have hgv : g ≫ v = 0 := Subsingleton.elim _ _
      have hsub_eq : T.mor₂ ≫ (u - v) = 0 := by
        change g ≫ (u - v) = 0
        rw [Preadditive.comp_sub, hgu, hgv, sub_self]
      obtain ⟨t, ht⟩ := Triangle.yoneda_exact₃ T hT' (u - v) hsub_eq
      have ht0 : t = 0 := hKb1_sub.elim t 0
      rw [ht0, comp_zero] at ht
      exact sub_eq_zero.mp ht
    obtain ⟨KW, hKWb, hKWf, ⟨eW⟩⟩ := ih a (b - 1) (by omega) W hW_ge hW_le hW_fin hW_hom
    have hKW_perf : OMA.S_mo_203919.IsStrictlyPerfect R KW := ⟨⟨a, b - 1, hKWb⟩, hKWf⟩
    have : KW.IsKProjective := isKProjective_of_strictlyPerfect hKW_perf
    let eKb1 : (DerivedCategory.Q.obj Kb)⟦(1 : ℤ)⟧ ≅ DerivedCategory.Q.obj (Kb⟦(1 : ℤ)⟧) :=
      ((DerivedCategory.Q.commShiftIso (1 : ℤ)).app Kb).symm
    let ψW : DerivedCategory.Q.obj KW ⟶ DerivedCategory.Q.obj (Kb⟦(1 : ℤ)⟧) :=
      eW.inv ≫ h ≫ eKb1.hom
    have hbij := CochainComplex.IsKProjective.Qh_map_bijective (K := KW)
      (L := (HomotopyCategory.quotient _ _).obj (Kb⟦(1 : ℤ)⟧))
    obtain ⟨gh, hgh⟩ := hbij.2 ψW
    obtain ⟨g0, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective gh
    have hQ : DerivedCategory.Q.map g0 = ψW := by rw [← hgh]; rfl
    let T_cone := DerivedCategory.Qh.mapTriangle.obj (CochainComplex.mappingCone.triangleh g0)
    have hTc : T_cone ∈ distTriang _ :=
      DerivedCategory.Qh.map_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished g0)
    have hTr : T.rotate.rotate ∈ distTriang _ := rot_of_distTriang _ (rot_of_distTriang T hT')
    have hcomm : T.rotate.rotate.mor₁ ≫ eKb1.hom = eW.hom ≫ T_cone.mor₁ := by
      change h ≫ eKb1.hom = eW.hom ≫ DerivedCategory.Q.map g0
      rw [hQ]
      simp [ψW]
    obtain ⟨eX1⟩ := iso_of_comm_distTriang hTr hTc eW eKb1 hcomm
    let K : CochainComplex (ModuleCat.{u} R) ℤ := (CochainComplex.mappingCone g0)⟦(-1 : ℤ)⟧
    have hKb1_perf : OMA.S_mo_203919.IsStrictlyPerfect R (Kb⟦(1 : ℤ)⟧) :=
      isStrictlyPerfect_shift hKb_perf 1
    have hcone_perf : OMA.S_mo_203919.IsStrictlyPerfect R (CochainComplex.mappingCone g0) :=
      isStrictlyPerfect_mappingCone hKW_perf hKb1_perf g0
    refine ⟨K, fun i hi => ?_, (isStrictlyPerfect_shift hcone_perf (-1)).2, ?_⟩
    · rw [show K.X i = (CochainComplex.mappingCone g0).X (i + (-1)) from rfl,
        CochainComplex.mappingCone.isZero_X_iff g0 (i + (-1))]
      refine ⟨hKWb _ (by rcases hi with h | h <;> [left; right] <;> omega), ?_⟩
      exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) _ _ _ (by dsimp; omega)
    · have eX_shift : X ≅ (X⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ :=
        (shiftEquiv (DerivedCategory.{w} (ModuleCat.{u} R)) (1 : ℤ)).unitIso.app X
      exact ⟨eX_shift ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso eX1 ≪≫
        ((DerivedCategory.Q.commShiftIso (-1 : ℤ)).app _).symm⟩

lemma isStableUnderRetracts_isPerfect :
    (OMA.S_mo_203919.isPerfect.{w, u} R).IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    obtain ⟨L, hL, ⟨eL⟩⟩ := hY
    obtain ⟨⟨a, b, hab⟩, hfree⟩ := hL
    have : L.IsKProjective := isKProjective_of_strictlyPerfect ⟨⟨a, b, hab⟩, hfree⟩
    have : L.IsStrictlyLE b := isStrictlyLE_of_bound L b (fun i hi => hab i (Or.inr hi))
    have : L.IsStrictlyGE a := isStrictlyGE_of_bound L a (fun i hi => hab i (Or.inl hi))
    have hQLge : (DerivedCategory.Q.obj L).IsGE a := by
      rw [DerivedCategory.isGE_Q_obj_iff]; infer_instance
    have hQLle : (DerivedCategory.Q.obj L).IsLE b := by
      rw [DerivedCategory.isLE_Q_obj_iff]; infer_instance
    have hYge : Y.IsGE a := (DerivedCategory.TStructure.t).isGE_of_iso eL.symm a
    have hYle : Y.IsLE b := (DerivedCategory.TStructure.t).isLE_of_iso eL.symm b
    have hXge : X.IsGE a := by
      rw [DerivedCategory.isGE_iff]
      intro i hi
      exact isZero_of_retract (r.map (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i))
        (DerivedCategory.isZero_of_isGE Y a i hi)
    have hXle : X.IsLE b := by
      rw [DerivedCategory.isLE_iff]
      intro i hi
      exact isZero_of_retract (r.map (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i))
        (DerivedCategory.isZero_of_isLE Y b i hi)
    have hXfin : ∀ i : ℤ,
        Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj X) := by
      intro i
      have : Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
          (DerivedCategory.Q.obj L)) :=
        finite_homology_of_strictlyPerfect ⟨⟨a, b, hab⟩, hfree⟩ i
      have : Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj Y) :=
        Module.Finite.equiv
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso eL).symm.toLinearEquiv
      let hret := r.map (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i)
      have : Epi hret.r :=
        ⟨fun g₁ g₂ hg => by
          have := congrArg (fun f => hret.i ≫ f) hg
          simpa [← Category.assoc, hret.retract] using this⟩
      exact finite_of_epi hret.r
    have hXhom : ∀ (N : ModuleCat.{u} R) (k : ℤ), -a < k →
        Subsingleton (X ⟶ ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)⟦k⟧) := by
      intro N k hk
      have hsub := subsingleton_hom_single_shift_of_strictlyGE (fun i hi => hab i (Or.inl hi)) N k hk
      refine ⟨fun u v => ?_⟩
      have heq : eL.inv ≫ r.r ≫ u = eL.inv ≫ r.r ≫ v := hsub.elim _ _
      have := congrArg (fun f => r.i ≫ eL.hom ≫ f) heq
      simpa [← Category.assoc, r.retract] using this
    obtain ⟨K, hKb, hKf, ⟨eK⟩⟩ :=
      exists_strictlyPerfect_aux (b - a).toNat a b (by omega) X hXge hXle hXfin hXhom
    exact ⟨K, ⟨⟨a, b, hKb⟩, hKf⟩, ⟨eK⟩⟩

end Retracts

end OMA_mo_203919_proof

theorem OMA.solution : type_of% @OMA.S_mo_203919.main := by
  intro R _ _ _ _
  exact ⟨OMA_mo_203919_proof.isTriangulated_isPerfect,
    OMA_mo_203919_proof.isStableUnderRetracts_isPerfect⟩
