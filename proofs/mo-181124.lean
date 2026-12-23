import OMAStatements.S_mo_181124

open CategoryTheory Category Limits Pretriangulated ZeroObject
open CochainComplex

namespace MO181124

universe u

open OMA.S_mo_181124

variable {k : Type u} [CommRing k]

private abbrev FinProj (M : ModuleCat.{u} k) : Prop := Projective M ∧ Module.Finite k M

private theorem finite_of_retract {M N : ModuleCat.{u} k}
    (r : Retract M N) (h : FinProj N) : FinProj M := by
  let := h.1
  let := h.2
  constructor
  · constructor
    intro A B f π hπ
    exact ⟨r.i ≫ Projective.factorThru (r.r ≫ f) π, by
      rw [assoc, Projective.factorThru_comp, ← assoc, r.retract, id_comp]⟩
  · apply Module.Finite.of_surjective r.r.hom
    intro m
    exact ⟨r.i m, DFunLike.congr_fun (congrArg ModuleCat.Hom.hom r.retract) m⟩

private theorem finProj_iso {M N : ModuleCat.{u} k} (e : M ≅ N) (h : FinProj N) :
    FinProj M :=
  finite_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩ h

private theorem finProj_zero {M : ModuleCat.{u} k} (h : IsZero M) : FinProj M :=
  by
  let : Subsingleton M := ModuleCat.isZero_iff_subsingleton.1 h
  exact ⟨h.projective, ⟨Subsingleton.elim (⊤ : Submodule k M) ⊥ ▸ Submodule.fg_bot⟩⟩

private theorem finProj_biprod {M N : ModuleCat.{u} k} (hM : FinProj M) (hN : FinProj N) :
    FinProj (M ⊞ N) := by
  let := hM.1
  let := hM.2
  let := hN.1
  let := hN.2
  refine ⟨inferInstance, ?_⟩
  let e := ModuleCat.biprodIsoProd M N
  exact Module.Finite.of_surjective e.inv.hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

private theorem finProj_single (M : ModuleCat.{u} k) (n : ℤ) (hM : FinProj M) (i : ℤ) :
    FinProj (((HomologicalComplex.single _ (.up ℤ) n).obj M).X i) := by
  by_cases h : i = n
  · subst i
    exact finProj_iso (HomologicalComplex.singleObjXSelf _ _ _) hM
  · exact finProj_zero (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)

variable [HasDerivedCategory (ModuleCat.{u} k)]

private theorem perfect_Q {P : CochainComplex (ModuleCat.{u} k) ℤ} {a b : ℤ}
    (ha : P.IsStrictlyGE a) (hb : P.IsStrictlyLE b) (hp : ∀ i, FinProj (P.X i)) :
    Perfect (DerivedCategory.Q.obj P) :=
  ⟨P, ⟨a, b, ha, hb⟩, hp, ⟨Iso.refl _⟩⟩

private theorem perfect_single (M : ModuleCat.{u} k) (n : ℤ) (hM : FinProj M) :
    Perfect ((DerivedCategory.singleFunctor _ n).obj M) :=
  perfect_Q (a := n) (b := n)
    (P := (HomologicalComplex.single _ (.up ℤ) n).obj M)
    inferInstance inferInstance (finProj_single M n hM)

private theorem perfect_iso {X Y : DerivedCategory (ModuleCat.{u} k)}
    (e : X ≅ Y) (hX : Perfect X) : Perfect Y := by
  obtain ⟨K, hK, hp, ⟨i⟩⟩ := hX
  exact ⟨K, hK, hp, ⟨i ≪≫ e⟩⟩

private theorem perfect_shift {X : DerivedCategory (ModuleCat.{u} k)} (hX : Perfect X) (n : ℤ) :
    Perfect (X⟦n⟧) := by
  obtain ⟨P, ⟨a, b, ha, hb⟩, hP, ⟨e⟩⟩ := hX
  let := ha
  let := hb
  apply perfect_iso (((DerivedCategory.Q.commShiftIso n).app P) ≪≫
    (CategoryTheory.shiftFunctor _ n).mapIso e)
  exact perfect_Q (P := P⟦n⟧)
    (P.isStrictlyGE_shift a n (a - n) (by omega))
    (P.isStrictlyLE_shift b n (b - n) (by omega))
    (fun i => finProj_iso (P.shiftFunctorObjXIso n i (i+n) rfl) (hP (i+n)))

/-- Every derived morphism out of a bounded-above complex of projectives lifts to a cochain map. -/
private theorem lift_from_bounded_projective {P L : CochainComplex (ModuleCat.{u} k) ℤ}
    (b : ℤ) (hb : P.IsStrictlyLE b) (hP : ∀ i, Projective (P.X i))
    (f : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj L) :
    ∃ g : P ⟶ L, DerivedCategory.Q.map g = f := by
  let := hb
  let : ∀ i, Projective (P.X i) := hP
  let := P.isKProjective_of_projective b
  let F := HomotopyCategory.quotient (ModuleCat.{u} k) (.up ℤ)
  let e := DerivedCategory.quotientCompQhIso (ModuleCat.{u} k)
  obtain ⟨h, hh⟩ := (IsKProjective.Qh_map_bijective P (F.obj L)).2
    (e.hom.app P ≫ f ≫ e.inv.app L)
  obtain ⟨g, rfl⟩ := F.map_surjective h
  refine ⟨g, ?_⟩
  apply (cancel_mono (e.inv.app L)).1
  rw [DerivedCategory.quotientCompQhIso_inv_naturality, hh]
  simp [e]

omit [HasDerivedCategory (ModuleCat.{u} k)] in
private theorem cone_finite {P L : CochainComplex (ModuleCat.{u} k) ℤ} (f : P ⟶ L)
    (hp : ∀ i, FinProj (P.X i)) (hl : ∀ i, FinProj (L.X i)) (n : ℤ) :
    FinProj ((mappingCone f).X n) :=
  finProj_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl)
    (finProj_biprod (hp _) (hl _))

private theorem perfect_cocone (T : Triangle (DerivedCategory (ModuleCat.{u} k)))
    (hT : T ∈ distTriang _) (h₁ : Perfect T.obj₁) (h₂ : Perfect T.obj₂) :
    Perfect T.obj₃ := by
  obtain ⟨P, ⟨a, b, ha, hb⟩, hP, ⟨e₁⟩⟩ := h₁
  obtain ⟨L, ⟨c, d, hc, hd⟩, hL, ⟨e₂⟩⟩ := h₂
  let := ha
  let := hb
  let := hc
  let := hd
  obtain ⟨f, hf⟩ := lift_from_bounded_projective b hb (fun i => (hP i).1)
    (e₁.hom ≫ T.mor₁ ≫ e₂.inv)
  let U := DerivedCategory.Q.mapTriangle.obj (mappingCone.triangle f)
  have hU : U ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished f
  have hcomm : U.mor₁ ≫ e₂.hom = e₁.hom ≫ T.mor₁ := by
    change DerivedCategory.Q.map f ≫ e₂.hom = _
    rw [hf]
    simp
  let e := isoTriangleOfIso₁₂ U T hU hT e₁ e₂ hcomm
  apply perfect_iso (Triangle.π₃.mapIso e)
  refine perfect_Q (P := mappingCone f) (a := min (a - 1) c) (b := max (b - 1) d) ?_ ?_
    (cone_finite f hP hL)
  · rw [isStrictlyGE_iff]
    intro i hi
    rw [mappingCone.isZero_X_iff]
    exact ⟨P.isZero_of_isStrictlyGE a _ (by omega),
      L.isZero_of_isStrictlyGE c _ (by omega)⟩
  · rw [isStrictlyLE_iff]
    intro i hi
    rw [mappingCone.isZero_X_iff]
    exact ⟨P.isZero_of_isStrictlyLE b _ (by omega),
      L.isZero_of_isStrictlyLE d _ (by omega)⟩

private noncomputable def topInclusion (P : CochainComplex (ModuleCat.{u} k) ℤ)
    (b : ℤ) [P.IsStrictlyLE b] : (HomologicalComplex.single _ (.up ℤ) b).obj (P.X b) ⟶ P :=
  HomologicalComplex.mkHomFromSingle (𝟙 (P.X b)) (fun j hj =>
    (P.isZero_of_isStrictlyLE b j (by change b + 1 = j at hj; omega)).eq_of_tgt _ _)

omit [HasDerivedCategory (ModuleCat.{u} k)] in
private theorem topInclusion_isIso_f (P : CochainComplex (ModuleCat.{u} k) ℤ)
    (b : ℤ) [P.IsStrictlyLE b] : IsIso ((topInclusion P b).f b) := by
  simpa [topInclusion] using (Iso.isIso_hom (HomologicalComplex.singleObjXSelf (.up ℤ) b (P.X b)))

omit [HasDerivedCategory (ModuleCat.{u} k)] in
private theorem topInclusion_mono (P : CochainComplex (ModuleCat.{u} k) ℤ)
    (b : ℤ) [P.IsStrictlyLE b] : Mono (topInclusion P b) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  by_cases h : i = b
  · subst i
    let := topInclusion_isIso_f P b
    infer_instance
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ h).mono _

/-- Quotienting by the stalk in the top degree deletes that degree. -/
private noncomputable def topSequence (P : CochainComplex (ModuleCat.{u} k) ℤ)
    (b : ℤ) [P.IsStrictlyLE b] : ShortComplex (CochainComplex (ModuleCat.{u} k) ℤ) :=
  ShortComplex.mk (topInclusion P b) (cokernel.π (topInclusion P b)) (cokernel.condition _)

omit [HasDerivedCategory (ModuleCat.{u} k)] in
private theorem topSequence_exact (P : CochainComplex (ModuleCat.{u} k) ℤ)
    (b : ℤ) [P.IsStrictlyLE b] : (topSequence P b).ShortExact := by
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel (topInclusion P b))
    (topInclusion_mono P b) (inferInstanceAs (Epi (cokernel.π (topInclusion P b))))

omit [HasDerivedCategory (ModuleCat.{u} k)] in
private theorem topQuotient_properties (P : CochainComplex (ModuleCat.{u} k) ℤ)
    (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (hP : ∀ i, FinProj (P.X i)) :
    (topSequence P b).X₃.IsStrictlyGE a ∧
    (topSequence P b).X₃.IsStrictlyLE (b - 1) ∧ ∀ i, FinProj ((topSequence P b).X₃.X i) := by
  let B := (topSequence P b).X₃
  have hExact := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 (topSequence_exact P b)
  have hz : IsZero (B.X b) := by
    let h := hExact b
    exact h.isIso_f_iff.1 (topInclusion_isIso_f P b)
  have hi (i : ℤ) (hi : i ≠ b) : Nonempty (B.X i ≅ P.X i) := by
    let h := hExact i
    let : IsIso ((topSequence P b).g.f i) :=
      h.isIso_g_iff.2 (HomologicalComplex.isZero_single_obj_X (.up ℤ) b (P.X b) i hi)
    exact ⟨(asIso ((topSequence P b).g.f i)).symm⟩
  refine ⟨(isStrictlyGE_iff _ _).2 ?_, (isStrictlyLE_iff _ _).2 ?_, ?_⟩
  · intro i h
    by_cases e : i = b
    · simpa [e] using hz
    · exact (P.isZero_of_isStrictlyGE a i h).of_iso (hi i e).some
  · intro i h
    by_cases e : i = b
    · simpa [e] using hz
    · exact (P.isZero_of_isStrictlyLE b i (by omega)).of_iso (hi i e).some
  · intro i
    by_cases e : i = b
    · subst i
      exact finProj_zero hz
    · exact finProj_iso ((hi i e).some) (hP i)

omit [HasDerivedCategory (ModuleCat.{u} k)] in
private theorem topInclusion_natural {P : CochainComplex (ModuleCat.{u} k) ℤ}
    (b : ℤ) [P.IsStrictlyLE b] (f : P ⟶ P) :
    (HomologicalComplex.single _ (.up ℤ) b).map (f.f b) ≫ topInclusion P b =
      topInclusion P b ≫ f := by
  apply HomologicalComplex.from_single_hom_ext
  simp [topInclusion, HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self]

omit [HasDerivedCategory (ModuleCat.{u} k)] in
private theorem product_range {a b : ℤ} {P L : CochainComplex (ModuleCat.{u} k) ℤ}
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] [L.IsStrictlyGE a] [L.IsStrictlyLE b]
    (hP : ∀ i, FinProj (P.X i)) (hL : ∀ i, FinProj (L.X i)) :
    (P ⊞ L).IsStrictlyGE a ∧ (P ⊞ L).IsStrictlyLE b ∧ ∀ i, FinProj ((P ⊞ L).X i) := by
  have e (i : ℤ) : (P ⊞ L).X i ≅ P.X i ⊞ L.X i :=
    (HomologicalComplex.eval _ _ i).mapBiprod _ _
  refine ⟨(isStrictlyGE_iff _ _).2 ?_, (isStrictlyLE_iff _ _).2 ?_,
    fun i => finProj_iso (e i) (finProj_biprod (hP i) (hL i))⟩
  · intro i hi
    exact IsZero.of_iso
      ((biprod_isZero_iff _ _).2 ⟨P.isZero_of_isStrictlyGE a i hi, L.isZero_of_isStrictlyGE a i hi⟩)
      (e i)
  · intro i hi
    exact IsZero.of_iso
      ((biprod_isZero_iff _ _).2 ⟨P.isZero_of_isStrictlyLE b i hi, L.isZero_of_isStrictlyLE b i hi⟩)
      (e i)

section Triangles

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ (n : ℤ), (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]

/-- Complete the two squares to triangles. The complementary map on the first object factors
through the rotated identity triangle. The sum of the two composites then acts by the
identity on the first and second objects, so it acts by an automorphism on the third. -/
private theorem retract_cone_of_lift (T S : Triangle D)
    (hT : T ∈ distTriang D) (hS : S ∈ distTriang D)
    (r : Retract T.obj₂ S.obj₂) (i : T.obj₁ = S.obj₁)
    (p : T.obj₁ ⟶ T.obj₁)
    (h₁ : T.mor₁ ≫ r.i = p ≫ eqToHom i ≫ S.mor₁)
    (h₂ : S.mor₁ ≫ r.r = eqToHom i.symm ≫ T.mor₁) :
    Nonempty (Retract T.obj₃ (S.obj₃ ⊞ (T.obj₁⟦(1 : ℤ)⟧))) := by
  let V := (contractibleTriangle T.obj₁).rotate
  have hV : V ∈ distTriang D := rot_of_distTriang _ (contractible_distinguished _)
  have hz : (𝟙 _ - p) ≫ T.mor₁ = 0 := by
    have hp : p ≫ T.mor₁ = T.mor₁ := by
      calc
        p ≫ T.mor₁ = (p ≫ eqToHom i ≫ S.mor₁) ≫ r.r := by simp [assoc, h₂]
        _ = T.mor₁ := by rw [← h₁, assoc, r.retract, comp_id]
    simp [Preadditive.sub_comp, hp]
  let f := completeDistinguishedTriangleMorphism T S hT hS (p ≫ eqToHom i) r.i
    (by simpa [assoc] using h₁)
  let g := completeDistinguishedTriangleMorphism T V hT hV (𝟙 _) 0 (by
    change T.mor₁ ≫ 0 = 𝟙 _ ≫ 0
    simp)
  let f' := completeDistinguishedTriangleMorphism S T hS hT (eqToHom i.symm) r.r h₂
  let g' := completeDistinguishedTriangleMorphism V T hV hT (𝟙 _ - p) 0 (by
    change (0 : T.obj₁ ⟶ _) ≫ 0 = _
    calc
      (0 : T.obj₁ ⟶ V.obj₂) ≫ (0 : V.obj₂ ⟶ T.obj₂) = 0 := by simp
      _ = _ := hz.symm)
  let m := f ≫ f' + g ≫ g'
  have hm₁ : m.hom₁ = 𝟙 _ := by
    change ((p ≫ eqToHom i) ≫ eqToHom i.symm) + (𝟙 _ ≫ (𝟙 _ - p)) = _
    simp [assoc, add_comm p]
  have hm₂ : m.hom₂ = 𝟙 _ := by
    change (r.i ≫ r.r) + (0 : T.obj₂ ⟶ V.obj₂) ≫ 0 = _
    simp
  let hm : IsIso m.hom₃ := isIso₃_of_isIso₁₂ m hT hT
    (by rw [hm₁]; infer_instance) (by rw [hm₂]; infer_instance)
  change Nonempty (Retract T.obj₃ (S.obj₃ ⊞ V.obj₃))
  exact ⟨⟨biprod.lift f.hom₃ g.hom₃, biprod.desc f'.hom₃ g'.hom₃ ≫ inv m.hom₃, by
    rw [← assoc, biprod.lift_desc]
    change m.hom₃ ≫ inv m.hom₃ = _
    simp⟩⟩

end Triangles

private theorem perfect_retract_single (M : ModuleCat.{u} k) (b : ℤ) (hM : FinProj M)
    {X : DerivedCategory (ModuleCat.{u} k)}
    (r : Retract X ((DerivedCategory.singleFunctor _ b).obj M)) : Perfect X := by
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} k) b
  obtain ⟨p, hp⟩ := F.map_surjective (r.r ≫ r.i)
  have hpp : p ≫ p = p := by
    apply F.map_injective
    rw [F.map_comp, hp]
    simp [assoc, r.retract_assoc]
  obtain ⟨N, j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split M p hpp
  have hqj' : F.map q ≫ F.map j = r.r ≫ r.i := by rw [← F.map_comp, hqj, hp]
  have hjq' : F.map j ≫ F.map q = 𝟙 _ := by rw [← F.map_comp, hjq, F.map_id]
  have e : F.obj N ≅ X :=
    ⟨F.map j ≫ r.r, r.i ≫ F.map q,
      by
        have h : F.map j ≫ r.r ≫ r.i = F.map j := by
          rw [← hqj', ← assoc, hjq', id_comp]
        rw [← Category.assoc, Category.assoc (F.map j) r.r r.i, h, hjq'],
      by
        calc
          (r.i ≫ F.map q) ≫ (F.map j ≫ r.r) =
              r.i ≫ (F.map q ≫ F.map j) ≫ r.r := by simp only [assoc]
          _ = (r.i ≫ r.r) ≫ (r.i ≫ r.r) := by rw [hqj']; simp only [assoc]
          _ = _ := by rw [r.retract, id_comp]⟩
  exact perfect_iso e (perfect_single N b (finite_of_retract ⟨j, q, hjq⟩ hM))

/-- A retract of a perfect complex is perfect, by induction on the width of its support. -/
private theorem perfect_retract_interval (a : ℤ) (n : ℕ) :
    ∀ (P : CochainComplex (ModuleCat.{u} k) ℤ)
      (_ : P.IsStrictlyGE a) (_ : P.IsStrictlyLE (a + n))
      (_ : ∀ i, FinProj (P.X i)) (X : DerivedCategory (ModuleCat.{u} k)),
      Retract X (DerivedCategory.Q.obj P) → Perfect X := by
  induction n with
  | zero =>
    intro P ha hb hP X r
    let := ha
    let : P.IsStrictlyLE a := by simpa using hb
    let : ∀ i, IsIso ((topInclusion P a).f i) := by
      intro i
      by_cases hi : i = a
      · subst i
        exact topInclusion_isIso_f P a
      · apply (HomologicalComplex.isZero_single_obj_X (.up ℤ) a (P.X a) i hi).isIso
        by_cases h : i < a
        · exact P.isZero_of_isStrictlyGE a i h
        · exact P.isZero_of_isStrictlyLE a i (by omega)
    let : IsIso (topInclusion P a) := HomologicalComplex.Hom.isIso_of_components _
    let e := asIso (topInclusion P a)
    exact perfect_retract_single (P.X a) a (hP a)
      (r.trans (DerivedCategory.Q.mapIso e.symm).retract)
  | succ n ih =>
    intro P ha hb hP X r
    let b : ℤ := a + (n + 1 : ℕ)
    let := ha
    let : P.IsStrictlyLE b := hb
    let A : CochainComplex (ModuleCat.{u} k) ℤ :=
      (HomologicalComplex.single (ModuleCat.{u} k) (.up ℤ) b).obj (P.X b)
    let S := DerivedCategory.triangleOfSES (topSequence_exact P b)
    have hS : S ∈ distTriang _ := DerivedCategory.triangleOfSES_distinguished _
    let g : DerivedCategory.Q.obj A ⟶ X := S.mor₁ ≫ r.r
    obtain ⟨Y, f, δ, hT⟩ := distinguished_cocone_triangle g
    let T := Triangle.mk g f δ
    change T ∈ distTriang _ at hT
    obtain ⟨p, hp⟩ := lift_from_bounded_projective b hb (fun i => (hP i).1) (r.r ≫ r.i)
    let ep := DerivedCategory.Q.map ((HomologicalComplex.single (ModuleCat.{u} k) (.up ℤ) b).map (p.f b))
    have hcomm' : (DerivedCategory.Q.map (topInclusion P b) ≫ r.r) ≫ r.i =
        ep ≫ DerivedCategory.Q.map (topInclusion P b) := by
      calc
        _ = DerivedCategory.Q.map (topInclusion P b ≫ p) := by
          rw [Functor.map_comp, hp, assoc]
        _ = _ := by rw [← topInclusion_natural b p, Functor.map_comp]
    have hcomm : T.mor₁ ≫ r.i = ep ≫ eqToHom (rfl : T.obj₁ = S.obj₁) ≫ S.mor₁ := by
      change (DerivedCategory.Q.map (topInclusion P b) ≫ r.r) ≫ r.i =
        ep ≫ 𝟙 (DerivedCategory.Q.obj A) ≫ DerivedCategory.Q.map (topInclusion P b)
      exact hcomm'.trans (congrArg
        (fun h : DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj P => ep ≫ h)
        (id_comp (DerivedCategory.Q.map (topInclusion P b)))).symm
    obtain ⟨s⟩ := retract_cone_of_lift T S hT hS r rfl ep hcomm (by
      change S.mor₁ ≫ r.r = 𝟙 _ ≫ g
      exact (id_comp g).symm)
    obtain ⟨hBa, hBb, hB⟩ := topQuotient_properties P a b hP
    let B := (topSequence P b).X₃
    let : B.IsStrictlyGE a := hBa
    let : B.IsStrictlyLE (b - 1) := hBb
    have hb' : b - 1 = a + n := by dsimp [b]; omega
    let L : CochainComplex (ModuleCat.{u} k) ℤ := A⟦(1 : ℤ)⟧
    let : L.IsStrictlyGE (b - 1) := A.isStrictlyGE_shift b 1 (b - 1) (by omega)
    let : L.IsStrictlyGE a := L.isStrictlyGE_of_ge a (b - 1) (by omega)
    let : L.IsStrictlyLE (b - 1) := A.isStrictlyLE_shift b 1 (b - 1) (by omega)
    obtain ⟨hLa, hLb, hL⟩ :=
      product_range (a := a) (b := b - 1) (P := B) (L := L) hB
        (fun i => finProj_iso (A.shiftFunctorObjXIso 1 i (i + 1) rfl)
          (finProj_single (P.X b) b (hP b) (i + 1)))
    let : PreservesBinaryBiproduct B L (DerivedCategory.Q (C := ModuleCat.{u} k)) :=
      preservesBinaryBiproduct_of_preservesBiproduct _ _ _
    let e : DerivedCategory.Q.obj (B ⊞ L) ≅
        S.obj₃ ⊞ (T.obj₁⟦(1 : ℤ)⟧) :=
      (DerivedCategory.Q.mapBiprod _ _) ≪≫ biprod.mapIso (Iso.refl _)
        ((DerivedCategory.Q.commShiftIso (1 : ℤ)).app A)
    have hY := ih _ hLa (hb' ▸ hLb) hL Y (s.trans e.symm.retract)
    exact perfect_cocone T.invRotate (inv_rot_of_distTriang _ hT) (perfect_shift hY (-1))
      (perfect_single (P.X b) b (hP b))

private theorem perfect_retract {X Y : DerivedCategory (ModuleCat.{u} k)} (r : Retract X Y)
    (hY : Perfect Y) : Perfect X := by
  obtain ⟨P, ⟨a, b, ha, hb⟩, hP, ⟨e⟩⟩ := hY
  let := hb
  let n := (b - a).toNat
  have h : b ≤ a + (n : ℤ) := by dsimp [n]; omega
  exact perfect_retract_interval a n P ha (P.isStrictlyLE_of_le b _ h) hP X
    (r.trans e.symm.retract)

private theorem perfect_triangulated :
    (Perfect (k := k)).IsTriangulated where
  exists_zero := by
    let F := DerivedCategory.singleFunctor (ModuleCat.{u} k) 0
    exact ⟨F.obj 0, F.map_isZero (isZero_zero _), perfect_single 0 0 (finProj_zero (isZero_zero _))⟩
  isStableUnderShiftBy n := ⟨fun X hX => perfect_shift hX n⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _
    (perfect_cocone T.invRotate (inv_rot_of_distTriang _ hT) (perfect_shift h₃ (-1)) h₁)

private theorem main_proof :
    ∀ (k : Type u) [CommRing k],
      letI := HasDerivedCategory.standard (ModuleCat.{u} k)
      ∀ X : DerivedCategory (ModuleCat.{u} k),
        ThickGenerated ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of k k)) X →
          Perfect X := by
  intro k _ X hX
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  exact hX Perfect perfect_triangulated ⟨fun e h => perfect_iso e h⟩
    ⟨fun r h => perfect_retract r h⟩
    (perfect_single (ModuleCat.of k k) 0 ⟨inferInstance, inferInstance⟩)

end MO181124

theorem OMA.solution : type_of% @OMA.S_mo_181124.main := MO181124.main_proof
