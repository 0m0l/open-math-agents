import OMAStatements.S_mo_260700
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Preadditive
open OMA.S_mo_260700

namespace OMA_Helpers

noncomputable section

abbrev Fd := FGModuleCat.{0} ℚ
abbrev V := SmallModel.{0} Fd

def equivV : V ≌ Fd := (equivSmallModel Fd).symm

instance : Preadditive V := Preadditive.ofFullyFaithful equivV.fullyFaithfulFunctor

instance : equivV.functor.Additive :=
  equivV.fullyFaithfulFunctor.additive_ofFullyFaithful

instance : HasFiniteLimits V :=
  ⟨fun _ _ => Adjunction.hasLimitsOfShape_of_equivalence equivV.functor⟩

instance : Abelian V := abelianOfEquivalence equivV.functor

def toModule : V ⥤ ModuleCat.{0} ℚ :=
  equivV.functor ⋙ forget₂ Fd (ModuleCat.{0} ℚ)

instance : toModule.Full := by unfold toModule; infer_instance

instance : toModule.Faithful := by unfold toModule; infer_instance

instance : PreservesFiniteColimits toModule := by unfold toModule; infer_instance

instance : PreservesFiniteLimits toModule := by unfold toModule; infer_instance

abbrev G := Discrete ℤ ⥤ V
abbrev C := CochainComplex V ℤ
abbrev K := HomotopyCategory V (ComplexShape.up ℤ)

abbrev Q : C ⥤ K := HomotopyCategory.quotient V _

def zc (X : G) : C where
  X := fun i => X.obj (Discrete.mk i)
  d := fun _ _ => 0
  shape := by intros; rfl
  d_comp_d' := by intros; simp

def liftGraded : G ⥤ C where
  obj := zc
  map f :=
    { f := fun i => f.app (Discrete.mk i)
      comm' := by intros; simp [zc] }
  map_id X := by ext i; rfl
  map_comp f g := by ext i; rfl

instance : liftGraded.Additive where
  map_add := by intros; ext i; rfl

def incl : G ⥤ K := liftGraded ⋙ Q

instance : incl.Additive := by
  dsimp [incl, Q]
  infer_instance

instance : incl.Full where
  map_surjective {X Y} f := by
    obtain ⟨g, hg⟩ := Q.map_surjective f
    refine ⟨Discrete.natTrans (fun i => g.f i.as), ?_⟩
    change Q.map _ = f
    rw [← hg]
    congr 1

lemma homotopy_zero_d {L M : C} (hL : ∀ i j, L.d i j = 0)
    (hM : ∀ i j, M.d i j = 0) {f g : L ⟶ M} (h : Homotopy f g) : f = g := by
  apply HomologicalComplex.Hom.ext
  funext i
  have hh := h.comm i
  simpa [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (i - 1) i from
      (show i - 1 + 1 = i by lia)), hL, hM] using hh

instance : incl.Faithful where
  map_injective {X Y} f g h := by
    have hh : liftGraded.map f = liftGraded.map g :=
      homotopy_zero_d (by intros; rfl) (by intros; rfl)
        (HomotopyCategory.homotopyOfEq _ _ h)
    apply NatTrans.ext
    funext ⟨i⟩
    exact congrArg (fun a : zc X ⟶ zc Y => a.f i) hh


lemma module_section {X Y : ModuleCat.{0} ℚ} (f : X ⟶ Y) [Epi f] :
    ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y := by
  let : Module.Projective ℚ Y := Module.Projective.of_free
  let : Projective Y := ModuleCat.projective_of_categoryTheory_projective Y
  exact ⟨Projective.factorThru (𝟙 Y) f, Projective.factorThru_comp _ _⟩

lemma module_retraction {X Y : ModuleCat.{0} ℚ} (f : X ⟶ Y) [Mono f] :
    ∃ r : Y ⟶ X, f ≫ r = 𝟙 X := by
  obtain ⟨r, hr⟩ := f.hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp inferInstance))
  exact ⟨ModuleCat.ofHom r, ModuleCat.hom_ext hr⟩

lemma base_section {X Y : V} (f : X ⟶ Y) [Epi f] :
    ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y := by
  obtain ⟨s, hs⟩ := module_section (toModule.map f)
  refine ⟨toModule.preimage s, toModule.map_injective ?_⟩
  simpa using hs

lemma base_retraction {X Y : V} (f : X ⟶ Y) [Mono f] :
    ∃ r : Y ⟶ X, f ≫ r = 𝟙 X := by
  obtain ⟨r, hr⟩ := module_retraction (toModule.map f)
  refine ⟨toModule.preimage r, toModule.map_injective ?_⟩
  simpa using hr

lemma inner_inverse {X Y : V} (f : X ⟶ Y) :
    ∃ b : Y ⟶ X, f ≫ b ≫ f = f := by
  obtain ⟨s, hs⟩ := base_section (factorThruImage f)
  obtain ⟨r, hr⟩ := base_retraction (image.ι f)
  refine ⟨r ≫ s, ?_⟩
  have hf : factorThruImage f ≫ image.ι f = f := image.fac f
  calc
    f ≫ (r ≫ s) ≫ f =
        factorThruImage f ≫ (image.ι f ≫ r) ≫ (s ≫ factorThruImage f) ≫ image.ι f := by
      simp only [Category.assoc, ← hf]
    _ = f := by simp [hr, hs, hf]

lemma graded_model (L : C) : ∃ X : G, Nonempty (incl.obj X ≅ Q.obj L) := by
  classical
  choose b hb using fun (i j : ℤ) => inner_inverse (L.d i j)
  let R (i : ℤ) := 𝟙 (L.X i) - L.d i (i + 1) ≫ b i (i + 1)
  let B (i : ℤ) := b (i - 1) i ≫ L.d (i - 1) i
  let P (i : ℤ) := R i - R i ≫ B i
  have dR (j i : ℤ) : L.d j i ≫ R i = L.d j i := by
    simp [R, comp_sub, ← Category.assoc, L.d_comp_d]
  have Rd (i : ℤ) : R i ≫ L.d i (i + 1) = 0 := by
    simp [R, sub_comp, Category.assoc, hb]
  have dP (i : ℤ) : L.d (i - 1) i ≫ P i = 0 := by
    rw [show P i = R i - R i ≫ B i from rfl, comp_sub, ← Category.assoc, dR]
    simp [B, hb]
  have Pd (i : ℤ) : P i ≫ L.d i (i + 1) = 0 := by
    simp [P, B, sub_comp, Category.assoc, Rd, L.d_comp_d]
  have BB (i : ℤ) : B i ≫ B i = B i := by
    dsimp [B]
    rw [Category.assoc, hb]
  have PP (i : ℤ) : P i ≫ P i = P i := by
    have h₁ : P i ≫ R i = P i := by
      simp [R, comp_sub, ← Category.assoc, Pd]
    have h₂ : P i ≫ B i = 0 := by
      simp [P, sub_comp, Category.assoc, BB]
    change P i ≫ (R i - R i ≫ B i) = P i
    rw [comp_sub, ← Category.assoc, h₁, h₂, sub_zero]
  let X : G := Discrete.functor fun i => kernel (𝟙 (L.X i) - P i)
  let ι (i : ℤ) : (zc X).X i ⟶ L.X i := kernel.ι _
  have hι (i : ℤ) : ι i ≫ P i = ι i := by
    change kernel.ι (𝟙 (L.X i) - P i) ≫ P i = kernel.ι _
    exact (sub_eq_zero.mp (by simpa [comp_sub] using
      (kernel.condition (𝟙 (L.X i) - P i)))).symm
  let π (i : ℤ) : L.X i ⟶ (zc X).X i :=
    kernel.lift _ (P i) (by simp [comp_sub, PP])
  have hπ (i : ℤ) : π i ≫ ι i = P i := kernel.lift_ι _ _ _
  let f : zc X ⟶ L :=
    { f := ι
      comm' := by
        intro i j hij
        change ι i ≫ L.d i j = 0 ≫ ι j
        change i + 1 = j at hij
        subst j
        rw [← hι i, Category.assoc, Pd, comp_zero, zero_comp] }
  let g : L ⟶ zc X :=
    { f := π
      comm' := by
        intro i j hij
        change π i ≫ 0 = L.d i j ≫ π j
        have e : j - 1 = i := by
          change i + 1 = j at hij
          lia
        let : Mono (ι j) := by change Mono (kernel.ι _); infer_instance
        apply (cancel_mono (ι j)).mp
        rw [comp_zero, zero_comp, Category.assoc, hπ]
        exact (e ▸ dP j).symm }
  have hfg : f ≫ g = 𝟙 (zc X) := by
    apply HomologicalComplex.Hom.ext
    funext i
    change ι i ≫ π i = 𝟙 _
    let : Mono (ι i) := by change Mono (kernel.ι _); infer_instance
    apply (cancel_mono (ι i)).mp
    simp [hπ, hι]
  let s (i j : ℤ) : L.X i ⟶ L.X j :=
    if (ComplexShape.up ℤ).Rel j i then R i ≫ b j i else 0
  have hom : Homotopy (𝟙 L) (g ≫ f) :=
    { hom := s
      zero := by intro i j hij; exact if_neg hij
      comm := by
        intro i
        have hn : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
        have hp : (ComplexShape.up ℤ).Rel (i - 1) i :=
          show i - 1 + 1 = i by lia
        have hn' := dR i (i + 1)
        rw [dNext_eq s hn, prevD_eq s hp]
        change 𝟙 _ = _ + _ + π i ≫ ι i
        rw [hπ]
        simp only [s, if_pos hn, if_pos hp, ← Category.assoc, hn']
        rw [Category.assoc (R i) (b (i - 1) i)]
        change 𝟙 _ = L.d i (i + 1) ≫ b i (i + 1) + R i ≫ B i + P i
        dsimp only [P, R]
        abel }
  exact ⟨X, ⟨HomotopyCategory.isoOfHomotopyEquiv
    ⟨f, g, hfg ▸ Homotopy.refl _, hom.symm⟩⟩⟩

instance : incl.EssSurj where
  mem_essImage Z := by
    obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
    exact graded_model L

lemma graded_section {X Y : G} (f : X ⟶ Y) [Epi f] :
    ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y := by
  have h (i : Discrete ℤ) := (NatTrans.epi_iff_epi_app f).mp (inferInstance : Epi f) i
  choose s hs using fun i => @base_section _ _ (f.app i) (h i)
  exact ⟨Discrete.natTrans s, NatTrans.ext (funext hs)⟩

instance : incl.IsEquivalence where

def scalar : V := equivV.inverse.obj (FGModuleCat.of ℚ ℚ)

instance : toModule.Additive := by unfold toModule; infer_instance

lemma scalar_nonzero : (𝟙 scalar : scalar ⟶ scalar) ≠ 0 := by
  intro h
  have z : (𝟙 (toModule.obj scalar) : _ ⟶ _) = 0 := by
    simpa using congrArg (fun f : scalar ⟶ scalar => toModule.map f) h
  let e : toModule.obj scalar ≅ ModuleCat.of ℚ ℚ :=
    (forget₂ Fd (ModuleCat.{0} ℚ)).mapIso (equivV.counitIso.app (FGModuleCat.of ℚ ℚ))
  have hz : (𝟙 (ModuleCat.of ℚ ℚ) : _ ⟶ _) = 0 := calc
    _ = e.inv ≫ 𝟙 _ ≫ e.hom := by simp
    _ = 0 := by rw [z]; simp
  have hh := congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f.hom (1 : ℚ)) hz
  change (1 : ℚ) = 0 at hh
  exact one_ne_zero hh

lemma nonzero_shift : ∃ (X : K) (f : X ⟶ X⟦(1 : ℤ)⟧), f ≠ 0 := by
  let L : C := zc (Discrete.functor (fun _ => scalar))
  let M : C := L⟦(1 : ℤ)⟧
  have hL (i j : ℤ) : L.d i j = 0 := rfl
  have hM (i j : ℤ) : M.d i j = 0 := by
    change ((shiftFunctor C (1 : ℤ)).obj L).d i j = 0
    rw [CochainComplex.shiftFunctor_obj_d', hL, smul_zero]
    rfl
  let f : L ⟶ M :=
    { f := fun _ => 𝟙 scalar
      comm' := by
        intro i j _
        rw [hL, hM]
        change (𝟙 scalar) ≫ 0 = 0 ≫ (𝟙 scalar)
        simp }
  have eq : (Q.obj L)⟦(1 : ℤ)⟧ = Q.obj M :=
    HomotopyCategory.shift_quotient_obj L 1
  refine ⟨Q.obj L, Q.map f ≫ eqToHom eq.symm, ?_⟩
  intro hz
  have hz' : Q.map f = 0 := (cancel_mono (eqToHom eq.symm)).mp (by simpa using hz)
  obtain ⟨hom⟩ := (HomotopyCategory.quotient_map_eq_zero_iff f).mp hz'
  have hf := homotopy_zero_d hL hM hom
  apply scalar_nonzero
  exact congrArg (fun g : L ⟶ M => g.f 0) hf

universe u v

local instance : Category.{0} (ULift.{u} K) := uliftCategory K

abbrev T := ULiftHom.{v} (ULift.{u} K)

def equivT : K ≌ T.{u,v} := ULiftHomULiftCategory.equiv K

instance : Preadditive T.{u,v} :=
  Preadditive.ofFullyFaithful equivT.fullyFaithfulInverse

instance : equivT.{u,v}.inverse.Additive :=
  equivT.fullyFaithfulInverse.additive_ofFullyFaithful

instance : equivT.{u,v}.functor.Additive := by
  let : equivT.{u,v}.symm.functor.Additive := inferInstanceAs equivT.{u,v}.inverse.Additive
  exact equivT.{u,v}.symm.inverse_additive

instance : HasZeroObject T.{u,v} := equivT.functor.hasZeroObject_of_additive

abbrev W := MorphismProperty.isomorphisms K

instance : equivT.{u,v}.functor.IsLocalization W := by
  exact Functor.IsLocalization.of_equivalence_target (𝟭 K) W equivT.functor equivT
    (Functor.leftUnitor _)

instance : W.HasLeftCalculusOfFractions :=
  Adjunction.id.hasLeftCalculusOfFractions'

instance : W.IsCompatibleWithShift ℤ where
  condition n := by
    ext X Y f
    change IsIso ((shiftFunctor K n).map f) ↔ IsIso f
    exact ⟨fun h => isIso_of_reflects_iso f (shiftFunctor K n), fun h => inferInstance⟩

instance : W.IsCompatibleWithTriangulation := by
  constructor
  intro T₁ T₂ h₁ h₂ a b ha hb hab
  obtain ⟨c, hc, hc'⟩ := complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b hab
  let m : T₁ ⟶ T₂ := ⟨a, b, c, hab, hc, hc'⟩
  exact ⟨c, isIso₃_of_isIso₁₂ m h₁ h₂ ha hb, hc, hc'⟩

instance : HasShift T.{u,v} ℤ := HasShift.localized equivT.functor W ℤ

instance : equivT.{u,v}.functor.CommShift ℤ := Functor.CommShift.localized equivT.functor W ℤ

instance (n : ℤ) : (shiftFunctor T.{u,v} n).Additive := by
  have := Functor.additive_of_iso (equivT.functor.commShiftIso n)
  exact equivT.functor.additive_of_full_essSurj_comp _

instance : Pretriangulated T.{u,v} :=
  Triangulated.Localization.pretriangulated equivT.functor W

instance : equivT.{u,v}.functor.IsTriangulated :=
  Triangulated.Localization.isTriangulated_functor equivT.functor W

instance : IsTriangulated T.{u,v} :=
  Triangulated.Localization.isTriangulated equivT.functor W

def toGraded : T.{u,v} ⥤ G := equivT.inverse ⋙ incl.inv

instance : toGraded.{u,v}.IsEquivalence := by unfold toGraded; infer_instance

instance : HasFiniteLimits T.{u,v} :=
  ⟨fun _ _ => Adjunction.hasLimitsOfShape_of_equivalence toGraded⟩

instance : Abelian T.{u,v} := abelianOfEquivalence toGraded

lemma lifted_section {X Y : T.{u,v}} (f : X ⟶ Y) [Epi f] :
    ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y := by
  obtain ⟨s, hs⟩ := graded_section (toGraded.map f)
  refine ⟨toGraded.preimage s, toGraded.map_injective ?_⟩
  simpa using hs

lemma admissible : IsAdmissible T.{u,v} (𝟭 T.{u,v}) := by
  intro S hs
  change ∃ δ, Triangle.mk S.f S.g δ ∈ distinguishedTriangles
  have := hs.epi_g
  obtain ⟨s, h⟩ := lifted_section S.g
  let sp := ShortComplex.Splitting.ofExactOfSection S hs.exact s h hs.mono_f
  let e : S.X₂ ≅ S.X₁ ⊞ S.X₃ :=
    { hom := biprod.lift sp.r S.g
      inv := biprod.desc S.f sp.s
      hom_inv_id := by rw [biprod.lift_desc]; exact sp.id
      inv_hom_id := by
        apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
          simp [sp.f_r, sp.s_g, sp.s_r, S.zero] }
  refine ⟨0, isomorphic_distinguished _ (binaryBiproductTriangle_distinguished S.X₁ S.X₃) _
    (Triangle.isoMk _ _ (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_)⟩
  · change S.f ≫ biprod.lift sp.r S.g = 𝟙 _ ≫ biprod.inl
    apply biprod.hom_ext <;> simp [sp.f_r, S.zero]
  · change S.g ≫ 𝟙 _ = biprod.lift sp.r S.g ≫ biprod.snd
    simp
  · change (0 : S.X₃ ⟶ S.X₁⟦(1 : ℤ)⟧) ≫ (shiftFunctor T (1 : ℤ)).map (𝟙 S.X₁) =
      𝟙 S.X₃ ≫ 0
    rw [zero_comp, comp_zero]

lemma stable : IsStableUnderExtension T.{u,v} (𝟭 T.{u,v}) := by
  intro X Y Z f g h hh
  exact ⟨Z, ⟨Iso.refl Z⟩⟩

lemma lifted_nonzero_shift : ∃ (X : T.{u,v}) (f : X ⟶ X⟦(1 : ℤ)⟧), f ≠ 0 := by
  obtain ⟨X, f, hf⟩ := nonzero_shift
  let e := (equivT.{u,v}.functor.commShiftIso (1 : ℤ)).app X
  refine ⟨equivT.functor.obj X, equivT.functor.map f ≫ e.hom, ?_⟩
  intro hz
  have hm : equivT.functor.map f = 0 := (cancel_mono e.hom).mp (by simpa using hz)
  exact hf (equivT.functor.map_injective (by simpa using hm))

end

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260700.main) := by
  intro h
  obtain ⟨X, f, hf⟩ := OMA_Helpers.lifted_nonzero_shift
  obtain ⟨φ, ψ, hφ, _, _, _, hbij, _⟩ := h OMA_Helpers.T OMA_Helpers.T
    (𝟭 OMA_Helpers.T) OMA_Helpers.admissible OMA_Helpers.stable X X
  obtain ⟨a, ha⟩ := hbij.surjective f
  revert ha
  refine Quot.inductionOn a ?_
  intro e he
  have mem := hφ e
  change Triangle.mk e.f e.g (φ (Quot.mk _ e)) ∈ distinguishedTriangles at mem
  have hg := comp_distTriang_mor_zero₂₃ _ mem
  have : Epi e.g := e.shortExact.epi_g
  change e.g ≫ φ (Quot.mk _ e) = 0 at hg
  rw [he] at hg
  exact hf ((cancel_epi e.g).mp (by simpa using hg))
