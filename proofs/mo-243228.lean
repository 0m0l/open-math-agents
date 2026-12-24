import OMAStatements.S_mo_243228
import Mathlib
-- Credit: @pankajarm
open CategoryTheory MonoidalCategory BraidedCategory
open OMA.S_mo_243228

namespace X151w3A

theorem coend_ext {V : Type*} [Category V] [MonoidalCategory V]
    {X : SimplexCategoryᵒᵖ ⥤ V} {D : SimplexCategory ⥤ V} {W Z : V}
    {c : TensorCowedge X D W} (hc : IsTensorCoend c) (f g : W ⟶ Z)
    (h : ∀ n, c.ι n ≫ f = c.ι n ≫ g) : f = g := by
  let c' : TensorCowedge X D Z :=
    { ι := fun n => c.ι n ≫ f
      dinatural := fun {m n} u => by
        rw [← Category.assoc, c.dinatural u, Category.assoc] }
  obtain ⟨d, _, hu⟩ := hc Z c'
  exact (hu f (fun n => rfl)).trans (hu g (fun n => (h n).symm)).symm

theorem tau_spec {V₁ V₂ : Type*} [Category V₁] [Category V₂]
    [MonoidalCategory V₁] [MonoidalCategory V₂]
    {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
    (F : V₁ ⥤ V₂) [F.LaxMonoidal] (φ : D₁ ⋙ F ≅ D₂)
    (R₁ : RealizationData D₁) (R₂ : RealizationData D₂) (X : SimplexCategoryᵒᵖ ⥤ V₁)
    (n : SimplexCategory) :
    (R₂.ι (X ⋙ F)).ι n ≫ (comparisonNatTrans F φ R₁ R₂).app X =
      (F.obj (X.obj (Opposite.op n)) ◁ φ.inv.app n) ≫
      Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (D₁.obj n) ≫
      F.map ((R₁.ι X).ι n) :=
  (Classical.choose_spec (R₂.isCoend (X ⋙ F) (F.obj (R₁.R.obj X))
    (comparisonCowedge F φ R₁ X))).1 n

theorem tau_w {V₁ V₂ : Type*} [Category V₁] [Category V₂]
    [MonoidalCategory V₁] [MonoidalCategory V₂]
    {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
    (F : V₁ ⥤ V₂) [F.LaxMonoidal] (φ : D₁ ⋙ F ≅ D₂)
    (R₁ : RealizationData D₁) (R₂ : RealizationData D₂) (X : SimplexCategoryᵒᵖ ⥤ V₁)
    (n : SimplexCategory) {Z : V₂} (h : F.obj (R₁.R.obj X) ⟶ Z) :
    (R₂.ι (((Functor.whiskeringRight SimplexCategoryᵒᵖ V₁ V₂).obj F).obj X)).ι n ≫
      (comparisonNatTrans F φ R₁ R₂).app X ≫ h =
      (F.obj (X.obj (Opposite.op n)) ◁ φ.inv.app n) ≫
      Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (D₁.obj n) ≫
      F.map ((R₁.ι X).ι n) ≫ h := by
  rw [← Category.assoc]
  erw [tau_spec F φ R₁ R₂ X n]
  simp only [Category.assoc]

theorem tau_w0 {V₁ V₂ : Type*} [Category V₁] [Category V₂]
    [MonoidalCategory V₁] [MonoidalCategory V₂]
    {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
    (F : V₁ ⥤ V₂) [F.LaxMonoidal] (φ : D₁ ⋙ F ≅ D₂)
    (R₁ : RealizationData D₁) (R₂ : RealizationData D₂) (X : SimplexCategoryᵒᵖ ⥤ V₁)
    (n : SimplexCategory) :
    (R₂.ι (((Functor.whiskeringRight SimplexCategoryᵒᵖ V₁ V₂).obj F).obj X)).ι n ≫
      (comparisonNatTrans F φ R₁ R₂).app X =
      (F.obj (X.obj (Opposite.op n)) ◁ φ.inv.app n) ≫
      Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (D₁.obj n) ≫
      F.map ((R₁.ι X).ι n) := tau_spec F φ R₁ R₂ X n

theorem map_ι_assoc' {V : Type*} [Category V] [MonoidalCategory V]
    {D : SimplexCategory ⥤ V} (R : RealizationData D)
    {X Y : SimplexCategoryᵒᵖ ⥤ V} (α : X ⟶ Y) (n : SimplexCategory) {Z : V}
    (h : R.R.obj Y ⟶ Z) :
    (R.ι X).ι n ≫ R.R.map α ≫ h = (α.app (Opposite.op n) ▷ D.obj n) ≫ (R.ι Y).ι n ≫ h := by
  rw [← Category.assoc, R.map_ι, Category.assoc]

open Functor.LaxMonoidal in
theorem gen_unit {V₁ V₂ : Type*} [Category V₁] [Category V₂]
    [MonoidalCategory V₁] [MonoidalCategory V₂]
    (F : V₁ ⥤ V₂) [F.LaxMonoidal] {E₁ M : V₁} {E₂ : V₂}
    (u₁ : E₁ ⟶ 𝟙_ V₁) (u₂ : E₂ ⟶ 𝟙_ V₂) (p : E₂ ⟶ F.obj E₁)
    (hp : p ≫ F.map u₁ = u₂ ≫ ε F) (e : 𝟙_ V₁ ⟶ M) :
    (ε F ▷ E₂) ≫ (F.obj (𝟙_ V₁) ◁ p) ≫ μ F (𝟙_ V₁) E₁ ≫
      F.map ((𝟙_ V₁ ◁ u₁) ≫ (λ_ _).hom ≫ e) =
    (𝟙_ V₂ ◁ u₂) ≫ (λ_ _).hom ≫ ε F ≫ F.map e := by
  rw [F.map_comp, ← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hp,
    MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, F.map_comp, ← left_unitality_assoc,
    ← leftUnitor_naturality_assoc]

open Functor.LaxMonoidal in
theorem gen_tensor {V₁ V₂ : Type*} [Category V₁] [Category V₂]
    [MonoidalCategory V₁] [MonoidalCategory V₂]
    [SymmetricCategory V₁] [SymmetricCategory V₂]
    (F : V₁ ⥤ V₂) [F.LaxBraided] {A B E₁ P Q M : V₁} {E₂ : V₂}
    (c₁ : E₁ ⟶ E₁ ⊗ E₁) (c₂ : E₂ ⟶ E₂ ⊗ E₂) (p : E₂ ⟶ F.obj E₁)
    (hp : p ≫ F.map c₁ = c₂ ≫ (p ⊗ₘ p) ≫ μ F E₁ E₁)
    (i₁ : A ⊗ E₁ ⟶ P) (i₂ : B ⊗ E₁ ⟶ Q) (m : P ⊗ Q ⟶ M) :
    (μ F A B ▷ E₂) ≫ (F.obj (A ⊗ B) ◁ p) ≫ μ F (A ⊗ B) E₁ ≫
      F.map (((A ⊗ B) ◁ c₁) ≫ tensorμ A B E₁ E₁ ≫ (i₁ ⊗ₘ i₂) ≫ m) =
    ((F.obj A ⊗ F.obj B) ◁ c₂) ≫ tensorμ (F.obj A) (F.obj B) E₂ E₂ ≫
      (((F.obj A ◁ p) ≫ μ F A E₁ ≫ F.map i₁) ⊗ₘ ((F.obj B ◁ p) ≫ μ F B E₁ ≫ F.map i₂)) ≫
      μ F P Q ≫ F.map m := by
  rw [F.map_comp, ← μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hp,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, ← tensorHom_def_assoc, F.map_comp,
    ← tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc, tensorμ_natural_right_assoc]
  simp only [← tensorHom_comp_tensorHom, Category.assoc, F.map_comp]
  rw [μ_natural_assoc]

open Functor.LaxMonoidal in
theorem gen_tensor' {V₁ V₂ : Type*} [Category V₁] [Category V₂]
    [MonoidalCategory V₁] [MonoidalCategory V₂]
    [SymmetricCategory V₁] [SymmetricCategory V₂]
    (F : V₁ ⥤ V₂) [F.LaxBraided] {A B E₁ P Q M : V₁} {E₂ : V₂}
    (c₁ : E₁ ⟶ E₁ ⊗ E₁) (c₂ : E₂ ⟶ E₂ ⊗ E₂) (p : E₂ ⟶ F.obj E₁)
    (hp : p ≫ F.map c₁ = c₂ ≫ (p ⊗ₘ p) ≫ μ F E₁ E₁)
    (i₁ : A ⊗ E₁ ⟶ P) (i₂ : B ⊗ E₁ ⟶ Q) (m : P ⊗ Q ⟶ M)
    {S T : V₂} (j₁ : F.obj A ⊗ E₂ ⟶ S) (j₂ : F.obj B ⊗ E₂ ⟶ T)
    (t₁ : S ⟶ F.obj P) (t₂ : T ⟶ F.obj Q)
    (h₁ : j₁ ≫ t₁ = (F.obj A ◁ p) ≫ μ F A E₁ ≫ F.map i₁)
    (h₂ : j₂ ≫ t₂ = (F.obj B ◁ p) ≫ μ F B E₁ ≫ F.map i₂) :
    (μ F A B ▷ E₂) ≫ (F.obj (A ⊗ B) ◁ p) ≫ μ F (A ⊗ B) E₁ ≫
      F.map ((((A ⊗ B) ◁ c₁) ≫ tensorμ A B E₁ E₁ ≫ (i₁ ⊗ₘ i₂)) ≫ m) =
    (((F.obj A ⊗ F.obj B) ◁ c₂) ≫ tensorμ (F.obj A) (F.obj B) E₂ E₂ ≫ (j₁ ⊗ₘ j₂)) ≫
      (t₁ ⊗ₘ t₂) ≫ μ F P Q ≫ F.map m := by
  have G := gen_tensor F c₁ c₂ p hp i₁ i₂ m
  rw [← h₁, ← h₂, ← tensorHom_comp_tensorHom] at G
  simp only [Category.assoc] at G ⊢
  exact G

theorem iota_unit {V : Type*} [Category V] [MonoidalCategory V] [SymmetricCategory V]
    {D : SimplexCategory ⥤ V} (C : CosimplicialComonoid D)
    (R : RealizationData D) [R.R.Monoidal] (h : IsInducedOplax C R) (n : SimplexCategory) :
    (R.ι (𝟙_ (SimplexCategoryᵒᵖ ⥤ V))).ι n =
      (𝟙_ V ◁ C.counit.app n) ≫ (λ_ (𝟙_ V)).hom ≫ Functor.LaxMonoidal.ε R.R := by
  rw [← Category.assoc, ← h.eta_spec n, Category.assoc, Functor.Monoidal.η_ε, Category.comp_id]

theorem part1 {V₁ V₂ : Type*} [Category V₁] [Category V₂]
      [MonoidalCategory V₁] [MonoidalCategory V₂]
      [SymmetricCategory V₁] [SymmetricCategory V₂]
      {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
      (C₁ : CosimplicialComonoid D₁) (C₂ : CosimplicialComonoid D₂)
      (R₁ : RealizationData D₁) (R₂ : RealizationData D₂)
      [R₁.R.Monoidal] [R₂.R.Monoidal]
      (h₁ : IsInducedOplax C₁ R₁) (h₂ : IsInducedOplax C₂ R₂)
      (F : V₁ ⥤ V₂) [F.LaxBraided] (φ : D₁ ⋙ F ≅ D₂)
      (hc : ComonoidCompat F φ C₁ C₂) :
      NatTrans.IsMonoidal (comparisonNatTrans F φ R₁ R₂) := by
  constructor
  · rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε]
    suffices H : R₂.R.map (Functor.LaxMonoidal.ε ((Functor.whiskeringRight SimplexCategoryᵒᵖ V₁ V₂).obj F)) ≫
        (comparisonNatTrans F φ R₁ R₂).app (𝟙_ _) =
        Functor.OplaxMonoidal.η R₂.R ≫ Functor.LaxMonoidal.ε F ≫ F.map (Functor.LaxMonoidal.ε R₁.R) by
      rw [Category.assoc, H, Functor.Monoidal.ε_η_assoc]
    apply coend_ext (R₂.isCoend _)
    intro n
    rw [map_ι_assoc', tau_w0]
    erw [reassoc_of% (h₂.eta_spec n)]
    rw [Functor.LaxMonoidal.whiskeringRight_ε_app]
    erw [iota_unit C₁ R₁ h₁ n]
    exact gen_unit F _ _ _ (hc.counit_compat n) _
  · intro X Y
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    suffices H : R₂.R.map (Functor.LaxMonoidal.μ ((Functor.whiskeringRight SimplexCategoryᵒᵖ V₁ V₂).obj F) X Y) ≫
        (comparisonNatTrans F φ R₁ R₂).app (X ⊗ Y) =
        Functor.OplaxMonoidal.δ R₂.R _ _ ≫ ((comparisonNatTrans F φ R₁ R₂).app X ⊗ₘ
          (comparisonNatTrans F φ R₁ R₂).app Y) ≫
          Functor.LaxMonoidal.μ F _ _ ≫ F.map (Functor.LaxMonoidal.μ R₁.R X Y) by
      rw [Category.assoc, H, Functor.Monoidal.μ_δ_assoc]
    apply coend_ext (R₂.isCoend _)
    intro n
    rw [map_ι_assoc', tau_w0, Functor.LaxMonoidal.whiskeringRight_μ_app]
    have hι : (R₁.ι (X ⊗ Y)).ι n = (R₁.ι (X ⊗ Y)).ι n ≫ Functor.OplaxMonoidal.δ R₁.R X Y ≫
        Functor.LaxMonoidal.μ R₁.R X Y := by rw [Functor.Monoidal.δ_μ, Category.comp_id]
    rw [hι, ← Category.assoc ((R₁.ι (X ⊗ Y)).ι n), h₁.delta_spec X Y n]
    erw [reassoc_of% (h₂.delta_spec (X ⋙ F) (Y ⋙ F) n)]
    exact gen_tensor' F (C₁.comul.app n) (C₂.comul.app n) (φ.inv.app n)
      (hc.comul_compat n) ((R₁.ι X).ι n) ((R₁.ι Y).ι n) (Functor.LaxMonoidal.μ R₁.R X Y)
      _ _ _ _ (tau_w0 F φ R₁ R₂ X n) (tau_w0 F φ R₁ R₂ Y n)

/-- The cosimplicial set `n ↦ Hom([0], n) × Bool`. -/
def Dcs : SimplexCategory ⥤ Type where
  obj n := (SimplexCategory.mk 0 ⟶ n) × Bool
  map f := TypeCat.ofHom (fun p => (p.1 ≫ f, p.2))
  map_id _ := by ext p <;> rfl
  map_comp _ _ := by ext p <;> rfl

def Rfun : (SimplexCategoryᵒᵖ ⥤ Type) ⥤ Type where
  obj X := X.obj (Opposite.op (SimplexCategory.mk 0)) × Bool
  map α := TypeCat.ofHom (fun p => (α.app _ p.1, p.2))
  map_id _ := by ext p <;> rfl
  map_comp _ _ := by ext p <;> rfl

def cw (X : SimplexCategoryᵒᵖ ⥤ Type) : TensorCowedge X Dcs (Rfun.obj X) where
  ι n := TypeCat.ofHom (fun p => (X.map p.2.1.op p.1, p.2.2))
  dinatural f := by
    ext p
    show (X.map p.2.1.op (X.map f.op p.1), p.2.2) = (X.map (p.2.1 ≫ f).op p.1, p.2.2)
    rw [op_comp, Functor.map_comp_apply]

theorem cw_coend (X : SimplexCategoryᵒᵖ ⥤ Type) : IsTensorCoend (cw X) := by
  intro Z c'
  refine ⟨TypeCat.ofHom (fun p => c'.ι (SimplexCategory.mk 0) (p.1, (𝟙 _, p.2))), ?_, ?_⟩
  · intro n
    ext p
    have := congrArg (fun g => g (p.1, (𝟙 _, p.2.2))) (c'.dinatural p.2.1)
    exact this.trans (congrArg (c'.ι n) (by
      show (p.1, (𝟙 _ ≫ p.2.1, p.2.2)) = p
      rw [Category.id_comp]; rfl))
  · intro g hg
    ext p
    have := congrArg (fun h => h (p.1, (𝟙 (SimplexCategory.mk 0), p.2))) (hg (SimplexCategory.mk 0))
    refine Eq.trans ?_ this
    show g p = g (X.map (𝟙 _).op p.1, p.2)
    rw [op_id, Functor.map_id_apply]; rfl

def Rdata : RealizationData Dcs where
  R := Rfun
  ι := cw
  isCoend := cw_coend
  map_ι {X Y} α n := by
    ext p
    show (α.app _ (X.map p.2.1.op p.1), p.2.2) = (Y.map p.2.1.op (α.app _ p.1), p.2.2)
    rw [NatTrans.naturality_apply]

instance Rlax : Rdata.R.LaxMonoidal where
  ε := TypeCat.ofHom (fun _ => (PUnit.unit, false))
  μ X Y := TypeCat.ofHom (fun p => ((p.1.1, p.2.1), xor p.1.2 p.2.2))
  μ_natural_left f X' := by ext p; rfl
  μ_natural_right X' f := by ext p; rfl
  associativity X Y Z := by
    ext p
    show (_, xor (xor p.1.1.2 p.1.2.2) p.2.2) = (_, xor p.1.1.2 (xor p.1.2.2 p.2.2))
    rw [Bool.xor_assoc]; rfl
  left_unitality X := by
    ext p
    show p.2 = (_, xor false p.2.2)
    rw [Bool.false_xor]; rfl
  right_unitality X := by
    ext p
    show p.1 = (_, xor p.1.2 false)
    rw [Bool.xor_false]; rfl

def flipIso : Dcs ⋙ 𝟭 Type ≅ Dcs :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun p => (p.1, !p.2)
      invFun := fun p => (p.1, !p.2)
      left_inv := fun p => Prod.ext rfl (Bool.not_not _)
      right_inv := fun p => Prod.ext rfl (Bool.not_not _) })
    (fun f => by ext p; rfl)

theorem part2 : ∃ (D : SimplexCategory ⥤ Type) (R : RealizationData D) (_ : R.R.LaxMonoidal)
      (φ : D ⋙ 𝟭 Type ≅ D),
      ¬ NatTrans.IsMonoidal (comparisonNatTrans (𝟭 Type) φ R R) := by
  refine ⟨Dcs, Rdata, Rlax, flipIso, ?_⟩
  intro h
  have hu := h.unit
  have key : ∀ (X : SimplexCategoryᵒᵖ ⥤ Type) (x : X.obj (Opposite.op (SimplexCategory.mk 0)))
      (b : Bool), (((comparisonNatTrans (𝟭 Type) flipIso Rdata Rdata).app X) (x, b)).2 = !b := by
    intro X x b
    have := congrArg (fun g => (g (x, (𝟙 (SimplexCategory.mk 0), b))).2)
      (tau_spec (𝟭 Type) flipIso Rdata Rdata X (SimplexCategory.mk 0))
    have hx : ((cw X).ι (SimplexCategory.mk 0)) (x, (𝟙 (SimplexCategory.mk 0), b)) = (x, b) := by
      show (X.map (𝟙 _).op x, b) = (x, b)
      rw [op_id, Functor.map_id_apply]
    exact (congrArg (fun q => (((comparisonNatTrans (𝟭 Type) flipIso Rdata Rdata).app X) q).2)
      hx.symm).trans this
  have h1 : ((Functor.LaxMonoidal.ε
      (((Functor.whiskeringRight SimplexCategoryᵒᵖ Type Type).obj (𝟭 Type)) ⋙ Rdata.R) ≫
        (comparisonNatTrans (𝟭 Type) flipIso Rdata Rdata).app (𝟙_ _)) PUnit.unit).2 = true := by
    rw [Functor.LaxMonoidal.comp_ε]
    exact key _ _ false
  have h2 : ((Functor.LaxMonoidal.ε (Rdata.R ⋙ 𝟭 Type)) PUnit.unit).2 = false := by
    rw [Functor.LaxMonoidal.comp_ε]; rfl
  rw [hu, h2] at h1
  exact Bool.false_ne_true h1

theorem cart_compat {V₁ V₂ : Type*} [Category V₁] [Category V₂]
      [CartesianMonoidalCategory V₁] [CartesianMonoidalCategory V₂]
      {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
      (F : V₁ ⥤ V₂) [F.LaxMonoidal] (φ : D₁ ⋙ F ≅ D₂)
      (hu : ∀ Z : V₂, Subsingleton (Z ⟶ F.obj (𝟙_ V₁)))
      (hp : ∀ (A B : V₁),
        (∀ {Z : V₂} (u v : Z ⟶ F.obj (A ⊗ B)),
          u ≫ F.map (CartesianMonoidalCategory.fst A B) =
            v ≫ F.map (CartesianMonoidalCategory.fst A B) →
          u ≫ F.map (CartesianMonoidalCategory.snd A B) =
            v ≫ F.map (CartesianMonoidalCategory.snd A B) →
          u = v) ∧
        Functor.LaxMonoidal.μ F A B ≫ F.map (CartesianMonoidalCategory.fst A B) =
          CartesianMonoidalCategory.fst (F.obj A) (F.obj B) ∧
        Functor.LaxMonoidal.μ F A B ≫ F.map (CartesianMonoidalCategory.snd A B) =
          CartesianMonoidalCategory.snd (F.obj A) (F.obj B)) :
      ComonoidCompat F φ (cartesianComonoid D₁) (cartesianComonoid D₂) where
  counit_compat n := (hu _).elim _ _
  comul_compat n := by
    obtain ⟨hext, hfst, hsnd⟩ := hp (D₁.obj n) (D₁.obj n)
    apply hext
    · show (φ.inv.app n ≫ F.map (CartesianMonoidalCategory.lift (𝟙 (D₁.obj n)) (𝟙 (D₁.obj n)))) ≫
          F.map (CartesianMonoidalCategory.fst _ _) =
        (CartesianMonoidalCategory.lift (𝟙 (D₂.obj n)) (𝟙 (D₂.obj n)) ≫
          (φ.inv.app n ⊗ₘ φ.inv.app n) ≫ Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n)) ≫
          F.map (CartesianMonoidalCategory.fst _ _)
      rw [Category.assoc, Category.assoc, Category.assoc, hfst, ← F.map_comp]
      simp
    · show (φ.inv.app n ≫ F.map (CartesianMonoidalCategory.lift (𝟙 (D₁.obj n)) (𝟙 (D₁.obj n)))) ≫
          F.map (CartesianMonoidalCategory.snd _ _) =
        (CartesianMonoidalCategory.lift (𝟙 (D₂.obj n)) (𝟙 (D₂.obj n)) ≫
          (φ.inv.app n ⊗ₘ φ.inv.app n) ≫ Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n)) ≫
          F.map (CartesianMonoidalCategory.snd _ _)
      rw [Category.assoc, Category.assoc, Category.assoc, hsnd, ← F.map_comp]
      simp

end X151w3A

open X151w3A in
theorem OMA.solution : type_of% @OMA.S_mo_243228.main := by
  refine ⟨?_, part2, ?_⟩
  · intro V₁ V₂ _ _ _ _ _ _ D₁ D₂ C₁ C₂ R₁ R₂ _ _ h₁ h₂ F _ φ hc
    exact part1 C₁ C₂ R₁ R₂ h₁ h₂ F φ hc
  · intro V₁ V₂ _ _ _ _ _ _ D₁ D₂ R₁ R₂ _ _ h₁ h₂ F _ φ hu hp
    exact part1 _ _ R₁ R₂ h₁ h₂ F φ (cart_compat F φ hu hp)
