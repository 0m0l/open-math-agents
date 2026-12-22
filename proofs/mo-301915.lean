import OMAStatements.S_mo_301915

open CategoryTheory AlgebraicTopology Opposite OMA.S_mo_301915

namespace OMA.P_mo_301915

lemma chainMap_id (Z : SSet.{0}) : chainMap (𝟙 Z) = 𝟙 (chainComplex Z) := by
  simp [chainMap, chainComplex]

lemma chainMap_comp {Z₁ Z₂ Z₃ : SSet.{0}} (φ : Z₁ ⟶ Z₂) (ψ : Z₂ ⟶ Z₃) :
    chainMap (φ ≫ ψ) = chainMap φ ≫ chainMap ψ := by
  simp [chainMap, chainComplex]

lemma homologyMap_id (Z : SSet.{0}) (k : ℕ) :
    homologyMap (𝟙 Z) k = 𝟙 (homology Z k) := by
  simp [homologyMap, homology, chainMap_id]

lemma homologyMap_comp {Z₁ Z₂ Z₃ : SSet.{0}} (φ : Z₁ ⟶ Z₂) (ψ : Z₂ ⟶ Z₃) (k : ℕ) :
    homologyMap (φ ≫ ψ) k = homologyMap φ k ≫ homologyMap ψ k := by
  simp [homologyMap, homology, chainMap_comp, HomologicalComplex.homologyMap_comp]

lemma chainComplex_d10 (Z : SSet.{0}) :
    (chainComplex Z).d 1 0 =
      AddCommGrpCat.free.map (Z.map (SimplexCategory.δ 0).op) -
        AddCommGrpCat.free.map (Z.map (SimplexCategory.δ 1).op) := by
  change (AlternatingFaceMapComplex.obj (Z ⋙ AddCommGrpCat.free.{0})).d 1 0 = _
  rw [AlternatingFaceMapComplex.obj_d_eq]
  simp [Fin.sum_univ_two, SimplicialObject.δ]
  abel

lemma chainComplex_d21 (Z : SSet.{0}) :
    (chainComplex Z).d 2 1 =
      AddCommGrpCat.free.map (Z.map (SimplexCategory.δ 0).op) -
        AddCommGrpCat.free.map (Z.map (SimplexCategory.δ 1).op) +
        AddCommGrpCat.free.map (Z.map (SimplexCategory.δ 2).op) := by
  change (AlternatingFaceMapComplex.obj (Z ⋙ AddCommGrpCat.free.{0})).d 2 1 = _
  rw [AlternatingFaceMapComplex.obj_d_eq]
  simp [Fin.sum_univ_three, SimplicialObject.δ]
  abel

lemma chainComplex_d10_of (Z : SSet.{0}) (σ : Z.obj (op (SimplexCategory.mk 1))) :
    (chainComplex Z).d 1 0 (FreeAbelianGroup.of σ) =
      FreeAbelianGroup.of (Z.map (SimplexCategory.δ 0).op σ) -
        FreeAbelianGroup.of (Z.map (SimplexCategory.δ 1).op σ) := by
  rw [chainComplex_d10]
  change FreeAbelianGroup.map (Z.map (SimplexCategory.δ 0).op) (FreeAbelianGroup.of σ) -
    FreeAbelianGroup.map (Z.map (SimplexCategory.δ 1).op) (FreeAbelianGroup.of σ) = _
  rfl

lemma chainComplex_d21_of (Z : SSet.{0}) (σ : Z.obj (op (SimplexCategory.mk 2))) :
    (chainComplex Z).d 2 1 (FreeAbelianGroup.of σ) =
      FreeAbelianGroup.of (Z.map (SimplexCategory.δ 0).op σ) -
        FreeAbelianGroup.of (Z.map (SimplexCategory.δ 1).op σ) +
        FreeAbelianGroup.of (Z.map (SimplexCategory.δ 2).op σ) := by
  rw [chainComplex_d21]
  change FreeAbelianGroup.map (Z.map (SimplexCategory.δ 0).op) (FreeAbelianGroup.of σ) -
    FreeAbelianGroup.map (Z.map (SimplexCategory.δ 1).op) (FreeAbelianGroup.of σ) +
    FreeAbelianGroup.map (Z.map (SimplexCategory.δ 2).op) (FreeAbelianGroup.of σ) = _
  rfl

lemma down_prev_zero : (ComplexShape.down ℕ).prev 0 = 1 :=
  (ComplexShape.down ℕ).prev_eq' (by decide)

lemma down_next_zero : (ComplexShape.down ℕ).next 0 = 0 :=
  (ComplexShape.down ℕ).next_eq_self' 0 (fun k hk => Nat.succ_ne_zero k hk)

lemma down_prev_one : (ComplexShape.down ℕ).prev 1 = 2 :=
  (ComplexShape.down ℕ).prev_eq' (by decide)

lemma down_next_one : (ComplexShape.down ℕ).next 1 = 0 :=
  (ComplexShape.down ℕ).next_eq' (by decide)

lemma freeAbelianGroup_apply_eq_zero {α β : Type} [AddCommGroup β]
    (f : FreeAbelianGroup α →+ β) (h : ∀ a, f (FreeAbelianGroup.of a) = 0)
    (y : FreeAbelianGroup α) : f y = 0 := by
  induction y using FreeAbelianGroup.induction_on with
  | zero => exact map_zero f
  | of a => exact h a
  | neg a ih => rw [map_neg, ih, neg_zero]
  | add a b iha ihb => rw [map_add, iha, ihb, add_zero]

lemma homologyMap_injective_of_retract {Z₁ Z₂ : SSet.{0}} (φ : Z₁ ⟶ Z₂) (ψ : Z₂ ⟶ Z₁)
    (h : φ ≫ ψ = 𝟙 Z₁) (k : ℕ) : Function.Injective (homologyMap φ k) := by
  intro a b hab
  have hcomp : homologyMap φ k ≫ homologyMap ψ k = 𝟙 (homology Z₁ k) := by
    rw [← homologyMap_comp, h, homologyMap_id]
  have h1 := congrArg (homologyMap ψ k) hab
  simpa [← ConcreteCategory.comp_apply, hcomp] using h1

lemma homologyMap_surjective_of_section {Z₁ Z₂ : SSet.{0}} (φ : Z₁ ⟶ Z₂) (ψ : Z₂ ⟶ Z₁)
    (h : ψ ≫ φ = 𝟙 Z₂) (k : ℕ) : Function.Surjective (homologyMap φ k) := by
  intro b
  refine ⟨homologyMap ψ k b, ?_⟩
  have hcomp : homologyMap ψ k ≫ homologyMap φ k = 𝟙 (homology Z₂ k) := by
    rw [← homologyMap_comp, h, homologyMap_id]
  have h1 : (homologyMap ψ k ≫ homologyMap φ k) b = b := by
    rw [hcomp]
    rfl
  simpa [ConcreteCategory.comp_apply] using h1

def constHoriz (A : SSet.{0}) : BiSSet where
  obj _ := A
  map _ := 𝟙 A
  map_id _ := rfl
  map_comp _ _ := (Category.comp_id _).symm

def constHorizMap {A B : SSet.{0}} (g : A ⟶ B) : constHoriz A ⟶ constHoriz B where
  app _ := g
  naturality _ _ _ := by simp [constHoriz]

def diagIso (A : SSet.{0}) : diag (constHoriz A) ≅ A where
  hom :=
    { app := fun _ => 𝟙 _
      naturality := fun _ _ f => by simp [diag, constHoriz] }
  inv :=
    { app := fun _ => 𝟙 _
      naturality := fun _ _ f => by simp [diag, constHoriz] }
  hom_inv_id := by ext n x; rfl
  inv_hom_id := by ext n x; rfl

lemma diagMap_constHorizMap {A B : SSet.{0}} (g : A ⟶ B) :
    diagMap (constHorizMap g) ≫ (diagIso B).hom = (diagIso A).hom ≫ g := by
  ext m x
  rfl

lemma colMap_constHorizMap_homology_injective {A B : SSet.{0}} (g : A ⟶ B)
    (hret : ∀ n : ℕ, ∃ r : B.obj (op (SimplexCategory.mk n)) → A.obj (op (SimplexCategory.mk n)),
      ∀ x, r (g.app (op (SimplexCategory.mk n)) x) = x)
    (n k : ℕ) : Function.Injective (homologyMap (colMap (constHorizMap g) n) k) := by
  obtain ⟨r, hr⟩ := hret n
  let ψ : col (constHoriz B) n ⟶ col (constHoriz A) n :=
    { app := fun _ => TypeCat.ofHom r
      naturality := fun _ _ _ => by ext x; rfl }
  refine homologyMap_injective_of_retract (colMap (constHorizMap g) n) ψ ?_ k
  ext m x
  exact hr x

lemma colMap_constHorizMap_homology_surjective {A B : SSet.{0}} (g : A ⟶ B)
    (hsurj : ∀ n : ℕ, Function.Surjective (g.app (op (SimplexCategory.mk n))))
    (n k : ℕ) : Function.Surjective (homologyMap (colMap (constHorizMap g) n) k) := by
  obtain ⟨s, hs⟩ := (hsurj n).hasRightInverse
  let ψ : col (constHoriz B) n ⟶ col (constHoriz A) n :=
    { app := fun _ => TypeCat.ofHom s
      naturality := fun _ _ _ => by ext x; rfl }
  refine homologyMap_surjective_of_section (colMap (constHorizMap g) n) ψ ?_ k
  ext m x
  exact hs x

lemma homologyMap_injective_of_diag {A B : SSet.{0}} (g : A ⟶ B) (k : ℕ)
    (hinj : Function.Injective (homologyMap (diagMap (constHorizMap g)) k)) :
    Function.Injective (homologyMap g k) := by
  have hcomp : homologyMap g k =
      homologyMap (diagIso A).inv k ≫ homologyMap (diagMap (constHorizMap g)) k ≫
        homologyMap (diagIso B).hom k := by
    rw [← homologyMap_comp, ← homologyMap_comp, diagMap_constHorizMap,
      ← Category.assoc, (diagIso A).inv_hom_id, Category.id_comp]
  have hA : Function.Injective (homologyMap (diagIso A).inv k) :=
    homologyMap_injective_of_retract _ _ (diagIso A).inv_hom_id k
  have hB : Function.Injective (homologyMap (diagIso B).hom k) :=
    homologyMap_injective_of_retract _ _ (diagIso B).hom_inv_id k
  rw [hcomp]
  exact hB.comp (hinj.comp hA)

lemma homologyMap_surjective_of_diag {A B : SSet.{0}} (g : A ⟶ B) (k : ℕ)
    (hsurj : Function.Surjective (homologyMap (diagMap (constHorizMap g)) k)) :
    Function.Surjective (homologyMap g k) := by
  intro b
  obtain ⟨a, ha⟩ := hsurj (homologyMap (diagIso B).inv k b)
  refine ⟨homologyMap (diagIso A).hom k a, ?_⟩
  have h1 : homologyMap (diagIso A).hom k ≫ homologyMap g k =
      homologyMap (diagMap (constHorizMap g)) k ≫ homologyMap (diagIso B).hom k := by
    rw [← homologyMap_comp, ← homologyMap_comp, diagMap_constHorizMap]
  have h2 : homologyMap (diagIso B).inv k ≫ homologyMap (diagIso B).hom k =
      𝟙 (homology B k) := by
    rw [← homologyMap_comp, (diagIso B).inv_hom_id, homologyMap_id]
  have h3 : (homologyMap (diagIso A).hom k ≫ homologyMap g k) a = b := by
    rw [h1, ConcreteCategory.comp_apply, ha, ← ConcreteCategory.comp_apply, h2]
    rfl
  simpa [ConcreteCategory.comp_apply] using h3

def constBool : SSet.{0} where
  obj _ := Bool
  map _ := TypeCat.ofHom id
  map_id _ := rfl
  map_comp _ _ := rfl

def simplex1 : SSet.{0} where
  obj m := Fin (m.unop.len + 1) →o Fin 2
  map f := TypeCat.ofHom (fun σ => σ.comp f.unop.toOrderHom)
  map_id _ := by
    ext σ i
    rfl
  map_comp _ _ := by
    ext σ i
    rfl

def constZero (n : ℕ) : Fin (n + 1) →o Fin 2 := OrderHom.const _ 0

def constOne (n : ℕ) : Fin (n + 1) →o Fin 2 := OrderHom.const _ 1

def idSimplex1 : Fin 2 →o Fin 2 := OrderHom.id

def inclBoolSimplex1 : constBool ⟶ simplex1 where
  app m := TypeCat.ofHom (fun (b : Bool) => if b then constOne m.unop.len else constZero m.unop.len)
  naturality _ _ _ := by
    ext (b : Bool) i
    cases b <;> rfl

lemma not_injective_homologyMap_incl :
    ¬ Function.Injective (homologyMap inclBoolSimplex1 0) := by
  intro hinj
  let K := chainComplex constBool
  let L := chainComplex simplex1
  let SK := K.sc' 1 0 0
  let SL := L.sc' 1 0 0
  let φ : SK ⟶ SL :=
    (HomologicalComplex.shortComplexFunctor' AddCommGrpCat.{0} (ComplexShape.down ℕ) 1 0 0).map
      (chainMap inclBoolSimplex1)
  let eK : homology constBool 0 ≅ SK.homology :=
    ShortComplex.homologyMapIso (K.isoSc' 1 0 0 down_prev_zero down_next_zero)
  let eL : homology simplex1 0 ≅ SL.homology :=
    ShortComplex.homologyMapIso (L.isoSc' 1 0 0 down_prev_zero down_next_zero)
  have hcomm : homologyMap inclBoolSimplex1 0 ≫ eL.hom = eK.hom ≫ ShortComplex.homologyMap φ := by
    change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _ =
      ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    exact (HomologicalComplex.natIsoSc' AddCommGrpCat.{0} (ComplexShape.down ℕ) 1 0 0
      down_prev_zero down_next_zero).hom.naturality (chainMap inclBoolSimplex1)
  let x : FreeAbelianGroup Bool := FreeAbelianGroup.of true - FreeAbelianGroup.of false
  have hx : SK.g x = 0 := by
    have hg : SK.g = 0 := K.shape 0 0 (by decide)
    rw [hg]
    rfl
  let c : SK.cycles := SK.abCyclesIso.inv ⟨x, hx⟩
  let a' : SK.homology := SK.homologyπ c
  have ha'_ne : a' ≠ 0 := by
    intro ha0
    have hq : SK.abHomologyIso.hom a' = 0 := by
      rw [ha0]
      exact map_zero _
    have hq' : SK.abHomologyIso.hom a' = QuotientAddGroup.mk ⟨x, hx⟩ := by
      have hcomp : SK.abLeftHomologyData.cyclesIso.inv ≫ SK.homologyπ ≫
          SK.abLeftHomologyData.homologyIso.hom = SK.abLeftHomologyData.π := by
        rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom, Iso.inv_hom_id_assoc]
      have hval := ConcreteCategory.congr_hom hcomp ⟨x, hx⟩
      exact hval
    rw [hq', QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range] at hq
    obtain ⟨y, hy⟩ := hq
    have hfy : SK.f y = x := congrArg Subtype.val hy
    have hf0 : SK.f = 0 := by
      change K.d 1 0 = 0
      rw [chainComplex_d10]
      change AddCommGrpCat.free.map (𝟙 _) - AddCommGrpCat.free.map (𝟙 _) = 0
      exact sub_self _
    rw [hf0] at hfy
    have hx0 : x = 0 := hfy.symm
    let eval : FreeAbelianGroup Bool →+ ℤ := FreeAbelianGroup.lift (fun b => if b then 1 else 0)
    have h1 : eval x = 1 := by
      simp [eval, x]
    rw [hx0, map_zero] at h1
    exact zero_ne_one h1
  have ha'_map : ShortComplex.homologyMap φ a' = 0 := by
    dsimp only [a']
    rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality, ConcreteCategory.comp_apply]
    let u : SL.X₁ := FreeAbelianGroup.of (idSimplex1 : simplex1.obj (op (SimplexCategory.mk 1)))
    have hcyc : ShortComplex.cyclesMap φ c = SL.toCycles u := by
      apply (AddCommGrpCat.mono_iff_injective SL.iCycles).mp inferInstance
      have hlhs : SL.iCycles (ShortComplex.cyclesMap φ c) =
          FreeAbelianGroup.of (constOne 0) - FreeAbelianGroup.of (constZero 0) := by
        rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i, ConcreteCategory.comp_apply]
        have hic : SK.iCycles c = x := ShortComplex.abCyclesIso_inv_apply_iCycles SK ⟨x, hx⟩
        rw [hic]
        change FreeAbelianGroup.map (fun b : Bool => if b then constOne 0 else constZero 0)
          (FreeAbelianGroup.of true - FreeAbelianGroup.of false) = _
        rw [map_sub, FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply]
        rfl
      have hrhs : SL.iCycles (SL.toCycles u) =
          FreeAbelianGroup.of (constOne 0) - FreeAbelianGroup.of (constZero 0) := by
        rw [← ConcreteCategory.comp_apply, ShortComplex.toCycles_i]
        change (chainComplex simplex1).d 1 0
          (FreeAbelianGroup.of (idSimplex1 : simplex1.obj (op (SimplexCategory.mk 1)))) = _
        have hd10 := chainComplex_d10_of simplex1 idSimplex1
        refine hd10.trans ?_
        congr 1
        · congr 1
          exact OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)
        · congr 1
          exact OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)
      rw [hlhs, hrhs]
    rw [hcyc, ← ConcreteCategory.comp_apply, ShortComplex.toCycles_comp_homologyπ]
    rfl
  let a : homology constBool 0 := eK.inv a'
  have ha_ne : a ≠ 0 := by
    intro h0
    have h1 : eK.hom a = 0 := by rw [h0, map_zero]
    have h2 : eK.hom a = a' := by
      rw [← ConcreteCategory.comp_apply, eK.inv_hom_id]
      rfl
    exact ha'_ne (h2.symm.trans h1)
  have ha_map : homologyMap inclBoolSimplex1 0 a = 0 := by
    have h1 : eL.hom (homologyMap inclBoolSimplex1 0 a) = 0 := by
      rw [← ConcreteCategory.comp_apply, hcomm, ConcreteCategory.comp_apply]
      have h2 : eK.hom a = a' := by
        rw [← ConcreteCategory.comp_apply, eK.inv_hom_id]
        rfl
      rw [h2, ha'_map]
    have h3 : eL.inv (eL.hom (homologyMap inclBoolSimplex1 0 a)) =
        homologyMap inclBoolSimplex1 0 a := by
      rw [← ConcreteCategory.comp_apply, eL.hom_inv_id]
      rfl
    rw [← h3, h1]
    exact map_zero eL.inv.hom
  have h0 : homologyMap inclBoolSimplex1 0 a = homologyMap inclBoolSimplex1 0 0 := by
    rw [ha_map, map_zero]
  exact ha_ne (hinj h0)

lemma not_injectiveProp : ¬ InjectiveProp := by
  intro hInj
  have hcol : ∀ n k : ℕ,
      Function.Injective (homologyMap (colMap (constHorizMap inclBoolSimplex1) n) k) := by
    intro n k
    refine colMap_constHorizMap_homology_injective inclBoolSimplex1 ?_ n k
    intro m
    refine ⟨fun (σ : Fin (m + 1) →o Fin 2) => decide (σ 0 = 1), ?_⟩
    intro (b : Bool)
    cases b <;> rfl
  have hdiag := hInj (constHoriz constBool) (constHoriz simplex1)
    (constHorizMap inclBoolSimplex1) hcol 0
  exact not_injective_homologyMap_incl (homologyMap_injective_of_diag inclBoolSimplex1 0 hdiag)

def IsConst {n : ℕ} (σ : Fin (n + 1) →o Fin 2) : Prop :=
  σ = constZero n ∨ σ = constOne n

lemma isConst_comp {m n : ℕ} {σ : Fin (n + 1) →o Fin 2} (h : IsConst σ)
    (f : Fin (m + 1) →o Fin (n + 1)) : IsConst (σ.comp f) := by
  rcases h with rfl | rfl
  · left; ext i; rfl
  · right; ext i; rfl

def circleSetoid (n : ℕ) : Setoid (Fin (n + 1) →o Fin 2) where
  r σ τ := σ = τ ∨ (IsConst σ ∧ IsConst τ)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro _ _ (rfl | ⟨h1, h2⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h2, h1⟩
      trans := by
        rintro _ _ _ (rfl | ⟨h1, h2⟩) (rfl | ⟨h2', h3⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h2', h3⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h3⟩ }

def circle1 : SSet.{0} where
  obj m := Quotient (circleSetoid m.unop.len)
  map f := TypeCat.ofHom (Quotient.map' (fun σ => σ.comp f.unop.toOrderHom) (by
    rintro σ τ (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨isConst_comp h1 _, isConst_comp h2 _⟩))
  map_id m := by
    ext q
    induction q using Quotient.ind with
    | _ σ =>
      change Quotient.mk (circleSetoid _) (σ.comp OrderHom.id) = Quotient.mk (circleSetoid _) σ
      rfl
  map_comp f g := by
    ext q
    induction q using Quotient.ind with
    | _ σ =>
      rfl

def quotSimplex1Circle1 : simplex1 ⟶ circle1 where
  app m := TypeCat.ofHom (Quotient.mk (circleSetoid m.unop.len))
  naturality _ _ _ := by
    ext σ
    rfl

def cone {n : ℕ} (σ : Fin (n + 1) →o Fin 2) : Fin (n + 2) →o Fin 2 where
  toFun i := Fin.cases 0 (fun j => σ j) i
  monotone' i j hij := by
    revert hij
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro _
      exact Fin.zero_le _
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro hij
        exact (Nat.not_lt_zero _ hij).elim
      · intro hij
        exact σ.monotone (Fin.succ_le_succ_iff.mp hij)

lemma isZero_homology_simplex1_one : Limits.IsZero (homology simplex1 1) := by
  let K := chainComplex simplex1
  change Limits.IsZero (K.homology 1)
  rw [← K.exactAt_iff_isZero_homology,
    K.exactAt_iff' 2 1 0 down_prev_one down_next_one,
    ShortComplex.ab_exact_iff]
  intro x₂ hx₂
  let H1 : (K.sc' 2 1 0).X₂ ⟶ (K.sc' 2 1 0).X₁ :=
    AddCommGrpCat.ofHom (FreeAbelianGroup.map (cone (n := 1)))
  let H0 : (K.sc' 2 1 0).X₃ ⟶ (K.sc' 2 1 0).X₂ :=
    AddCommGrpCat.ofHom (FreeAbelianGroup.map (cone (n := 0)))
  let D : FreeAbelianGroup (Fin 2 →o Fin 2) →+ FreeAbelianGroup (Fin 2 →o Fin 2) :=
    ((K.sc' 2 1 0).f.hom.comp H1.hom + H0.hom.comp (K.sc' 2 1 0).g.hom) - AddMonoidHom.id _
  have hD : ∀ x : FreeAbelianGroup (Fin 2 →o Fin 2), D x = 0 := by
    refine freeAbelianGroup_apply_eq_zero D (fun σ => ?_)
    let t1 : FreeAbelianGroup (Fin 2 →o Fin 2) :=
      (chainComplex simplex1).d 2 1
        (FreeAbelianGroup.of (cone σ : simplex1.obj (op (SimplexCategory.mk 2))))
    let t2 : FreeAbelianGroup (Fin 2 →o Fin 2) :=
      FreeAbelianGroup.map (cone (n := 0))
        ((chainComplex simplex1).d 1 0
          (FreeAbelianGroup.of (σ : simplex1.obj (op (SimplexCategory.mk 1)))))
    have hstep1 : t1 =
        FreeAbelianGroup.of ((cone σ).comp (SimplexCategory.δ (0 : Fin 3)).toOrderHom) -
          FreeAbelianGroup.of ((cone σ).comp (SimplexCategory.δ (1 : Fin 3)).toOrderHom) +
          FreeAbelianGroup.of ((cone σ).comp (SimplexCategory.δ (2 : Fin 3)).toOrderHom) :=
      chainComplex_d21_of simplex1 (cone σ)
    have h10 : ((chainComplex simplex1).d 1 0
        (FreeAbelianGroup.of (σ : simplex1.obj (op (SimplexCategory.mk 1)))) :
          FreeAbelianGroup (Fin 1 →o Fin 2)) =
        FreeAbelianGroup.of (σ.comp (SimplexCategory.δ (0 : Fin 2)).toOrderHom) -
          FreeAbelianGroup.of (σ.comp (SimplexCategory.δ (1 : Fin 2)).toOrderHom) :=
      chainComplex_d10_of simplex1 σ
    have hstep2 : t2 =
        FreeAbelianGroup.of (cone (σ.comp (SimplexCategory.δ (0 : Fin 2)).toOrderHom)) -
          FreeAbelianGroup.of (cone (σ.comp (SimplexCategory.δ (1 : Fin 2)).toOrderHom)) := by
      dsimp only [t2]
      rw [h10, map_sub]
      rfl
    change t1 + t2 - FreeAbelianGroup.of σ = 0
    rw [hstep1, hstep2]
    have h0 : (cone σ).comp (SimplexCategory.δ (0 : Fin 3)).toOrderHom = σ := by
      ext i; fin_cases i <;> rfl
    have h1 : (cone σ).comp (SimplexCategory.δ (1 : Fin 3)).toOrderHom =
        cone (σ.comp (SimplexCategory.δ (0 : Fin 2)).toOrderHom) := by
      ext i; fin_cases i <;> rfl
    have h2 : (cone σ).comp (SimplexCategory.δ (2 : Fin 3)).toOrderHom =
        cone (σ.comp (SimplexCategory.δ (1 : Fin 2)).toOrderHom) := by
      ext i; fin_cases i <;> rfl
    rw [h0, h1, h2]
    abel
  refine ⟨H1 x₂, ?_⟩
  have hsub : (K.sc' 2 1 0).f (H1 x₂) + H0 ((K.sc' 2 1 0).g x₂) - x₂ = 0 := hD x₂
  rw [hx₂, map_zero, add_zero] at hsub
  exact sub_eq_zero.mp hsub

def circleMk {n : ℕ} (σ : Fin (n + 1) →o Fin 2) :
    circle1.obj (op (SimplexCategory.mk n)) :=
  Quotient.mk (circleSetoid n) σ

lemma exists_nonzero_homology_circle1_one : ∃ z : homology circle1 1, z ≠ 0 := by
  let M := chainComplex circle1
  let S := M.sc' 2 1 0
  let z₀ : FreeAbelianGroup (circle1.obj (op (SimplexCategory.mk 1))) :=
    FreeAbelianGroup.of (circleMk idSimplex1)
  have hz₀ : S.g z₀ = 0 := by
    change (chainComplex circle1).d 1 0 (FreeAbelianGroup.of (circleMk idSimplex1)) = 0
    rw [chainComplex_d10_of]
    refine sub_eq_zero.mpr ?_
    congr 1
    apply Quotient.sound
    right
    constructor
    · right; ext i; fin_cases i; rfl
    · left; ext i; fin_cases i; rfl
  let φ₁ : circle1.obj (op (SimplexCategory.mk 1)) → ℤ :=
    Quotient.lift (fun σ : Fin 2 →o Fin 2 => (σ 1 : ℤ) - (σ 0 : ℤ)) (by
      rintro σ τ (rfl | ⟨h1, h2⟩)
      · rfl
      · have hs : (σ 1 : ℤ) - (σ 0 : ℤ) = 0 := by
          rcases h1 with rfl | rfl <;> rfl
        have ht : (τ 1 : ℤ) - (τ 0 : ℤ) = 0 := by
          rcases h2 with rfl | rfl <;> rfl
        rw [hs, ht])
  let Φ : FreeAbelianGroup (circle1.obj (op (SimplexCategory.mk 1))) →+ ℤ :=
    FreeAbelianGroup.lift φ₁
  have hΦ_f : ∀ y : S.X₁, Φ (S.f y) = 0 := by
    intro y
    refine freeAbelianGroup_apply_eq_zero (Φ.comp S.f.hom) (fun q => ?_) y
    induction q using Quotient.ind with
    | _ τ =>
      change Φ ((chainComplex circle1).d 2 1 (FreeAbelianGroup.of (circleMk τ))) = 0
      rw [chainComplex_d21_of]
      simp [Φ]
      change ((τ 2 : ℤ) - (τ 1 : ℤ)) - ((τ 2 : ℤ) - (τ 0 : ℤ)) +
        ((τ 1 : ℤ) - (τ 0 : ℤ)) = 0
      ring
  let qz : (AddMonoidHom.ker S.g.hom) ⧸ AddMonoidHom.range S.abToCycles :=
    QuotientAddGroup.mk ⟨z₀, hz₀⟩
  have hqz_ne : qz ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range] at h0
    obtain ⟨y, hy⟩ := h0
    have hfy : S.f y = z₀ := congrArg Subtype.val hy
    have h1 : Φ z₀ = 1 := by
      change (1 : ℤ) - 0 = 1
      norm_num
    rw [← hfy, hΦ_f y] at h1
    exact zero_ne_one h1
  let e : homology circle1 1 ≅
      AddCommGrpCat.of ((AddMonoidHom.ker S.g.hom) ⧸ AddMonoidHom.range S.abToCycles) :=
    (ShortComplex.homologyMapIso (M.isoSc' 2 1 0 down_prev_one down_next_one)).trans S.abHomologyIso
  refine ⟨e.inv qz, ?_⟩
  intro hz0
  have h1 : e.hom (e.inv qz) = 0 := by
    rw [hz0, map_zero]
  have h2 : e.hom (e.inv qz) = qz := by
    rw [← ConcreteCategory.comp_apply, e.inv_hom_id]
    rfl
  exact hqz_ne (h2.symm.trans h1)

lemma not_surjective_homologyMap_quot :
    ¬ Function.Surjective (homologyMap quotSimplex1Circle1 1) := by
  intro hsurj
  obtain ⟨z, hz⟩ := exists_nonzero_homology_circle1_one
  obtain ⟨w, hw⟩ := hsurj z
  have hw0 : w = 0 := by
    have hid : 𝟙 (homology simplex1 1) = 0 := isZero_homology_simplex1_one.eq_of_src _ _
    calc w = (𝟙 (homology simplex1 1)) w := rfl
      _ = (0 : homology simplex1 1 ⟶ homology simplex1 1) w := by rw [hid]
      _ = 0 := rfl
  rw [hw0, map_zero] at hw
  exact hz hw.symm

lemma not_surjectiveProp : ¬ SurjectiveProp := by
  intro hSurj
  have hcol : ∀ n k : ℕ,
      Function.Surjective (homologyMap (colMap (constHorizMap quotSimplex1Circle1) n) k) := by
    intro n k
    refine colMap_constHorizMap_homology_surjective quotSimplex1Circle1 ?_ n k
    intro m
    exact Quotient.mk_surjective
  have hdiag := hSurj (constHoriz simplex1) (constHoriz circle1)
    (constHorizMap quotSimplex1Circle1) hcol 1
  exact not_surjective_homologyMap_quot (homologyMap_surjective_of_diag quotSimplex1Circle1 1 hdiag)

end OMA.P_mo_301915

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301915.main) := by
  rintro (hS | hI)
  · exact OMA.P_mo_301915.not_surjectiveProp hS
  · exact OMA.P_mo_301915.not_injectiveProp hI
