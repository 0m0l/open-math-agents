import OMAStatements.S_mo_503272
open OMA.S_mo_503272
open CategoryTheory CategoryTheory.Limits
universe u v w
namespace Counter503272
section Functors
variable {C : Type u} [Category.{v} C] [Preadditive C]

def post {P T : C} (p : P ⟶ T) (X : C) : (X ⟶ P) →+ (X ⟶ T) where
  toFun f := f ≫ p
  map_zero' := by simp
  map_add' := by simp

noncomputable def stable (P T : C) (p : P ⟶ T) : Cᵒᵖ ⥤+ Ab.{v} where
  obj :=
    { obj := fun X => AddCommGrpCat.of ((X.unop ⟶ T) ⧸ (post p X.unop).range)
      map := fun {X Y} f => AddCommGrpCat.ofHom (QuotientAddGroup.map _ _
        ((homFunctor C T).map f).hom (by
          rintro z ⟨g, rfl⟩
          exact ⟨f.unop ≫ g, Category.assoc _ _ _⟩))
      map_id := by
        intro X
        ext z
        simp [homFunctor, QuotientAddGroup.map_mk]
      map_comp := by
        intro X Y Z f g
        ext z
        simp [homFunctor, QuotientAddGroup.map_mk, Category.assoc] }
  property := ⟨by
    intro X Y f g
    ext z
    simp [homFunctor, QuotientAddGroup.map_mk, Preadditive.add_comp]⟩

lemma stable_vanish {P T : C} [Projective P] (p : P ⟶ T) [Epi p] :
    VanishesOnProjectiveMaps C (stable P T p) := by
  intro X Y f hf
  obtain ⟨Q, hQ, g, h, rfl⟩ := hf
  ext z
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
  change QuotientAddGroup.mk ((g ≫ h) ≫ a) = 0
  apply (QuotientAddGroup.eq_zero_iff _).2
  obtain ⟨b, hb⟩ := Projective.factors (h ≫ a) p
  exact ⟨g ≫ b, by change (g ≫ b) ≫ p = _; simp [Category.assoc, hb]⟩

noncomputable def postNat {P T : C} (p : P ⟶ T) : homFunctor C P ⟶ homFunctor C T where
  app X := AddCommGrpCat.ofHom (post p X.unop)
  naturality := by
    intro X Y f
    ext x
    exact Category.assoc f.unop x p

noncomputable def projection {P T : C} (p : P ⟶ T) : homFunctor C T ⟶ (stable P T p).obj where
  app X := AddCommGrpCat.ofHom (QuotientAddGroup.mk' _)
  naturality := by intros; ext; rfl

lemma projection_zero {P T : C} (p : P ⟶ T) : postNat p ≫ projection p = 0 := by
  ext X f
  change QuotientAddGroup.mk (f ≫ p) = 0
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨f, rfl⟩

noncomputable def projectionColimit {P T : C} (p : P ⟶ T) :
    IsColimit (CokernelCofork.ofπ (projection p) (projection_zero p)) := by
  refine Cofork.IsColimit.mk _ ?_ ?_ ?_
  · intro s
    exact
      { app := fun X => AddCommGrpCat.ofHom (QuotientAddGroup.lift _ ((Cofork.π s).app X).hom
          (by
            rintro z ⟨g, rfl⟩
            exact congrArg (fun f : homFunctor C P ⟶ s.pt => (f.app X).hom g)
              (CokernelCofork.condition s)))
        naturality := by
          intro X Y f
          ext z
          obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
          exact congrArg (fun g : (homFunctor C T).obj X ⟶ s.pt.obj Y => g.hom a)
            ((Cofork.π s).naturality f) }
  · intro s
    ext X x
    rfl
  · intro s m hm
    ext X z
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact congrArg (fun f : homFunctor C T ⟶ s.pt => (f.app X).hom a) hm

noncomputable def singletonCoprod (H : Fin 1 → Cᵒᵖ ⥤ Ab.{v}) : (∐ H) ≅ H 0 where
  hom := Limits.Sigma.desc (fun i => eqToHom (congrArg H (Subsingleton.elim i 0)))
  inv := Limits.Sigma.ι H 0
  hom_inv_id := by
    apply Limits.Sigma.hom_ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  inv_hom_id := by simp

lemma stable_fp {P T : C} (p : P ⟶ T) [HasFiniteCoproducts (Cᵒᵖ ⥤ Ab.{w})] :
    IsFinitelyPresented C (stable P T p) := by
  let e := singletonCoprod (fun _ => homFunctor C P)
  let d := singletonCoprod (fun _ => homFunctor C T)
  refine ⟨1, 1, fun _ => P, fun _ => T, e.hom ≫ postNat p ≫ d.inv, ⟨((cokernelIsCokernel (postNat p)).coconePointUniqueUpToIso
    (projectionColimit p)).symm ≪≫ cokernel.mapIso _ _ e.symm d.symm (by simp [Category.assoc])⟩⟩

def filtered {F : Cᵒᵖ ⥤+ Ab.{v}} (M : ℕ → C)
    (n : ℕ) (X : Cᵒᵖ) : AddSubgroup (F.obj.obj X) where
  carrier := {x | ∀ i < n, ∀ f : M i ⟶ X.unop, (F.obj.map f.op).hom x = 0}
  zero_mem' := by intros; simp
  add_mem' := by intro a b ha hb i hi f; rw [map_add, ha i hi f, hb i hi f, add_zero]
  neg_mem' := by intro a ha i hi f; rw [map_neg, ha i hi f, neg_zero]

def filteredFunctor (F : Cᵒᵖ ⥤+ Ab.{v}) (M : ℕ → C) (n : ℕ) : Cᵒᵖ ⥤+ Ab.{v} where
  obj :=
    { obj := fun X => AddCommGrpCat.of (filtered (F := F) M n X)
      map := fun {X Y} f => AddCommGrpCat.ofHom
        (((F.obj.map f).hom.comp (filtered M n X).subtype).codRestrict _ (by
          intro z i hi g
          exact (congrArg (fun a : F.obj.obj X ⟶ F.obj.obj (Opposite.op (M i)) =>
            a.hom z.val) (F.obj.map_comp f g.op)).symm.trans
              (z.property i hi (g ≫ f.unop))))
      map_id := by
        intro X
        ext z
        exact congrArg (fun a : F.obj.obj X ⟶ F.obj.obj X => a.hom z.val) (F.obj.map_id X)
      map_comp := by
        intro X Y Z f g
        ext z
        exact congrArg (fun a : F.obj.obj X ⟶ F.obj.obj Z => a.hom z.val) (F.obj.map_comp f g) }
  property := ⟨by
    intro X Y f g
    ext z
    have := F.property
    exact congrArg (fun a : F.obj.obj X ⟶ F.obj.obj Y => a.hom z.val) (F.obj.map_add (f := f) (g := g))⟩

def filteredι (F : Cᵒᵖ ⥤+ Ab.{v}) (M : ℕ → C) (n : ℕ) :
    filteredFunctor F M n ⟶ F :=
  ⟨{ app := fun X => AddCommGrpCat.ofHom (filtered M n X).subtype
     naturality := by intros; ext; rfl }⟩

instance (F : Cᵒᵖ ⥤+ Ab.{v}) (M : ℕ → C) (n : ℕ) : Mono (filteredι F M n) := by
  let G := AdditiveFunctor.forget Cᵒᵖ Ab.{v}
  apply G.mono_of_mono_map
  letI (X : Cᵒᵖ) : Mono ((G.map (filteredι F M n)).app X) :=
    (AddCommGrpCat.mono_iff_injective _).2 Subtype.val_injective
  exact NatTrans.mono_of_mono_app _

lemma stable_not_artinian {P T : C} (p : P ⟶ T) (M : ℕ → C) (q : ∀ i, M i ⟶ T)
    (hn : ∀ i (f : M i ⟶ P), f ≫ p ≠ q i)
    (hz : ∀ i j, i ≠ j → ∀ f : M i ⟶ M j, f ≫ q j = 0) :
    ¬ IsArtinianObject (stable P T p) := by
  classical
  intro h
  let F := stable P T p
  let S := fun n => Subobject.mk (filteredι F M n)
  apply (isArtinianObject_iff_not_strictAnti _).1 h S
  apply strictAnti_nat_of_succ_lt
  intro n
  apply lt_of_le_not_ge
  · let j : filteredFunctor F M (n + 1) ⟶ filteredFunctor F M n := ⟨{
      app := fun X => AddCommGrpCat.ofHom (AddSubgroup.inclusion (by
        intro z hz' i hi f
        exact hz' i (Nat.lt.step hi) f))
      naturality := by intros; ext; rfl }⟩
    exact Subobject.mk_le_mk_of_comm j rfl
  · intro hn'
    let j := Subobject.ofMkLEMk _ _ hn'
    let X := Opposite.op (M n)
    let z : F.obj.obj X := QuotientAddGroup.mk (q n)
    have hz' : z ∈ filtered (F := F) M n X := by
      intro i hi f
      change QuotientAddGroup.mk (f ≫ q n) = 0
      rw [hz i n (Nat.ne_of_lt hi) f]
      rfl
    let x : (filteredFunctor F M n).obj.obj X := ⟨z, hz'⟩
    have eq := congrArg (fun a : filteredFunctor F M n ⟶ F => ((a.hom.app X).hom x))
      (Subobject.ofMkLEMk_comp hn')
    have hh := ((j.hom.app X).hom x).property n (Nat.lt_succ_self n) (𝟙 (M n))
    change (F.obj.map (𝟙 X)).hom (((j.hom.app X).hom x).val) = 0 at hh
    rw [F.obj.map_id] at hh
    change ((j.hom.app X).hom x).val = 0 at hh
    change ((j.hom.app X).hom x).val = z at eq
    rw [eq] at hh
    obtain ⟨f, hf⟩ := (QuotientAddGroup.eq_zero_iff (q n)).1 hh
    exact hn n f hf

end Functors
end Counter503272
namespace Counter503272
open MonoidalCategory
abbrev K := AlgebraicClosure (ZMod 2)
abbrev G := Multiplicative (ZMod 2 × ZMod 2)
abbrev D := FDRep K G

def a : G := Multiplicative.ofAdd (1, 0)
def b : G := Multiplicative.ofAdd (0, 1)
lemma aa : a * a = 1 := by decide
lemma bb : b * b = 1 := by decide
lemma gg (g : G) : g * g = 1 := by fin_cases g <;> decide

noncomputable instance : RigidCategory D where
  toLeftRigidCategory := BraidedCategory.leftRigidCategoryOfRightRigidCategory
  toRightRigidCategory := inferInstance

noncomputable def lin {X Y : D} (f : X ⟶ Y) : X →ₗ[K] Y := f.hom.hom.hom

lemma lin_comm {X Y : D} (f : X ⟶ Y) (g : G) (x : X) :
    lin f (X.ρ g x) = Y.ρ g (lin f x) :=
  congrArg (fun h : X.V ⟶ Y.V => h.hom.hom x) (f.comm g)

noncomputable def fromLin {X Y : D} (l : X →ₗ[K] Y)
    (h : ∀ g x, l (X.ρ g x) = Y.ρ g (l x)) : X ⟶ Y :=
  ⟨InducedCategory.homMk (ModuleCat.ofHom l), fun g =>
    InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext (h g)))⟩

lemma lin_inj {X Y : D} : Function.Injective (lin : (X ⟶ Y) → X →ₗ[K] Y) :=
  fun _ _ h => Action.hom_injective (InducedCategory.hom_ext (ModuleCat.hom_ext h))

noncomputable def tr (t : K) : (K × K) →ₗ[K] K × K where
  toFun x := (x.1 + t * x.2, x.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' r x := by ext <;> simp <;> ring

noncomputable def cast2 : ZMod 2 →+* K := ZMod.castHom (by simp [ringChar.eq K 2]) K

noncomputable def rho (t : K) : Representation K G (K × K) where
  toFun g := tr (cast2 g.toAdd.1 + t * cast2 g.toAdd.2)
  map_one' := by
    apply LinearMap.ext
    intro x
    change tr (cast2 0 + t * cast2 0) x = x
    simp [tr]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change x.1 + (cast2 (g.toAdd.1 + h.toAdd.1) +
        t * cast2 (g.toAdd.2 + h.toAdd.2)) * x.2 =
        (x.1 + (cast2 h.toAdd.1 + t * cast2 h.toAdd.2) * x.2) +
        (cast2 g.toAdd.1 + t * cast2 g.toAdd.2) * x.2
      simp only [map_add]
      ring
    · rfl

noncomputable abbrev V (t : K) : D := FDRep.of (rho t)
noncomputable abbrev T : D := 𝟙_ D
noncomputable abbrev R : D := FDRep.of (Representation.leftRegular K G)

lemma va (t : K) (x : K × K) : (V t).ρ a x = (x.1 + x.2, x.2) := by
  change tr (cast2 1 + t * cast2 0) x = _
  simp [tr]
lemma vb (t : K) (x : K × K) : (V t).ρ b x = (x.1 + t * x.2, x.2) := by
  change tr (cast2 0 + t * cast2 1) x = _
  simp [tr]

noncomputable def q (t : K) : V t ⟶ T := fromLin (LinearMap.snd K K K) (fun _ _ => rfl)

lemma cross (s t : K) (hne : s ≠ t) (f : V s ⟶ V t) : f ≫ q t = 0 := by
  apply lin_inj
  apply LinearMap.ext
  intro x
  change (lin f x).2 = 0
  have ha := congrArg Prod.fst (lin_comm f a x)
  have hb := congrArg Prod.fst (lin_comm f b x)
  rw [va, va] at ha
  rw [vb, vb] at hb
  have h1 : (lin f (x.2, 0)).1 = (lin f x).2 := by
    have e : (x.1 + x.2, x.2) = x + (x.2, 0) := by
      change _ = (x.1 + x.2, x.2 + 0)
      simp
    rw [e, map_add] at ha
    simpa using ha
  have h2 : s * (lin f (x.2, 0)).1 = t * (lin f x).2 := by
    have e : (x.1 + s * x.2, x.2) = x + s • (x.2, 0) := by
      change _ = (x.1 + s * x.2, x.2 + s * 0)
      simp
    rw [e, map_add, map_smul] at hb
    simpa using hb
  rw [h1] at h2
  exact (mul_eq_zero.mp (show (s - t) * (lin f x).2 = 0 by rw [sub_mul, h2, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

noncomputable abbrev forgetV : D ⥤ ModuleCat K :=
  Action.forget (FGModuleCat K) G ⋙ forget₂ (FGModuleCat K) (ModuleCat K)
noncomputable abbrev forgetR : D ⥤ Rep K G := forget₂ D (Rep K G)

lemma epiLin {X Y : D} (f : X ⟶ Y) : Epi f ↔ Function.Surjective (lin f) := by
  constructor
  · intro h
    exact (ModuleCat.epi_iff_surjective (forgetV.map f)).1 inferInstance
  · intro h
    exact forgetV.epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 h)

lemma monoLin {X Y : D} (f : X ⟶ Y) : Mono f ↔ Function.Injective (lin f) := by
  constructor
  · intro h
    exact (ModuleCat.mono_iff_injective (forgetV.map f)).1 inferInstance
  · intro h
    exact forgetV.mono_of_mono_map ((ModuleCat.mono_iff_injective _).2 h)

lemma regular_projective : Projective R := by
  classical
  apply forgetR.projective_of_map_projective
  change Projective (Rep.leftRegular K G)
  constructor
  intro X Y f e he
  have hes : Function.Surjective e.hom := by
    exact (ModuleCat.epi_iff_surjective ((forget₂ (Rep K G) (ModuleCat K)).map e)).1 inferInstance
  obtain ⟨x, hx⟩ := hes (Rep.leftRegularHomEquiv Y f)
  refine ⟨(Rep.leftRegularHomEquiv X).symm x, (Rep.leftRegularHomEquiv Y).injective ?_⟩
  change e.hom (((Rep.leftRegularHomEquiv X).symm x).hom (MonoidAlgebra.single 1 1)) = _
  rw [Rep.leftRegularHomEquiv_symm_single, map_one]
  exact hx

noncomputable abbrev freeD (n : ℕ) : D :=
  FDRep.of (Representation.free K G (Fin n))

lemma free_projective (n : ℕ) : Projective (freeD n) := by
  classical
  apply forgetR.projective_of_map_projective
  change Projective (Rep.free K G (Fin n))
  constructor
  intro X Y f e he
  have hes : Function.Surjective e.hom := by
    exact (ModuleCat.epi_iff_surjective ((forget₂ (Rep K G) (ModuleCat K)).map e)).1 inferInstance
  choose x hx using fun i : Fin n => hes (f.hom (Finsupp.single i (MonoidAlgebra.single 1 1)))
  refine ⟨Rep.freeLift K G X x, Rep.free_ext K G Y _ _ (fun i => ?_)⟩
  change e.hom (X.ρ.freeLift x (Finsupp.single i (MonoidAlgebra.single 1 1))) = _
  simpa [Representation.freeLift_single_single] using hx i

noncomputable instance : EnoughProjectives D where
  presentation X := by
    classical
    let B := Module.finBasis K X
    let f : freeD (Module.finrank K X) ⟶ X :=
      forgetR.preimage (Rep.freeLift K G (forgetR.obj X) B)
    have hf : Epi f := by
      apply (epiLin f).2
      apply LinearMap.range_eq_top.mp
      apply top_unique
      rw [← B.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine ⟨Finsupp.single i (MonoidAlgebra.single 1 1), ?_⟩
      change ((forgetR.map f).hom) _ = _
      rw [show forgetR.map f = Rep.freeLift K G (forgetR.obj X) B by exact forgetR.map_preimage _]
      exact (Representation.freeLift_single_single (forgetR.obj X).ρ i 1 1
        (show Fin (Module.finrank K X) → forgetR.obj X from B)).trans (by simp [Module.End.one_eq_id]; rfl)
    exact ⟨{ p := _, f := f, projective := free_projective _, epi := hf }⟩

noncomputable def aug : R →ₗ[K] T :=
  (Finsupp.linearCombination K (fun _ : G => (1 : K))).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma aug_comm (g : G) (x : R) : aug (R.ρ g x) = T.ρ g (aug x) := by
  change aug (R.ρ g x) = aug x
  have h : aug.comp (R.ρ g) = aug := by
    apply (LinearMap.cancel_right (MonoidAlgebra.coeffLinearEquiv K (S := K) (M := G)).symm.surjective).1
    apply Finsupp.lhom_ext
    intro i r
    change aug (Representation.leftRegular K G g (MonoidAlgebra.single i r)) = aug (MonoidAlgebra.single i r)
    simp [aug]
  exact LinearMap.congr_fun h x

noncomputable def p : R ⟶ T := fromLin aug aug_comm

lemma p_epi : Epi p := by
  apply (epiLin p).2
  intro x
  refine ⟨MonoidAlgebra.single 1 x, ?_⟩
  change aug (MonoidAlgebra.single 1 x) = x
  simp [aug]

lemma sumGroup (f : G → MonoidAlgebra K G) :
    ∑ g, f g = f 1 + f a + f b + f (a * b) := by
  classical
  have h : (Finset.univ : Finset G) = {1, a, b, a * b} := by
    ext g
    fin_cases g <;> decide
  rw [h]
  have h₁ : (1 : G) ∉ ({a, b, a * b} : Finset G) := by decide
  have h₂ : a ∉ ({b, a * b} : Finset G) := by decide
  have h₃ : b ≠ a * b := by decide
  rw [Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_pair h₃]
  abel

lemma noLift (t : K) (f : V t ⟶ R) : f ≫ p ≠ q t := by
  intro h
  let x : V t := (0, 1)
  let y : V t := (1, 0)
  let z := lin f x
  let w := lin f y
  have hax : R.ρ a z = z + w := by
    rw [← lin_comm]
    have e : (V t).ρ a x = x + y := by simpa [x, y] using va t (0, 1)
    rw [e, map_add]
  have hbx : R.ρ b z = z + t • w := by
    rw [← lin_comm]
    have e : (V t).ρ b x = x + t • y := by simpa [x, y] using vb t (0, 1)
    rw [e, map_add, map_smul]
  have hay : R.ρ a w = w := by rw [← lin_comm, va]; simp [y, w]
  have hab : R.ρ (a * b) z = z + w + t • w := by
    rw [map_mul]
    change R.ρ a (R.ρ b z) = _
    rw [hbx, map_add, map_smul, hax, hay]
  have hz : (Representation.leftRegular K G).norm z = 0 := by
    change (∑ g, R.ρ g z) = 0
    rw [sumGroup, hax, hbx, hab, map_one]
    change z + (z + w) + (z + t • w) + (z + w + t • w) = 0
    have d (r : R) : r + r = 0 := by
      rw [← two_smul K r]
      have h₂ : (2 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 2)
      rw [h₂, zero_smul]
    calc
      _ = (z + z) + (z + z) + (w + w) + (t • w + t • w) := by abel
      _ = 0 := by simp [d]
  have e : aug z = 0 := (Representation.leftRegular_norm_eq_zero_iff z).1 hz
  have hh := congrArg (fun m : V t ⟶ T => lin m x) h
  change aug z = (1 : K) at hh
  exact (one_ne_zero : (1 : K) ≠ 0) (hh.symm.trans e)

end Counter503272
namespace Counter503272
open MonoidalCategory

lemma simpleUnit : Simple T := by
  constructor
  intro X f hf
  refine ⟨fun h => ?_, fun h => ?_⟩
  · intro eq
    have := (epiLin f).1 (show Epi f by infer_instance) (show T from (1 : K))
    obtain ⟨x, hx⟩ := this
    rw [eq] at hx
    exact (zero_ne_one : (0 : K) ≠ 1) hx
  · have hx : ∃ x : X, lin f x ≠ 0 := by
      by_contra! h'
      exact h (lin_inj (LinearMap.ext h'))
    obtain ⟨x, hx⟩ := hx
    have : Epi f := (epiLin f).2 (by
      intro y
      change K at y
      change lin f x ≠ (0 : K) at hx
      refine ⟨(y / lin f x) • x, ?_⟩
      rw [map_smul]
      change y / lin f x * lin f x = y
      exact div_mul_cancel₀ _ hx)
    exact isIso_of_mono_of_epi f

lemma action_simple (X : D) [Simple X] (g : G) : X.ρ g = 1 := by
  let d : X ⟶ X := fromLin (X.ρ g - 1) (by
    intro h x
    have e := LinearMap.congr_fun (show X.ρ g * X.ρ h = X.ρ h * X.ρ g by
      rw [← map_mul, ← map_mul, mul_comm]) x
    change X.ρ g (X.ρ h x) - X.ρ h x = X.ρ h (X.ρ g x - x)
    rw [map_sub]
    exact congrArg (fun z => z - X.ρ h x) e)
  have dsq : d ≫ d = 0 := by
    apply lin_inj
    apply LinearMap.ext
    intro x
    change X.ρ g (X.ρ g x - x) - (X.ρ g x - x) = 0
    rw [map_sub]
    have hh := LinearMap.congr_fun (show X.ρ g * X.ρ g = 1 by rw [← map_mul, gg, map_one]) x
    change X.ρ g (X.ρ g x) = x at hh
    rw [hh]
    have s (r : X) : r + r = 0 := by
      rw [← two_smul K r]
      have h₂ : (2 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 2)
      rw [h₂, zero_smul]
    calc
      _ = (x + x) - (X.ρ g x + X.ρ g x) := by abel
      _ = 0 := by simp [s]
  have dz : d = 0 := by
    by_contra h
    letI : IsIso d := isIso_of_hom_simple h
    exact h ((cancel_mono d).1 (dsq.trans (zero_comp (f := d)).symm))
  apply sub_eq_zero.mp
  exact congrArg lin dz

lemma iso_simple (X : D) [Simple X] : Nonempty (X ≅ T) := by
  letI : Simple T := simpleUnit
  have hx : ∃ x : X, x ≠ 0 := by
    by_contra! h
    apply Simple.not_isZero X
    apply (IsZero.iff_id_eq_zero X).2
    exact lin_inj (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hx
  let f : T ⟶ X := fromLin ((LinearMap.id : K →ₗ[K] K).smulRight x) (by
    intro g r
    rw [action_simple X g]
    rfl)
  have : IsIso f := isIso_of_hom_simple (by
    intro h
    apply hx
    have e := congrArg (fun a : T ⟶ X => lin a (show T from (1 : K))) h
    change (1 : K) • x = 0 at e
    simpa using e)
  exact ⟨(asIso f).symm⟩

lemma length_of_equiv {C : Type u} [Category.{v} C] (J : C ⥤ D)
    [J.PreservesMonomorphisms] [J.ReflectsIsomorphisms] (X : C) :
    IsFiniteLengthObject X := by
  let d : Subobject X → ℕ := fun S => Module.finrank K (J.obj (S : C))
  have dm {S S' : Subobject X} (h : S ≤ S') : d S ≤ d S' :=
    LinearMap.finrank_le_finrank_of_injective ((monoLin (J.map (S.ofLE S' h))).1 inferInstance)
  have ds : StrictMono d := by
    intro S S' h
    apply lt_of_le_of_ne (dm h.le)
    intro e
    let f := S.ofLE S' h.le
    have hm : Mono f := inferInstance
    have he : Epi (J.map f) := (epiLin _).2
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).1
        ((monoLin (J.map f)).1 inferInstance))
    have hi : IsIso (J.map f) := isIso_of_mono_of_epi _
    have hi' : IsIso f := isIso_of_reflects_iso f J
    exact h.ne (Subobject.eq_of_comm (asIso f) (Subobject.ofLE_arrow _))
  constructor
  · apply (isNoetherianObject_iff_not_strictMono X).2
    intro f hf
    have h := (ds.comp hf).id_le (d ⊤ + 1)
    have h' := dm (show f (d ⊤ + 1) ≤ ⊤ from le_top)
    exact Nat.not_succ_le_self _ (h.trans h')
  · exact (isArtinianObject_iff_not_strictAnti X).2 fun f hf =>
      not_strictAnti_of_wellFoundedLT (d ∘ f) (ds.comp_strictAnti hf)

end Counter503272
namespace Counter503272
open MonoidalCategory

noncomputable def Model : Type u := ULift.{u} (Σ n : ℕ, Representation K G (Fin n → K))

noncomputable def modelObj (X : Model.{u}) : D := FDRep.of X.down.2

noncomputable instance : Category.{v} Model.{u} where
  Hom X Y := ULift.{v} (modelObj X ⟶ modelObj Y)
  id X := ⟨𝟙 (modelObj X)⟩
  comp f g := ⟨f.down ≫ g.down⟩
  id_comp f := ULift.ext _ _ (Category.id_comp f.down)
  comp_id f := ULift.ext _ _ (Category.comp_id f.down)
  assoc f g h := ULift.ext _ _ (Category.assoc f.down g.down h.down)

noncomputable def toD : Model.{u} ⥤ D where
  obj := modelObj
  map f := f.down

noncomputable def toDFF : (toD.{u,v}).FullyFaithful where
  preimage f := ULift.up f

instance : (toD.{u,v}).IsEquivalence where
  full := toDFF.full
  faithful := toDFF.faithful
  essSurj := ⟨by
    intro X
    let e := (Module.finBasis K X).equivFun
    let r : Representation K G (Fin (Module.finrank K X) → K) :=
      e.conjRingEquiv.toMonoidHom.comp X.ρ
    refine ⟨ULift.up ⟨_, r⟩, ⟨Action.mkIso e.symm.toFGModuleCatIso (fun g => ?_)⟩⟩
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    ext x
    change e.symm (e (X.ρ g (e.symm x))) = X.ρ g (e.symm x)
    exact e.symm_apply_apply _⟩

noncomputable def modelEquiv : CategoryTheory.Equivalence.{0,v,1,u} D Model.{u} := (toD.{u,v}).asEquivalence.symm

noncomputable instance : Preadditive.{v,u} Model.{u} := Preadditive.ofFullyFaithful toDFF.{u,v}
instance : (toD.{u,v}).Additive := toDFF.additive_ofFullyFaithful

noncomputable instance : Abelian.{v,u} Model.{u} := by
  letI : HasFiniteLimits Model.{u} := ⟨fun _ _ _ =>
    Adjunction.hasLimitsOfShape_of_equivalence (toD.{u,v})⟩
  exact abelianOfEquivalence (toD.{u,v})

noncomputable instance : MonoidalCategory.{v,u} Model.{u} :=
  Monoidal.transport (modelEquiv.{u,v})

noncomputable instance : (toD.{u,v}).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (modelEquiv.{u,v})).inverse.Monoidal

instance : MonoidalPreadditive.{v,u} Model.{u} :=
  monoidalPreadditive_of_faithful (toD.{u,v})

noncomputable instance : RigidCategory.{v,u} Model.{u} := by
  letI : (toD.{u,v}).asEquivalence.functor.Monoidal := by
    change (toD.{u,v}).Monoidal
    infer_instance
  exact rigidCategoryOfEquivalence (toD.{u,v}).asEquivalence.toAdjunction

instance : EnoughProjectives.{v,u} Model.{u} :=
  (modelEquiv.{u,v}).enoughProjectives_iff.mp inferInstance

noncomputable abbrev liftK : Type u := ULift.{u} K

noncomputable instance : Linear liftK.{u} D where
  homModule X Y := Module.compHom (X ⟶ Y) ULift.ringEquiv.toRingHom
  smul_comp X Y Z r f g := Linear.smul_comp X Y Z r.down f g
  comp_smul X Y Z f r g := Linear.comp_smul X Y Z f r.down g

instance : MonoidalLinear liftK.{u} D where
  whiskerLeft_smul X _ _ r f := MonoidalLinear.whiskerLeft_smul X r.down f
  smul_whiskerRight r _ _ f X := MonoidalLinear.smul_whiskerRight r.down f X

noncomputable instance : Linear.{u,v,u} liftK.{u} Model.{u} where
  homModule X Y := (toDFF.{u,v}.homEquiv (X := X) (Y := Y)).module liftK.{u}
  smul_comp X Y Z r f g := ULift.ext _ _ (Linear.smul_comp _ _ _ r.down f.down g.down)
  comp_smul X Y Z f r g := ULift.ext _ _ (Linear.comp_smul _ _ _ f.down r.down g.down)

instance : (toD.{u,v}).Linear liftK.{u} where
  map_smul := by intros; rfl

instance : MonoidalLinear.{u,v,u} liftK.{u} Model.{u} :=
  MonoidalLinear.ofFaithful liftK.{u} (toD.{u,v})

lemma modelHomFinite (X Y : Model.{u}) : @Module.Finite liftK.{u} (ULift.{v} (modelObj X ⟶ modelObj Y)) _ _
      (Linear.homModule (R := liftK.{u}) X Y) := by
  letI md : Module liftK.{u} (ULift.{v} (modelObj X ⟶ modelObj Y)) :=
    Linear.homModule (R := liftK.{u}) X Y
  let f : (modelObj X ⟶ modelObj Y) →ₛₗ[(ULift.ringEquiv (R := K)).symm.toRingHom]
      ULift.{v} (modelObj X ⟶ modelObj Y) :=
    { toFun := ULift.up
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact @Module.Finite.of_surjective K _ _ _ _ liftK.{u} _ _ _ md _ inferInstance f
    (fun x => ⟨x.down, rfl⟩)

end Counter503272
namespace Counter503272
open MonoidalCategory

lemma modelFinite : IsFiniteTensorCategory.{u,v} liftK.{u} Model.{u} := by
  let e := modelEquiv.{u,v}
  letI : Simple T := simpleUnit
  have hs : Simple (𝟙_ Model.{u}) := by
    change Simple (e.functor.obj T)
    exact (simple_obj_iff e.functor T).2 inferInstance
  refine ⟨modelHomFinite, length_of_equiv (toD.{u,v}), hs, ULift.{u} Unit,
    inferInstance, (fun _ => 𝟙_ Model.{u}), (fun _ => hs), ?_⟩
  intro X hx
  have hX : Simple (toD.{u,v}.obj X) := (simple_obj_iff (toD.{u,v}) X).2 hx
  obtain ⟨i⟩ := iso_simple (toD.{u,v}.obj X)
  exact ⟨⟨()⟩, ⟨(e.counitIso.app X).symm ≪≫ e.functor.mapIso i⟩⟩

noncomputable def param : ℕ ↪ K := Infinite.natEmbedding K

lemma model_bad [HasFiniteCoproducts (Model.{u}ᵒᵖ ⥤ Ab.{w})] :
    ∃ (F : AdditiveFunctor (Model.{u}ᵒᵖ) Ab.{v}),
      VanishesOnProjectiveMaps Model.{u} F ∧ IsFinitelyPresented Model.{u} F ∧
        ¬ IsFiniteLengthObject F := by
  let e := modelEquiv.{u,v}
  let P := e.functor.obj R
  let U := e.functor.obj T
  let p' : P ⟶ U := e.functor.map p
  let M := fun n => e.functor.obj (V (param n))
  let q' : ∀ n, M n ⟶ U := fun n => e.functor.map (q (param n))
  haveI : Projective P := (e.map_projective_iff R).2 regular_projective
  haveI : Epi p := p_epi
  haveI : Epi p' := by dsimp [p']; infer_instance
  refine ⟨stable P U p', stable_vanish p', stable_fp p', fun h => ?_⟩
  apply stable_not_artinian p' M q' ?_ ?_ h.2
  · intro n f hf
    obtain ⟨g, rfl⟩ := e.functor.map_surjective f
    apply noLift (param n) g
    apply e.functor.map_injective
    simpa only [e.functor.map_comp] using hf
  · intro i j hij f
    obtain ⟨g, rfl⟩ := e.functor.map_surjective f
    change e.functor.map g ≫ e.functor.map (q (param j)) = 0
    rw [← e.functor.map_comp, cross _ _ (fun h => hij (param.injective h)), e.functor.map_zero]

end Counter503272

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503272.main) := by
  intro h
  obtain ⟨F, hv, hp, hn⟩ := Counter503272.model_bad
  exact hn (h Counter503272.liftK Counter503272.Model Counter503272.modelFinite F hv hp)
