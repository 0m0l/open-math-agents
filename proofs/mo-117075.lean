import OMAStatements.S_mo_117075
import Mathlib

-- Problem: mo-117075
-- Upstream: https://mathoverflow.net/questions/117075
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry


namespace OMA.Aux_mo_117075
open OMA.S_mo_117075
noncomputable section

def mat {C : Type 1} [Category.{0} C] [Preadditive C] [HasFiniteBiproducts C]
    (A : C) (n : ℕ) :
    End (⨁ fun _ : Fin n => A) ≃* Matrix (Fin n) (Fin n) (End A) where
  toFun f := Matrix.of fun i j => (biproduct.components f j i : End A)
  invFun M := biproduct.matrix fun i j => M j i
  left_inv f := biproduct.components_matrix f
  right_inv M := by
    funext i j
    apply biproduct.matrix_components
  map_mul' f g := by
    let a := fun _ : Fin n => A
    funext i j
    change biproduct.ι a j ≫ (g ≫ f) ≫ biproduct.π a i = _
    rw [Matrix.mul_apply]
    conv_lhs => rw [← Category.id_comp f, ← biproduct.total]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, biproduct.components,
      Matrix.of_apply, End.mul_def, Category.assoc]
    rfl

def evalInit {C : Type} [Category.{0} C] (F : C ⥤ Type) {i : C} (h : IsInitial i) :
    F.sections ≃ F.obj i where
  toFun s := s.val i
  invFun x := ⟨fun j => F.map (h.to j) x, by
    intro j k f
    rw [← Functor.map_comp_apply, h.hom_ext (h.to j ≫ f) (h.to k)]⟩
  left_inv s := Subtype.ext (funext fun j => s.property (h.to j))
  right_inv x := by simp

open SheafOfModules in
def scalars (T : Scheme.{0}) : End (unit T.ringCatSheaf) ≃+* Γ(T, ⊤) where
  toEquiv := (unitHomEquiv _).trans (evalInit _ (isTerminalTop (α := T.Opens)).op)
  map_add' _ _ := rfl
  map_mul' f g := by
    let F : Γ(T, ⊤) →ₗ[Γ(T, ⊤)] Γ(T, ⊤) := f.val.app (Opposite.op ⊤) |>.hom
    let G : Γ(T, ⊤) →ₗ[Γ(T, ⊤)] Γ(T, ⊤) := g.val.app (Opposite.op ⊤) |>.hom
    change F (G (1 : Γ(T, ⊤))) = F (1 : Γ(T, ⊤)) * G (1 : Γ(T, ⊤))
    rw [mul_comm]
    exact (by simpa using F.map_smul (G (1 : Γ(T, ⊤)) : Γ(T, ⊤)) (1 : Γ(T, ⊤)))

def gl (T : Scheme.{0}) (n : ℕ) :
    Aut (freeRank T n) ≃* Matrix.GeneralLinearGroup (Fin n) Γ(T, ⊤) :=
  letI : HasFiniteBiproducts (SheafOfModules.{0} T.ringCatSheaf) :=
    HasFiniteBiproducts.of_hasFiniteCoproducts
  let A : SheafOfModules.{0} T.ringCatSheaf := SheafOfModules.unit T.ringCatSheaf
  (Aut.autMulEquivOfIso (biproduct.isoCoproduct (fun _ : Fin n => A)).symm).trans
    ((Aut.unitsEndEquivAut _).symm.trans
      (Units.mapEquiv ((mat A n).trans (scalars T).mapMatrix.toMulEquiv)))

variable {X T : Scheme.{0}}

theorem finMap (x : T ⟶ X) : (TopologicalSpace.Opens.map x.base).Final := by
  let F := Functor.fromPUnit.{0} (⊤ : X.Opens)
  have : F.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
  have : (F ⋙ TopologicalSpace.Opens.map x.base).Final :=
    Functor.final_fromPUnit_of_isTerminal (isTerminalTop (α := T.Opens))
  exact Functor.final_of_final_comp F _

def pb (x : T ⟶ X) (n : ℕ) :
    (Scheme.Modules.pullback x).obj (freeRank X n) ≅ freeRank T n :=
  letI := finMap x
  letI : (SheafOfModules.pushforward.{0} x.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward x).IsRightAdjoint
  SheafOfModules.pullbackObjFreeIso.{0} x.toRingCatSheafHom (Fin n)

abbrev grp (E : X.Modules) (T : Scheme.{0}) : Groupoid.{0} (T ⟶ X) where
  Hom x y := (Scheme.Modules.pullback x).obj E ≅ (Scheme.Modules.pullback y).obj E
  id _ := Iso.refl _
  comp f g := f.trans g
  inv f := f.symm
  id_comp f := by simp
  comp_id f := by simp
  assoc f g h := by simp
  inv_comp f := by simp
  comp_inv f := by simp

def fiber (E : X.Modules) (x y : T ⟶ X) :
    ((Scheme.Modules.pullback x).obj E ≅ (Scheme.Modules.pullback y).obj E) ≃
      IsomFiber E x y := by
  let p := prod.lift x y
  let e := Iso.isoCongr
    (((Scheme.Modules.pullbackComp p prod.fst).app E) ≪≫
      (Scheme.Modules.pullbackCongr (prod.lift_fst x y)).app E)
    (((Scheme.Modules.pullbackComp p prod.snd).app E) ≪≫
      (Scheme.Modules.pullbackCongr (prod.lift_snd x y)).app E)
  refine e.symm.trans (Equiv.ofBijective
    (fun i => (⟨⟨p, i⟩, prod.lift_fst x y, prod.lift_snd x y⟩ : IsomFiber E x y)) ?_)
  constructor
  · intro i j h
    have := congrArg Subtype.val h
    exact (IsomPoint.mk.inj this).2 |> eq_of_heq
  · rintro ⟨⟨q, i⟩, h, k⟩
    have hq : q = p := prod.hom_ext (h.trans (prod.lift_fst x y).symm)
      (k.trans (prod.lift_snd x y).symm)
    subst q
    exact ⟨i, rfl⟩

theorem torsor {G A : Type} [Group G] (e : A ≃ G) :
    ∃ act : G → A → A, (∀ a, act 1 a = a) ∧
      (∀ g h a, act (g * h) a = act g (act h a)) ∧
      (∀ a b, ∃! g, act g a = b) := by
  refine ⟨fun g a => e.symm (g * e a), by simp, by simp [mul_assoc], ?_⟩
  intro a b
  refine ⟨e b * (e a)⁻¹, by simp, ?_⟩
  intro g h
  exact eq_mul_inv_of_mul_eq (e.symm_apply_eq.mp h)

end
end OMA.Aux_mo_117075

open OMA.Aux_mo_117075 OMA.S_mo_117075

theorem OMA.solution : type_of% @OMA.S_mo_117075.main := by
  refine ⟨fun X E => ⟨fun T => ⟨grp E T, fun x y =>
    ⟨⟨fiber E x y⟩, ⟨Equiv.refl _⟩⟩⟩, fun T x => ⟨(fiber E x x).symm⟩⟩, ?_, ?_, ?_⟩
  · intro k _ n X T
    let x : T ⟶ X := Scheme.Spec.map (CommRingCat.ofHom (RingHom.fst k k)).op
    let y : T ⟶ X := Scheme.Spec.map (CommRingCat.ofHom (RingHom.snd k k)).op
    obtain ⟨a, h, j⟩ := fiber (freeRank X n) x y (pb x n ≪≫ (pb y n).symm)
    refine ⟨a, ?_⟩
    rw [h, j]
    intro he
    have hh := Quiver.Hom.op_inj (Scheme.Spec.map_injective he)
    exact one_ne_zero (show (1 : k) = 0 from
      congrArg (fun f : CommRingCat.of (k × k) ⟶ CommRingCat.of k => f (1, 0)) hh)
  · rintro X T E n x y ⟨i⟩ ⟨j⟩
    exact torsor ((fiber E x y).symm.trans ((Iso.isoCongr i j).trans (gl T n).toEquiv))
  · intro k _ n X
    let e : Aut (freeRank X n) ≃* Matrix.GeneralLinearGroup (Fin n) k :=
      (gl X n).trans (Units.mapEquiv
        (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.mapMatrix.toMulEquiv)
    let i := (Scheme.Modules.pullbackId X).app (freeRank X n)
    exact ⟨⟨e⟩, ⟨(fiber _ (𝟙 X) (𝟙 X)).symm.trans ((Iso.isoCongr i i).trans e.toEquiv)⟩⟩
