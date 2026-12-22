import OMAStatements.S_mo_101499

open OMA.S_mo_101499
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open ExactPairing HasRightDual

namespace OMA.P_mo_101499

def liftPB (s : PullbackCone terminal terminal) : s.pt ⟶ loops (Bool × Bool) where
  obj := fun _ => Quiver.SingleObj.star (Bool × Bool)
  map := fun f => (s.fst.map f, s.snd.map f)

lemma pf_heq {A B : Quiv} {F G : A ⟶ B} (h : F = G) {x y : A} (f : x ⟶ y) :
    HEq (F.map f) (G.map f) := by cases h; rfl

lemma single_ext {A : Quiv} {E : Type} {F G : A ⟶ loops E}
    (h : ∀ (x y : A) (f : x ⟶ y), (F.map f : E) = G.map f) : F = G := by
  apply Prefunctor.ext' (fun _ => Quiver.SingleObj.ext)
  intro x y f
  exact (h x y f).trans (eq_of_heq (Quiver.homOfEq_heq _ _ (G.map f))).symm

def pbLimit : IsLimit sourceCone := by
  unfold sourceCone
  apply PullbackCone.IsLimit.mk _ liftPB
  · intro s
    apply single_ext
    intros
    rfl
  · intro s
    apply single_ext
    intros
    rfl
  · intro s m h1 h2
    apply single_ext
    intro x y f
    apply Prod.ext
    · exact eq_of_heq (pf_heq h1 f)
    · exact eq_of_heq (pf_heq h2 f)

def scalar {A : Pivotal} {x : A.obj} (f : x ⟶ x) : 𝟙_ A.obj ⟶ 𝟙_ A.obj :=
  η_ x (rightDual x) ≫ ((f ≫ (A.pivotal x).hom) ⊗ₘ 𝟙 (rightDual x)) ≫
    ε_ (rightDual x) (rightDual (rightDual x))

lemma map_scalar {A B : Pivotal} (F : PivotalMap A B) {x : A.obj} (f : x ⟶ x) :
    HEq (F.F.map (scalar f)) (scalar (F.F.map f)) := by
  have e := F.dualObj x
  have d : F.F.obj (rightDual (rightDual x)) = rightDual (rightDual (F.F.obj x)) :=
    (F.dualObj (rightDual x)).trans (congrArg (fun y : B.obj => rightDual y) e)
  have t : F.F.obj (x ⊗ rightDual x) = F.F.obj x ⊗ rightDual (F.F.obj x) := by
    rw [F.tensorObj, e]
  have u : F.F.obj (rightDual (rightDual x) ⊗ rightDual x) =
      rightDual (rightDual (F.F.obj x)) ⊗ rightDual (F.F.obj x) := by
    rw [F.tensorObj, d, e]
  have hm : HEq (F.F.map (f ≫ (A.pivotal x).hom))
      (F.F.map f ≫ (B.pivotal (F.F.obj x)).hom) := by
    rw [F.F.map_comp]
    exact heq_comp rfl rfl d HEq.rfl (F.pivotalMap x)
  have hi : HEq (F.F.map (𝟙 (rightDual x))) (𝟙 (rightDual (F.F.obj x))) := by
    rw [F.F.map_id]
    exact congr_arg_heq (fun y : B.obj => 𝟙 y) e
  have ht := F.tensorMap (f ≫ (A.pivotal x).hom) (𝟙 (rightDual x))
  have ht' : HEq (F.F.map (f ≫ (A.pivotal x).hom) ⊗ₘ F.F.map (𝟙 (rightDual x)))
      ((F.F.map f ≫ (B.pivotal (F.F.obj x)).hom) ⊗ₘ 𝟙 (rightDual (F.F.obj x))) := by
    congr!
  have hc : HEq (F.F.map (ε_ (rightDual x) (rightDual (rightDual x))))
      (ε_ (rightDual (F.F.obj x)) (rightDual (rightDual (F.F.obj x)))) := by
    exact (F.capMap (rightDual x)).trans
      (congr_arg_heq (fun y : B.obj => ε_ y (rightDual y)) e)
  unfold scalar
  simp only [Functor.map_comp]
  exact heq_comp F.unitObj t F.unitObj (F.cupMap x)
    (heq_comp t u F.unitObj (ht.trans ht') hc)

lemma scalar_comm (A : Pivotal) (f g : 𝟙_ A.obj ⟶ 𝟙_ A.obj) : f ≫ g = g ≫ f := by
  have h := MonoidalCategory.tensorHom_comp_tensorHom f (𝟙 _) (𝟙 _) g
  have k := MonoidalCategory.tensorHom_comp_tensorHom (𝟙 _) g f (𝟙 _)
  simp only [Category.comp_id, Category.id_comp, tensorHom_id, id_tensorHom] at h k
  have hn := rightUnitor_naturality f
  have hk := leftUnitor_naturality g
  rw [← unitors_equal] at hn
  apply (cancel_epi (λ_ (𝟙_ A.obj)).hom).mp
  calc
    _ = (f ▷ 𝟙_ A.obj) ≫ (𝟙_ A.obj ◁ g) ≫ (λ_ (𝟙_ A.obj)).hom := by rw [hk, ← Category.assoc (f ▷ 𝟙_ A.obj), hn, Category.assoc]
    _ = (𝟙_ A.obj ◁ g) ≫ (f ▷ 𝟙_ A.obj) ≫ (λ_ (𝟙_ A.obj)).hom := by rw [← Category.assoc, h, ← k, Category.assoc]
    _ = _ := by rw [hn, ← Category.assoc (𝟙_ A.obj ◁ g), hk, Category.assoc]

abbrev D := SingleObj (Fin 2)

instance : MonoidalCategory D where
  tensorObj := fun _ _ => default
  whiskerLeft := fun _ _ _ f => f
  whiskerRight := fun f _ => f
  tensorUnit := default
  associator := fun _ _ _ => Iso.refl _
  leftUnitor := fun _ => ⟨(1 : Fin 2), (1 : Fin 2), rfl, rfl⟩
  rightUnitor := fun _ => ⟨(1 : Fin 2), (1 : Fin 2), rfl, rfl⟩
  tensorHom_comp_tensorHom := by
    intro X Y Z U V W f g h k
    change ((show Fin 2 from k) * (show Fin 2 from h)) * ((show Fin 2 from g) * (show Fin 2 from f)) = _
    change _ = ((show Fin 2 from k) * (show Fin 2 from g)) * ((show Fin 2 from h) * (show Fin 2 from f))
    ac_rfl
  associator_naturality := by intros; simp only [SingleObj.comp_as_mul, Iso.refl_hom, SingleObj.id_as_one, mul_one, one_mul]; ac_rfl
  leftUnitor_naturality := by intro X Y f; exact mul_comm (1 : Fin 2) (show Fin 2 from f)
  rightUnitor_naturality := by intro X Y f; exact mul_comm (1 : Fin 2) (show Fin 2 from f)

instance : RightRigidCategory D where
  rightDual X := {
    rightDual := default
    exact := { coevaluation' := (1 : Fin 2), evaluation' := (1 : Fin 2),
               coevaluation_evaluation' := rfl, evaluation_coevaluation' := rfl } }

abbrev model : Pivotal where
  obj := D
  pivotal X := ⟨(1 : Fin 2), (1 : Fin 2), rfl, rfl⟩
  naturality := by intro X Y f; fin_cases f <;> rfl
  unit := rfl
  tensor := by intros; rfl

lemma scalar_model {x : model.obj} (f : x ⟶ x) : (scalar f : Fin 2) = f := by
  fin_cases f <;> rfl

def genObj {E : Type} (P : FreeOn (loops E)) : P.value.obj := P.gen.obj (Quiver.SingleObj.star E)
def edge {E : Type} (P : FreeOn (loops E)) (i : E) : genObj P ⟶ genObj P :=
  P.gen.map (Quiver.SingleObj.toHom i)

def unitLoop (A : Pivotal) (s : 𝟙_ A.obj ⟶ 𝟙_ A.obj) : loops Unit ⟶ A.graph :=
  @loopMap Unit A.graph (𝟙_ A.obj) (fun _ => s)

lemma loop_eq {A B : Pivotal} (F : PivotalMap A B)
    {f g : 𝟙_ A.obj ⟶ 𝟙_ A.obj} (h : F.F.map f = F.F.map g) :
    unitLoop A f ≫ F.graphMap = unitLoop A g ≫ F.graphMap := by
  refine Prefunctor.ext' (F := unitLoop A f ≫ F.graphMap) (G := unitLoop A g ≫ F.graphMap) (fun _ => rfl) ?_
  intro x y e
  change F.F.map f = Quiver.homOfEq (F.F.map g) rfl rfl
  rw [Quiver.homOfEq_rfl]
  exact h

lemma compare {A B : Pivotal} (F : PivotalMap A B) {x : A.obj} (a b c d : x ⟶ x)
    (h : scalar (F.F.map a) ≫ scalar (F.F.map b) =
      scalar (F.F.map c) ≫ scalar (F.F.map d)) :
    F.F.map (scalar a ≫ scalar b) = F.F.map (scalar c ≫ scalar d) := by
  simp only [Functor.map_comp]
  exact eq_of_heq ((heq_comp F.unitObj F.unitObj F.unitObj (map_scalar F a) (map_scalar F b)).trans
    ((heq_of_eq h).trans (heq_comp F.unitObj F.unitObj F.unitObj (map_scalar F c) (map_scalar F d)).symm))

end OMA.P_mo_101499

open OMA.P_mo_101499

theorem OMA.solution : type_of% @OMA.S_mo_101499.main := by
  classical
  refine ⟨⟨pbLimit⟩, ?_⟩
  intro P X Y
  obtain ⟨L, hL, _⟩ := P.lift_unique X.value (first ≫ X.gen)
  obtain ⟨R, hR, _⟩ := P.lift_unique Y.value (second ≫ Y.gen)
  refine ⟨L, R, hL, hR, unitLoop P.value
    (scalar (edge P (false,false)) ≫ scalar (edge P (true,true))),
    unitLoop P.value (scalar (edge P (false,true)) ≫ scalar (edge P (true,false))), ?_, ?_, ?_⟩
  · intro he
    let val : Bool × Bool → Fin 2 := fun p => if p = (false,false) then 0 else 1
    let lab : loops (Bool × Bool) ⟶ model.graph := loopMap (G := model.graph) (Quiver.SingleObj.star (Fin 2)) val
    obtain ⟨M, hM, _⟩ := P.lift_unique model lab
    have v (p : Bool × Bool) : @Eq (Fin 2) (M.F.map (edge P p)) (val p) :=
      eq_of_heq (pf_heq hM (Quiver.SingleObj.toHom p))
    have hh := eq_of_heq (pf_heq he (Quiver.SingleObj.toHom ()))
    change scalar (edge P (false,false)) ≫ scalar (edge P (true,true)) =
      scalar (edge P (false,true)) ≫ scalar (edge P (true,false)) at hh
    have he' := congrArg (fun f => M.F.map f) hh
    simp only [Functor.map_comp] at he'
    have vs (p : Bool × Bool) : @Eq (Fin 2) (M.F.map (scalar (edge P p))) (val p) :=
      (eq_of_heq (map_scalar M (edge P p))).trans ((scalar_model _).trans (v p))
    change (show Fin 2 from M.F.map (scalar (edge P (true,true)))) * (show Fin 2 from M.F.map (scalar (edge P (false,false)))) =
      (show Fin 2 from M.F.map (scalar (edge P (true,false)))) * (show Fin 2 from M.F.map (scalar (edge P (false,true)))) at he'
    rw [vs, vs, vs, vs] at he'
    change (1 : Fin 2) * 0 = 1 * 1 at he'
    exact (by decide : ¬ ((1 : Fin 2) * 0 = 1 * 1)) he'
  · apply loop_eq
    apply OMA.P_mo_101499.compare
    have h0 : L.F.map (edge P (false,false)) = L.F.map (edge P (false,true)) :=
      eq_of_heq ((pf_heq hL (Quiver.SingleObj.toHom (false,false))).trans (pf_heq hL (Quiver.SingleObj.toHom (false,true))).symm)
    have h1 : L.F.map (edge P (true,true)) = L.F.map (edge P (true,false)) :=
      eq_of_heq ((pf_heq hL (Quiver.SingleObj.toHom (true,true))).trans (pf_heq hL (Quiver.SingleObj.toHom (true,false))).symm)
    rw [h0, h1]
  · apply loop_eq
    apply OMA.P_mo_101499.compare
    have h0 : R.F.map (edge P (false,false)) = R.F.map (edge P (true,false)) :=
      eq_of_heq ((pf_heq hR (Quiver.SingleObj.toHom (false,false))).trans (pf_heq hR (Quiver.SingleObj.toHom (true,false))).symm)
    have h1 : R.F.map (edge P (true,true)) = R.F.map (edge P (false,true)) :=
      eq_of_heq ((pf_heq hR (Quiver.SingleObj.toHom (true,true))).trans (pf_heq hR (Quiver.SingleObj.toHom (false,true))).symm)
    rw [h0, h1, scalar_comm]
