import OMAStatements.S_mo_501096

open OMA.S_mo_501096 CategoryTheory Opposite

namespace OMA.P_mo_501096

universe u v
variable {C : Type} [Category.{0} C] {FC : FiniteProdCat C}
variable {D : Type u} [Category.{v} D] {CD : StrictCCC D}

structure Model (FC : FiniteProdCat C) (CD : StrictCCC D) where
  F : C ⥤ D
  oh : F.obj FC.one ⟶ CD.one
  oi : CD.one ⟶ F.obj FC.one
  ph : ∀ X Y, F.obj (FC.prod X Y) ⟶ CD.prod (F.obj X) (F.obj Y)
  pi : ∀ X Y, CD.prod (F.obj X) (F.obj Y) ⟶ F.obj (FC.prod X Y)
  ohi : oh ≫ oi = 𝟙 _
  oih : oi ≫ oh = 𝟙 _
  phi : ∀ X Y, ph X Y ≫ pi X Y = 𝟙 _
  pih : ∀ X Y, pi X Y ≫ ph X Y = 𝟙 _
  pf : ∀ X Y, pi X Y ≫ F.map (FC.fst X Y) = CD.fst (F.obj X) (F.obj Y)
  ps : ∀ X Y, pi X Y ≫ F.map (FC.snd X Y) = CD.snd (F.obj X) (F.obj Y)

def obj (M : Model FC CD) : FreeCCCObj C → D
  | .atom X => M.F.obj X
  | .unit => CD.one
  | .prod A B => CD.prod (obj M A) (obj M B)
  | .exp A B => CD.exp (obj M A) (obj M B)

def term (M : Model FC CD) : ∀ {A B}, FreeCCCTerm FC A B → (obj M A ⟶ obj M B)
  | _, _, .emb f => M.F.map f
  | _, _, .id _ => 𝟙 _
  | _, _, .comp f g => term M f ≫ term M g
  | _, _, .toUnit _ => CD.toOne _
  | _, _, .fst _ _ => CD.fst _ _
  | _, _, .snd _ _ => CD.snd _ _
  | _, _, .pair f g => CD.pair (term M f) (term M g)
  | _, _, .eval _ _ => CD.eval _ _
  | _, _, .curry f => CD.curry (term M f)
  | _, _, .oneIsoHom => M.oh
  | _, _, .oneIsoInv => M.oi
  | _, _, .prodIsoHom X Y => M.ph X Y
  | _, _, .prodIsoInv X Y => M.pi X Y

theorem sound (M : Model FC CD) {A B} {f g : FreeCCCTerm FC A B} (h : FreeCCCEq FC f g) :
    term M f = term M g := by
  induction h <;> simp_all only [term, obj, Category.id_comp, Category.comp_id, Category.assoc,
    Functor.map_id, Functor.map_comp, CD.pair_fst, CD.pair_snd, CD.pair_uniq,
    CD.eval_curry, CD.curry_uniq, M.ohi, M.oih, M.phi, M.pih, M.pf, M.ps]
  all_goals first | exact M.pf _ _ | exact M.ps _ _ | exact M.phi _ _ | exact M.pih _ _ | exact M.ohi | exact M.oih | exact CD.toOne_uniq _ | exact CD.pair_uniq _ | exact CD.eval_curry _ | exact CD.curry_uniq _ | exact CD.pair_fst _ _ | exact CD.pair_snd _ _ | aesop

def sem (M : Model FC CD) : FreeCCC FC ⥤ D where
  obj A := obj M A.obj
  map := Quot.lift (term M) (fun _ _ => sound M)
  map_id _ := rfl
  map_comp f g := by
    induction f using Quot.ind
    induction g using Quot.ind
    rfl

def strictModel (F : StrictFPFunctor FC CD.toFiniteProdCat) : Model FC CD where
  F := F.toFunctor
  oh := eqToHom F.map_one
  oi := eqToHom F.map_one.symm
  ph X Y := eqToHom (F.map_prod X Y)
  pi X Y := eqToHom (F.map_prod X Y).symm
  ohi := by simp
  oih := by simp
  phi _ _ := by simp
  pih _ _ := by simp
  pf := F.map_fst
  ps := F.map_snd

def extend (F : StrictFPFunctor FC CD.toFiniteProdCat) : StrictCCCFunctor (freeCCCStructure FC) CD where
  toFunctor := sem (strictModel F)
  map_one := rfl
  map_prod _ _ := rfl
  map_fst _ _ := by exact Category.id_comp _
  map_snd _ _ := by exact Category.id_comp _
  map_exp _ _ := rfl
  map_eval _ _ := by exact Category.id_comp _

def rep (FC : FiniteProdCat C) (T : C) : Model FC setCCC where
  F :=
    { obj := fun X => T ⟶ X
      map := fun f => TypeCat.ofHom (fun g => g ≫ f)
      map_id := by intro; ext; simp
      map_comp := by intro; intros; ext; simp }
  oh := TypeCat.ofHom (fun _ => PUnit.unit)
  oi := TypeCat.ofHom (fun _ => FC.toOne T)
  ph X Y := TypeCat.ofHom (fun h => (h ≫ FC.fst X Y, h ≫ FC.snd X Y))
  pi _ _ := TypeCat.ofHom (fun p => FC.pair p.1 p.2)
  ohi := by ext h; exact (FC.toOne_uniq h).symm
  oih := by ext h; change PUnit.unit = h; exact Subsingleton.elim _ _
  phi _ _ := by ext h; exact FC.pair_uniq h
  pih _ _ := by ext h; exact Prod.ext (FC.pair_fst h.1 h.2) (FC.pair_snd h.1 h.2)
  pf _ _ := by ext h; exact FC.pair_fst h.1 h.2
  ps _ _ := by ext h; exact FC.pair_snd h.1 h.2

theorem presh_idem :
    selfCompEndo (presheafCCC FinSetOp) ((yonedaPsh FinSetOp).obj ⟨1⟩) =
    𝟙 ((presheafCCC FinSetOp).exp ((yonedaPsh FinSetOp).obj ⟨1⟩)
      ((yonedaPsh FinSetOp).obj ⟨1⟩)) := by
  ext c a
  apply Subtype.ext
  funext d u x
  change a.1 d u (a.1 d u x) = a.1 d u x
  let t : FinSetOp := finSetOpFP.prod c.unop ⟨1⟩
  let p : t ⟶ c.unop := finSetOpFP.fst _ _
  let q : t ⟶ (⟨1⟩ : FinSetOp) := finSetOpFP.snd _ _
  let b := a.1 (op t) p q
  have hh (y : d.unop ⟶ (⟨1⟩ : FinSetOp)) :
      a.1 d u y = finSetOpFP.pair u y ≫ b := by
    have h := a.2 (finSetOpFP.pair u y).op p q
    change finSetOpFP.pair u y ≫ b =
      a.1 d (finSetOpFP.pair u y ≫ p) (finSetOpFP.pair u y ≫ q) at h
    rw [show finSetOpFP.pair u y ≫ p = u from finSetOpFP.pair_fst u y,
      show finSetOpFP.pair u y ≫ q = y from finSetOpFP.pair_snd u y] at h
    exact h.symm
  funext i
  have hx := congrFun (hh x) i
  have hy := congrFun (hh (a.1 d u x)) i
  rw [hy, hx]
  change (if h : (b i).val < c.unop.dim then u ⟨_, h⟩ else
    (a.1 d u x) ⟨_, _⟩) = (if h : (b i).val < c.unop.dim then u ⟨_, h⟩ else x ⟨_, _⟩)
  split
  next => rfl
  next h =>
    have e : (⟨(b i).val - c.unop.dim, by have := (b i).isLt; change (b i).val < c.unop.dim + 1 at this; omega⟩ : Fin 1) = i := Subsingleton.elim _ _
    rw [e, hx]
    change (if h' : (b i).val < c.unop.dim then u ⟨_, h'⟩ else x ⟨_, _⟩) = x i
    simp only [h, dite_false]
    rw [e]

end OMA.P_mo_501096

open OMA.P_mo_501096 in
theorem OMA.solution : type_of% @OMA.S_mo_501096.main := by
  refine ⟨?_, ?_, presh_idem, ?_, ?_⟩
  · intro C _ FC D _ CD F
    refine ⟨extend F, fun _ => rfl, ?_, ?_⟩
    · intro X Y f
      exact (Category.id_comp _).trans (Category.comp_id _)
    · intro H h A
      cases A with
      | mk a =>
        induction a with
        | atom X => exact h X
        | unit => exact H.map_one
        | prod A B ha hb =>
          exact (H.map_prod ⟨A⟩ ⟨B⟩).trans (congrArg₂ CD.prod ha hb)
        | exp A B ha hb =>
          exact (H.map_exp ⟨A⟩ ⟨B⟩).trans (congrArg₂ CD.exp ha hb)
  · intro C _ FC X Y f g h
    have e := congrArg (fun k => (sem (rep FC X)).map k) h
    have e' := congrArg (fun k : (X ⟶ X) ⟶ (X ⟶ Y) => k (𝟙 X)) e
    change 𝟙 X ≫ f = 𝟙 X ≫ g at e'
    simpa using e'
  · intro h
    have e := congrArg (fun k : (Bool → Bool) ⟶ (Bool → Bool) => k Bool.not false) h
    change false = true at e
    contradiction
  · intro h
    have e := congrArg (fun k => (sem (rep finSetOpFP ⟨2⟩)).map k) h
    let f : (⟨2⟩ : FinSetOp) ⟶ ⟨1⟩ := fun _ => 0
    let n : ((⟨2⟩ : FinSetOp) ⟶ ⟨1⟩) → ((⟨2⟩ : FinSetOp) ⟶ ⟨1⟩) :=
      fun g _ => if g 0 = 0 then 1 else 0
    let E : Type := (⟨2⟩ : FinSetOp) ⟶ ⟨1⟩
    have e' := congrArg (fun k : (E → E) ⟶ (E → E) => k n f (0 : Fin 1)) e
    change (0 : Fin 2) = 1 at e'
    contradiction
