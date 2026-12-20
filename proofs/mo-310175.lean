import OMAStatements.S_mo_310175

namespace OMA.S_mo_310175

/-! ### Part 3d: Thin-Hom Stabilization (used also in Part 2a) -/

private theorem part3d (M : StrictMonCat)
    (hsub : ∀ (x y : M.cat.Obj) (f g : M.cat.Hom x y), f = g)
    (β : ∀ x y : M.cat.Obj, M.cat.Hom (M.tensorObj x y) (M.tensorObj y x)) :
    ∃ B : Braiding M, B.beta = β ∧ B.IsSymmetric :=
  ⟨{ beta := β
     betaInv := fun x y => β y x
     left_inv := fun _ _ => hsub _ _ _ _
     right_inv := fun _ _ => hsub _ _ _ _
     nat := fun _ _ => hsub _ _ _ _
     hex1 := fun _ _ _ => hsub _ _ _ _
     hex2 := fun _ _ _ => hsub _ _ _ _ },
   rfl, fun _ _ => hsub _ _ _ _⟩

/-! ### Part 1a: `StrictMonCat` on `HoCat R.toRelCat` -/

private def zzTensorLeft (R : RelMonoidalCat) (x : R.mon.cat.Obj) :
    ∀ {y z : R.toRelCat.cat.Obj}, ZigZag R.toRelCat y z → ZigZag R.toRelCat (R.mon.tensorObj x y) (R.mon.tensorObj x z)
  | _, _, .nil a => ZigZag.nil (R := R.toRelCat) (R.mon.tensorObj x a)
  | _, _, .fwd f rest => .fwd (R.mon.tensorHom (R.mon.cat.id x) f) (zzTensorLeft R x rest)
  | _, _, .bwd w hw rest => .bwd (R.mon.tensorHom (R.mon.cat.id x) w) (R.W_tensor (R.W_id x) hw) (zzTensorLeft R x rest)

private def zzTensorRight (R : RelMonoidalCat) (z : R.mon.cat.Obj) :
    ∀ {x y : R.toRelCat.cat.Obj}, ZigZag R.toRelCat x y → ZigZag R.toRelCat (R.mon.tensorObj x z) (R.mon.tensorObj y z)
  | _, _, .nil a => ZigZag.nil (R := R.toRelCat) (R.mon.tensorObj a z)
  | _, _, .fwd f rest => .fwd (R.mon.tensorHom f (R.mon.cat.id z)) (zzTensorRight R z rest)
  | _, _, .bwd w hw rest => .bwd (R.mon.tensorHom w (R.mon.cat.id z)) (R.W_tensor hw (R.W_id z)) (zzTensorRight R z rest)

private theorem zzTensorLeft_append (R : RelMonoidalCat) (x : R.mon.cat.Obj)
    {a b c : R.toRelCat.cat.Obj} (p : ZigZag R.toRelCat a b) (q : ZigZag R.toRelCat b c) :
    zzTensorLeft R x (p.append q) = (zzTensorLeft R x p).append (zzTensorLeft R x q) := by
  induction p with
  | nil _ => rfl
  | fwd f _ ih => exact congrArg (ZigZag.fwd _) (ih q)
  | bwd w hw _ ih => exact congrArg (ZigZag.bwd _ _) (ih q)

private theorem zzTensorRight_append (R : RelMonoidalCat) (z : R.mon.cat.Obj)
    {a b c : R.toRelCat.cat.Obj} (p : ZigZag R.toRelCat a b) (q : ZigZag R.toRelCat b c) :
    zzTensorRight R z (p.append q) = (zzTensorRight R z p).append (zzTensorRight R z q) := by
  induction p with
  | nil _ => rfl
  | fwd f _ ih => exact congrArg (ZigZag.fwd _) (ih q)
  | bwd w hw _ ih => exact congrArg (ZigZag.bwd _ _) (ih q)

private theorem zzTensorLeft_hoRel (R : RelMonoidalCat) (x : R.mon.cat.Obj)
    {a b : R.toRelCat.cat.Obj} {p q : ZigZag R.toRelCat a b} (h : HoRel R.toRelCat p q) :
    HoRel R.toRelCat (zzTensorLeft R x p) (zzTensorLeft R x q) := by
  induction h with
  | fwd_id p =>
    dsimp only [zzTensorLeft]
    erw [show R.mon.tensorHom (R.mon.cat.id x) (R.toRelCat.cat.id _) = R.toRelCat.cat.id _ from R.mon.tensor_id x _]
    exact HoRel.fwd_id _
  | fwd_comp f g p =>
    dsimp only [zzTensorLeft]
    have hc : R.toRelCat.cat.comp (R.mon.tensorHom (R.mon.cat.id x) g) (R.mon.tensorHom (R.mon.cat.id x) f) =
        R.mon.tensorHom (R.mon.cat.id x) (R.toRelCat.cat.comp g f) := by
      erw [← R.mon.tensor_comp, R.mon.cat.id_comp]; rfl
    rw [← hc]
    exact HoRel.fwd_comp _ _ _
  | bwd_fwd w hw p => exact HoRel.bwd_fwd _ _ _
  | fwd_bwd w hw p => exact HoRel.fwd_bwd _ _ _
  | cong_fwd f _ ih => exact HoRel.cong_fwd _ ih
  | cong_bwd w hw _ ih => exact HoRel.cong_bwd _ _ ih

private theorem zzTensorRight_hoRel (R : RelMonoidalCat) (z : R.mon.cat.Obj)
    {a b : R.toRelCat.cat.Obj} {p q : ZigZag R.toRelCat a b} (h : HoRel R.toRelCat p q) :
    HoRel R.toRelCat (zzTensorRight R z p) (zzTensorRight R z q) := by
  induction h with
  | fwd_id p =>
    dsimp only [zzTensorRight]
    erw [show R.mon.tensorHom (R.toRelCat.cat.id _) (R.mon.cat.id z) = R.toRelCat.cat.id _ from R.mon.tensor_id _ z]
    exact HoRel.fwd_id _
  | fwd_comp f g p =>
    dsimp only [zzTensorRight]
    have hc : R.toRelCat.cat.comp (R.mon.tensorHom g (R.mon.cat.id z)) (R.mon.tensorHom f (R.mon.cat.id z)) =
        R.mon.tensorHom (R.toRelCat.cat.comp g f) (R.mon.cat.id z) := by
      erw [← R.mon.tensor_comp, R.mon.cat.id_comp]; rfl
    rw [← hc]
    exact HoRel.fwd_comp _ _ _
  | bwd_fwd w hw p => exact HoRel.bwd_fwd _ _ _
  | fwd_bwd w hw p => exact HoRel.fwd_bwd _ _ _
  | cong_fwd f _ ih => exact HoRel.cong_fwd _ ih
  | cong_bwd w hw _ ih => exact HoRel.cong_bwd _ _ ih

private def hoTensorLeft (R : RelMonoidalCat) (x : R.mon.cat.Obj) {y z : R.mon.cat.Obj}
    (q : (HoCat R.toRelCat).Hom y z) :
    (HoCat R.toRelCat).Hom (R.mon.tensorObj x y) (R.mon.tensorObj x z) :=
  Quot.lift (fun p => Quot.mk (HoRel R.toRelCat) (zzTensorLeft R x p))
    (fun _ _ h => Quot.sound (zzTensorLeft_hoRel R x h)) q

private def hoTensorRight (R : RelMonoidalCat) (z : R.mon.cat.Obj) {x y : R.mon.cat.Obj}
    (p : (HoCat R.toRelCat).Hom x y) :
    (HoCat R.toRelCat).Hom (R.mon.tensorObj x z) (R.mon.tensorObj y z) :=
  Quot.lift (fun q => Quot.mk (HoRel R.toRelCat) (zzTensorRight R z q))
    (fun _ _ h => Quot.sound (zzTensorRight_hoRel R z h)) p

private theorem hoTensorLeft_comp (R : RelMonoidalCat) (x : R.mon.cat.Obj)
    {a b c : R.mon.cat.Obj} (g : (HoCat R.toRelCat).Hom b c) (f : (HoCat R.toRelCat).Hom a b) :
    hoTensorLeft R x ((HoCat R.toRelCat).comp g f) =
      (HoCat R.toRelCat).comp (hoTensorLeft R x g) (hoTensorLeft R x f) := by
  induction f using Quot.ind with
  | _ p =>
    induction g using Quot.ind with
    | _ q => exact congrArg (Quot.mk _) (zzTensorLeft_append R x p q)

private theorem hoTensorRight_comp (R : RelMonoidalCat) (z : R.mon.cat.Obj)
    {a b c : R.mon.cat.Obj} (g : (HoCat R.toRelCat).Hom b c) (f : (HoCat R.toRelCat).Hom a b) :
    hoTensorRight R z ((HoCat R.toRelCat).comp g f) =
      (HoCat R.toRelCat).comp (hoTensorRight R z g) (hoTensorRight R z f) := by
  induction f using Quot.ind with
  | _ p =>
    induction g using Quot.ind with
    | _ q => exact congrArg (Quot.mk _) (zzTensorRight_append R z p q)

private theorem ho_fwd_comp_eq (R : RelCat) {x y z : R.cat.Obj}
    (g : R.cat.Hom y z) (f : R.cat.Hom x y) :
    (HoCat R).comp (Quot.mk (HoRel R) (.fwd g (.nil z))) (Quot.mk (HoRel R) (.fwd f (.nil y))) =
    Quot.mk (HoRel R) (.fwd (R.cat.comp g f) (.nil z)) :=
  Quot.sound (HoRel.fwd_comp f g (.nil z))

private theorem ho_bwd_left_inv (R : RelCat) {x y : R.cat.Obj} (w : R.cat.Hom x y) (hw : R.W w) :
    (HoCat R).comp (Quot.mk (HoRel R) (.bwd w hw (.nil x))) (Quot.mk (HoRel R) (.fwd w (.nil y))) =
    (HoCat R).id x :=
  Quot.sound (HoRel.bwd_fwd w hw (.nil x))

private theorem ho_bwd_right_inv (R : RelCat) {x y : R.cat.Obj} (w : R.cat.Hom x y) (hw : R.W w) :
    (HoCat R).comp (Quot.mk (HoRel R) (.fwd w (.nil y))) (Quot.mk (HoRel R) (.bwd w hw (.nil x))) =
    (HoCat R).id y :=
  Quot.sound (HoRel.fwd_bwd w hw (.nil y))

private theorem ho_interchange (R : RelMonoidalCat) {x₁ y₁ x₂ y₂ : R.toRelCat.cat.Obj}
    (p : (HoCat R.toRelCat).Hom x₁ y₁) (q : (HoCat R.toRelCat).Hom x₂ y₂) :
    (HoCat R.toRelCat).comp (hoTensorLeft R y₁ q) (hoTensorRight R x₂ p) =
    (HoCat R.toRelCat).comp (hoTensorRight R y₂ p) (hoTensorLeft R x₁ q) := by
  have hff : ∀ {a₁ b₁ a₂ b₂ : R.mon.cat.Obj} (f : R.mon.cat.Hom a₁ b₁) (g : R.mon.cat.Hom a₂ b₂),
      (HoCat R.toRelCat).comp
        (Quot.mk (HoRel R.toRelCat) (.fwd (R.mon.tensorHom (R.mon.cat.id b₁) g) (.nil _)))
        (Quot.mk (HoRel R.toRelCat) (.fwd (R.mon.tensorHom f (R.mon.cat.id a₂)) (.nil _))) =
      (HoCat R.toRelCat).comp
        (Quot.mk (HoRel R.toRelCat) (.fwd (R.mon.tensorHom f (R.mon.cat.id b₂)) (.nil _)))
        (Quot.mk (HoRel R.toRelCat) (.fwd (R.mon.tensorHom (R.mon.cat.id a₁) g) (.nil _))) := by
    intro a₁ b₁ a₂ b₂ f g
    erw [ho_fwd_comp_eq, ho_fwd_comp_eq]
    congr 1; congr 1
    show R.mon.cat.comp (R.mon.tensorHom (R.mon.cat.id b₁) g) (R.mon.tensorHom f (R.mon.cat.id a₂)) =
         R.mon.cat.comp (R.mon.tensorHom f (R.mon.cat.id b₂)) (R.mon.tensorHom (R.mon.cat.id a₁) g)
    rw [← R.mon.tensor_comp, ← R.mon.tensor_comp, R.mon.cat.id_comp, R.mon.cat.comp_id, R.mon.cat.comp_id, R.mon.cat.id_comp]
  have hstep_q : ∀ {a₁ b₁ a₂ b₂ : R.toRelCat.cat.Obj} (f : R.toRelCat.cat.Hom a₁ b₁) (q : ZigZag R.toRelCat a₂ b₂),
      (HoCat R.toRelCat).comp (hoTensorLeft R b₁ (Quot.mk _ q))
        (hoTensorRight R a₂ (Quot.mk _ (ZigZag.fwd (R := R.toRelCat) f (.nil b₁)))) =
      (HoCat R.toRelCat).comp (hoTensorRight R b₂ (Quot.mk _ (ZigZag.fwd (R := R.toRelCat) f (.nil b₁))))
        (hoTensorLeft R a₁ (Quot.mk _ q)) := by
    intro a₁ b₁ a₂ b₂ f q
    induction q with
    | nil _ =>
      dsimp only [hoTensorLeft, hoTensorRight, zzTensorLeft, zzTensorRight]
      erw [(HoCat R.toRelCat).id_comp]
    | fwd g rest ih =>
      have hq : Quot.mk (HoRel R.toRelCat) (.fwd g rest) =
          (HoCat R.toRelCat).comp (Quot.mk _ rest) (Quot.mk _ (.fwd g (.nil _))) := rfl
      erw [hq, hoTensorLeft_comp, hoTensorLeft_comp, (HoCat R.toRelCat).assoc, hff,
        ← (HoCat R.toRelCat).assoc, ih, (HoCat R.toRelCat).assoc]
    | @bwd xa ya _ w hw rest ih =>
      have hq : Quot.mk (HoRel R.toRelCat) (.bwd w hw rest) =
          (HoCat R.toRelCat).comp (Quot.mk _ rest) (Quot.mk _ (.bwd w hw (.nil _))) := rfl
      have hfb : (HoCat R.toRelCat).comp
          (Quot.mk (HoRel R.toRelCat) (.bwd (R.mon.tensorHom (R.mon.cat.id b₁) w) (R.W_tensor (R.W_id b₁) hw) (.nil _)))
          (Quot.mk (HoRel R.toRelCat) (.fwd (R.mon.tensorHom f (R.mon.cat.id xa)) (.nil _))) =
        (HoCat R.toRelCat).comp
          (Quot.mk (HoRel R.toRelCat) (.fwd (R.mon.tensorHom f (R.mon.cat.id ya)) (.nil _)))
          (Quot.mk (HoRel R.toRelCat) (.bwd (R.mon.tensorHom (R.mon.cat.id a₁) w) (R.W_tensor (R.W_id a₁) hw) (.nil _))) := by
        let wb := Quot.mk (HoRel R.toRelCat) (.bwd (R.mon.tensorHom (R.mon.cat.id b₁) w) (R.W_tensor (R.W_id b₁) hw) (.nil _))
        let wf := Quot.mk (HoRel R.toRelCat) (.fwd (R.mon.tensorHom (R.mon.cat.id b₁) w) (.nil _))
        let wa := Quot.mk (HoRel R.toRelCat) (.bwd (R.mon.tensorHom (R.mon.cat.id a₁) w) (R.W_tensor (R.W_id a₁) hw) (.nil _))
        let wfa := Quot.mk (HoRel R.toRelCat) (.fwd (R.mon.tensorHom (R.mon.cat.id a₁) w) (.nil _))
        let f1 := Quot.mk (HoRel R.toRelCat) (.fwd (R.mon.tensorHom f (R.mon.cat.id ya)) (.nil _))
        let f2 := Quot.mk (HoRel R.toRelCat) (.fwd (R.mon.tensorHom f (R.mon.cat.id xa)) (.nil _))
        calc (HoCat R.toRelCat).comp wb f2
            = (HoCat R.toRelCat).comp ((HoCat R.toRelCat).comp wb f2) ((HoCat R.toRelCat).id _) := ((HoCat R.toRelCat).comp_id _).symm
          _ = (HoCat R.toRelCat).comp ((HoCat R.toRelCat).comp wb f2) ((HoCat R.toRelCat).comp wfa wa) := by erw [ho_bwd_right_inv]
          _ = (HoCat R.toRelCat).comp wb ((HoCat R.toRelCat).comp ((HoCat R.toRelCat).comp f2 wfa) wa) := by
                erw [(HoCat R.toRelCat).assoc]
          _ = (HoCat R.toRelCat).comp wb ((HoCat R.toRelCat).comp ((HoCat R.toRelCat).comp wf f1) wa) := by erw [← hff]
          _ = (HoCat R.toRelCat).comp ((HoCat R.toRelCat).comp wb wf) ((HoCat R.toRelCat).comp f1 wa) := by
                erw [← (HoCat R.toRelCat).assoc, ← (HoCat R.toRelCat).assoc, (HoCat R.toRelCat).assoc wb]
          _ = (HoCat R.toRelCat).comp ((HoCat R.toRelCat).id _) ((HoCat R.toRelCat).comp f1 wa) := by erw [ho_bwd_left_inv]
          _ = (HoCat R.toRelCat).comp f1 wa := (HoCat R.toRelCat).id_comp _
      erw [hq, hoTensorLeft_comp, hoTensorLeft_comp, (HoCat R.toRelCat).assoc, hfb,
        ← (HoCat R.toRelCat).assoc, ih, (HoCat R.toRelCat).assoc]
  induction p using Quot.ind with
  | _ p0 =>
    induction p0 with
    | nil _ =>
      dsimp only [hoTensorRight, zzTensorRight]
      erw [(HoCat R.toRelCat).comp_id, (HoCat R.toRelCat).id_comp]
    | fwd f rest ih =>
      have hp : Quot.mk (HoRel R.toRelCat) (.fwd f rest) =
          (HoCat R.toRelCat).comp (Quot.mk _ rest) (Quot.mk _ (.fwd f (.nil _))) := rfl
      erw [hp, hoTensorRight_comp, hoTensorRight_comp, ← (HoCat R.toRelCat).assoc,
        ih, (HoCat R.toRelCat).assoc]
      induction q using Quot.ind with
      | _ q0 => erw [hstep_q f q0, ← (HoCat R.toRelCat).assoc]
    | bwd w hw rest ih =>
      have hp : Quot.mk (HoRel R.toRelCat) (.bwd w hw rest) =
          (HoCat R.toRelCat).comp (Quot.mk _ rest) (Quot.mk _ (.bwd w hw (.nil _))) := rfl
      have hbf : (HoCat R.toRelCat).comp (hoTensorLeft R _ q)
            (hoTensorRight R _ (Quot.mk _ (.bwd w hw (.nil _)))) =
          (HoCat R.toRelCat).comp (hoTensorRight R _ (Quot.mk _ (.bwd w hw (.nil _))))
            (hoTensorLeft R _ q) := by
        let wb1 := hoTensorRight R x₂ (Quot.mk _ (.bwd w hw (.nil _)))
        let wf1 := hoTensorRight R x₂ (Quot.mk _ (.fwd w (.nil _)))
        let wb2 := hoTensorRight R y₂ (Quot.mk _ (.bwd w hw (.nil _)))
        let wf2 := hoTensorRight R y₂ (Quot.mk _ (.fwd w (.nil _)))
        have hstep_w : (HoCat R.toRelCat).comp (hoTensorLeft R _ q) wf1 =
            (HoCat R.toRelCat).comp wf2 (hoTensorLeft R _ q) := by
          induction q using Quot.ind with
          | _ q0 => exact hstep_q w q0
        calc (HoCat R.toRelCat).comp (hoTensorLeft R _ q) wb1
            = (HoCat R.toRelCat).comp ((HoCat R.toRelCat).id _) ((HoCat R.toRelCat).comp (hoTensorLeft R _ q) wb1) :=
                ((HoCat R.toRelCat).id_comp _).symm
          _ = (HoCat R.toRelCat).comp ((HoCat R.toRelCat).comp wb2 wf2) ((HoCat R.toRelCat).comp (hoTensorLeft R _ q) wb1) := by
                erw [ho_bwd_left_inv]
          _ = (HoCat R.toRelCat).comp wb2 ((HoCat R.toRelCat).comp ((HoCat R.toRelCat).comp wf2 (hoTensorLeft R _ q)) wb1) := by
                erw [(HoCat R.toRelCat).assoc, ← (HoCat R.toRelCat).assoc wf2]
          _ = (HoCat R.toRelCat).comp wb2 ((HoCat R.toRelCat).comp ((HoCat R.toRelCat).comp (hoTensorLeft R _ q) wf1) wb1) := by
                erw [← hstep_w]
          _ = (HoCat R.toRelCat).comp wb2 ((HoCat R.toRelCat).comp (hoTensorLeft R _ q) ((HoCat R.toRelCat).comp wf1 wb1)) := by
                erw [(HoCat R.toRelCat).assoc (hoTensorLeft R _ q)]
          _ = (HoCat R.toRelCat).comp wb2 ((HoCat R.toRelCat).comp (hoTensorLeft R _ q) ((HoCat R.toRelCat).id _)) := by
                erw [ho_bwd_right_inv]
          _ = (HoCat R.toRelCat).comp wb2 (hoTensorLeft R _ q) := by erw [(HoCat R.toRelCat).comp_id]
      erw [hp, hoTensorRight_comp, hoTensorRight_comp, ← (HoCat R.toRelCat).assoc,
        ih, (HoCat R.toRelCat).assoc, hbf, ← (HoCat R.toRelCat).assoc]

private theorem zz_homCast_left_unit (R : RelMonoidalCat) {x y : R.toRelCat.cat.Obj}
    (p : ZigZag R.toRelCat x y) :
    homCast (C := HoCat R.toRelCat) (R.mon.left_unit x) (R.mon.left_unit y)
      (Quot.mk (HoRel R.toRelCat) (zzTensorLeft R R.mon.unit p)) =
    Quot.mk (HoRel R.toRelCat) p := by
  induction p with
  | nil a =>
    dsimp only [zzTensorLeft]
    have h : ∀ (u v : R.toRelCat.cat.Obj) (huv : u = v),
        homCast (C := HoCat R.toRelCat) huv huv (Quot.mk (HoRel R.toRelCat) (.nil u)) =
        Quot.mk (HoRel R.toRelCat) (.nil v) := by
      intro _ _ huv; subst huv; rfl
    exact h _ _ (R.mon.left_unit a)
  | fwd f rest ih =>
    have h1 : ∀ (a b c a' b' c' : R.toRelCat.cat.Obj) (ha : a = a') (hb : b = b') (hc : c = c')
        (g : R.mon.cat.Hom a b) (r : ZigZag R.toRelCat b c),
        homCast (C := HoCat R.toRelCat) ha hc (Quot.mk (HoRel R.toRelCat) (.fwd g r)) =
        (HoCat R.toRelCat).comp (homCast (C := HoCat R.toRelCat) hb hc (Quot.mk (HoRel R.toRelCat) r))
          (Quot.mk (HoRel R.toRelCat) (.fwd (homCast (C := R.mon.cat) ha hb g) (.nil b'))) := by
      intro _ _ _ _ _ _ ha hb hc _ _; subst ha; subst hb; subst hc; rfl
    dsimp only [zzTensorLeft]
    erw [h1 _ _ _ _ _ _ (R.mon.left_unit _) (R.mon.left_unit _) (R.mon.left_unit _),
      R.mon.tensorHom_left_unit, ih]
    rfl
  | bwd w hw rest ih =>
    have h1 : ∀ (a b c a' b' c' : R.toRelCat.cat.Obj) (ha : a = a') (hb : b = b') (hc : c = c')
        (g : R.mon.cat.Hom b a) (hg : R.W g) (hg' : R.W (homCast (C := R.mon.cat) hb ha g)) (r : ZigZag R.toRelCat b c),
        homCast (C := HoCat R.toRelCat) ha hc (Quot.mk (HoRel R.toRelCat) (.bwd g hg r)) =
        (HoCat R.toRelCat).comp (homCast (C := HoCat R.toRelCat) hb hc (Quot.mk (HoRel R.toRelCat) r))
          (Quot.mk (HoRel R.toRelCat) (.bwd (homCast (C := R.mon.cat) hb ha g) hg' (.nil b'))) := by
      intro _ _ _ _ _ _ ha hb hc _ _ _ _; subst ha; subst hb; subst hc; rfl
    dsimp only [zzTensorLeft]
    erw [h1 _ _ _ _ _ _ (R.mon.left_unit _) (R.mon.left_unit _) (R.mon.left_unit _) _ _
      (by erw [R.mon.tensorHom_left_unit]; exact hw), ih]
    have hcast : ∀ {a b : R.toRelCat.cat.Obj} (g1 g2 : R.mon.cat.Hom b a) (h : g1 = g2) (h1 : R.W g1) (h2 : R.W g2),
        Quot.mk (HoRel R.toRelCat) (.bwd g1 h1 (.nil b)) = Quot.mk (HoRel R.toRelCat) (.bwd g2 h2 (.nil b)) := by
      intro _ _ _ _ h _ _; subst h; rfl
    rw [hcast _ _ (R.mon.tensorHom_left_unit w) _ hw]
    rfl

private theorem zz_homCast_right_unit (R : RelMonoidalCat) {x y : R.toRelCat.cat.Obj}
    (p : ZigZag R.toRelCat x y) :
    homCast (C := HoCat R.toRelCat) (R.mon.right_unit x) (R.mon.right_unit y)
      (Quot.mk (HoRel R.toRelCat) (zzTensorRight R R.mon.unit p)) =
    Quot.mk (HoRel R.toRelCat) p := by
  induction p with
  | nil a =>
    dsimp only [zzTensorRight]
    have h : ∀ (u v : R.toRelCat.cat.Obj) (huv : u = v),
        homCast (C := HoCat R.toRelCat) huv huv (Quot.mk (HoRel R.toRelCat) (.nil u)) =
        Quot.mk (HoRel R.toRelCat) (.nil v) := by
      intro _ _ huv; subst huv; rfl
    exact h _ _ (R.mon.right_unit a)
  | fwd f rest ih =>
    have h1 : ∀ (a b c a' b' c' : R.toRelCat.cat.Obj) (ha : a = a') (hb : b = b') (hc : c = c')
        (g : R.mon.cat.Hom a b) (r : ZigZag R.toRelCat b c),
        homCast (C := HoCat R.toRelCat) ha hc (Quot.mk (HoRel R.toRelCat) (.fwd g r)) =
        (HoCat R.toRelCat).comp (homCast (C := HoCat R.toRelCat) hb hc (Quot.mk (HoRel R.toRelCat) r))
          (Quot.mk (HoRel R.toRelCat) (.fwd (homCast (C := R.mon.cat) ha hb g) (.nil b'))) := by
      intro _ _ _ _ _ _ ha hb hc _ _; subst ha; subst hb; subst hc; rfl
    dsimp only [zzTensorRight]
    erw [h1 _ _ _ _ _ _ (R.mon.right_unit _) (R.mon.right_unit _) (R.mon.right_unit _),
      R.mon.tensorHom_right_unit, ih]
    rfl
  | bwd w hw rest ih =>
    have h1 : ∀ (a b c a' b' c' : R.toRelCat.cat.Obj) (ha : a = a') (hb : b = b') (hc : c = c')
        (g : R.mon.cat.Hom b a) (hg : R.W g) (hg' : R.W (homCast (C := R.mon.cat) hb ha g)) (r : ZigZag R.toRelCat b c),
        homCast (C := HoCat R.toRelCat) ha hc (Quot.mk (HoRel R.toRelCat) (.bwd g hg r)) =
        (HoCat R.toRelCat).comp (homCast (C := HoCat R.toRelCat) hb hc (Quot.mk (HoRel R.toRelCat) r))
          (Quot.mk (HoRel R.toRelCat) (.bwd (homCast (C := R.mon.cat) hb ha g) hg' (.nil b'))) := by
      intro _ _ _ _ _ _ ha hb hc _ _ _ _; subst ha; subst hb; subst hc; rfl
    dsimp only [zzTensorRight]
    erw [h1 _ _ _ _ _ _ (R.mon.right_unit _) (R.mon.right_unit _) (R.mon.right_unit _) _ _
      (by erw [R.mon.tensorHom_right_unit]; exact hw), ih]
    have hcast : ∀ {a b : R.toRelCat.cat.Obj} (g1 g2 : R.mon.cat.Hom b a) (h : g1 = g2) (h1 : R.W g1) (h2 : R.W g2),
        Quot.mk (HoRel R.toRelCat) (.bwd g1 h1 (.nil b)) = Quot.mk (HoRel R.toRelCat) (.bwd g2 h2 (.nil b)) := by
      intro _ _ _ _ h _ _; subst h; rfl
    rw [hcast _ _ (R.mon.tensorHom_right_unit w) _ hw]
    rfl

private theorem homCast_comp {C : SmallCat} {a₁ a₂ b₁ b₂ c₁ c₂ : C.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (g : C.Hom b₁ c₁) (f : C.Hom a₁ b₁) :
    homCast ha hc (C.comp g f) = C.comp (homCast hb hc g) (homCast ha hb f) := by
  subst ha; subst hb; subst hc; rfl

private theorem zz_homCast_assoc_L (R : RelMonoidalCat) (x y : R.mon.cat.Obj) {z₁ z₂ : R.toRelCat.cat.Obj}
    (p : ZigZag R.toRelCat z₁ z₂) :
    homCast (C := HoCat R.toRelCat) (R.mon.tensor_assoc x y z₁) (R.mon.tensor_assoc x y z₂)
      (Quot.mk (HoRel R.toRelCat) (zzTensorLeft R (R.mon.tensorObj x y) p)) =
    Quot.mk (HoRel R.toRelCat) (zzTensorLeft R x (zzTensorLeft R y p)) := by
  induction p with
  | nil a =>
    dsimp only [zzTensorLeft]
    have h : ∀ (u v : R.toRelCat.cat.Obj) (huv : u = v),
        homCast (C := HoCat R.toRelCat) huv huv (Quot.mk (HoRel R.toRelCat) (.nil u)) =
        Quot.mk (HoRel R.toRelCat) (.nil v) := by intro _ _ huv; subst huv; rfl
    exact h _ _ (R.mon.tensor_assoc x y a)
  | fwd f rest ih =>
    have h1 : ∀ (a b c a' b' c' : R.toRelCat.cat.Obj) (ha : a = a') (hb : b = b') (hc : c = c')
        (g : R.mon.cat.Hom a b) (r : ZigZag R.toRelCat b c),
        homCast (C := HoCat R.toRelCat) ha hc (Quot.mk (HoRel R.toRelCat) (.fwd g r)) =
        (HoCat R.toRelCat).comp (homCast (C := HoCat R.toRelCat) hb hc (Quot.mk (HoRel R.toRelCat) r))
          (Quot.mk (HoRel R.toRelCat) (.fwd (homCast (C := R.mon.cat) ha hb g) (.nil b'))) := by
      intro _ _ _ _ _ _ ha hb hc _ _; subst ha; subst hb; subst hc; rfl
    dsimp only [zzTensorLeft]
    erw [h1 _ _ _ _ _ _ (R.mon.tensor_assoc x y _) (R.mon.tensor_assoc x y _) (R.mon.tensor_assoc x y _), ih]
    have htid := R.mon.tensorHom_assoc (R.mon.cat.id x) (R.mon.cat.id y) f
    rw [R.mon.tensor_id] at htid
    rw [htid]; rfl
  | bwd w hw rest ih =>
    have htid := R.mon.tensorHom_assoc (R.mon.cat.id x) (R.mon.cat.id y) w
    rw [R.mon.tensor_id] at htid
    have h1 : ∀ (a b c a' b' c' : R.toRelCat.cat.Obj) (ha : a = a') (hb : b = b') (hc : c = c')
        (g : R.mon.cat.Hom b a) (hg : R.W g) (hg' : R.W (homCast (C := R.mon.cat) hb ha g)) (r : ZigZag R.toRelCat b c),
        homCast (C := HoCat R.toRelCat) ha hc (Quot.mk (HoRel R.toRelCat) (.bwd g hg r)) =
        (HoCat R.toRelCat).comp (homCast (C := HoCat R.toRelCat) hb hc (Quot.mk (HoRel R.toRelCat) r))
          (Quot.mk (HoRel R.toRelCat) (.bwd (homCast (C := R.mon.cat) hb ha g) hg' (.nil b'))) := by
      intro _ _ _ _ _ _ ha hb hc _ _ _ _; subst ha; subst hb; subst hc; rfl
    dsimp only [zzTensorLeft]
    erw [h1 _ _ _ _ _ _ (R.mon.tensor_assoc x y _) (R.mon.tensor_assoc x y _) (R.mon.tensor_assoc x y _)
      (R.mon.tensorHom (R.mon.cat.id (R.mon.tensorObj x y)) w) _
      (by rw [htid]; exact R.W_tensor (R.W_id x) (R.W_tensor (R.W_id y) hw)), ih]
    have hcast : ∀ {a b : R.toRelCat.cat.Obj} (g1 g2 : R.mon.cat.Hom b a) (h : g1 = g2) (h1 : R.W g1) (h2 : R.W g2),
        Quot.mk (HoRel R.toRelCat) (.bwd g1 h1 (.nil b)) = Quot.mk (HoRel R.toRelCat) (.bwd g2 h2 (.nil b)) := by
      intro _ _ _ _ h _ _; subst h; rfl
    rw [hcast _ _ htid _ (R.W_tensor (R.W_id x) (R.W_tensor (R.W_id y) hw))]; rfl

private theorem zz_homCast_assoc_M (R : RelMonoidalCat) (x z : R.mon.cat.Obj) {y₁ y₂ : R.toRelCat.cat.Obj}
    (p : ZigZag R.toRelCat y₁ y₂) :
    homCast (C := HoCat R.toRelCat) (R.mon.tensor_assoc x y₁ z) (R.mon.tensor_assoc x y₂ z)
      (Quot.mk (HoRel R.toRelCat) (zzTensorRight R z (zzTensorLeft R x p))) =
    Quot.mk (HoRel R.toRelCat) (zzTensorLeft R x (zzTensorRight R z p)) := by
  induction p with
  | nil a =>
    dsimp only [zzTensorLeft, zzTensorRight]
    have h : ∀ (u v : R.toRelCat.cat.Obj) (huv : u = v),
        homCast (C := HoCat R.toRelCat) huv huv (Quot.mk (HoRel R.toRelCat) (.nil u)) =
        Quot.mk (HoRel R.toRelCat) (.nil v) := by intro _ _ huv; subst huv; rfl
    exact h _ _ (R.mon.tensor_assoc x a z)
  | fwd f rest ih =>
    have h1 : ∀ (a b c a' b' c' : R.toRelCat.cat.Obj) (ha : a = a') (hb : b = b') (hc : c = c')
        (g : R.mon.cat.Hom a b) (r : ZigZag R.toRelCat b c),
        homCast (C := HoCat R.toRelCat) ha hc (Quot.mk (HoRel R.toRelCat) (.fwd g r)) =
        (HoCat R.toRelCat).comp (homCast (C := HoCat R.toRelCat) hb hc (Quot.mk (HoRel R.toRelCat) r))
          (Quot.mk (HoRel R.toRelCat) (.fwd (homCast (C := R.mon.cat) ha hb g) (.nil b'))) := by
      intro _ _ _ _ _ _ ha hb hc _ _; subst ha; subst hb; subst hc; rfl
    dsimp only [zzTensorLeft, zzTensorRight]
    erw [h1 _ _ _ _ _ _ (R.mon.tensor_assoc x _ z) (R.mon.tensor_assoc x _ z) (R.mon.tensor_assoc x _ z),
      R.mon.tensorHom_assoc, ih]; rfl
  | bwd w hw rest ih =>
    have htid := R.mon.tensorHom_assoc (R.mon.cat.id x) w (R.mon.cat.id z)
    have h1 : ∀ (a b c a' b' c' : R.toRelCat.cat.Obj) (ha : a = a') (hb : b = b') (hc : c = c')
        (g : R.mon.cat.Hom b a) (hg : R.W g) (hg' : R.W (homCast (C := R.mon.cat) hb ha g)) (r : ZigZag R.toRelCat b c),
        homCast (C := HoCat R.toRelCat) ha hc (Quot.mk (HoRel R.toRelCat) (.bwd g hg r)) =
        (HoCat R.toRelCat).comp (homCast (C := HoCat R.toRelCat) hb hc (Quot.mk (HoRel R.toRelCat) r))
          (Quot.mk (HoRel R.toRelCat) (.bwd (homCast (C := R.mon.cat) hb ha g) hg' (.nil b'))) := by
      intro _ _ _ _ _ _ ha hb hc _ _ _ _; subst ha; subst hb; subst hc; rfl
    dsimp only [zzTensorLeft, zzTensorRight]
    erw [h1 _ _ _ _ _ _ (R.mon.tensor_assoc x _ z) (R.mon.tensor_assoc x _ z) (R.mon.tensor_assoc x _ z)
      (R.mon.tensorHom (R.mon.tensorHom (R.mon.cat.id x) w) (R.mon.cat.id z)) _
      (by rw [htid]; exact R.W_tensor (R.W_id x) (R.W_tensor hw (R.W_id z))), ih]
    have hcast : ∀ {a b : R.toRelCat.cat.Obj} (g1 g2 : R.mon.cat.Hom b a) (h : g1 = g2) (h1 : R.W g1) (h2 : R.W g2),
        Quot.mk (HoRel R.toRelCat) (.bwd g1 h1 (.nil b)) = Quot.mk (HoRel R.toRelCat) (.bwd g2 h2 (.nil b)) := by
      intro _ _ _ _ h _ _; subst h; rfl
    rw [hcast _ _ htid _ (R.W_tensor (R.W_id x) (R.W_tensor hw (R.W_id z)))]; rfl

private theorem zz_homCast_assoc_R (R : RelMonoidalCat) (y z : R.mon.cat.Obj) {x₁ x₂ : R.toRelCat.cat.Obj}
    (p : ZigZag R.toRelCat x₁ x₂) :
    homCast (C := HoCat R.toRelCat) (R.mon.tensor_assoc x₁ y z) (R.mon.tensor_assoc x₂ y z)
      (Quot.mk (HoRel R.toRelCat) (zzTensorRight R z (zzTensorRight R y p))) =
    Quot.mk (HoRel R.toRelCat) (zzTensorRight R (R.mon.tensorObj y z) p) := by
  induction p with
  | nil a =>
    dsimp only [zzTensorRight]
    have h : ∀ (u v : R.toRelCat.cat.Obj) (huv : u = v),
        homCast (C := HoCat R.toRelCat) huv huv (Quot.mk (HoRel R.toRelCat) (.nil u)) =
        Quot.mk (HoRel R.toRelCat) (.nil v) := by intro _ _ huv; subst huv; rfl
    exact h _ _ (R.mon.tensor_assoc a y z)
  | fwd f rest ih =>
    have h1 : ∀ (a b c a' b' c' : R.toRelCat.cat.Obj) (ha : a = a') (hb : b = b') (hc : c = c')
        (g : R.mon.cat.Hom a b) (r : ZigZag R.toRelCat b c),
        homCast (C := HoCat R.toRelCat) ha hc (Quot.mk (HoRel R.toRelCat) (.fwd g r)) =
        (HoCat R.toRelCat).comp (homCast (C := HoCat R.toRelCat) hb hc (Quot.mk (HoRel R.toRelCat) r))
          (Quot.mk (HoRel R.toRelCat) (.fwd (homCast (C := R.mon.cat) ha hb g) (.nil b'))) := by
      intro _ _ _ _ _ _ ha hb hc _ _; subst ha; subst hb; subst hc; rfl
    dsimp only [zzTensorRight]
    erw [h1 _ _ _ _ _ _ (R.mon.tensor_assoc _ y z) (R.mon.tensor_assoc _ y z) (R.mon.tensor_assoc _ y z),
      R.mon.tensorHom_assoc, R.mon.tensor_id, ih]; rfl
  | bwd w hw rest ih =>
    have htid := R.mon.tensorHom_assoc w (R.mon.cat.id y) (R.mon.cat.id z)
    rw [R.mon.tensor_id] at htid
    have h1 : ∀ (a b c a' b' c' : R.toRelCat.cat.Obj) (ha : a = a') (hb : b = b') (hc : c = c')
        (g : R.mon.cat.Hom b a) (hg : R.W g) (hg' : R.W (homCast (C := R.mon.cat) hb ha g)) (r : ZigZag R.toRelCat b c),
        homCast (C := HoCat R.toRelCat) ha hc (Quot.mk (HoRel R.toRelCat) (.bwd g hg r)) =
        (HoCat R.toRelCat).comp (homCast (C := HoCat R.toRelCat) hb hc (Quot.mk (HoRel R.toRelCat) r))
          (Quot.mk (HoRel R.toRelCat) (.bwd (homCast (C := R.mon.cat) hb ha g) hg' (.nil b'))) := by
      intro _ _ _ _ _ _ ha hb hc _ _ _ _; subst ha; subst hb; subst hc; rfl
    dsimp only [zzTensorRight]
    erw [h1 _ _ _ _ _ _ (R.mon.tensor_assoc _ y z) (R.mon.tensor_assoc _ y z) (R.mon.tensor_assoc _ y z)
      (R.mon.tensorHom (R.mon.tensorHom w (R.mon.cat.id y)) (R.mon.cat.id z)) _
      (by rw [htid]; exact R.W_tensor hw (R.W_id _)), ih]
    have hcast : ∀ {a b : R.toRelCat.cat.Obj} (g1 g2 : R.mon.cat.Hom b a) (h : g1 = g2) (h1 : R.W g1) (h2 : R.W g2),
        Quot.mk (HoRel R.toRelCat) (.bwd g1 h1 (.nil b)) = Quot.mk (HoRel R.toRelCat) (.bwd g2 h2 (.nil b)) := by
      intro _ _ _ _ h _ _; subst h; rfl
    rw [hcast _ _ htid _ (R.W_tensor hw (R.W_id _))]; rfl

private def hoStrictMonCat (R : RelMonoidalCat) : StrictMonCat where
  cat := HoCat R.toRelCat
  unit := R.mon.unit
  tensorObj := R.mon.tensorObj
  tensorHom := fun {x₁ y₁ x₂ y₂} p q =>
    (HoCat R.toRelCat).comp (hoTensorLeft R y₁ q) (hoTensorRight R x₂ p)
  tensor_id := fun x y => by
    dsimp only [HoCat, hoTensorLeft, hoTensorRight, zzTensorLeft, zzTensorRight, ZigZag.append]
  tensor_comp := fun g₁ f₁ g₂ f₂ => by
    erw [hoTensorLeft_comp, hoTensorRight_comp, (HoCat R.toRelCat).assoc,
      ← (HoCat R.toRelCat).assoc (hoTensorLeft R _ f₂), ho_interchange,
      (HoCat R.toRelCat).assoc, ← (HoCat R.toRelCat).assoc]
  tensor_assoc := R.mon.tensor_assoc
  left_unit := R.mon.left_unit
  right_unit := R.mon.right_unit
  tensorHom_assoc := fun f g h => by
    induction f using Quot.ind with | _ f0 =>
    induction g using Quot.ind with | _ g0 =>
    induction h using Quot.ind with | _ h0 =>
    erw [hoTensorRight_comp, homCast_comp (C := HoCat R.toRelCat) _ (R.mon.tensor_assoc _ _ _) _,
      homCast_comp (C := HoCat R.toRelCat) _ (R.mon.tensor_assoc _ _ _) _,
      zz_homCast_assoc_L, zz_homCast_assoc_M, zz_homCast_assoc_R,
      hoTensorLeft_comp, (HoCat R.toRelCat).assoc]
    rfl
  tensorHom_left_unit := fun f => by
    induction f using Quot.ind with | _ f0 =>
    dsimp only [hoTensorRight, zzTensorRight]
    erw [(HoCat R.toRelCat).comp_id]
    exact zz_homCast_left_unit R f0
  tensorHom_right_unit := fun f => by
    induction f using Quot.ind with | _ f0 =>
    dsimp only [hoTensorLeft, zzTensorLeft]
    erw [(HoCat R.toRelCat).id_comp]
    exact zz_homCast_right_unit R f0

/-! ### Part 1b: `StrictMonCat` on `pi0Cat X` and Relative Tensor Functor -/

private def pi0StrictMonCat (X : SimpMonoidalCat) : StrictMonCat where
  cat := pi0Cat X
  unit := X.unit
  tensorObj := X.tensorObj
  tensorHom := fun f g =>
    Quot.lift (fun f0 =>
      Quot.lift (fun g0 => Quot.mk (SimpHomEdge X) (X.tensorHom f0 g0))
        (fun _ _ ⟨e, h1, h0⟩ => by
          let toZero1 : SimplexMap 1 0 := ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ _ _ => Nat.le_refl 0⟩
          have hf1 : SimplexMap.comp toZero1 SimplexMap.face1 = SimplexMap.id 0 := by
            change SimplexMap.mk _ _ = SimplexMap.mk _ _
            congr 1; funext i
            exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm
          have hf0 : SimplexMap.comp toZero1 SimplexMap.face0 = SimplexMap.id 0 := by
            change SimplexMap.mk _ _ = SimplexMap.mk _ _
            congr 1; funext i
            exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm
          exact Quot.sound ⟨X.tensorHom (X.reindex toZero1 f0) e,
            by erw [X.tensor_reindex, ← X.reindex_comp, hf1, X.reindex_id, h1],
            by erw [X.tensor_reindex, ← X.reindex_comp, hf0, X.reindex_id, h0]⟩) g)
      (fun _ _ ⟨e, h1, h0⟩ => by
        induction g using Quot.ind with
        | _ g0 =>
          let toZero1 : SimplexMap 1 0 := ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ _ _ => Nat.le_refl 0⟩
          have hf1 : SimplexMap.comp toZero1 SimplexMap.face1 = SimplexMap.id 0 := by
            change SimplexMap.mk _ _ = SimplexMap.mk _ _
            congr 1; funext i
            exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm
          have hf0 : SimplexMap.comp toZero1 SimplexMap.face0 = SimplexMap.id 0 := by
            change SimplexMap.mk _ _ = SimplexMap.mk _ _
            congr 1; funext i
            exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm
          exact Quot.sound ⟨X.tensorHom e (X.reindex toZero1 g0),
            by erw [X.tensor_reindex, ← X.reindex_comp, hf1, X.reindex_id, h1],
            by erw [X.tensor_reindex, ← X.reindex_comp, hf0, X.reindex_id, h0]⟩) f
  tensor_id := fun x y => congrArg (Quot.mk _) (X.tensor_id 0 x y)
  tensor_comp := fun g₁ f₁ g₂ f₂ => by
    induction f₁ using Quot.ind with | _ f1 =>
    induction g₁ using Quot.ind with | _ g1 =>
    induction f₂ using Quot.ind with | _ f2 =>
    induction g₂ using Quot.ind with | _ g2 =>
    exact congrArg (Quot.mk _) (X.tensor_comp g1 f1 g2 f2)
  tensor_assoc := X.tensor_assoc
  left_unit := X.left_unit
  right_unit := X.right_unit
  tensorHom_assoc := fun f g h => by
    induction f using Quot.ind with | _ f0 =>
    induction g using Quot.ind with | _ g0 =>
    induction h using Quot.ind with | _ h0 =>
    have hcast : ∀ {a₁ a₂ b₁ b₂ : X.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) (u : X.Hom 0 a₁ b₁),
        homCast (C := pi0Cat X) ha hb (Quot.mk (SimpHomEdge X) u) =
        Quot.mk (SimpHomEdge X) (ha ▸ hb ▸ u) := by
      intro _ _ _ _ ha hb _; subst ha; subst hb; rfl
    exact (hcast _ _ _).trans (congrArg (Quot.mk _) (X.tensorHom_assoc f0 g0 h0))
  tensorHom_left_unit := fun f => by
    induction f using Quot.ind with | _ f0 =>
    have hcast : ∀ {a₁ a₂ b₁ b₂ : X.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) (u : X.Hom 0 a₁ b₁),
        homCast (C := pi0Cat X) ha hb (Quot.mk (SimpHomEdge X) u) =
        Quot.mk (SimpHomEdge X) (ha ▸ hb ▸ u) := by
      intro _ _ _ _ ha hb _; subst ha; subst hb; rfl
    exact (hcast _ _ _).trans (congrArg (Quot.mk _) (X.tensorHom_left_unit f0))
  tensorHom_right_unit := fun f => by
    induction f using Quot.ind with | _ f0 =>
    have hcast : ∀ {a₁ a₂ b₁ b₂ : X.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) (u : X.Hom 0 a₁ b₁),
        homCast (C := pi0Cat X) ha hb (Quot.mk (SimpHomEdge X) u) =
        Quot.mk (SimpHomEdge X) (ha ▸ hb ▸ u) := by
      intro _ _ _ _ ha hb _; subst ha; subst hb; rfl
    exact (hcast _ _ _).trans (congrArg (Quot.mk _) (X.tensorHom_right_unit f0))

private def relTensorFunctor (X : SimpMonoidalCat) :
    RelFunctor (relCatOfSimpProd X) (relCatOfSimpMon X) where
  toFunctor :=
    { obj := fun a => (a.1, X.tensorObj a.2.1 a.2.2)
      map := fun f => (f.1, X.tensorHom f.2.1 f.2.2)
      map_id := fun a => Prod.ext rfl (X.tensor_id a.1 a.2.1 a.2.2)
      map_comp := fun g f => Prod.ext rfl (by
        show X.tensorHom (X.comp g.2.1 (X.reindex g.1 f.2.1)) (X.comp g.2.2 (X.reindex g.1 f.2.2)) =
             X.comp (X.tensorHom g.2.1 g.2.2) (X.reindex g.1 (X.tensorHom f.2.1 f.2.2))
        rw [X.tensor_comp, X.tensor_reindex]) }
  map_W := fun hf => by
    cases hf with
    | cart m n x y α =>
      show RelSimpW X (a := (m, X.tensorObj x y)) (b := (n, X.tensorObj x y)) (α, X.tensorHom (X.id n x) (X.id n y))
      rw [X.tensor_id]
      exact RelSimpW.cart m n (X.tensorObj x y) α

/-! ### Part 2: `wordInvRelMon` and `intBraidMonCat` -/

private def repBool : Nat → Bool → List Bool
  | 0, _ => []
  | n + 1, b => b :: repBool n b

private theorem countFalse_append (u v : List Bool) : countFalse (u ++ v) = countFalse u + countFalse v := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons b u ih =>
    cases b
    · show countFalse (u ++ v) + 1 = (countFalse u + 1) + countFalse v; rw [ih]; omega
    · exact ih

private theorem countTrue_append (u v : List Bool) : countTrue (u ++ v) = countTrue u + countTrue v := by
  induction u with
  | nil => exact (Nat.zero_add _).symm
  | cons b u ih =>
    cases b
    · exact ih
    · show countTrue (u ++ v) + 1 = (countTrue u + 1) + countTrue v; rw [ih]; omega

private theorem countFalse_repBool (n : Nat) (b : Bool) :
    countFalse (repBool n b) = if b then 0 else n := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    cases b
    · show countFalse (repBool n false) + 1 = n + 1; rw [ih]; rfl
    · exact ih

private theorem countTrue_repBool (n : Nat) (b : Bool) :
    countTrue (repBool n b) = if b then n else 0 := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    cases b
    · exact ih
    · show countTrue (repBool n true) + 1 = n + 1; rw [ih]; rfl

private theorem invCount_le_prod (u : List Bool) : invCount u ≤ countTrue u * countFalse u := by
  induction u with
  | nil => exact Nat.le_refl 0
  | cons b u ih =>
    cases b
    · show invCount u ≤ countTrue u * (countFalse u + 1)
      rw [Nat.mul_add, Nat.mul_one]; omega
    · show countFalse u + invCount u ≤ (countTrue u + 1) * countFalse u
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem invCount_top (ct cf : Nat) :
    invCount (repBool ct true ++ repBool cf false) = ct * cf := by
  induction ct with
  | zero =>
    show invCount (repBool cf false) = 0 * cf
    rw [Nat.zero_mul]
    induction cf with
    | zero => rfl
    | succ k ih => exact ih
  | succ k ih =>
    show countFalse (repBool k true ++ repBool cf false) + invCount (repBool k true ++ repBool cf false) = (k + 1) * cf
    rw [countFalse_append, countFalse_repBool, countFalse_repBool, ih, Nat.add_mul, Nat.one_mul]
    simp; omega

private theorem wordInv_ho_subsingleton (u v : List Bool)
    (f g : (HoCat wordInvRelMon.toRelCat).Hom u v) : f = g := by
  let top (w : List Bool) : List Bool := repBool (countTrue w) true ++ repBool (countFalse w) false
  have htoTop : ∀ w : List Bool, wordInvRelMon.mon.cat.Hom w (top w) := fun w =>
    ⟨⟨by rw [countFalse_append, countFalse_repBool, countFalse_repBool]; simp,
      by rw [countTrue_append, countTrue_repBool, countTrue_repBool]; simp,
      by rw [invCount_top]; exact invCount_le_prod w⟩⟩
  have htop_eq : ∀ {a b : List Bool} (hcf : countFalse a = countFalse b) (hct : countTrue a = countTrue b),
      top a = top b := fun hcf hct => by dsimp only [top]; rw [hcf, hct]
  have hzz : ∀ {a b : wordInvRelMon.toRelCat.cat.Obj} (p : ZigZag wordInvRelMon.toRelCat a b),
      ∃ (ht : top a = top b),
        Quot.mk (HoRel wordInvRelMon.toRelCat) p =
        (HoCat wordInvRelMon.toRelCat).comp
          (Quot.mk (HoRel wordInvRelMon.toRelCat) (ZigZag.bwd (R := wordInvRelMon.toRelCat) (htoTop b) trivial (ZigZag.nil (R := wordInvRelMon.toRelCat) b)))
          (Quot.mk (HoRel wordInvRelMon.toRelCat) (ZigZag.fwd (R := wordInvRelMon.toRelCat) (ht ▸ htoTop a : wordInvRelMon.toRelCat.cat.Hom a (top b)) (ZigZag.nil (R := wordInvRelMon.toRelCat) (top b)))) := by
    intro a b p
    induction p with
    | nil x =>
      exact ⟨rfl, (ho_bwd_left_inv wordInvRelMon.toRelCat (htoTop x) trivial).symm⟩
    | fwd e rest ih =>
      rcases ih with ⟨ht, hrest⟩
      have ht1 : top _ = top _ := htop_eq e.down.1 e.down.2.1
      refine ⟨ht1.trans ht, ?_⟩
      have hp : Quot.mk (HoRel wordInvRelMon.toRelCat) (.fwd e rest) =
          (HoCat wordInvRelMon.toRelCat).comp (Quot.mk _ rest) (Quot.mk _ (.fwd e (.nil _))) := rfl
      erw [hp, hrest, (HoCat wordInvRelMon.toRelCat).assoc, ho_fwd_comp_eq]; rfl
    | bwd e he rest ih =>
      rcases ih with ⟨ht, hrest⟩
      have ht1 : top _ = top _ := htop_eq e.down.1.symm e.down.2.1.symm
      refine ⟨ht1.trans ht, ?_⟩
      have hp : Quot.mk (HoRel wordInvRelMon.toRelCat) (.bwd e he rest) =
          (HoCat wordInvRelMon.toRelCat).comp (Quot.mk _ rest) (Quot.mk _ (.bwd e he (.nil _))) := rfl
      erw [hp, hrest, (HoCat wordInvRelMon.toRelCat).assoc]
      congr 1
      have htri : wordInvRelMon.toRelCat.cat.comp ((ht1.trans ht) ▸ htoTop _ : wordInvRelMon.toRelCat.cat.Hom _ _) e =
          (ht ▸ htoTop _ : wordInvRelMon.toRelCat.cat.Hom _ _) := rfl
      have h1 : (HoCat wordInvRelMon.toRelCat).comp
              (Quot.mk (HoRel wordInvRelMon.toRelCat) (ZigZag.fwd (R := wordInvRelMon.toRelCat) (ht ▸ htoTop _ : wordInvRelMon.toRelCat.cat.Hom _ _) (ZigZag.nil (R := wordInvRelMon.toRelCat) (top _))))
              (Quot.mk (HoRel wordInvRelMon.toRelCat) (ZigZag.bwd (R := wordInvRelMon.toRelCat) e he (ZigZag.nil (R := wordInvRelMon.toRelCat) _))) =
          (HoCat wordInvRelMon.toRelCat).comp
              ((HoCat wordInvRelMon.toRelCat).comp
                (Quot.mk (HoRel wordInvRelMon.toRelCat) (ZigZag.fwd (R := wordInvRelMon.toRelCat) ((ht1.trans ht) ▸ htoTop _ : wordInvRelMon.toRelCat.cat.Hom _ _) (ZigZag.nil (R := wordInvRelMon.toRelCat) (top _))))
                (Quot.mk (HoRel wordInvRelMon.toRelCat) (ZigZag.fwd (R := wordInvRelMon.toRelCat) e (ZigZag.nil (R := wordInvRelMon.toRelCat) _))))
              (Quot.mk (HoRel wordInvRelMon.toRelCat) (ZigZag.bwd (R := wordInvRelMon.toRelCat) e he (ZigZag.nil (R := wordInvRelMon.toRelCat) _))) := by
        erw [ho_fwd_comp_eq, htri]; rfl
      erw [h1, (HoCat wordInvRelMon.toRelCat).assoc, ho_bwd_right_inv, (HoCat wordInvRelMon.toRelCat).comp_id]
  induction f using Quot.ind with | _ p =>
  induction g using Quot.ind with | _ q =>
  rcases hzz p with ⟨htp, hp⟩
  rcases hzz q with ⟨htq, hq⟩
  rw [hp, hq]

private def wordInvBeta (u v : List Bool) :
    (HoCat wordInvRelMon.toRelCat).Hom (u ++ v) (v ++ u) :=
  if h : invCount (u ++ v) ≤ invCount (v ++ u) then
    Quot.mk (HoRel wordInvRelMon.toRelCat)
      (.fwd ⟨⟨by rw [countFalse_append, countFalse_append]; omega,
              by rw [countTrue_append, countTrue_append]; omega, h⟩⟩ (.nil _))
  else
    Quot.mk (HoRel wordInvRelMon.toRelCat)
      (.bwd ⟨⟨by rw [countFalse_append, countFalse_append]; omega,
              by rw [countTrue_append, countTrue_append]; omega, by omega⟩⟩ trivial (.nil _))

private theorem part2a :
    ∃ (M : StrictMonCat) (B : Braiding M),
      M.cat = HoCat wordInvRelMon.toRelCat ∧
      HEq M.unit wordInvRelMon.mon.unit ∧
      HEq M.tensorObj wordInvRelMon.mon.tensorObj ∧
      B.IsSymmetric := by
  let M := hoStrictMonCat wordInvRelMon
  have hsub : ∀ x y : M.cat.Obj, ∀ f g : M.cat.Hom x y, f = g := by
    dsimp only [M, hoStrictMonCat]
    exact wordInv_ho_subsingleton
  let β : ∀ u v : M.cat.Obj, M.cat.Hom (M.tensorObj u v) (M.tensorObj v u) := by
    dsimp only [M, hoStrictMonCat]
    exact wordInvBeta
  rcases part3d M hsub β with ⟨B, _, hsym⟩
  exact ⟨M, B, rfl,
    by dsimp only [M, hoStrictMonCat]; exact HEq.rfl,
    by dsimp only [M, hoStrictMonCat]; exact HEq.rfl, hsym⟩

private theorem part2b : ¬ Nonempty (Braiding wordInvRelMon.mon) := by
  rintro ⟨B⟩
  have h := (B.beta [true] [false]).down.2.2
  change 1 ≤ 0 at h
  omega

private theorem intBraid_homCast_snd {x₁ x₂ y₁ y₂ : intBraidMonCat.cat.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (f : intBraidMonCat.cat.Hom x₁ y₁) :
    (homCast (C := intBraidMonCat.cat) hx hy f).2 = f.2 := by
  subst hx; subst hy; rfl

private theorem part2c : ∃ B : Braiding intBraidMonCat, ¬ B.IsSymmetric := by
  let B : Braiding intBraidMonCat :=
    { beta := fun (m n : Int) => (⟨Int.add_comm m n⟩, m * n)
      betaInv := fun (m n : Int) => (⟨Int.add_comm n m⟩, -(m * n))
      left_inv := fun (m n : Int) => Prod.ext rfl (Int.add_left_neg (m * n))
      right_inv := fun (m n : Int) => Prod.ext rfl (Int.add_right_neg (m * n))
      nat := fun f g => Prod.ext rfl (by
        cases f with | mk hf kf =>
        cases g with | mk hg kg =>
        cases hf with | up hf =>
        cases hg with | up hg =>
        subst hf; subst hg
        show _ * _ + (kf + kg) = (kg + kf) + _ * _
        omega)
      hex1 := fun (m n k : Int) => Prod.ext rfl (by
        show (0 + m * k) + (homCast (C := intBraidMonCat.cat) _ _ (intBraidMonCat.tensorHom (⟨Int.add_comm m n⟩, m * n) (⟨rfl⟩, 0))).2 =
             (homCast (C := intBraidMonCat.cat) rfl _ (⟨Int.add_comm m (n + k)⟩, m * (n + k))).2
        erw [intBraid_homCast_snd, intBraid_homCast_snd]
        show (0 + m * k) + (m * n + 0) = m * (n + k)
        rw [Int.mul_add]; omega)
      hex2 := fun (m n k : Int) => Prod.ext rfl (by
        show (m * k + 0) + (homCast (C := intBraidMonCat.cat) _ _ (intBraidMonCat.tensorHom (⟨rfl⟩, 0) (⟨Int.add_comm n k⟩, n * k))).2 =
             (homCast (C := intBraidMonCat.cat) rfl _ (⟨Int.add_comm (m + n) k⟩, (m + n) * k)).2
        erw [intBraid_homCast_snd, intBraid_homCast_snd]
        show (m * k + 0) + (0 + n * k) = (m + n) * k
        rw [Int.add_mul]; omega) }
  refine ⟨B, fun hsym => ?_⟩
  have h11 := congrArg Prod.snd (hsym (1 : Int) (1 : Int))
  dsimp only [B, intBraidMonCat] at h11
  omega

/-! ### Part 3a, 3b, 3c: `bZ2MonCat` and Non-Coherent `γ` on `intBraidMonCat` -/

private theorem part3a : ∃ B : Braiding bZ2MonCat, B.IsSymmetric :=
  ⟨{ beta := fun _ _ => false
     betaInv := fun _ _ => false
     left_inv := fun _ _ => rfl
     right_inv := fun _ _ => rfl
     nat := fun f g => by cases f <;> cases g <;> rfl
     hex1 := fun _ _ _ => rfl
     hex2 := fun _ _ _ => rfl },
   fun _ _ => rfl⟩

private theorem part3b : ∃ a b : (pi0Cat bZ2SimpMon).Hom () (), a ≠ b := by
  refine ⟨Quot.mk (SimpHomEdge bZ2SimpMon) false, Quot.mk (SimpHomEdge bZ2SimpMon) true, fun h => ?_⟩
  let toBool : (pi0Cat bZ2SimpMon).Hom () () → Bool :=
    Quot.lift (fun b => b) (fun _ _ ⟨e, h1, h0⟩ => h1.symm.trans h0)
  exact Bool.noConfusion (congrArg toBool h)

private theorem part3c :
    let γ : ∀ m n : Int, intBraidMonCat.cat.Hom (m + n) (n + m) := fun m n => (⟨Int.add_comm m n⟩, 1)
    (∀ m n : Int, ∃ inv : intBraidMonCat.cat.Hom (n + m) (m + n),
      intBraidMonCat.cat.comp inv (γ m n) = intBraidMonCat.cat.id (m + n) ∧
      intBraidMonCat.cat.comp (γ m n) inv = intBraidMonCat.cat.id (n + m)) ∧
    (¬ ∃ B : Braiding intBraidMonCat, B.beta = γ) := by
  dsimp only
  refine ⟨fun m n => ⟨(⟨Int.add_comm n m⟩, -1), Prod.ext rfl rfl, Prod.ext rfl rfl⟩, ?_⟩
  rintro ⟨B, hB⟩
  have h := congrArg Prod.snd (B.hex1 (0 : Int) (0 : Int) (0 : Int))
  rw [hB] at h
  dsimp only [intBraidMonCat] at h
  erw [intBraid_homCast_snd] at h
  dsimp only at h
  omega

end OMA.S_mo_310175

theorem OMA.solution : type_of% @OMA.S_mo_310175.main :=
  ⟨⟨fun R => ⟨OMA.S_mo_310175.hoStrictMonCat R, rfl,
      by dsimp only [OMA.S_mo_310175.hoStrictMonCat]; exact HEq.rfl,
      by dsimp only [OMA.S_mo_310175.hoStrictMonCat]; exact HEq.rfl⟩,
    fun X => ⟨⟨OMA.S_mo_310175.pi0StrictMonCat X, rfl,
      by dsimp only [OMA.S_mo_310175.pi0StrictMonCat]; exact HEq.rfl,
      by dsimp only [OMA.S_mo_310175.pi0StrictMonCat]; exact HEq.rfl⟩,
              ⟨OMA.S_mo_310175.relTensorFunctor X, fun _ => rfl⟩⟩⟩,
   ⟨OMA.S_mo_310175.part2a, OMA.S_mo_310175.part2b, OMA.S_mo_310175.part2c⟩,
   ⟨OMA.S_mo_310175.part3a, OMA.S_mo_310175.part3b, OMA.S_mo_310175.part3c, OMA.S_mo_310175.part3d⟩⟩
