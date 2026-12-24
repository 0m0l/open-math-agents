import OMAStatements.S_mo_304711

namespace OMA.P_mo_304711

open OMA.S_mo_304711

universe u v

/-! ### Basic extensionality and `eqToHom` lemmas -/

private theorem bij_ext {α : Type u} {β : Type v} {f g : Bij α β}
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f with
  | mk tf iv li ri =>
    cases g with
    | mk tf' iv' li' ri' =>
      dsimp only at h
      have htf : tf = tf' := funext h
      subst htf
      have hiv : iv = iv' := by
        funext b
        calc iv b = iv (tf (iv' b)) := congrArg iv (ri' b).symm
          _ = iv' b := li (iv' b)
      subst hiv
      rfl

private theorem bij_injective {α : Type u} {β : Type v} (f : Bij α β) {a₁ a₂ : α}
    (h : f.toFun a₁ = f.toFun a₂) : a₁ = a₂ := by
  calc a₁ = f.invFun (f.toFun a₁) := (f.left_inv a₁).symm
    _ = f.invFun (f.toFun a₂) := congrArg f.invFun h
    _ = a₂ := f.left_inv a₂

private theorem eqToHom_rfl {G : Grpd.{u}} (x : G.Obj) :
    Grpd.eqToHom (rfl : x = x) = G.id x := rfl

private theorem eqToHom_id_comp {G : Grpd.{u}} {x y : G.Obj} (h : x = x) (f : G.Hom x y) :
    G.comp (Grpd.eqToHom h) f = f := G.id_comp f

private theorem eqToHom_comp_id {G : Grpd.{u}} {x y : G.Obj} (h : y = y) (f : G.Hom x y) :
    G.comp f (Grpd.eqToHom h) = f := G.comp_id f

private theorem eqToHom_trans {G : Grpd.{u}} {x y z : G.Obj} (h1 : x = y) (h2 : y = z) :
    G.comp (Grpd.eqToHom h1) (Grpd.eqToHom h2) = Grpd.eqToHom (h1.trans h2) := by
  subst h1; subst h2; exact G.id_comp _

private theorem map_eqToHom {G H : Grpd.{u}} (F : GrpdFunctor G H) {x y : G.Obj} (h : x = y) :
    F.map (Grpd.eqToHom h) = Grpd.eqToHom (congrArg F.obj h) := by
  subst h; exact F.map_id x

private theorem grpdNatIso_ext {G H : Grpd.{u}} {F K : GrpdFunctor G H}
    {α β : GrpdNatIso F K} (h : ∀ x, α.app x = β.app x) : α = β := by
  cases α; cases β; congr 1; exact funext h

private theorem bagHom_ext {G : Grpd.{u}} {x y : (bagGrpd G).Obj} {f g : (bagGrpd G).Hom x y}
    (hp : ∀ i, f.perm.toFun i = g.perm.toFun i)
    (hm : ∀ i, G.comp (f.maps i) (Grpd.eqToHom (congrArg y.elem (hp i))) = g.maps i) :
    f = g := by
  cases f with
  | mk pf mf =>
    cases g with
    | mk pg mg =>
      dsimp only at hp hm
      have hpeq : pf = pg := bij_ext hp
      subst hpeq
      congr 1
      funext i
      have hi := hm i
      rw [eqToHom_rfl, G.comp_id] at hi
      exact hi

private theorem bagHom_ext_eqToHom {G : Grpd.{u}} {x y : (bagGrpd G).Obj}
    {f g : (bagGrpd G).Hom x y}
    (hp : ∀ i, f.perm.toFun i = g.perm.toFun i)
    (hf : ∀ i, ∃ h, f.maps i = Grpd.eqToHom h)
    (hg : ∀ i, ∃ h, g.maps i = Grpd.eqToHom h) :
    f = g := by
  refine bagHom_ext hp fun i => ?_
  rcases hf i with ⟨h1, e1⟩
  rcases hg i with ⟨h2, e2⟩
  rw [e1, e2, eqToHom_trans]

private theorem is_eqToHom_id {G : Grpd.{u}} (x : G.Obj) :
    ∃ h : x = x, G.id x = Grpd.eqToHom h := ⟨rfl, rfl⟩

private theorem is_eqToHom_comp {G : Grpd.{u}} {x y z : G.Obj}
    {f : G.Hom x y} {g : G.Hom y z}
    (hf : ∃ h, f = Grpd.eqToHom h) (hg : ∃ h, g = Grpd.eqToHom h) :
    ∃ h, G.comp f g = Grpd.eqToHom h := by
  rcases hf with ⟨h1, rfl⟩
  rcases hg with ⟨h2, rfl⟩
  exact ⟨h1.trans h2, eqToHom_trans h1 h2⟩

private theorem finCast_heq {a b : Nat} (h : a = b) (x : Fin a) : HEq (Fin.cast h x) x := by
  subst h; exact HEq.rfl

private theorem sum_cases {α : Type u} {β : Type v} (s : Sum α β) :
    (∃ a, s = Sum.inl a) ∨ (∃ b, s = Sum.inr b) := by
  cases s with
  | inl a => exact Or.inl ⟨a, rfl⟩
  | inr b => exact Or.inr ⟨b, rfl⟩

private theorem sigma_heq_ext {α : Type} {β : α → Type} {x y : (a : α) × β a}
    (h1 : x.1 = y.1) (h2 : HEq x.2 y.2) : x = y := by
  cases x; cases y; dsimp only at h1 h2; subst h1; cases eq_of_heq h2; rfl

/-! ### Part 1: `Grpd` is a strict 2-category -/

private theorem isTwoCatGpd : IsTwoCatGpd.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H F K α
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply grpdNatIso_ext; intro x; exact H.id_comp (α.app x)
    · apply grpdNatIso_ext; intro x; exact H.comp_id (α.app x)
    · apply grpdNatIso_ext; intro x; exact H.comp_inv (α.app x)
    · apply grpdNatIso_ext; intro x; exact H.inv_comp (α.app x)
  · intro G H F K L M α β γ
    apply grpdNatIso_ext; intro x; exact H.comp_assoc (α.app x) (β.app x) (γ.app x)
  · intro G H K F₁ F₂ F₃ L₁ L₂ L₃ α₁ α₂ β₁ β₂
    apply grpdNatIso_ext; intro x
    show K.comp (L₁.map (H.comp (α₁.app x) (α₂.app x)))
        (K.comp (β₁.app (F₃.obj x)) (β₂.app (F₃.obj x))) =
      K.comp (K.comp (L₁.map (α₁.app x)) (β₁.app (F₂.obj x)))
        (K.comp (L₂.map (α₂.app x)) (β₂.app (F₃.obj x)))
    rw [L₁.map_comp, K.comp_assoc, ← K.comp_assoc (L₁.map (α₂.app x)),
      β₁.naturality (α₂.app x), K.comp_assoc, ← K.comp_assoc (L₁.map (α₁.app x))]

/-! ### Part 2: The Bag 2-endofunctor and its pseudomonad structure -/

private def X4 {G H : Grpd.{u}} (F : GrpdFunctor G H) :
    GrpdFunctor (bagGrpd G) (bagGrpd H) where
  obj x := ⟨x.size, fun i => F.obj (x.elem i)⟩
  map f := ⟨f.perm, fun i => F.map (f.maps i)⟩
  map_id x := by
    refine bagHom_ext (fun _ => rfl) fun i => ?_
    erw [eqToHom_comp_id]; exact F.map_id (x.elem i)
  map_comp f g := by
    refine bagHom_ext (fun _ => rfl) fun i => ?_
    erw [eqToHom_comp_id]; exact F.map_comp (f.maps i) (g.maps (f.perm.toFun i))

private def bagOnNat {G H : Grpd.{u}} {F K : GrpdFunctor G H} (α : GrpdNatIso F K) :
    GrpdNatIso (X4 F) (X4 K) where
  app x := ⟨Bij.id (Fin x.size), fun i => α.app (x.elem i)⟩
  naturality f := by
    refine bagHom_ext (fun _ => rfl) fun i => ?_
    erw [eqToHom_comp_id]; exact α.naturality (f.maps i)

private def bagTwoFunctor : TwoEndoFunctorGpd.{u} where
  onObj := bagGrpd
  onFun := X4
  onNat := bagOnNat
  onFun_id _ := rfl
  onFun_comp _ _ := rfl
  onNat_id F := by
    apply grpdNatIso_ext; intro x
    refine bagHom_ext (fun _ => rfl) fun i => ?_
    erw [eqToHom_comp_id]; rfl
  onNat_vcomp α β := by
    apply grpdNatIso_ext; intro x
    refine bagHom_ext (fun _ => rfl) fun i => ?_
    erw [eqToHom_comp_id]; rfl
  onNat_hcomp α β x := by
    erw [eqToHom_id_comp, eqToHom_comp_id]
    refine bagHom_ext (fun _ => rfl) fun i => ?_
    erw [eqToHom_comp_id]; rfl

/-! #### Constructive finite coproduct and dependent sum bijections -/

private def X3 (a b : Nat) : Bij (Sum (Fin a) (Fin b)) (Fin (a + b)) where
  toFun s := match s with
    | Sum.inl i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩
    | Sum.inr j => ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩
  invFun k :=
    if h : k.val < a then Sum.inl ⟨k.val, h⟩
    else Sum.inr ⟨k.val - a, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.isLt⟩
  left_inv s := by
    cases s with
    | inl i =>
      dsimp only
      rw [dif_pos i.isLt]
    | inr j =>
      dsimp only
      have h : ¬ (a + j.val < a) := Nat.not_lt.mpr (Nat.le_add_right a j.val)
      rw [dif_neg h]
      congr 1; apply Fin.ext; exact Nat.add_sub_cancel_left a j.val
  right_inv k := by
    by_cases h : k.val < a
    · rw [dif_pos h]
    · rw [dif_neg h]
      apply Fin.ext
      exact Nat.add_sub_of_le (Nat.le_of_not_lt h)

private def X17 {α₁ α₂ β₁ β₂ : Type u} (f : Bij α₁ β₁) (g : Bij α₂ β₂) :
    Bij (Sum α₁ α₂) (Sum β₁ β₂) where
  toFun s := match s with
    | Sum.inl a => Sum.inl (f.toFun a)
    | Sum.inr a => Sum.inr (g.toFun a)
  invFun s := match s with
    | Sum.inl b => Sum.inl (f.invFun b)
    | Sum.inr b => Sum.inr (g.invFun b)
  left_inv s := by
    cases s with
    | inl a => exact congrArg Sum.inl (f.left_inv a)
    | inr a => exact congrArg Sum.inr (g.left_inv a)
  right_inv s := by
    cases s with
    | inl b => exact congrArg Sum.inl (f.right_inv b)
    | inr b => exact congrArg Sum.inr (g.right_inv b)

private def X22 : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f ⟨0, Nat.zero_lt_succ k⟩ + X22 k (fun i => f i.succ)

private def sigmaSplit (k : Nat) (f : Fin (k + 1) → Nat) :
    Bij ((i : Fin (k + 1)) × Fin (f i))
      (Sum (Fin (f ⟨0, Nat.zero_lt_succ k⟩)) ((i : Fin k) × Fin (f i.succ))) where
  toFun p := match p with
    | ⟨⟨0, _⟩, j⟩ => Sum.inl j
    | ⟨⟨m + 1, hm⟩, j⟩ => Sum.inr ⟨⟨m, Nat.lt_of_succ_lt_succ hm⟩, j⟩
  invFun s := match s with
    | Sum.inl j => ⟨⟨0, Nat.zero_lt_succ k⟩, j⟩
    | Sum.inr ⟨i, j⟩ => ⟨i.succ, j⟩
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, j⟩
    cases i with
    | zero => rfl
    | succ m => rfl
  right_inv s := by
    cases s with
    | inl j => rfl
    | inr p => rcases p with ⟨⟨m, hm⟩, j⟩; rfl

private def X8 : (k : Nat) → (f : Fin k → Nat) →
    Bij ((i : Fin k) × Fin (f i)) (Fin (X22 k f))
  | 0, _ =>
    { toFun := fun p => Fin.elim0 p.1
      invFun := fun k => Fin.elim0 k
      left_inv := fun p => Fin.elim0 p.1
      right_inv := fun k => Fin.elim0 k }
  | k + 1, f =>
    Bij.comp (sigmaSplit k f)
      (Bij.comp (X17 (Bij.id _) (X8 k (fun i => f i.succ)))
        (X3 (f ⟨0, Nat.zero_lt_succ k⟩) (X22 k (fun i => f i.succ))))

/-! #### Unit and Multiplication 2-natural transformations -/

private def bagUnitComp (G : Grpd.{u}) : GrpdFunctor G (bagGrpd G) where
  obj x := ⟨1, fun _ => x⟩
  map f := ⟨Bij.id (Fin 1), fun _ => f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def bagUnit : TwoNatTrans TwoEndoFunctorGpd.id bagTwoFunctor.{u} where
  comp := bagUnitComp
  nat_fun _ := rfl
  nat_two α x := by
    erw [eqToHom_comp_id, eqToHom_id_comp]
    rfl

private def X0 {G : Grpd.{u}} (xx : BagObj (bagGrpd G)) :
    Bij ((i : Fin xx.size) × Fin (xx.elem i).size)
      (Fin (X22 xx.size (fun i => (xx.elem i).size))) :=
  X8 xx.size (fun i => (xx.elem i).size)

private def X18 {G : Grpd.{u}} {xx yy : BagObj (bagGrpd G)} (ff : BagHom xx yy) :
    Bij ((i : Fin xx.size) × Fin (xx.elem i).size)
      ((i : Fin yy.size) × Fin (yy.elem i).size) where
  toFun p := ⟨ff.perm.toFun p.1, (ff.maps p.1).perm.toFun p.2⟩
  invFun q :=
    ⟨ff.perm.invFun q.1,
      (ff.maps (ff.perm.invFun q.1)).perm.invFun
        (Fin.cast (congrArg BagObj.size (congrArg yy.elem (ff.perm.right_inv q.1))).symm q.2)⟩
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hi : ff.perm.invFun (ff.perm.toFun i) = i := ff.perm.left_inv i
    have hstep : ∀ (v : Fin xx.size) (hv : v = i),
        (⟨v, (ff.maps v).perm.invFun
          (Fin.cast (congrArg BagObj.size (congrArg yy.elem (congrArg ff.perm.toFun hv))).symm
            ((ff.maps i).perm.toFun j))⟩ : (i : Fin xx.size) × Fin (xx.elem i).size) = ⟨i, j⟩ := by
      intro v hv; subst hv
      congr 1
      exact (ff.maps v).perm.left_inv j
    exact hstep (ff.perm.invFun (ff.perm.toFun i)) hi
  right_inv q := by
    rcases q with ⟨i', j'⟩
    have hi' : ff.perm.toFun (ff.perm.invFun i') = i' := ff.perm.right_inv i'
    have hstep : ∀ (w : Fin yy.size) (hw : w = i')
        (j0 : Fin (yy.elem w).size)
        (hj : j0 = Fin.cast (congrArg BagObj.size (congrArg yy.elem hw)).symm j'),
        (⟨w, j0⟩ : (i : Fin yy.size) × Fin (yy.elem i).size) = ⟨i', j'⟩ := by
      intro w hw j0 hj; subst hw; subst hj; rfl
    exact hstep (ff.perm.toFun (ff.perm.invFun i')) hi' _
      ((ff.maps (ff.perm.invFun i')).perm.right_inv _)

private def X1 {G : Grpd.{u}} (xx : BagObj (bagGrpd G)) : BagObj G where
  size := X22 xx.size (fun i => (xx.elem i).size)
  elem p :=
    let s := (X0 xx).invFun p
    (xx.elem s.1).elem s.2

private def X5 {G : Grpd.{u}} {xx yy : BagObj (bagGrpd G)} (ff : BagHom xx yy) :
    BagHom (X1 xx) (X1 yy) where
  perm := Bij.comp (X0 xx).symm (Bij.comp (X18 ff) (X0 yy))
  maps p :=
    let s := (X0 xx).invFun p
    G.comp ((ff.maps s.1).maps s.2)
      (Grpd.eqToHom
        (congrArg (fun t : (i : Fin yy.size) × Fin (yy.elem i).size => (yy.elem t.1).elem t.2)
          ((X0 yy).left_inv ((X18 ff).toFun s))).symm)

private theorem bagMulMap_invFun_perm {G : Grpd.{u}} {xx yy : BagObj (bagGrpd G)}
    (ff : BagHom xx yy) (p : Fin (X1 xx).size) :
    (X0 yy).invFun ((X5 ff).perm.toFun p) =
      ⟨ff.perm.toFun ((X0 xx).invFun p).1,
        (ff.maps ((X0 xx).invFun p).1).perm.toFun ((X0 xx).invFun p).2⟩ :=
  (X0 yy).left_inv _

private def X2 (G : Grpd.{u}) :
    GrpdFunctor (bagGrpd (bagGrpd G)) (bagGrpd G) where
  obj := X1
  map := X5
  map_id xx := by
    refine bagHom_ext ?_ ?_
    · intro p
      exact (X0 xx).right_inv p
    · intro p
      change G.comp (G.comp (G.id _) (Grpd.eqToHom _)) (Grpd.eqToHom _) = G.id _
      rw [G.id_comp]; erw [eqToHom_trans]; rfl
  map_comp {xx yy zz} ff gg := by
    refine bagHom_ext ?_ ?_
    · intro p
      change (X0 zz).toFun ((X18 ((bagGrpd (bagGrpd G)).comp ff gg)).toFun ((X0 xx).invFun p)) =
        (X0 zz).toFun ((X18 gg).toFun ((X0 yy).invFun ((X0 yy).toFun ((X18 ff).toFun ((X0 xx).invFun p)))))
      rw [(X0 yy).left_inv]
      rfl
    · intro p
      change G.comp (G.comp (G.comp ((ff.maps ((X0 xx).invFun p).1).maps ((X0 xx).invFun p).2)
            ((gg.maps (ff.perm.toFun ((X0 xx).invFun p).1)).maps ((ff.maps ((X0 xx).invFun p).1).perm.toFun ((X0 xx).invFun p).2)))
          (Grpd.eqToHom _))
          (Grpd.eqToHom _) =
        G.comp (G.comp ((ff.maps ((X0 xx).invFun p).1).maps ((X0 xx).invFun p).2) (Grpd.eqToHom _))
          (G.comp ((gg.maps ((X0 yy).invFun ((X5 ff).perm.toFun p)).1).maps
              ((X0 yy).invFun ((X5 ff).perm.toFun p)).2)
            (Grpd.eqToHom _))
      let s := (X0 xx).invFun p
      let t := (X18 ff).toFun s
      have hleft : (X0 yy).invFun ((X5 ff).perm.toFun p) = t := (X0 yy).left_inv t
      have hnat : ∀ (t' : (i : Fin yy.size) × Fin (yy.elem i).size) (ht : t' = t)
          (h1 : (yy.elem t.1).elem t.2 = (yy.elem t'.1).elem t'.2)
          (h2 : (zz.elem (gg.perm.toFun t'.1)).elem ((gg.maps t'.1).perm.toFun t'.2) =
                (X1 zz).elem ((X5 gg).perm.toFun ((X5 ff).perm.toFun p)))
          (h3 : (zz.elem (gg.perm.toFun t.1)).elem ((gg.maps t.1).perm.toFun t.2) =
                (X1 zz).elem ((X5 gg).perm.toFun ((X5 ff).perm.toFun p))),
          G.comp ((gg.maps t.1).maps t.2) (Grpd.eqToHom h3) =
          G.comp (Grpd.eqToHom h1) (G.comp ((gg.maps t'.1).maps t'.2) (Grpd.eqToHom h2)) := by
        intro t' ht h1 h2 h3; subst ht
        rw [eqToHom_rfl, G.id_comp]
      rw [G.comp_assoc]; erw [eqToHom_trans]; rw [G.comp_assoc, G.comp_assoc]
      exact congrArg (G.comp ((ff.maps s.1).maps s.2)) (hnat _ hleft _ _ _)

private theorem bagMul_nat_fun {G H : Grpd.{u}} (F : GrpdFunctor G H) :
    GrpdFunctor.comp ((TwoEndoFunctorGpd.comp bagTwoFunctor bagTwoFunctor).onFun F) (X2 H) =
      GrpdFunctor.comp (X2 G) (bagTwoFunctor.onFun F) := by
  have hm : ∀ {xx yy : BagObj (bagGrpd G)} (ff : BagHom xx yy),
      (X2 H).map ((X4 (X4 F)).map ff) =
        (X4 F).map ((X2 G).map ff) := by
    intro xx yy ff
    refine bagHom_ext (fun _ => rfl) fun p => ?_
    change H.comp (H.comp (F.map _) (Grpd.eqToHom _)) (Grpd.eqToHom _) =
      F.map (G.comp _ (Grpd.eqToHom _))
    erw [eqToHom_comp_id, F.map_comp, map_eqToHom]; rfl
  cases h1 : GrpdFunctor.comp ((TwoEndoFunctorGpd.comp bagTwoFunctor bagTwoFunctor).onFun F) (X2 H) with
  | mk o1 m1 mi1 mc1 =>
    cases h2 : GrpdFunctor.comp (X2 G) (bagTwoFunctor.onFun F) with
    | mk o2 m2 mi2 mc2 =>
      have ho : o1 = o2 := (congrArg GrpdFunctor.obj h1).symm.trans (congrArg GrpdFunctor.obj h2)
      have hm_eq : HEq (@m1) (@m2) := by
        have hm1 : HEq (@m1) (fun {xx yy : BagObj (bagGrpd G)} (ff : BagHom xx yy) =>
            (X2 H).map ((X4 (X4 F)).map ff)) := by
          cases h1; exact HEq.rfl
        have hm2 : HEq (@m2) (fun {xx yy : BagObj (bagGrpd G)} (ff : BagHom xx yy) =>
            (X4 F).map ((X2 G).map ff)) := by
          cases h2; exact HEq.rfl
        have hm12 : (fun {xx yy : BagObj (bagGrpd G)} (ff : BagHom xx yy) =>
            (X2 H).map ((X4 (X4 F)).map ff)) =
          (fun {xx yy : BagObj (bagGrpd G)} (ff : BagHom xx yy) =>
            (X4 F).map ((X2 G).map ff)) := by
          funext xx yy ff; exact hm ff
        exact hm1.trans ((heq_of_eq hm12).trans hm2.symm)
      subst ho
      cases eq_of_heq hm_eq
      rfl

private def bagMul : TwoNatTrans (TwoEndoFunctorGpd.comp bagTwoFunctor bagTwoFunctor) bagTwoFunctor.{u} where
  comp := X2
  nat_fun := bagMul_nat_fun
  nat_two {G H} {F K} α xx := by
    erw [eqToHom_comp_id, eqToHom_id_comp]
    refine bagHom_ext ?_ ?_
    · intro p
      exact (X0 ((X4 (X4 K)).obj xx)).right_inv p
    · intro p
      change H.comp (H.comp (α.app _) (Grpd.eqToHom _)) (Grpd.eqToHom _) = α.app _
      rw [H.comp_assoc]
      erw [eqToHom_trans, eqToHom_comp_id]

/-! #### Unitors `leftUnit`, `rightUnit` -/

private def leftUnitBij (n : Nat) : Bij (Fin (X22 1 (fun _ : Fin 1 => n))) (Fin n) where
  toFun p := ((X8 1 (fun _ => n)).invFun p).2
  invFun i := (X8 1 (fun _ => n)).toFun ⟨⟨0, Nat.zero_lt_one⟩, i⟩
  left_inv p := by
    cases hs : (X8 1 (fun _ => n)).invFun p with
    | mk i j =>
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      dsimp only
      rw [← hs]
      exact (X8 1 (fun _ => n)).right_inv p
  right_inv i := by
    change ((X8 1 (fun _ => n)).invFun ((X8 1 (fun _ => n)).toFun ⟨⟨0, Nat.zero_lt_one⟩, i⟩)).2 = i
    rw [(X8 1 (fun _ => n)).left_inv]

private def bagLeftUnit (G : Grpd.{u}) :
    GrpdNatIso (GrpdFunctor.comp (bagUnit.comp (bagGrpd G)) (bagMul.comp G))
      (GrpdFunctor.id (bagGrpd G)) where
  app x :=
    { perm := leftUnitBij x.size
      maps := fun p => G.id (x.elem ((leftUnitBij x.size).toFun p)) }
  naturality {x y} f := by
    refine bagHom_ext ?_ ?_
    · intro p
      change ((X8 1 (fun _ => y.size)).invFun
        ((X8 1 (fun _ => y.size)).toFun
          ⟨((X8 1 (fun _ => x.size)).invFun p).1, f.perm.toFun ((leftUnitBij x.size).toFun p)⟩)).2 =
        f.perm.toFun ((leftUnitBij x.size).toFun p)
      rw [(X8 1 (fun _ => y.size)).left_inv]
    · intro p
      change G.comp (G.comp (G.comp (f.maps _) (Grpd.eqToHom _)) (G.id _)) (Grpd.eqToHom _) =
        G.comp (G.id _) (f.maps _)
      erw [G.comp_id, G.id_comp, G.comp_assoc, eqToHom_trans, eqToHom_comp_id]

private def rightUnitBij (n : Nat) : Bij (Fin (X22 n (fun _ : Fin n => 1))) (Fin n) where
  toFun p := ((X8 n (fun _ => 1)).invFun p).1
  invFun i := (X8 n (fun _ => 1)).toFun ⟨i, ⟨0, Nat.zero_lt_one⟩⟩
  left_inv p := by
    cases hs : (X8 n (fun _ => 1)).invFun p with
    | mk i j =>
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst hj
      dsimp only
      rw [← hs]
      exact (X8 n (fun _ => 1)).right_inv p
  right_inv i := by
    change ((X8 n (fun _ => 1)).invFun ((X8 n (fun _ => 1)).toFun ⟨i, ⟨0, Nat.zero_lt_one⟩⟩)).1 = i
    rw [(X8 n (fun _ => 1)).left_inv]

private def bagRightUnit (G : Grpd.{u}) :
    GrpdNatIso (GrpdFunctor.comp (bagTwoFunctor.onFun (bagUnit.comp G)) (bagMul.comp G))
      (GrpdFunctor.id (bagGrpd G)) where
  app x :=
    { perm := rightUnitBij x.size
      maps := fun p => G.id (x.elem ((rightUnitBij x.size).toFun p)) }
  naturality {x y} f := by
    refine bagHom_ext ?_ ?_
    · intro p
      change ((X8 y.size (fun _ => 1)).invFun
        ((X8 y.size (fun _ => 1)).toFun ⟨f.perm.toFun ((rightUnitBij x.size).toFun p), _⟩)).1 =
        f.perm.toFun ((rightUnitBij x.size).toFun p)
      rw [(X8 y.size (fun _ => 1)).left_inv]
    · intro p
      change G.comp (G.comp (G.comp (f.maps _) (Grpd.eqToHom _)) (G.id _)) (Grpd.eqToHom _) =
        G.comp (G.id _) (f.maps _)
      erw [G.comp_id, G.id_comp, G.comp_assoc, eqToHom_trans, eqToHom_comp_id]

/-! #### Associator `assoc` via triple-index bijections -/

private abbrev X12 {G : Grpd.{u}} (xxx : BagObj (bagGrpd (bagGrpd G))) : Type :=
  (i : Fin xxx.size) × (j : Fin (xxx.elem i).size) × Fin ((xxx.elem i).elem j).size

private def X14 {G : Grpd.{u}} (xxx : BagObj (bagGrpd (bagGrpd G)))
    (t : X12 xxx) : G.Obj :=
  ((xxx.elem t.1).elem t.2.1).elem t.2.2

private def X6 {G : Grpd.{u}} (xxx : BagObj (bagGrpd (bagGrpd G))) :
    Bij (Fin (X1 ((X4 (X2 G)).obj xxx)).size) (X12 xxx) where
  toFun p :=
    let s1 := (X0 ((X4 (X2 G)).obj xxx)).invFun p
    let s2 := (X0 (xxx.elem s1.1)).invFun s1.2
    ⟨s1.1, s2.1, s2.2⟩
  invFun t :=
    (X0 ((X4 (X2 G)).obj xxx)).toFun
      ⟨t.1, (X0 (xxx.elem t.1)).toFun ⟨t.2.1, t.2.2⟩⟩
  left_inv p := by
    dsimp only
    cases hs1 : (X0 ((X4 (X2 G)).obj xxx)).invFun p with
    | mk i q =>
      dsimp only
      cases hs2 : (X0 (xxx.elem i)).invFun q with
      | mk j k =>
        dsimp only
        rw [← hs2]; erw [(X0 (xxx.elem i)).right_inv]; rw [← hs1]
        exact (X0 ((X4 (X2 G)).obj xxx)).right_inv p
  right_inv t := by
    rcases t with ⟨i, j, k⟩
    dsimp only
    have hl := (X0 ((X4 (X2 G)).obj xxx)).left_inv
      ⟨i, (X0 (xxx.elem i)).toFun ⟨j, k⟩⟩
    have hstep : ∀ (u : (i : Fin xxx.size) × Fin (X1 (xxx.elem i)).size)
        (hu : u = ⟨i, (X0 (xxx.elem i)).toFun ⟨j, k⟩⟩),
        (⟨u.1, ((X0 (xxx.elem u.1)).invFun u.2).1,
          ((X0 (xxx.elem u.1)).invFun u.2).2⟩ : X12 xxx) = ⟨i, j, k⟩ := by
      intro u hu; subst hu
      dsimp only
      rw [(X0 (xxx.elem i)).left_inv]
    exact hstep _ hl

private def X9 {G : Grpd.{u}} (xxx : BagObj (bagGrpd (bagGrpd G))) :
    Bij (Fin (X1 (X1 xxx)).size) (X12 xxx) where
  toFun r :=
    let s1 := (X0 (X1 xxx)).invFun r
    let s2 := (X0 xxx).invFun s1.1
    ⟨s2.1, s2.2, s1.2⟩
  invFun t :=
    let q := (X0 xxx).toFun ⟨t.1, t.2.1⟩
    let hsz : ((xxx.elem t.1).elem t.2.1).size = ((X1 xxx).elem q).size :=
      congrArg (fun u : (i : Fin xxx.size) × Fin (xxx.elem i).size => ((xxx.elem u.1).elem u.2).size)
        ((X0 xxx).left_inv ⟨t.1, t.2.1⟩).symm
    (X0 (X1 xxx)).toFun ⟨q, Fin.cast hsz t.2.2⟩
  left_inv r := by
    dsimp only
    let s1 := (X0 (X1 xxx)).invFun r
    have hq : (X0 xxx).toFun ((X0 xxx).invFun s1.1) = s1.1 :=
      (X0 xxx).right_inv s1.1
    have hpair : ∀ (q' : Fin (X1 xxx).size) (hq' : q' = s1.1)
        (k' : Fin ((X1 xxx).elem q').size) (hk' : HEq k' s1.2),
        (⟨q', k'⟩ : (i : Fin (X1 xxx).size) × Fin ((X1 xxx).elem i).size) = s1 := by
      intro q' hq' k' hk'; subst hq'; cases eq_of_heq hk'; rfl
    have heqPair : (⟨(X0 xxx).toFun ((X0 xxx).invFun s1.1),
        Fin.cast (congrArg (fun u : (i : Fin xxx.size) × Fin (xxx.elem i).size => ((xxx.elem u.1).elem u.2).size)
          ((X0 xxx).left_inv ((X0 xxx).invFun s1.1)).symm) s1.2⟩ :
        (i : Fin (X1 xxx).size) × Fin ((X1 xxx).elem i).size) = s1 :=
      hpair _ hq _ (finCast_heq _ s1.2)
    rw [heqPair]
    exact (X0 (X1 xxx)).right_inv r
  right_inv t := by
    rcases t with ⟨i, j, k⟩
    dsimp only
    have hl1 := (X0 (X1 xxx)).left_inv
      ⟨(X0 xxx).toFun ⟨i, j⟩,
        Fin.cast (congrArg (fun u : (i : Fin xxx.size) × Fin (xxx.elem i).size => ((xxx.elem u.1).elem u.2).size)
          ((X0 xxx).left_inv ⟨i, j⟩).symm) k⟩
    have hstep1 : ∀ (v : (i : Fin (X1 xxx).size) × Fin ((X1 xxx).elem i).size)
        (hv : v = ⟨(X0 xxx).toFun ⟨i, j⟩,
          Fin.cast (congrArg (fun u : (i : Fin xxx.size) × Fin (xxx.elem i).size => ((xxx.elem u.1).elem u.2).size)
            ((X0 xxx).left_inv ⟨i, j⟩).symm) k⟩),
        (⟨((X0 xxx).invFun v.1).1, ((X0 xxx).invFun v.1).2, v.2⟩ : X12 xxx) =
        ⟨i, j, k⟩ := by
      intro v hv; subst hv
      dsimp only
      have hl2 := (X0 xxx).left_inv ⟨i, j⟩
      have hstep2 : ∀ (u : (i : Fin xxx.size) × Fin (xxx.elem i).size) (hu : u = ⟨i, j⟩),
          (⟨u.1, u.2, Fin.cast (congrArg (fun w : (i : Fin xxx.size) × Fin (xxx.elem i).size =>
            ((xxx.elem w.1).elem w.2).size) hu.symm) k⟩ : X12 xxx) = ⟨i, j, k⟩ := by
        intro u hu; subst hu; rfl
      exact hstep2 _ hl2
    exact hstep1 _ hl1

private theorem tripleBijL_elem {G : Grpd.{u}} (xxx : BagObj (bagGrpd (bagGrpd G)))
    (p : Fin (X1 ((X4 (X2 G)).obj xxx)).size) :
    (X1 ((X4 (X2 G)).obj xxx)).elem p =
      X14 xxx ((X6 xxx).toFun p) := rfl

private theorem tripleBijR_elem {G : Grpd.{u}} (xxx : BagObj (bagGrpd (bagGrpd G)))
    (r : Fin (X1 (X1 xxx)).size) :
    (X1 (X1 xxx)).elem r =
      X14 xxx ((X9 xxx).toFun r) := rfl

private def X11 {G : Grpd.{u}} (xxx : BagObj (bagGrpd (bagGrpd G))) :
    Bij (Fin (X1 ((X4 (X2 G)).obj xxx)).size)
      (Fin (X1 (X1 xxx)).size) :=
  Bij.comp (X6 xxx) (X9 xxx).symm

private theorem tripleBijR_bagAssocPerm {G : Grpd.{u}} (xxx : BagObj (bagGrpd (bagGrpd G)))
    (p : Fin (X1 ((X4 (X2 G)).obj xxx)).size) :
    (X9 xxx).toFun ((X11 xxx).toFun p) = (X6 xxx).toFun p :=
  (X9 xxx).right_inv ((X6 xxx).toFun p)

private def X13 {G : Grpd.{u}} (xxx : BagObj (bagGrpd (bagGrpd G))) :
    BagHom (X1 ((X4 (X2 G)).obj xxx)) (X1 (X1 xxx)) where
  perm := X11 xxx
  maps p :=
    Grpd.eqToHom (by
      rw [tripleBijL_elem, tripleBijR_elem]
      exact congrArg (X14 xxx) (tripleBijR_bagAssocPerm xxx p).symm)

private def X15 {G : Grpd.{u}} {xxx yyy : BagObj (bagGrpd (bagGrpd G))}
    (fff : BagHom xxx yyy) (t : X12 xxx) : X12 yyy :=
  ⟨fff.perm.toFun t.1, (fff.maps t.1).perm.toFun t.2.1, ((fff.maps t.1).maps t.2.1).perm.toFun t.2.2⟩

private theorem tripleBijL_bagMul_onFun {G : Grpd.{u}} {xxx yyy : BagObj (bagGrpd (bagGrpd G))}
    (fff : BagHom xxx yyy)
    (p : Fin (X1 ((X4 (X2 G)).obj xxx)).size) :
    (X6 yyy).toFun ((X5 ((X4 (X2 G)).map fff)).perm.toFun p) =
      X15 fff ((X6 xxx).toFun p) := by
  dsimp only [X6]
  have h1 := bagMulMap_invFun_perm ((X4 (X2 G)).map fff) p
  have hstep : ∀ (u : (i : Fin yyy.size) × Fin (X1 (yyy.elem i)).size)
      (hu : u = ⟨fff.perm.toFun ((X0 ((X4 (X2 G)).obj xxx)).invFun p).1,
        (X5 (fff.maps ((X0 ((X4 (X2 G)).obj xxx)).invFun p).1)).perm.toFun
          ((X0 ((X4 (X2 G)).obj xxx)).invFun p).2⟩),
      (⟨u.1, ((X0 (yyy.elem u.1)).invFun u.2).1,
        ((X0 (yyy.elem u.1)).invFun u.2).2⟩ : X12 yyy) =
      X15 fff ((X6 xxx).toFun p) := by
    intro u hu; subst hu
    dsimp only [X15, X6]
    have h2 := bagMulMap_invFun_perm
      (fff.maps ((X0 ((X4 (X2 G)).obj xxx)).invFun p).1)
      ((X0 ((X4 (X2 G)).obj xxx)).invFun p).2
    rw [h2]
  exact hstep _ h1

private theorem bagEqToHom_perm {G : Grpd.{u}} {a b : BagObj G} (h : a = b) (x : Fin a.size) :
    (@Grpd.eqToHom (bagGrpd G) a b h).perm.toFun x = Fin.cast (congrArg BagObj.size h) x := by
  subst h; rfl

private theorem bagEqToHom_maps {G : Grpd.{u}} {a b : BagObj G} (h : a = b) (i : Fin a.size) :
    ∃ h' : a.elem i = b.elem ((@Grpd.eqToHom (bagGrpd G) a b h).perm.toFun i),
      (@Grpd.eqToHom (bagGrpd G) a b h).maps i = Grpd.eqToHom h' := by
  subst h; exact ⟨rfl, rfl⟩

private theorem tripleBijR_bagMul_bagMul {G : Grpd.{u}} {xxx yyy : BagObj (bagGrpd (bagGrpd G))}
    (fff : BagHom xxx yyy)
    (r : Fin (X1 (X1 xxx)).size) :
    (X9 yyy).toFun ((X5 (X5 fff)).perm.toFun r) =
      X15 fff ((X9 xxx).toFun r) := by
  dsimp only [X9]
  have h1 := bagMulMap_invFun_perm (X5 fff) r
  have hstep : ∀ (u : (i : Fin (X1 yyy).size) × Fin ((X1 yyy).elem i).size)
      (hu : u = ⟨(X5 fff).perm.toFun ((X0 (X1 xxx)).invFun r).1,
        ((X5 fff).maps ((X0 (X1 xxx)).invFun r).1).perm.toFun
          ((X0 (X1 xxx)).invFun r).2⟩),
      (⟨((X0 yyy).invFun u.1).1, ((X0 yyy).invFun u.1).2, u.2⟩ : X12 yyy) =
      X15 fff ((X9 xxx).toFun r) := by
    intro u hu; subst hu
    dsimp only [X15, X9]
    have h2 := bagMulMap_invFun_perm fff ((X0 (X1 xxx)).invFun r).1
    have hstep2 : ∀ (v : (i : Fin yyy.size) × Fin (yyy.elem i).size)
        (hv : v = ⟨fff.perm.toFun ((X0 xxx).invFun ((X0 (X1 xxx)).invFun r).1).1,
          (fff.maps ((X0 xxx).invFun ((X0 (X1 xxx)).invFun r).1).1).perm.toFun
            ((X0 xxx).invFun ((X0 (X1 xxx)).invFun r).1).2⟩)
        (k0 : Fin ((yyy.elem v.1).elem v.2).size)
        (hk0 : HEq k0 (((fff.maps ((X0 xxx).invFun ((X0 (X1 xxx)).invFun r).1).1).maps
            ((X0 xxx).invFun ((X0 (X1 xxx)).invFun r).1).2).perm.toFun
            ((X0 (X1 xxx)).invFun r).2)),
        (⟨v.1, v.2, k0⟩ : X12 yyy) =
        ⟨fff.perm.toFun ((X0 xxx).invFun ((X0 (X1 xxx)).invFun r).1).1,
          (fff.maps ((X0 xxx).invFun ((X0 (X1 xxx)).invFun r).1).1).perm.toFun
            ((X0 xxx).invFun ((X0 (X1 xxx)).invFun r).1).2,
          ((fff.maps ((X0 xxx).invFun ((X0 (X1 xxx)).invFun r).1).1).maps
            ((X0 xxx).invFun ((X0 (X1 xxx)).invFun r).1).2).perm.toFun
            ((X0 (X1 xxx)).invFun r).2⟩ := by
      intro v hv k0 hk0; subst hv; cases eq_of_heq hk0; rfl
    apply hstep2 _ h2
    change HEq ((@Grpd.eqToHom (bagGrpd G) _ _ _).perm.toFun _) _
    erw [bagEqToHom_perm]
    exact finCast_heq _ _
  exact hstep _ h1

private theorem bagMulMap_onFun_maps {G : Grpd.{u}} {xxx yyy : BagObj (bagGrpd (bagGrpd G))}
    (fff : BagHom xxx yyy)
    (p : Fin (X1 ((X4 (X2 G)).obj xxx)).size) :
    ∃ h : X14 yyy (X15 fff ((X6 xxx).toFun p)) =
        (X1 ((X4 (X2 G)).obj yyy)).elem
          ((X5 ((X4 (X2 G)).map fff)).perm.toFun p),
      (X5 ((X4 (X2 G)).map fff)).maps p =
        G.comp (((fff.maps ((X6 xxx).toFun p).1).maps ((X6 xxx).toFun p).2.1).maps
          ((X6 xxx).toFun p).2.2) (Grpd.eqToHom h) := by
  refine ⟨?_, ?_⟩
  · rw [tripleBijL_elem, tripleBijL_bagMul_onFun]
  · change G.comp (G.comp (((fff.maps _).maps _).maps _) (Grpd.eqToHom _)) (Grpd.eqToHom _) = _
    rw [G.comp_assoc]
    erw [eqToHom_trans]; rfl

private theorem bagMulMap_bagMul_maps {G : Grpd.{u}} {xxx yyy : BagObj (bagGrpd (bagGrpd G))}
    (fff : BagHom xxx yyy)
    (r : Fin (X1 (X1 xxx)).size) :
    ∃ h : X14 yyy (X15 fff ((X9 xxx).toFun r)) =
        (X1 (X1 yyy)).elem ((X5 (X5 fff)).perm.toFun r),
      (X5 (X5 fff)).maps r =
        G.comp (((fff.maps ((X9 xxx).toFun r).1).maps ((X9 xxx).toFun r).2.1).maps
          ((X9 xxx).toFun r).2.2) (Grpd.eqToHom h) := by
  refine ⟨?_, ?_⟩
  · rw [tripleBijR_elem, tripleBijR_bagMul_bagMul]
  · change G.comp (G.comp (((fff.maps _).maps _).maps _)
        ((@Grpd.eqToHom (bagGrpd G) _ _ _).maps _)) (Grpd.eqToHom _) = _
    rcases bagEqToHom_maps (G := G)
      (congrArg (fun t : (i : Fin yyy.size) × Fin (yyy.elem i).size => (yyy.elem t.1).elem t.2)
        ((X0 yyy).left_inv ((X18 fff).toFun ((X0 xxx).invFun ((X0 (X1 xxx)).invFun r).1)))).symm
      (((fff.maps ((X0 xxx).invFun ((X0 (X1 xxx)).invFun r).1).1).maps
          ((X0 xxx).invFun ((X0 (X1 xxx)).invFun r).1).2).perm.toFun
        ((X0 (X1 xxx)).invFun r).2) with ⟨h', eh'⟩
    erw [eh', G.comp_assoc, eqToHom_trans]; rfl

private def X19 (G : Grpd.{u}) :
    GrpdNatIso
      (GrpdFunctor.comp (bagTwoFunctor.onFun (bagMul.comp G)) (bagMul.comp G))
      (GrpdFunctor.comp (bagMul.comp (bagGrpd G)) (bagMul.comp G)) where
  app := X13
  naturality {xxx yyy} fff := by
    refine bagHom_ext ?_ ?_
    · intro p
      apply bij_injective (X9 yyy)
      change (X9 yyy).toFun ((X11 yyy).toFun ((X5 ((X4 (X2 G)).map fff)).perm.toFun p)) =
        (X9 yyy).toFun ((X5 (X5 fff)).perm.toFun ((X11 xxx).toFun p))
      erw [tripleBijR_bagAssocPerm, tripleBijL_bagMul_onFun, tripleBijR_bagMul_bagMul, tripleBijR_bagAssocPerm]
    · intro p
      rcases bagMulMap_onFun_maps fff p with ⟨hL, eL⟩
      rcases bagMulMap_bagMul_maps fff ((X11 xxx).toFun p) with ⟨hR, eR⟩
      change G.comp (G.comp ((X5 ((X4 (X2 G)).map fff)).maps p)
            ((X13 yyy).maps _)) (Grpd.eqToHom _) =
        G.comp ((X13 xxx).maps p) ((X5 (X5 fff)).maps ((X11 xxx).toFun p))
      rw [eL, eR]
      dsimp only [X13]
      erw [G.comp_assoc, G.comp_assoc, eqToHom_trans, eqToHom_trans]
      have htr := tripleBijR_bagAssocPerm xxx p
      have hmid : ∀ (t' : X12 xxx) (ht' : t' = (X6 xxx).toFun p)
          (h1 : X14 xxx ((X6 xxx).toFun p) = X14 xxx t')
          (h2 : X14 yyy (X15 fff t') =
                (X1 (X1 yyy)).elem ((X5 (X5 fff)).perm.toFun ((X11 xxx).toFun p)))
          (h3 : X14 yyy (X15 fff ((X6 xxx).toFun p)) =
                (X1 (X1 yyy)).elem ((X5 (X5 fff)).perm.toFun ((X11 xxx).toFun p))),
          G.comp (((fff.maps ((X6 xxx).toFun p).1).maps ((X6 xxx).toFun p).2.1).maps
              ((X6 xxx).toFun p).2.2) (Grpd.eqToHom h3) =
          G.comp (Grpd.eqToHom h1)
            (G.comp (((fff.maps t'.1).maps t'.2.1).maps t'.2.2) (Grpd.eqToHom h2)) := by
        intro t' ht' h1 h2 h3; subst ht'
        rw [eqToHom_rfl, G.id_comp]; rfl
      exact hmid _ htr _ _ _

/-! #### Triangle and Pentagon coherence laws -/

private theorem bagTriangle (G : Grpd.{u}) (xx : BagObj (bagGrpd G)) :
    (bagGrpd G).comp
      ((X19 G).app ((bagTwoFunctor.onFun (bagUnit.comp (bagGrpd G))).obj xx))
      ((bagMul.comp G).map ((bagRightUnit (bagGrpd G)).app xx)) =
    (bagGrpd G).comp
      (Grpd.eqToHom
        (congrArg (bagMul.comp G).obj
          (congrFun (congrArg GrpdFunctor.obj
            (bagTwoFunctor.onFun_comp (bagUnit.comp (bagGrpd G)) (bagMul.comp G))).symm xx)))
      ((bagGrpd G).comp
        ((bagMul.comp G).map ((bagTwoFunctor.onNat (bagLeftUnit G)).app xx))
        (Grpd.eqToHom
          (congrArg (bagMul.comp G).obj
            (congrFun (congrArg GrpdFunctor.obj (bagTwoFunctor.onFun_id (bagGrpd G))) xx)))) := by
  erw [eqToHom_id_comp, eqToHom_comp_id]
  apply bagHom_ext_eqToHom
  · intro p
    apply bij_injective (X0 xx).symm
    let xxx := (X4 (bagUnitComp (bagGrpd G))).obj xx
    change (X0 xx).invFun ((X5 ((bagRightUnit (bagGrpd G)).app xx)).perm.toFun ((X11 xxx).toFun p)) =
      (X0 xx).invFun ((X5 ((bagOnNat (bagLeftUnit G)).app xx)).perm.toFun p)
    erw [bagMulMap_invFun_perm, bagMulMap_invFun_perm]
    have htr := tripleBijR_bagAssocPerm xxx p
    have htr_proj : ∀ (a b : X12 xxx), a = b →
        (⟨a.1, a.2.2⟩ : (i : Fin xx.size) × Fin (xx.elem i).size) = ⟨b.1, b.2.2⟩ := by
      intro a b hab; subst hab; rfl
    exact htr_proj _ _ htr
  · intro p
    change ∃ h, G.comp ((X13 _).maps p)
      (G.comp (G.id _) (Grpd.eqToHom _)) = Grpd.eqToHom h
    exact is_eqToHom_comp ⟨_, rfl⟩ (is_eqToHom_comp (is_eqToHom_id _) ⟨_, rfl⟩)
  · intro p
    change ∃ h, G.comp (G.id _) (Grpd.eqToHom _) = Grpd.eqToHom h
    exact is_eqToHom_comp (is_eqToHom_id _) ⟨_, rfl⟩

private abbrev X20 {G : Grpd.{u}} (xxxx : BagObj (bagGrpd (bagGrpd (bagGrpd G)))) : Type :=
  (i : Fin xxxx.size) × (j : Fin (xxxx.elem i).size) ×
    (k : Fin ((xxxx.elem i).elem j).size) × Fin (((xxxx.elem i).elem j).elem k).size

private def X21 {G : Grpd.{u}} (xxxx : BagObj (bagGrpd (bagGrpd (bagGrpd G))))
    (r : Fin (X1 (X1 (X1 xxxx))).size) : X20 xxxx :=
  let s1 := (X0 (X1 (X1 xxxx))).invFun r
  let s2 := (X0 (X1 xxxx)).invFun s1.1
  let s3 := (X0 xxxx).invFun s2.1
  ⟨s3.1, s3.2, s2.2, s1.2⟩

private theorem quad_eq_parts {G : Grpd.{u}} {xxxx : BagObj (bagGrpd (bagGrpd (bagGrpd G)))}
    {i₁ i₂ : Fin xxxx.size} {j₁ : Fin (xxxx.elem i₁).size} {j₂ : Fin (xxxx.elem i₂).size}
    {k₁ : Fin ((xxxx.elem i₁).elem j₁).size} {k₂ : Fin ((xxxx.elem i₂).elem j₂).size}
    {l₁ : Fin (((xxxx.elem i₁).elem j₁).elem k₁).size} {l₂ : Fin (((xxxx.elem i₂).elem j₂).elem k₂).size}
    (h : (⟨i₁, j₁, k₁, l₁⟩ : X20 xxxx) = ⟨i₂, j₂, k₂, l₂⟩) :
    (⟨i₁, j₁⟩ : (i : Fin xxxx.size) × Fin (xxxx.elem i).size) = ⟨i₂, j₂⟩ ∧ HEq k₁ k₂ ∧ HEq l₁ l₂ := by
  cases h; exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private theorem quadOfV3_injective {G : Grpd.{u}} (xxxx : BagObj (bagGrpd (bagGrpd (bagGrpd G))))
    {r₁ r₂ : Fin (X1 (X1 (X1 xxxx))).size}
    (h : X21 xxxx r₁ = X21 xxxx r₂) : r₁ = r₂ := by
  dsimp only [X21] at h
  rcases quad_eq_parts h with ⟨hij, hk, hl⟩
  have hq : ((X0 (X1 xxxx)).invFun ((X0 (X1 (X1 xxxx))).invFun r₁).1).1 =
      ((X0 (X1 xxxx)).invFun ((X0 (X1 (X1 xxxx))).invFun r₂).1).1 :=
    bij_injective (X0 xxxx).symm hij
  have hp : ((X0 (X1 (X1 xxxx))).invFun r₁).1 =
      ((X0 (X1 (X1 xxxx))).invFun r₂).1 :=
    bij_injective (X0 (X1 xxxx)).symm (sigma_heq_ext hq hk)
  exact bij_injective (X0 (X1 (X1 xxxx))).symm (sigma_heq_ext hp hl)

private theorem bagPentagon (G : Grpd.{u}) (xxxx : BagObj (bagGrpd (bagGrpd (bagGrpd G)))) :
    (bagGrpd G).comp
      (Grpd.eqToHom
        (congrArg (bagMul.comp G).obj
          (congrFun (congrArg GrpdFunctor.obj
            (bagTwoFunctor.onFun_comp (bagTwoFunctor.onFun (bagMul.comp G)) (bagMul.comp G))).symm xxxx)))
      ((bagGrpd G).comp
        ((bagMul.comp G).map ((bagTwoFunctor.onNat (X19 G)).app xxxx))
        ((bagGrpd G).comp
          (Grpd.eqToHom
            (congrArg (bagMul.comp G).obj
              (congrFun (congrArg GrpdFunctor.obj
                (bagTwoFunctor.onFun_comp (bagMul.comp (bagGrpd G)) (bagMul.comp G))) xxxx)))
          ((bagGrpd G).comp
            ((X19 G).app ((bagTwoFunctor.onFun (bagMul.comp (bagGrpd G))).obj xxxx))
            ((bagMul.comp G).map ((X19 (bagGrpd G)).app xxxx))))) =
    (bagGrpd G).comp
      ((X19 G).app ((bagTwoFunctor.onFun (bagTwoFunctor.onFun (bagMul.comp G))).obj xxxx))
      ((bagGrpd G).comp
        (Grpd.eqToHom
          (congrArg (bagMul.comp G).obj
            (congrFun (congrArg GrpdFunctor.obj (bagMul.nat_fun (bagMul.comp G))) xxxx)))
        ((X19 G).app ((bagMul.comp (bagGrpd (bagGrpd G))).obj xxxx))) := by
  refine (eqToHom_id_comp (G := bagGrpd G) _ _).trans ?_
  refine Eq.trans ?_ (congrArg ((bagGrpd G).comp _) (eqToHom_id_comp (G := bagGrpd G) _ _)).symm
  refine (congrArg ((bagGrpd G).comp _) (eqToHom_id_comp (G := bagGrpd G) _ _)).trans ?_
  apply bagHom_ext_eqToHom
  · intro p
    apply quadOfV3_injective xxxx
    let v0 := (X4 (X2 G)).obj ((X4 (X4 (X2 G))).obj xxxx)
    let s0 := (X0 v0).invFun p
    let t0 := (X6 (xxxx.elem s0.1)).toFun s0.2
    let p1 := (X5 ((bagOnNat (X19 G)).app xxxx)).perm.toFun p
    let p2 := (X11 ((X4 (X2 (bagGrpd G))).obj xxxx)).toFun p1
    let p3 := (X5 (X13 xxxx)).perm.toFun p2
    have hLHS : X21 xxxx p3 = ⟨s0.1, t0.1, t0.2.1, t0.2.2⟩ := by
      dsimp only [X21]
      have hp3 : (X0 (X1 (X1 xxxx))).invFun p3 =
          ⟨(X11 xxxx).toFun ((X0 (X1 ((X4 (X2 (bagGrpd G))).obj xxxx))).invFun p2).1,
            ((X13 xxxx).maps ((X0 (X1 ((X4 (X2 (bagGrpd G))).obj xxxx))).invFun p2).1).perm.toFun
              ((X0 (X1 ((X4 (X2 (bagGrpd G))).obj xxxx))).invFun p2).2⟩ :=
        bagMulMap_invFun_perm (X13 xxxx) p2
      have hstep3 : ∀ (u : (a : Fin (X1 (X1 xxxx)).size) × Fin ((X1 (X1 xxxx)).elem a).size)
          (hu : u = ⟨(X11 xxxx).toFun ((X0 (X1 ((X4 (X2 (bagGrpd G))).obj xxxx))).invFun p2).1,
            ((X13 xxxx).maps ((X0 (X1 ((X4 (X2 (bagGrpd G))).obj xxxx))).invFun p2).1).perm.toFun
              ((X0 (X1 ((X4 (X2 (bagGrpd G))).obj xxxx))).invFun p2).2⟩),
          (⟨((X0 xxxx).invFun ((X0 (X1 xxxx)).invFun u.1).1).1,
            ((X0 xxxx).invFun ((X0 (X1 xxxx)).invFun u.1).1).2,
            ((X0 (X1 xxxx)).invFun u.1).2, u.2⟩ : X20 xxxx) =
          ⟨s0.1, t0.1, t0.2.1, t0.2.2⟩ := by
        intro u hu; subst hu
        dsimp only
        have htrX := tripleBijR_bagAssocPerm xxxx
          ((X0 (X1 ((X4 (X2 (bagGrpd G))).obj xxxx))).invFun p2).1
        dsimp only [X9] at htrX
        have htrP2 := tripleBijR_bagAssocPerm ((X4 (X2 (bagGrpd G))).obj xxxx) p1
        have hp1 : (X0 ((X4 (X2 G)).obj ((X4 (X2 (bagGrpd G))).obj xxxx))).invFun p1 =
            ⟨s0.1, (X11 (xxxx.elem s0.1)).toFun s0.2⟩ :=
          bagMulMap_invFun_perm ((bagOnNat (X19 G)).app xxxx) p
        have hstepX : ∀ (w : X12 xxxx)
            (hw : w = (X6 xxxx).toFun ((X0 (X1 ((X4 (X2 (bagGrpd G))).obj xxxx))).invFun p2).1)
            (l0 : Fin (((xxxx.elem w.1).elem w.2.1).elem w.2.2).size)
            (hl0 : HEq l0 ((X0 (X1 ((X4 (X2 (bagGrpd G))).obj xxxx))).invFun p2).2),
            (⟨w.1, w.2.1, w.2.2, l0⟩ : X20 xxxx) = ⟨s0.1, t0.1, t0.2.1, t0.2.2⟩ := by
          intro w hw l0 hl0; subst hw
          dsimp only [X6] at l0 hl0 ⊢
          have hstepP2 : ∀ (v : X12 ((X4 (X2 (bagGrpd G))).obj xxxx))
              (hv : v = (X6 ((X4 (X2 (bagGrpd G))).obj xxxx)).toFun p1)
              (l1 : Fin ((X1 (xxxx.elem v.1)).elem v.2.1).size) (hl1 : HEq l1 v.2.2),
              (⟨v.1, ((X0 (xxxx.elem v.1)).invFun v.2.1).1,
                ((X0 (xxxx.elem v.1)).invFun v.2.1).2, l1⟩ : X20 xxxx) =
              ⟨s0.1, t0.1, t0.2.1, t0.2.2⟩ := by
            intro v hv l1 hl1; subst hv
            dsimp only [X6] at l1 hl1 ⊢
            have hstepP1 : ∀ (q : (i : Fin xxxx.size) × Fin (X1 (X1 (xxxx.elem i))).size)
                (hq : q = ⟨s0.1, (X11 (xxxx.elem s0.1)).toFun s0.2⟩)
                (l2 : Fin ((X1 (xxxx.elem q.1)).elem ((X0 (X1 (xxxx.elem q.1))).invFun q.2).1).size)
                (hl2 : HEq l2 ((X0 (X1 (xxxx.elem q.1))).invFun q.2).2),
                (⟨q.1, ((X0 (xxxx.elem q.1)).invFun ((X0 (X1 (xxxx.elem q.1))).invFun q.2).1).1,
                  ((X0 (xxxx.elem q.1)).invFun ((X0 (X1 (xxxx.elem q.1))).invFun q.2).1).2,
                  l2⟩ : X20 xxxx) = ⟨s0.1, t0.1, t0.2.1, t0.2.2⟩ := by
              intro q hq l2 hl2; subst hq
              dsimp only at l2 hl2 ⊢
              have htr0 := tripleBijR_bagAssocPerm (xxxx.elem s0.1) s0.2
              cases eq_of_heq hl2
              have htr0_eq : ∀ (a b : X12 (xxxx.elem s0.1)), a = b →
                  (⟨s0.1, a.1, a.2.1, a.2.2⟩ : X20 xxxx) = ⟨s0.1, b.1, b.2.1, b.2.2⟩ := by
                intro a b hab; subst hab; rfl
              exact htr0_eq _ _ htr0
            exact hstepP1 _ hp1 l1 hl1
          exact hstepP2 ((X9 ((X4 (X2 (bagGrpd G))).obj xxxx)).toFun p2) htrP2 l0 hl0
        apply hstepX ((X9 xxxx).toFun _) htrX
        change HEq ((@Grpd.eqToHom (bagGrpd G) _ _ _).perm.toFun _) _
        erw [bagEqToHom_perm]
        exact finCast_heq _ _
      exact hstep3 _ hp3
    let rB1 := (X11 ((X4 (X4 (X2 G))).obj xxxx)).toFun p
    let rB2 := (X11 (X1 xxxx)).toFun rB1
    have hRHS : X21 xxxx rB2 = ⟨s0.1, t0.1, t0.2.1, t0.2.2⟩ := by
      dsimp only [X21]
      have hB2 := tripleBijR_bagAssocPerm (X1 xxxx) rB1
      have hB1 := tripleBijR_bagAssocPerm ((X4 (X4 (X2 G))).obj xxxx) p
      have hstepB2 : ∀ (w : X12 (X1 xxxx))
          (hw : w = (X6 (X1 xxxx)).toFun rB1),
          (⟨((X0 xxxx).invFun w.1).1, ((X0 xxxx).invFun w.1).2, w.2.1, w.2.2⟩ :
            X20 xxxx) = ⟨s0.1, t0.1, t0.2.1, t0.2.2⟩ := by
        intro w hw; subst hw
        dsimp only [X6]
        have hstepB1 : ∀ (v : X12 ((X4 (X4 (X2 G))).obj xxxx))
            (hv : v = (X6 ((X4 (X4 (X2 G))).obj xxxx)).toFun p),
            (⟨v.1, v.2.1,
              ((X0 ((xxxx.elem v.1).elem v.2.1)).invFun v.2.2).1,
              ((X0 ((xxxx.elem v.1).elem v.2.1)).invFun v.2.2).2⟩ :
              X20 xxxx) = ⟨s0.1, t0.1, t0.2.1, t0.2.2⟩ := by
          intro v hv; subst hv; rfl
        exact hstepB1 ((X9 ((X4 (X4 (X2 G))).obj xxxx)).toFun rB1) hB1
      exact hstepB2 ((X9 (X1 xxxx)).toFun rB2) hB2
    exact hLHS.trans hRHS.symm
  · intro p
    have h4 : ∀ (a : Fin (X1 ((X4 (X2 (bagGrpd G))).obj xxxx)).size)
        (b : Fin ((X1 ((X4 (X2 (bagGrpd G))).obj xxxx)).elem a).size),
        ∃ h, ((X13 xxxx).maps a).maps b = Grpd.eqToHom h :=
      fun a b => bagEqToHom_maps _ b
    exact is_eqToHom_comp
      (is_eqToHom_comp ⟨_, rfl⟩ ⟨_, rfl⟩)
      (is_eqToHom_comp ⟨_, rfl⟩ (is_eqToHom_comp (h4 _ _) ⟨_, rfl⟩))
  · intro p
    exact is_eqToHom_comp ⟨_, rfl⟩ ⟨_, rfl⟩

private def bagPseudoMonad : PseudoMonadOnGpd bagTwoFunctor.{u} where
  unit := bagUnit
  mul := bagMul
  leftUnit := bagLeftUnit
  rightUnit := bagRightUnit
  assoc := X19
  triangle := bagTriangle
  pentagon := bagPentagon

/-! ### Part 3: `Bag(1)` is the groupoid of finite sets and bijections -/

private def bagTermHomBij (x y : (bagGrpd termGrpd.{u}).Obj) :
    Bij ((bagGrpd termGrpd.{u}).Hom x y) (Bij (Fin x.size) (Fin y.size)) where
  toFun f := f.perm
  invFun p := ⟨p, fun _ => PUnit.unit⟩
  left_inv f := by
    cases f with
    | mk p m =>
      congr 1
  right_inv _ := rfl

/-! ### Part 4: Symmetric monoidal bag-union structure on `Bag(G)` -/

private def bagEmpty (G : Grpd.{u}) : (bagGrpd G).Obj where
  size := 0
  elem := Fin.elim0

private def X7 {G : Grpd.{u}} (xy : BagObj G × BagObj G) : BagObj G where
  size := xy.1.size + xy.2.size
  elem k :=
    match (X3 xy.1.size xy.2.size).invFun k with
    | Sum.inl i => xy.1.elem i
    | Sum.inr j => xy.2.elem j

private theorem bagUnionObj_elem_inl {G : Grpd.{u}} (x y : BagObj G) (i : Fin x.size) :
    (X7 (x, y)).elem ((X3 x.size y.size).toFun (Sum.inl i)) = x.elem i := by
  dsimp only [X7]
  rw [(X3 x.size y.size).left_inv]

private theorem bagUnionObj_elem_inr {G : Grpd.{u}} (x y : BagObj G) (j : Fin y.size) :
    (X7 (x, y)).elem ((X3 x.size y.size).toFun (Sum.inr j)) = y.elem j := by
  dsimp only [X7]
  rw [(X3 x.size y.size).left_inv]

private def X10 {G : Grpd.{u}} {xy₁ xy₂ : BagObj G × BagObj G}
    (fg : BagHom xy₁.1 xy₂.1 × BagHom xy₁.2 xy₂.2) :
    BagHom (X7 xy₁) (X7 xy₂) where
  perm := Bij.comp (X3 xy₁.1.size xy₁.2.size).symm
    (Bij.comp (X17 fg.1.perm fg.2.perm) (X3 xy₂.1.size xy₂.2.size))
  maps k :=
    match h : (X3 xy₁.1.size xy₁.2.size).invFun k with
    | Sum.inl i =>
      G.comp (Grpd.eqToHom (by dsimp only [X7]; rw [h]))
        (G.comp (fg.1.maps i)
          (Grpd.eqToHom (by
            change xy₂.1.elem (fg.1.perm.toFun i) =
              (X7 xy₂).elem ((X3 xy₂.1.size xy₂.2.size).toFun
                ((X17 fg.1.perm fg.2.perm).toFun ((X3 xy₁.1.size xy₁.2.size).invFun k)))
            rw [h]; exact (bagUnionObj_elem_inl xy₂.1 xy₂.2 (fg.1.perm.toFun i)).symm)))
    | Sum.inr j =>
      G.comp (Grpd.eqToHom (by dsimp only [X7]; rw [h]))
        (G.comp (fg.2.maps j)
          (Grpd.eqToHom (by
            change xy₂.2.elem (fg.2.perm.toFun j) =
              (X7 xy₂).elem ((X3 xy₂.1.size xy₂.2.size).toFun
                ((X17 fg.1.perm fg.2.perm).toFun ((X3 xy₁.1.size xy₁.2.size).invFun k)))
            rw [h]; exact (bagUnionObj_elem_inr xy₂.1 xy₂.2 (fg.2.perm.toFun j)).symm)))

private theorem bagUnionMap_maps_inl {G : Grpd.{u}} {xy₁ xy₂ : BagObj G × BagObj G}
    (fg : BagHom xy₁.1 xy₂.1 × BagHom xy₁.2 xy₂.2)
    (k : Fin (X7 xy₁).size) (i : Fin xy₁.1.size)
    (h : (X3 xy₁.1.size xy₁.2.size).invFun k = Sum.inl i) :
    ∃ (h1 : (X7 xy₁).elem k = xy₁.1.elem i)
      (h2 : xy₂.1.elem (fg.1.perm.toFun i) = (X7 xy₂).elem ((X10 fg).perm.toFun k)),
      (X10 fg).maps k = G.comp (Grpd.eqToHom h1) (G.comp (fg.1.maps i) (Grpd.eqToHom h2)) := by
  dsimp only [X10]
  refine ⟨by dsimp only [X7]; rw [h],
    by change xy₂.1.elem (fg.1.perm.toFun i) = (X7 xy₂).elem ((X3 xy₂.1.size xy₂.2.size).toFun
        ((X17 fg.1.perm fg.2.perm).toFun ((X3 xy₁.1.size xy₁.2.size).invFun k)))
       rw [h]; exact (bagUnionObj_elem_inl xy₂.1 xy₂.2 (fg.1.perm.toFun i)).symm, ?_⟩
  split
  · rename_i i' hi'
    have hii' : i' = i := Sum.inl.inj (hi'.symm.trans h)
    subst hii'; rfl
  · rename_i j' hj'
    exact nomatch (hj'.symm.trans h)

private theorem bagUnionMap_maps_inr {G : Grpd.{u}} {xy₁ xy₂ : BagObj G × BagObj G}
    (fg : BagHom xy₁.1 xy₂.1 × BagHom xy₁.2 xy₂.2)
    (k : Fin (X7 xy₁).size) (j : Fin xy₁.2.size)
    (h : (X3 xy₁.1.size xy₁.2.size).invFun k = Sum.inr j) :
    ∃ (h1 : (X7 xy₁).elem k = xy₁.2.elem j)
      (h2 : xy₂.2.elem (fg.2.perm.toFun j) = (X7 xy₂).elem ((X10 fg).perm.toFun k)),
      (X10 fg).maps k = G.comp (Grpd.eqToHom h1) (G.comp (fg.2.maps j) (Grpd.eqToHom h2)) := by
  dsimp only [X10]
  refine ⟨by dsimp only [X7]; rw [h],
    by change xy₂.2.elem (fg.2.perm.toFun j) = (X7 xy₂).elem ((X3 xy₂.1.size xy₂.2.size).toFun
        ((X17 fg.1.perm fg.2.perm).toFun ((X3 xy₁.1.size xy₁.2.size).invFun k)))
       rw [h]; exact (bagUnionObj_elem_inr xy₂.1 xy₂.2 (fg.2.perm.toFun j)).symm, ?_⟩
  split
  · rename_i i' hi'
    exact nomatch (hi'.symm.trans h)
  · rename_i j' hj'
    have hjj' : j' = j := Sum.inr.inj (hj'.symm.trans h)
    subst hjj'; rfl

private def bagUnion (G : Grpd.{u}) :
    GrpdFunctor (prodGrpd (bagGrpd G) (bagGrpd G)) (bagGrpd G) where
  obj := X7
  map := X10
  map_id xy := by
    refine bagHom_ext ?_ ?_
    · intro k
      change (X3 xy.1.size xy.2.size).toFun
        ((X17 (Bij.id _) (Bij.id _)).toFun ((X3 xy.1.size xy.2.size).invFun k)) = k
      cases h : (X3 xy.1.size xy.2.size).invFun k with
      | inl i =>
        dsimp only [X17, Bij.id]
        rw [← h]
        exact (X3 xy.1.size xy.2.size).right_inv k
      | inr j =>
        dsimp only [X17, Bij.id]
        rw [← h]
        exact (X3 xy.1.size xy.2.size).right_inv k
    · intro k
      change G.comp ((X10 ((bagGrpd G).id xy.1, (bagGrpd G).id xy.2)).maps k)
        (Grpd.eqToHom _) = G.id _
      rcases sum_cases ((X3 xy.1.size xy.2.size).invFun k) with ⟨i, h⟩ | ⟨j, h⟩
      · rcases bagUnionMap_maps_inl ((bagGrpd G).id xy.1, (bagGrpd G).id xy.2) k i h with ⟨h1, h2, e⟩
        rw [e]; erw [G.id_comp, eqToHom_trans, eqToHom_trans]; rfl
      · rcases bagUnionMap_maps_inr ((bagGrpd G).id xy.1, (bagGrpd G).id xy.2) k j h with ⟨h1, h2, e⟩
        rw [e]; erw [G.id_comp, eqToHom_trans, eqToHom_trans]; rfl
  map_comp {xy₁ xy₂ xy₃} fg₁ fg₂ := by
    refine bagHom_ext ?_ ?_
    · intro k
      change (X3 xy₃.1.size xy₃.2.size).toFun
          ((X17 (Bij.comp fg₁.1.perm fg₂.1.perm) (Bij.comp fg₁.2.perm fg₂.2.perm)).toFun
            ((X3 xy₁.1.size xy₁.2.size).invFun k)) =
        (X3 xy₃.1.size xy₃.2.size).toFun
          ((X17 fg₂.1.perm fg₂.2.perm).toFun
            ((X3 xy₂.1.size xy₂.2.size).invFun
              ((X3 xy₂.1.size xy₂.2.size).toFun
                ((X17 fg₁.1.perm fg₁.2.perm).toFun ((X3 xy₁.1.size xy₁.2.size).invFun k)))))
      rw [(X3 xy₂.1.size xy₂.2.size).left_inv]
      cases (X3 xy₁.1.size xy₁.2.size).invFun k <;> rfl
    · intro k
      change G.comp ((X10 ((bagGrpd G).comp fg₁.1 fg₂.1, (bagGrpd G).comp fg₁.2 fg₂.2)).maps k)
          (Grpd.eqToHom _) =
        G.comp ((X10 fg₁).maps k) ((X10 fg₂).maps ((X10 fg₁).perm.toFun k))
      rcases sum_cases ((X3 xy₁.1.size xy₁.2.size).invFun k) with ⟨i, h⟩ | ⟨j, h⟩
      · have h2 : (X3 xy₂.1.size xy₂.2.size).invFun ((X10 fg₁).perm.toFun k) =
            Sum.inl (fg₁.1.perm.toFun i) := by
          change (X3 xy₂.1.size xy₂.2.size).invFun
            ((X3 xy₂.1.size xy₂.2.size).toFun
              ((X17 fg₁.1.perm fg₁.2.perm).toFun ((X3 xy₁.1.size xy₁.2.size).invFun k))) = _
          rw [h]; exact (X3 xy₂.1.size xy₂.2.size).left_inv _
        rcases bagUnionMap_maps_inl ((bagGrpd G).comp fg₁.1 fg₂.1, (bagGrpd G).comp fg₁.2 fg₂.2) k i h with ⟨_, _, e12⟩
        rcases bagUnionMap_maps_inl fg₁ k i h with ⟨_, _, e1⟩
        rcases bagUnionMap_maps_inl fg₂ ((X10 fg₁).perm.toFun k) (fg₁.1.perm.toFun i) h2 with ⟨_, _, e2⟩
        rw [e12, e1, e2]
        change G.comp (G.comp (Grpd.eqToHom _) (G.comp (G.comp (fg₁.1.maps i) (fg₂.1.maps (fg₁.1.perm.toFun i))) (Grpd.eqToHom _))) (Grpd.eqToHom _) =
          G.comp (G.comp (Grpd.eqToHom _) (G.comp (fg₁.1.maps i) (Grpd.eqToHom _)))
            (G.comp (Grpd.eqToHom _) (G.comp (fg₂.1.maps (fg₁.1.perm.toFun i)) (Grpd.eqToHom _)))
        rw [G.comp_assoc, G.comp_assoc, G.comp_assoc]
        erw [eqToHom_trans]
        rw [G.comp_assoc, G.comp_assoc, ← G.comp_assoc (Grpd.eqToHom _) (Grpd.eqToHom _)]
        erw [eqToHom_trans, eqToHom_id_comp]
      · have h2 : (X3 xy₂.1.size xy₂.2.size).invFun ((X10 fg₁).perm.toFun k) =
            Sum.inr (fg₁.2.perm.toFun j) := by
          change (X3 xy₂.1.size xy₂.2.size).invFun
            ((X3 xy₂.1.size xy₂.2.size).toFun
              ((X17 fg₁.1.perm fg₁.2.perm).toFun ((X3 xy₁.1.size xy₁.2.size).invFun k))) = _
          rw [h]; exact (X3 xy₂.1.size xy₂.2.size).left_inv _
        rcases bagUnionMap_maps_inr ((bagGrpd G).comp fg₁.1 fg₂.1, (bagGrpd G).comp fg₁.2 fg₂.2) k j h with ⟨_, _, e12⟩
        rcases bagUnionMap_maps_inr fg₁ k j h with ⟨_, _, e1⟩
        rcases bagUnionMap_maps_inr fg₂ ((X10 fg₁).perm.toFun k) (fg₁.2.perm.toFun j) h2 with ⟨_, _, e2⟩
        rw [e12, e1, e2]
        change G.comp (G.comp (Grpd.eqToHom _) (G.comp (G.comp (fg₁.2.maps j) (fg₂.2.maps (fg₁.2.perm.toFun j))) (Grpd.eqToHom _))) (Grpd.eqToHom _) =
          G.comp (G.comp (Grpd.eqToHom _) (G.comp (fg₁.2.maps j) (Grpd.eqToHom _)))
            (G.comp (Grpd.eqToHom _) (G.comp (fg₂.2.maps (fg₁.2.perm.toFun j)) (Grpd.eqToHom _)))
        rw [G.comp_assoc, G.comp_assoc, G.comp_assoc]
        erw [eqToHom_trans]
        rw [G.comp_assoc, G.comp_assoc, ← G.comp_assoc (Grpd.eqToHom _) (Grpd.eqToHom _)]
        erw [eqToHom_trans, eqToHom_id_comp]

private def X16 (α β : Type u) : Bij (Sum α β) (Sum β α) where
  toFun s := match s with | Sum.inl a => Sum.inr a | Sum.inr b => Sum.inl b
  invFun s := match s with | Sum.inl b => Sum.inr b | Sum.inr a => Sum.inl a
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

private def bagSwap (G : Grpd.{u}) :
    GrpdNatIso (bagUnion G) (GrpdFunctor.comp (swapProdGrpd (bagGrpd G)) (bagUnion G)) where
  app xy :=
    { perm := Bij.comp (X3 xy.1.size xy.2.size).symm
        (Bij.comp (X16 (Fin xy.1.size) (Fin xy.2.size)) (X3 xy.2.size xy.1.size))
      maps := fun k =>
        Grpd.eqToHom (by
          change (X7 xy).elem k =
            (X7 (xy.2, xy.1)).elem ((X3 xy.2.size xy.1.size).toFun
              ((X16 _ _).toFun ((X3 xy.1.size xy.2.size).invFun k)))
          dsimp only [X7]
          cases h : (X3 xy.1.size xy.2.size).invFun k with
          | inl i =>
            dsimp only [X16]
            rw [(X3 xy.2.size xy.1.size).left_inv]
          | inr j =>
            dsimp only [X16]
            rw [(X3 xy.2.size xy.1.size).left_inv]) }
  naturality {xy₁ xy₂} fg := by
    refine bagHom_ext ?_ ?_
    · intro k
      change (X3 xy₂.2.size xy₂.1.size).toFun
          ((X16 _ _).toFun ((X3 xy₂.1.size xy₂.2.size).invFun
            ((X3 xy₂.1.size xy₂.2.size).toFun
              ((X17 fg.1.perm fg.2.perm).toFun ((X3 xy₁.1.size xy₁.2.size).invFun k))))) =
        (X3 xy₂.2.size xy₂.1.size).toFun
          ((X17 fg.2.perm fg.1.perm).toFun ((X3 xy₁.2.size xy₁.1.size).invFun
            ((X3 xy₁.2.size xy₁.1.size).toFun
              ((X16 _ _).toFun ((X3 xy₁.1.size xy₁.2.size).invFun k)))))
      rw [(X3 xy₂.1.size xy₂.2.size).left_inv, (X3 xy₁.2.size xy₁.1.size).left_inv]
      cases (X3 xy₁.1.size xy₁.2.size).invFun k <;> rfl
    · intro k
      change G.comp (G.comp ((X10 fg).maps k) (Grpd.eqToHom _)) (Grpd.eqToHom _) =
        G.comp (Grpd.eqToHom _) ((X10 (xy₁ := (xy₁.2, xy₁.1)) (xy₂ := (xy₂.2, xy₂.1)) (fg.2, fg.1)).maps
          ((X3 xy₁.2.size xy₁.1.size).toFun ((X16 _ _).toFun ((X3 xy₁.1.size xy₁.2.size).invFun k))))
      rcases sum_cases ((X3 xy₁.1.size xy₁.2.size).invFun k) with ⟨i, h⟩ | ⟨j, h⟩
      · have h2 : (X3 xy₁.2.size xy₁.1.size).invFun
            ((X3 xy₁.2.size xy₁.1.size).toFun ((X16 _ _).toFun ((X3 xy₁.1.size xy₁.2.size).invFun k))) =
            Sum.inr i := by
          rw [h]; exact (X3 xy₁.2.size xy₁.1.size).left_inv _
        rcases bagUnionMap_maps_inl fg k i h with ⟨_, _, e1⟩
        rcases bagUnionMap_maps_inr (xy₁ := (xy₁.2, xy₁.1)) (xy₂ := (xy₂.2, xy₂.1)) (fg.2, fg.1) _ i h2 with ⟨_, _, e2⟩
        rw [e1, e2]
        rw [G.comp_assoc, G.comp_assoc, G.comp_assoc]
        erw [eqToHom_trans, eqToHom_trans]
        erw [← G.comp_assoc (Grpd.eqToHom _) (Grpd.eqToHom _), eqToHom_trans]
      · have h2 : (X3 xy₁.2.size xy₁.1.size).invFun
            ((X3 xy₁.2.size xy₁.1.size).toFun ((X16 _ _).toFun ((X3 xy₁.1.size xy₁.2.size).invFun k))) =
            Sum.inl j := by
          rw [h]; exact (X3 xy₁.2.size xy₁.1.size).left_inv _
        rcases bagUnionMap_maps_inr fg k j h with ⟨_, _, e1⟩
        rcases bagUnionMap_maps_inl (xy₁ := (xy₁.2, xy₁.1)) (xy₂ := (xy₂.2, xy₂.1)) (fg.2, fg.1) _ j h2 with ⟨_, _, e2⟩
        rw [e1, e2]
        rw [G.comp_assoc, G.comp_assoc, G.comp_assoc]
        erw [eqToHom_trans, eqToHom_trans]
        erw [← G.comp_assoc (Grpd.eqToHom _) (Grpd.eqToHom _), eqToHom_trans]

private theorem bagSwap_involutive (G : Grpd.{u}) (x y : (bagGrpd G).Obj) :
    (bagGrpd G).comp ((bagSwap G).app (x, y)) ((bagSwap G).app (y, x)) =
      (bagGrpd G).id ((bagUnion G).obj (x, y)) := by
  apply bagHom_ext_eqToHom
  · intro k
    change (X3 x.size y.size).toFun
        ((X16 _ _).toFun ((X3 y.size x.size).invFun
          ((X3 y.size x.size).toFun ((X16 _ _).toFun ((X3 x.size y.size).invFun k))))) = k
    rw [(X3 y.size x.size).left_inv]
    cases h : (X3 x.size y.size).invFun k with
    | inl i =>
      dsimp only [X16]
      rw [← h]
      exact (X3 x.size y.size).right_inv k
    | inr j =>
      dsimp only [X16]
      rw [← h]
      exact (X3 x.size y.size).right_inv k
  · intro k
    exact is_eqToHom_comp ⟨_, rfl⟩ ⟨_, rfl⟩
  · intro k
    exact is_eqToHom_id _

/-! ### Main theorem -/

private theorem mainProof :
    IsTwoCatGpd.{u} ∧
    (∃ T : TwoEndoFunctorGpd.{u},
      T.onObj = bagGrpd.{u} ∧ Nonempty (PseudoMonadOnGpd T)) ∧
    (∀ x y : (bagGrpd termGrpd.{u}).Obj,
      Nonempty (Bij ((bagGrpd termGrpd.{u}).Hom x y) (Bij (Fin x.size) (Fin y.size)))) ∧
    (∀ G : Grpd.{u},
      ∃ (empty : (bagGrpd G).Obj)
        (union : GrpdFunctor (prodGrpd (bagGrpd G) (bagGrpd G)) (bagGrpd G))
        (swap : GrpdNatIso union (GrpdFunctor.comp (swapProdGrpd (bagGrpd G)) union)),
        empty.size = 0 ∧
        (∀ x y : (bagGrpd G).Obj, (union.obj (x, y)).size = x.size + y.size) ∧
        (∀ x y : (bagGrpd G).Obj,
          (bagGrpd G).comp (swap.app (x, y)) (swap.app (y, x)) =
            (bagGrpd G).id (union.obj (x, y)))) := by
  refine ⟨isTwoCatGpd, ⟨bagTwoFunctor, rfl, ⟨bagPseudoMonad⟩⟩,
    fun x y => ⟨bagTermHomBij x y⟩,
    fun G => ⟨bagEmpty G, bagUnion G, bagSwap G, rfl, fun _ _ => rfl, bagSwap_involutive G⟩⟩

end OMA.P_mo_304711

theorem OMA.solution : type_of% @OMA.S_mo_304711.main :=
  OMA.P_mo_304711.mainProof
