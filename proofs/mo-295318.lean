import OMAStatements.S_mo_295318

open OMA.S_mo_295318

namespace OMA.P_mo_295318

def typeEquiv_trans {α β γ : Type} (e₁ : TypeEquiv α β) (e₂ : TypeEquiv β γ) :
    TypeEquiv α γ where
  toFun a := e₂.toFun (e₁.toFun a)
  invFun c := e₁.invFun (e₂.invFun c)
  left_inv a := by rw [e₂.left_inv, e₁.left_inv]
  right_inv c := by rw [e₁.right_inv, e₂.right_inv]

def typeEquiv_symm {α β : Type} (e : TypeEquiv α β) : TypeEquiv β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def fin_cast_equiv {a b : Nat} (h : a = b) : TypeEquiv (Fin a) (Fin b) where
  toFun i := ⟨i.val, h ▸ i.isLt⟩
  invFun j := ⟨j.val, h.symm ▸ j.isLt⟩
  left_inv i := Fin.ext rfl
  right_inv j := Fin.ext rfl

def bisimpIso_trans {X Y Z : BisimplicialSet}
    (e₁ : BisimplicialIso X Y) (e₂ : BisimplicialIso Y Z) :
    BisimplicialIso X Z where
  level m n := typeEquiv_trans (e₁.level m n) (e₂.level m n)
  natural α β x := by
    dsimp only [typeEquiv_trans]
    rw [e₁.natural, e₂.natural]

def bisimpIso_symm {X Y : BisimplicialSet} (e : BisimplicialIso X Y) :
    BisimplicialIso Y X where
  level m n := typeEquiv_symm (e.level m n)
  natural α β y := by
    dsimp only [typeEquiv_symm]
    have h := e.natural α β ((e.level _ _).invFun y)
    rw [(e.level _ _).right_inv] at h
    have h2 := congrArg (e.level _ _).invFun h
    rw [(e.level _ _).left_inv] at h2
    exact h2.symm

def simpIso_trans {X Y Z : SimplicialSet}
    (e₁ : SimplicialIso X Y) (e₂ : SimplicialIso Y Z) :
    SimplicialIso X Z where
  level n := typeEquiv_trans (e₁.level n) (e₂.level n)
  natural α x := by
    dsimp only [typeEquiv_trans]
    rw [e₁.natural, e₂.natural]

def simpIso_symm {X Y : SimplicialSet} (e : SimplicialIso X Y) :
    SimplicialIso Y X where
  level n := typeEquiv_symm (e.level n)
  natural α y := by
    dsimp only [typeEquiv_symm]
    have h := e.natural α ((e.level _).invFun y)
    rw [(e.level _).right_inv] at h
    have h2 := congrArg (e.level _).invFun h
    rw [(e.level _).left_inv] at h2
    exact h2.symm

def diagBisimp_iso {X Y : BisimplicialSet} (e : BisimplicialIso X Y) :
    SimplicialIso (diagBisimp X) (diagBisimp Y) where
  level k := e.level k k
  natural α x := e.natural α α x

lemma part1 :
    ∀ (C D E : SmallCat) (F : SmallFunctor D C) (G : SmallFunctor E C)
      (x : TwObj F G) (d : D.Obj) (e : E.Obj) (u : D.Hom d x.d) (v : E.Hom x.e e),
      ∃ (k : C.Hom (F.obj d) (G.obj e)) (s : ElementLift x d e u v k),
        k = C.comp (G.map v) (C.comp x.hom (F.map u)) ∧
        (∀ k', ElementLift x d e u v k' → k' = k) ∧
        ∀ s' : ElementLift x d e u v k, s' = s := by
  intro C D E F G x d e u v
  refine ⟨C.comp (G.map v) (C.comp x.hom (F.map u)),
    ⟨C.assoc (G.map v) x.hom (F.map u), rfl, ⟨rfl, rfl⟩⟩,
    rfl, ?_, ?_⟩
  · intro k' s'
    exact s'.onRight.symm
  · intro s'
    cases s' with
    | mk oL oR cell =>
      cases cell
      rfl

lemma twObj_eq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x y : TwObj F G}
    (hd : x.d = y.d) (he : x.e = y.e) (hhom : x.hom ≍ y.hom) : x = y := by
  cases x; cases y
  dsimp only at hd he hhom
  cases hd; cases he
  cases eq_of_heq hhom
  rfl

lemma ttwVHom_heq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x₁ x₂ y₁ y₂ : TwObj F G}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    (a : TTwVHom F G x₁ y₁) (b : TTwVHom F G x₂ y₂)
    (hu : a.u ≍ b.u) : a ≍ b := by
  cases hx; cases hy; cases a; cases b
  dsimp only at hu
  cases eq_of_heq hu
  exact HEq.rfl

lemma ttwHHom_heq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x₁ x₂ y₁ y₂ : TwObj F G}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    (a : TTwHHom F G x₁ y₁) (b : TTwHHom F G x₂ y₂)
    (hv : a.v ≍ b.v) : a ≍ b := by
  cases hx; cases hy; cases a; cases b
  dsimp only at hv
  cases eq_of_heq hv
  exact HEq.rfl

lemma ttwSquare_heq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x₀₀ x₀₁ x₁₀ x₁₁ : TwObj F G}
    {t₁ t₂ : TTwHHom F G x₀₀ x₀₁} {b₁ b₂ : TTwHHom F G x₁₀ x₁₁}
    {l₁ l₂ : TTwVHom F G x₀₀ x₁₀} {r₁ r₂ : TTwVHom F G x₀₁ x₁₁}
    (ht : t₁ = t₂) (hb : b₁ = b₂) (hl : l₁ = l₂) (hr : r₁ = r₂)
    (s₁ : TTwSquare t₁ b₁ l₁ r₁) (s₂ : TTwSquare t₂ b₂ l₂ r₂) :
    s₁ ≍ s₂ := by
  cases ht; cases hb; cases hl; cases hr; cases s₁; cases s₂; exact HEq.rfl

lemma ttw_square_u_heq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x₀₀ x₀₁ x₁₀ x₁₁ : TwObj F G}
    {top : TTwHHom F G x₀₀ x₀₁} {bot : TTwHHom F G x₁₀ x₁₁}
    {left : TTwVHom F G x₀₀ x₁₀} {right : TTwVHom F G x₀₁ x₁₁}
    (s : TTwSquare top bot left right) :
    left.u ≍ right.u := by
  cases x₀₀; cases x₀₁; cases x₁₀; cases x₁₁
  cases top with | mk _ thd _ =>
  cases bot with | mk _ bhd _ =>
  cases s with | mk shu _ =>
  dsimp only at thd bhd shu
  cases thd; cases bhd
  exact heq_of_eq shu.symm

lemma ttw_square_v_heq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x₀₀ x₀₁ x₁₀ x₁₁ : TwObj F G}
    {top : TTwHHom F G x₀₀ x₀₁} {bot : TTwHHom F G x₁₀ x₁₁}
    {left : TTwVHom F G x₀₀ x₁₀} {right : TTwVHom F G x₀₁ x₁₁}
    (s : TTwSquare top bot left right) :
    top.v ≍ bot.v := by
  cases x₀₀; cases x₀₁; cases x₁₀; cases x₁₁
  cases left with | mk _ lhe _ =>
  cases right with | mk _ rhe _ =>
  cases s with | mk _ shv =>
  dsimp only at lhe rhe shv
  cases lhe; cases rhe
  exact heq_of_eq shv.symm

lemma ttw_rect_hom {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x₀₀ x₀₁ x₁₀ x₁₁ : TwObj F G}
    (top : TTwHHom F G x₀₀ x₀₁) (bot : TTwHHom F G x₁₀ x₁₁)
    (left : TTwVHom F G x₀₀ x₁₀) (right : TTwVHom F G x₀₁ x₁₁)
    (s : TTwSquare top bot left right) :
    C.comp (G.map top.v) (C.comp x₀₀.hom (F.map left.u)) ≍ x₁₁.hom := by
  cases x₀₀; cases x₀₁; cases x₁₀; cases x₁₁
  cases top with | mk tv thd tc =>
  cases bot with | mk bv bhd bc =>
  cases left with | mk lu lhe lc =>
  cases right with | mk ru rhe rc =>
  cases s with | mk shu shv =>
  dsimp only at thd bhd lhe rhe tc bc lc rc shu shv ⊢
  cases thd; cases bhd; cases lhe; cases rhe
  dsimp only [castCod, castDom] at lc bc shv ⊢
  rw [← shv, lc, bc]

lemma ttwDoubleGrid_ext {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m n : Nat} {g₁ g₂ : DoubleGrid (TTwDoubleCat F G) m n}
    (hobj : ∀ i j, g₁.obj i j = g₂.obj i j)
    (hv : ∀ i₁ i₂ j hi, g₁.vHom i₁ i₂ j hi ≍ g₂.vHom i₁ i₂ j hi)
    (hh : ∀ i j₁ j₂ hj, g₁.hHom i j₁ j₂ hj ≍ g₂.hHom i j₁ j₂ hj) :
    g₁ = g₂ := by
  cases g₁ with | mk obj₁ v₁ vi₁ vc₁ h₁ hi₁ hc₁ sq₁ svi₁ shi₁ svc₁ shc₁ =>
  cases g₂ with | mk obj₂ v₂ vi₂ vc₂ h₂ hi₂ hc₂ sq₂ svi₂ shi₂ svc₂ shc₂ =>
  have hobj' : obj₁ = obj₂ := funext fun i => funext fun j => hobj i j
  subst hobj'
  have hv' : v₁ = v₂ := funext fun i₁ => funext fun i₂ => funext fun j => funext fun hi => eq_of_heq (hv i₁ i₂ j hi)
  have hh' : h₁ = h₂ := funext fun i => funext fun j₁ => funext fun j₂ => funext fun hj => eq_of_heq (hh i j₁ j₂ hj)
  subst hv'
  subst hh'
  have hsq' : sq₁ = sq₂ := funext fun i₁ => funext fun i₂ => funext fun j₁ => funext fun j₂ => funext fun hi => funext fun hj => by
    exact eq_of_heq (ttwSquare_heq rfl rfl rfl rfl (sq₁ i₁ i₂ j₁ j₂ hi hj) (sq₂ i₁ i₂ j₁ j₂ hi hj))
  subst hsq'
  rfl

lemma simplex_ext {C : SmallCat} {n : Nat} {s₁ s₂ : Simplex C n}
    (hobj : ∀ i, s₁.obj i = s₂.obj i)
    (hhom : ∀ i j hij, s₁.hom i j hij ≍ s₂.hom i j hij) :
    s₁ = s₂ := by
  cases s₁ with | mk obj₁ hom₁ _ _ =>
  cases s₂ with | mk obj₂ hom₂ _ _ =>
  have h1 : obj₁ = obj₂ := funext hobj
  subst h1
  have h2 : hom₁ = hom₂ := funext fun i => funext fun j => funext fun hij => eq_of_heq (hhom i j hij)
  subst h2
  rfl

lemma relCell_ext {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m n : Nat} {c₁ c₂ : RelCell F G m n}
    (hl : c₁.left = c₂.left) (hr : c₁.right = c₂.right)
    (hb : c₁.bridge ≍ c₂.bridge) : c₁ = c₂ := by
  cases c₁; cases c₂
  dsimp only at hl hr hb
  subst hl; subst hr
  cases eq_of_heq hb
  rfl

lemma simplex_hom_heq {C : SmallCat} {n : Nat} (s : Simplex C n)
    {a₁ a₂ b₁ b₂ : Fin (n + 1)} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val) :
    s.hom a₁ b₁ h₁ ≍ s.hom a₂ b₂ h₂ := by
  cases ha; cases hb; rfl

def gridToRelCell {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m n : Nat} (g : DoubleGrid (TTwDoubleCat F G) m n) : RelCell F G m n where
  left :=
    { obj i := (g.obj i ⟨0, Nat.zero_lt_succ n⟩).d
      hom i₁ i₂ hi := (g.vHom i₁ i₂ ⟨0, Nat.zero_lt_succ n⟩ hi).u
      hom_id i := congrArg TTwVHom.u (g.vHom_id i ⟨0, Nat.zero_lt_succ n⟩)
      hom_comp i₁ i₂ i₃ h₁₂ h₂₃ :=
        congrArg TTwVHom.u (g.vHom_comp i₁ i₂ i₃ ⟨0, Nat.zero_lt_succ n⟩ h₁₂ h₂₃) }
  right :=
    { obj j := (g.obj ⟨0, Nat.zero_lt_succ m⟩ j).e
      hom j₁ j₂ hj := (g.hHom ⟨0, Nat.zero_lt_succ m⟩ j₁ j₂ hj).v
      hom_id j := congrArg TTwHHom.v (g.hHom_id ⟨0, Nat.zero_lt_succ m⟩ j)
      hom_comp j₁ j₂ j₃ h₁₂ h₂₃ :=
        congrArg TTwHHom.v (g.hHom_comp ⟨0, Nat.zero_lt_succ m⟩ j₁ j₂ j₃ h₁₂ h₂₃) }
  bridge := (g.obj ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ n⟩).hom

lemma ttwVHom_eq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x y : TwObj F G} {a b : TTwVHom F G x y}
    (hu : a.u = b.u) : a = b := by
  cases a; cases b; dsimp only at hu; cases hu; rfl

lemma ttwHHom_eq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x y : TwObj F G} {a b : TTwHHom F G x y}
    (hv : a.v = b.v) : a = b := by
  cases a; cases b; dsimp only at hv; cases hv; rfl

def relCellToGrid {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m n : Nat} (c : RelCell F G m n) : DoubleGrid (TTwDoubleCat F G) m n where
  obj i j :=
    { d := c.left.obj i
      e := c.right.obj j
      hom := C.comp (G.map (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ j (Nat.zero_le _)))
        (C.comp c.bridge (F.map (c.left.hom ⟨0, Nat.zero_lt_succ m⟩ i (Nat.zero_le _)))) }
  vHom i₁ i₂ j hi :=
    { u := c.left.hom i₁ i₂ hi
      he := rfl
      comm := by
        dsimp only [castCod]
        have hF := F.map_comp (c.left.hom ⟨0, Nat.zero_lt_succ m⟩ i₁ (Nat.zero_le _)) (c.left.hom i₁ i₂ hi)
        rw [C.assoc, C.assoc c.bridge, ← hF]
        have hcomp := c.left.hom_comp ⟨0, Nat.zero_lt_succ m⟩ i₁ i₂ (Nat.zero_le _) hi
        change c.left.hom ⟨0, Nat.zero_lt_succ m⟩ i₂ _ =
          D.comp (c.left.hom ⟨0, Nat.zero_lt_succ m⟩ i₁ (Nat.zero_le _)) (c.left.hom i₁ i₂ hi) at hcomp
        rw [← hcomp] }
  vHom_id i j := ttwVHom_eq (c.left.hom_id i)
  vHom_comp i₁ i₂ i₃ j h₁₂ h₂₃ := ttwVHom_eq (c.left.hom_comp i₁ i₂ i₃ h₁₂ h₂₃)
  hHom i j₁ j₂ hj :=
    { v := c.right.hom j₁ j₂ hj
      hd := rfl
      comm := by
        dsimp only [castDom]
        rw [← C.assoc (G.map _), ← G.map_comp]
        have hcomp := c.right.hom_comp ⟨0, Nat.zero_lt_succ n⟩ j₁ j₂ (Nat.zero_le _) hj
        change C.comp (G.map (E.comp (c.right.hom j₁ j₂ hj) (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ j₁ (Nat.zero_le _)))) _ = _
        rw [← hcomp] }
  hHom_id i j := ttwHHom_eq (c.right.hom_id j)
  hHom_comp i j₁ j₂ j₃ h₁₂ h₂₃ := ttwHHom_eq (c.right.hom_comp j₁ j₂ j₃ h₁₂ h₂₃)
  sq i₁ i₂ j₁ j₂ hi hj := { hu := rfl, hv := rfl }
  sq_vId i j₁ j₂ hj := by
    dsimp only [TTwDoubleCat]
    exact ttwSquare_heq rfl rfl
      (ttwVHom_eq (c.left.hom_id i))
      (ttwVHom_eq (c.left.hom_id i))
      _ _
  sq_hId i₁ i₂ j hi := by
    dsimp only [TTwDoubleCat]
    exact ttwSquare_heq
      (ttwHHom_eq (c.right.hom_id j))
      (ttwHHom_eq (c.right.hom_id j))
      rfl rfl _ _
  sq_vComp i₁ i₂ i₃ j₁ j₂ h₁₂ h₂₃ hj := by
    dsimp only [TTwDoubleCat]
    exact ttwSquare_heq rfl rfl
      (ttwVHom_eq (c.left.hom_comp i₁ i₂ i₃ h₁₂ h₂₃))
      (ttwVHom_eq (c.left.hom_comp i₁ i₂ i₃ h₁₂ h₂₃))
      _ _
  sq_hComp i₁ i₂ j₁ j₂ j₃ hi h₁₂ h₂₃ := by
    dsimp only [TTwDoubleCat]
    exact ttwSquare_heq
      (ttwHHom_eq (c.right.hom_comp j₁ j₂ j₃ h₁₂ h₂₃))
      (ttwHHom_eq (c.right.hom_comp j₁ j₂ j₃ h₁₂ h₂₃))
      rfl rfl _ _

def doubleNerve_TTw_iso_relNerve {C D E : SmallCat}
    (F : SmallFunctor D C) (G : SmallFunctor E C) :
    BisimplicialIso (doubleNerve (TTwDoubleCat F G)) (relNerve F G) where
  level m n :=
    { toFun := gridToRelCell
      invFun := relCellToGrid
      left_inv g := by
        apply ttwDoubleGrid_ext
        · intro i j
          apply twObj_eq
          · exact (g.hHom i ⟨0, Nat.zero_lt_succ n⟩ j (Nat.zero_le _)).hd.symm
          · exact (g.vHom ⟨0, Nat.zero_lt_succ m⟩ i j (Nat.zero_le _)).he.symm
          · exact ttw_rect_hom
              (g.hHom ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ n⟩ j (Nat.zero_le _))
              (g.hHom i ⟨0, Nat.zero_lt_succ n⟩ j (Nat.zero_le _))
              (g.vHom ⟨0, Nat.zero_lt_succ m⟩ i ⟨0, Nat.zero_lt_succ n⟩ (Nat.zero_le _))
              (g.vHom ⟨0, Nat.zero_lt_succ m⟩ i j (Nat.zero_le _))
              (g.sq ⟨0, Nat.zero_lt_succ m⟩ i ⟨0, Nat.zero_lt_succ n⟩ j (Nat.zero_le _) (Nat.zero_le _))
        · intro i₁ i₂ j hi
          apply ttwVHom_heq
          · apply twObj_eq
            · exact (g.hHom i₁ ⟨0, Nat.zero_lt_succ n⟩ j (Nat.zero_le _)).hd.symm
            · exact (g.vHom ⟨0, Nat.zero_lt_succ m⟩ i₁ j (Nat.zero_le _)).he.symm
            · exact ttw_rect_hom _ _ _ _
                (g.sq ⟨0, Nat.zero_lt_succ m⟩ i₁ ⟨0, Nat.zero_lt_succ n⟩ j (Nat.zero_le _) (Nat.zero_le _))
          · apply twObj_eq
            · exact (g.hHom i₂ ⟨0, Nat.zero_lt_succ n⟩ j (Nat.zero_le _)).hd.symm
            · exact (g.vHom ⟨0, Nat.zero_lt_succ m⟩ i₂ j (Nat.zero_le _)).he.symm
            · exact ttw_rect_hom _ _ _ _
                (g.sq ⟨0, Nat.zero_lt_succ m⟩ i₂ ⟨0, Nat.zero_lt_succ n⟩ j (Nat.zero_le _) (Nat.zero_le _))
          · have hsq := ttw_square_u_heq
              (g.sq i₁ i₂ ⟨0, Nat.zero_lt_succ n⟩ j hi (Nat.zero_le _))
            exact hsq
        · intro i j₁ j₂ hj
          apply ttwHHom_heq
          · apply twObj_eq
            · exact (g.hHom i ⟨0, Nat.zero_lt_succ n⟩ j₁ (Nat.zero_le _)).hd.symm
            · exact (g.vHom ⟨0, Nat.zero_lt_succ m⟩ i j₁ (Nat.zero_le _)).he.symm
            · exact ttw_rect_hom _ _ _ _
                (g.sq ⟨0, Nat.zero_lt_succ m⟩ i ⟨0, Nat.zero_lt_succ n⟩ j₁ (Nat.zero_le _) (Nat.zero_le _))
          · apply twObj_eq
            · exact (g.hHom i ⟨0, Nat.zero_lt_succ n⟩ j₂ (Nat.zero_le _)).hd.symm
            · exact (g.vHom ⟨0, Nat.zero_lt_succ m⟩ i j₂ (Nat.zero_le _)).he.symm
            · exact ttw_rect_hom _ _ _ _
                (g.sq ⟨0, Nat.zero_lt_succ m⟩ i ⟨0, Nat.zero_lt_succ n⟩ j₂ (Nat.zero_le _) (Nat.zero_le _))
          · have hsq := ttw_square_v_heq
              (g.sq ⟨0, Nat.zero_lt_succ m⟩ i j₁ j₂ (Nat.zero_le _) hj)
            exact hsq
      right_inv c := by
        apply relCell_ext
        · apply simplex_ext
          · intro i; rfl
          · intro i₁ i₂ hi; exact HEq.rfl
        · apply simplex_ext
          · intro j; rfl
          · intro j₁ j₂ hj; exact HEq.rfl
        · dsimp only [relNerve, gridToRelCell, relCellToGrid]
          rw [c.left.hom_id, c.right.hom_id]
          have hFid := F.map_id (c.left.obj ⟨0, Nat.zero_lt_succ m⟩)
          have hGid := G.map_id (c.right.obj ⟨0, Nat.zero_lt_succ n⟩)
          change C.comp (G.map (E.id _)) (C.comp c.bridge (F.map (D.id _))) ≍ c.bridge
          rw [hFid, hGid, C.comp_id, C.id_comp] }
  natural α β g := by
    apply relCell_ext
    · apply simplex_ext
      · intro i
        exact (g.hHom (α.fn i) ⟨0, Nat.zero_lt_succ _⟩ (β.fn ⟨0, Nat.zero_lt_succ _⟩) (Nat.zero_le _)).hd
      · intro i₁ i₂ hi
        exact (ttw_square_u_heq
          (g.sq (α.fn i₁) (α.fn i₂) ⟨0, Nat.zero_lt_succ _⟩ (β.fn ⟨0, Nat.zero_lt_succ _⟩) (α.mono hi) (Nat.zero_le _))).symm
    · apply simplex_ext
      · intro j
        exact (g.vHom ⟨0, Nat.zero_lt_succ _⟩ (α.fn ⟨0, Nat.zero_lt_succ _⟩) (β.fn j) (Nat.zero_le _)).he
      · intro j₁ j₂ hj
        exact (ttw_square_v_heq
          (g.sq ⟨0, Nat.zero_lt_succ _⟩ (α.fn ⟨0, Nat.zero_lt_succ _⟩) (β.fn j₁) (β.fn j₂) (Nat.zero_le _) (β.mono hj))).symm
    · dsimp only [doubleNerve, relNerve, gridToRelCell]
      exact (ttw_rect_hom
        (g.hHom ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ (β.fn ⟨0, Nat.zero_lt_succ _⟩) (Nat.zero_le _))
        (g.hHom (α.fn ⟨0, Nat.zero_lt_succ _⟩) ⟨0, Nat.zero_lt_succ _⟩ (β.fn ⟨0, Nat.zero_lt_succ _⟩) (Nat.zero_le _))
        (g.vHom ⟨0, Nat.zero_lt_succ _⟩ (α.fn ⟨0, Nat.zero_lt_succ _⟩) ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_le _))
        (g.vHom ⟨0, Nat.zero_lt_succ _⟩ (α.fn ⟨0, Nat.zero_lt_succ _⟩) (β.fn ⟨0, Nat.zero_lt_succ _⟩) (Nat.zero_le _))
        (g.sq ⟨0, Nat.zero_lt_succ _⟩ (α.fn ⟨0, Nat.zero_lt_succ _⟩) ⟨0, Nat.zero_lt_succ _⟩ (β.fn ⟨0, Nat.zero_lt_succ _⟩) (Nat.zero_le _) (Nat.zero_le _))).symm

def joinToRelCell {C : SmallCat} {m n : Nat} (s : Simplex C (m + n + 1)) :
    RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n where
  left :=
    { obj i := s.obj ⟨m - i.val, by omega⟩
      hom i₁ i₂ hi := s.hom ⟨m - i₂.val, by omega⟩ ⟨m - i₁.val, by omega⟩ (Nat.sub_le_sub_left hi m)
      hom_id i := s.hom_id ⟨m - i.val, by omega⟩
      hom_comp i₁ i₂ i₃ h₁₂ h₂₃ :=
        s.hom_comp ⟨m - i₃.val, by omega⟩ ⟨m - i₂.val, by omega⟩ ⟨m - i₁.val, by omega⟩
          (Nat.sub_le_sub_left h₂₃ m) (Nat.sub_le_sub_left h₁₂ m) }
  right :=
    { obj j := s.obj ⟨m + 1 + j.val, by omega⟩
      hom j₁ j₂ hj := s.hom ⟨m + 1 + j₁.val, by omega⟩ ⟨m + 1 + j₂.val, by omega⟩ (Nat.add_le_add_left hj (m + 1))
      hom_id j := s.hom_id ⟨m + 1 + j.val, by omega⟩
      hom_comp j₁ j₂ j₃ h₁₂ h₂₃ :=
        s.hom_comp ⟨m + 1 + j₁.val, by omega⟩ ⟨m + 1 + j₂.val, by omega⟩ ⟨m + 1 + j₃.val, by omega⟩
          (Nat.add_le_add_left h₁₂ (m + 1)) (Nat.add_le_add_left h₂₃ (m + 1)) }
  bridge := s.hom ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (Nat.le_succ m)

def relToJoinObj {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    (k : Fin (m + n + 2)) : C.Obj :=
  if hk : k.val ≤ m then c.left.obj ⟨m - k.val, by omega⟩
  else c.right.obj ⟨k.val - (m + 1), by omega⟩

def relToJoinHom {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    (k₁ k₂ : Fin (m + n + 2)) (h : k₁.val ≤ k₂.val) :
    C.Hom (relToJoinObj c k₁) (relToJoinObj c k₂) :=
  if hk₁ : k₁.val ≤ m then
    if hk₂ : k₂.val ≤ m then
      castDom (dif_pos hk₁).symm (castCod (dif_pos hk₂).symm
        (c.left.hom ⟨m - k₂.val, by omega⟩ ⟨m - k₁.val, by omega⟩ (Nat.sub_le_sub_left h m)))
    else
      castDom (dif_pos hk₁).symm (castCod (dif_neg hk₂).symm
        (C.comp (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ ⟨k₂.val - (m + 1), by omega⟩ (Nat.zero_le _))
          (C.comp c.bridge (c.left.hom ⟨0, Nat.zero_lt_succ m⟩ ⟨m - k₁.val, by omega⟩ (Nat.zero_le _)))))
  else
    castDom (dif_neg hk₁).symm (castCod (dif_neg (by omega : ¬ k₂.val ≤ m)).symm
      (c.right.hom ⟨k₁.val - (m + 1), by omega⟩ ⟨k₂.val - (m + 1), by omega⟩
        (Nat.sub_le_sub_right h (m + 1))))

lemma castDom_heq {C : SmallCat} {a₁ a₂ b : C.Obj} (ha : a₁ = a₂) (f : C.Hom a₁ b) :
    castDom ha f ≍ f := by
  cases ha; rfl

lemma castCod_heq {C : SmallCat} {a b₁ b₂ : C.Obj} (hb : b₁ = b₂) (f : C.Hom a b₁) :
    castCod hb f ≍ f := by
  cases hb; rfl

lemma comp_heq {C : SmallCat} {a₁ a₂ b₁ b₂ c₁ c₂ : C.Obj}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {g₁ : C.Hom b₁ c₁} {g₂ : C.Hom b₂ c₂}
    {f₁ : C.Hom a₁ b₁} {f₂ : C.Hom a₂ b₂}
    (hg : g₁ ≍ g₂) (hf : f₁ ≍ f₂) :
    C.comp g₁ f₁ ≍ C.comp g₂ f₂ := by
  cases ha; cases hb; cases hc
  cases eq_of_heq hg; cases eq_of_heq hf
  exact HEq.rfl

lemma relToJoinHom_ll {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    {k₁ k₂ : Fin (m + n + 2)} (h : k₁.val ≤ k₂.val)
    (hk₁ : k₁.val ≤ m) (hk₂ : k₂.val ≤ m) :
    relToJoinHom c k₁ k₂ h ≍
      c.left.hom ⟨m - k₂.val, by omega⟩ ⟨m - k₁.val, by omega⟩ (Nat.sub_le_sub_left h m) := by
  dsimp only [relToJoinHom]
  rw [dif_pos hk₁, dif_pos hk₂]
  exact (castDom_heq _ _).trans (castCod_heq _ _)

lemma relToJoinHom_lr {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    {k₁ k₂ : Fin (m + n + 2)} (h : k₁.val ≤ k₂.val)
    (hk₁ : k₁.val ≤ m) (hk₂ : ¬ k₂.val ≤ m) :
    relToJoinHom c k₁ k₂ h ≍
      C.comp (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ ⟨k₂.val - (m + 1), by omega⟩ (Nat.zero_le _))
        (C.comp c.bridge (c.left.hom ⟨0, Nat.zero_lt_succ m⟩ ⟨m - k₁.val, by omega⟩ (Nat.zero_le _))) := by
  dsimp only [relToJoinHom]
  rw [dif_pos hk₁, dif_neg hk₂]
  exact (castDom_heq _ _).trans (castCod_heq _ _)

lemma relToJoinHom_rr {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    {k₁ k₂ : Fin (m + n + 2)} (h : k₁.val ≤ k₂.val)
    (hk₁ : ¬ k₁.val ≤ m) :
    relToJoinHom c k₁ k₂ h ≍
      c.right.hom ⟨k₁.val - (m + 1), by omega⟩ ⟨k₂.val - (m + 1), by omega⟩
        (Nat.sub_le_sub_right h (m + 1)) := by
  dsimp only [relToJoinHom]
  rw [dif_neg hk₁]
  exact (castDom_heq _ _).trans (castCod_heq _ _)

lemma relToJoinObj_pos {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    {k : Fin (m + n + 2)} (hk : k.val ≤ m) :
    c.left.obj ⟨m - k.val, by omega⟩ = relToJoinObj c k := by
  dsimp only [relToJoinObj]
  erw [dif_pos hk]

lemma relToJoinObj_neg {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n)
    {k : Fin (m + n + 2)} (hk : ¬ k.val ≤ m) :
    c.right.obj ⟨k.val - (m + 1), by omega⟩ = relToJoinObj c k := by
  dsimp only [relToJoinObj]
  erw [dif_neg hk]

lemma id_heq {C : SmallCat} {a₁ a₂ : C.Obj} (h : a₁ = a₂) : C.id a₁ ≍ C.id a₂ := by
  cases h; exact HEq.rfl

def relCellToJoin {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n) :
    Simplex C (m + n + 1) where
  obj := relToJoinObj c
  hom := relToJoinHom c
  hom_id k := by
    apply eq_of_heq
    by_cases hk : k.val ≤ m
    · have h1 := relToJoinHom_ll c (Nat.le_refl k.val) hk hk
      rw [c.left.hom_id] at h1
      exact h1.trans (id_heq (C := C) (relToJoinObj_pos c hk))
    · have h1 := relToJoinHom_rr c (Nat.le_refl k.val) hk
      rw [c.right.hom_id] at h1
      exact h1.trans (id_heq (C := C) (relToJoinObj_neg c hk))
  hom_comp k₁ k₂ k₃ h₁₂ h₂₃ := by
    apply eq_of_heq
    by_cases hk₁ : k₁.val ≤ m
    · by_cases hk₂ : k₂.val ≤ m
      · by_cases hk₃ : k₃.val ≤ m
        · have h13 := relToJoinHom_ll c (Nat.le_trans h₁₂ h₂₃) hk₁ hk₃
          have h23 := relToJoinHom_ll c h₂₃ hk₂ hk₃
          have h12 := relToJoinHom_ll c h₁₂ hk₁ hk₂
          have hc := c.left.hom_comp ⟨m - k₃.val, by omega⟩ ⟨m - k₂.val, by omega⟩ ⟨m - k₁.val, by omega⟩
            (Nat.sub_le_sub_left h₂₃ m) (Nat.sub_le_sub_left h₁₂ m)
          change c.left.hom ⟨m - k₃.val, _⟩ ⟨m - k₁.val, _⟩ _ =
            C.comp (c.left.hom ⟨m - k₃.val, _⟩ ⟨m - k₂.val, _⟩ _) (c.left.hom ⟨m - k₂.val, _⟩ ⟨m - k₁.val, _⟩ _) at hc
          exact (h13.trans (heq_of_eq hc)).trans (comp_heq (C := C) (relToJoinObj_pos c hk₁) (relToJoinObj_pos c hk₂)
            (relToJoinObj_pos c hk₃) h23.symm h12.symm)
        · have h13 := relToJoinHom_lr c (Nat.le_trans h₁₂ h₂₃) hk₁ hk₃
          have h23 := relToJoinHom_lr c h₂₃ hk₂ hk₃
          have h12 := relToJoinHom_ll c h₁₂ hk₁ hk₂
          have hc := c.left.hom_comp ⟨0, Nat.zero_lt_succ m⟩ ⟨m - k₂.val, by omega⟩ ⟨m - k₁.val, by omega⟩
            (Nat.zero_le _) (Nat.sub_le_sub_left h₁₂ m)
          change c.left.hom ⟨0, _⟩ ⟨m - k₁.val, _⟩ _ =
            C.comp (c.left.hom ⟨0, _⟩ ⟨m - k₂.val, _⟩ _) (c.left.hom ⟨m - k₂.val, _⟩ ⟨m - k₁.val, _⟩ _) at hc
          let r03 : C.Hom (c.right.obj ⟨0, Nat.zero_lt_succ n⟩) (c.right.obj ⟨k₃.val - (m + 1), by omega⟩) :=
            c.right.hom ⟨0, Nat.zero_lt_succ n⟩ ⟨k₃.val - (m + 1), by omega⟩ (Nat.zero_le _)
          let l02 : C.Hom (c.left.obj ⟨m - k₂.val, by omega⟩) (c.left.obj ⟨0, Nat.zero_lt_succ m⟩) :=
            c.left.hom ⟨0, Nat.zero_lt_succ m⟩ ⟨m - k₂.val, by omega⟩ (Nat.zero_le _)
          let l21 : C.Hom (c.left.obj ⟨m - k₁.val, by omega⟩) (c.left.obj ⟨m - k₂.val, by omega⟩) :=
            c.left.hom ⟨m - k₂.val, by omega⟩ ⟨m - k₁.val, by omega⟩ (Nat.sub_le_sub_left h₁₂ m)
          have heq_lhs := congrArg (fun x => C.comp r03 (C.comp c.bridge x)) hc
          have heq_rhs :=
            (congrArg (C.comp r03) (C.assoc c.bridge l02 l21).symm).trans
              (C.assoc r03 (C.comp c.bridge l02) l21).symm
          exact (h13.trans (heq_of_eq (heq_lhs.trans heq_rhs))).trans
            (comp_heq (C := C) (relToJoinObj_pos c hk₁) (relToJoinObj_pos c hk₂)
              (relToJoinObj_neg c hk₃) h23.symm h12.symm)
      · have hk₃ : ¬ k₃.val ≤ m := by omega
        have h13 := relToJoinHom_lr c (Nat.le_trans h₁₂ h₂₃) hk₁ hk₃
        have h23 := relToJoinHom_rr c h₂₃ hk₂
        have h12 := relToJoinHom_lr c h₁₂ hk₁ hk₂
        have hc := c.right.hom_comp ⟨0, Nat.zero_lt_succ n⟩ ⟨k₂.val - (m + 1), by omega⟩ ⟨k₃.val - (m + 1), by omega⟩
          (Nat.zero_le _) (Nat.sub_le_sub_right h₂₃ (m + 1))
        let l01 : C.Hom (c.left.obj ⟨m - k₁.val, by omega⟩) (c.left.obj ⟨0, Nat.zero_lt_succ m⟩) :=
          c.left.hom ⟨0, Nat.zero_lt_succ m⟩ ⟨m - k₁.val, by omega⟩ (Nat.zero_le _)
        have heq_lhs := congrArg (fun x => C.comp x (C.comp c.bridge l01)) hc
        have hassoc := C.assoc
          (c.right.hom ⟨k₂.val - (m + 1), by omega⟩ ⟨k₃.val - (m + 1), by omega⟩ (Nat.sub_le_sub_right h₂₃ (m + 1)))
          (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ ⟨k₂.val - (m + 1), by omega⟩ (Nat.zero_le _))
          (C.comp c.bridge l01)
        exact (h13.trans (heq_of_eq (heq_lhs.trans hassoc))).trans
          (comp_heq (C := C) (relToJoinObj_pos c hk₁) (relToJoinObj_neg c hk₂)
            (relToJoinObj_neg c hk₃) h23.symm h12.symm)
    · have hk₂ : ¬ k₂.val ≤ m := by omega
      have hk₃ : ¬ k₃.val ≤ m := by omega
      have h13 := relToJoinHom_rr c (Nat.le_trans h₁₂ h₂₃) hk₁
      have h23 := relToJoinHom_rr c h₂₃ hk₂
      have h12 := relToJoinHom_rr c h₁₂ hk₁
      exact (h13.trans (heq_of_eq (c.right.hom_comp ⟨k₁.val - (m + 1), by omega⟩ ⟨k₂.val - (m + 1), by omega⟩
        ⟨k₃.val - (m + 1), by omega⟩ (Nat.sub_le_sub_right h₁₂ (m + 1)) (Nat.sub_le_sub_right h₂₃ (m + 1))))).trans
        (comp_heq (C := C) (relToJoinObj_neg c hk₁) (relToJoinObj_neg c hk₂)
          (relToJoinObj_neg c hk₃) h23.symm h12.symm)

lemma joinNerve_right_inv {C : SmallCat} {m n : Nat}
    (c : RelCell (SmallFunctor.id C) (SmallFunctor.id C) m n) :
    joinToRelCell (relCellToJoin c) = c := by
  apply relCell_ext
  · apply simplex_ext
    · intro i
      dsimp only [joinToRelCell, relCellToJoin, relToJoinObj]
      have hi : m - i.val ≤ m := Nat.sub_le m i.val
      exact (dif_pos hi).trans (congrArg c.left.obj (Fin.ext (by dsimp only; omega)))
    · intro i₁ i₂ hi
      dsimp only [joinToRelCell, relCellToJoin]
      have h1 := relToJoinHom_ll c (k₁ := ⟨m - i₂.val, by omega⟩) (k₂ := ⟨m - i₁.val, by omega⟩)
        (by omega : m - i₂.val ≤ m - i₁.val) (Nat.sub_le m i₂.val) (Nat.sub_le m i₁.val)
      have ha : (⟨m - (m - i₁.val), by omega⟩ : Fin (m + 1)) = i₁ := Fin.ext (by dsimp only; omega)
      have hb : (⟨m - (m - i₂.val), by omega⟩ : Fin (m + 1)) = i₂ := Fin.ext (by dsimp only; omega)
      have h2 := simplex_hom_heq c.left ha hb (by omega) hi
      exact h1.trans h2
  · apply simplex_ext
    · intro j
      dsimp only [joinToRelCell, relCellToJoin, relToJoinObj]
      have hj : ¬ (m + 1 + j.val ≤ m) := by omega
      exact (dif_neg hj).trans (congrArg c.right.obj (Fin.ext (by dsimp only; omega)))
    · intro j₁ j₂ hj
      dsimp only [joinToRelCell, relCellToJoin]
      have h1 := relToJoinHom_rr c (k₁ := ⟨m + 1 + j₁.val, by omega⟩) (k₂ := ⟨m + 1 + j₂.val, by omega⟩)
        (by omega : m + 1 + j₁.val ≤ m + 1 + j₂.val) (by omega : ¬ (m + 1 + j₁.val ≤ m))
      have ha : (⟨m + 1 + j₁.val - (m + 1), by omega⟩ : Fin (n + 1)) = j₁ := Fin.ext (by dsimp only; omega)
      have hb : (⟨m + 1 + j₂.val - (m + 1), by omega⟩ : Fin (n + 1)) = j₂ := Fin.ext (by dsimp only; omega)
      have h2 := simplex_hom_heq c.right ha hb (by omega) hj
      exact h1.trans h2
  · dsimp only [joinToRelCell, relCellToJoin]
    have h1 := relToJoinHom_lr c (k₁ := ⟨m, by omega⟩) (k₂ := ⟨m + 1, by omega⟩)
      (by omega : m ≤ m + 1) (Nat.le_refl m) (by omega : ¬ (m + 1 ≤ m))
    have ha : (⟨m - m, by omega⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (by dsimp only; omega)
    have hb : (⟨m + 1 - (m + 1), by omega⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (by dsimp only; omega)
    have hL : c.left.hom ⟨0, Nat.zero_lt_succ m⟩ ⟨m - m, by omega⟩ (Nat.zero_le _) ≍
        C.id (c.left.obj ⟨0, Nat.zero_lt_succ m⟩) := by
      have hL1 := simplex_hom_heq c.left (a₁ := ⟨0, Nat.zero_lt_succ m⟩) (a₂ := ⟨0, Nat.zero_lt_succ m⟩)
        rfl ha (Nat.zero_le _) (Nat.le_refl 0)
      rw [c.left.hom_id] at hL1
      exact hL1
    have hR : c.right.hom ⟨0, Nat.zero_lt_succ n⟩ ⟨m + 1 - (m + 1), by omega⟩ (Nat.zero_le _) ≍
        C.id (c.right.obj ⟨0, Nat.zero_lt_succ n⟩) := by
      have hR1 := simplex_hom_heq c.right (a₁ := ⟨0, Nat.zero_lt_succ n⟩) (a₂ := ⟨0, Nat.zero_lt_succ n⟩)
        rfl hb (Nat.zero_le _) (Nat.le_refl 0)
      rw [c.right.hom_id] at hR1
      exact hR1
    have hc1 := (comp_heq (C := C) (congrArg c.left.obj ha) rfl rfl (HEq.rfl : c.bridge ≍ c.bridge) hL).trans
      (heq_of_eq (C.comp_id c.bridge))
    have hc2 := (comp_heq (C := C) (congrArg c.left.obj ha) rfl (congrArg c.right.obj hb) hR hc1).trans
      (heq_of_eq (C.id_comp c.bridge))
    exact h1.trans hc2

lemma joinNerve_left_inv {C : SmallCat} {m n : Nat}
    (s : Simplex C (m + n + 1)) :
    relCellToJoin (joinToRelCell s) = s := by
  apply simplex_ext
  · intro k
    dsimp only [relCellToJoin, relToJoinObj, joinToRelCell]
    by_cases hk : k.val ≤ m
    · exact (relToJoinObj_pos (joinToRelCell s) hk).symm.trans
        (congrArg s.obj (Fin.ext (by dsimp only; omega)))
    · exact (relToJoinObj_neg (joinToRelCell s) hk).symm.trans
        (congrArg s.obj (Fin.ext (by dsimp only; omega)))
  · intro k₁ k₂ h
    dsimp only [relCellToJoin]
    by_cases hk₁ : k₁.val ≤ m
    · by_cases hk₂ : k₂.val ≤ m
      · have h1 := relToJoinHom_ll (joinToRelCell s) h hk₁ hk₂
        dsimp only [joinToRelCell] at h1
        have ha : (⟨m - (m - k₁.val), by omega⟩ : Fin (m + n + 2)) = k₁ := Fin.ext (by dsimp only; omega)
        have hb : (⟨m - (m - k₂.val), by omega⟩ : Fin (m + n + 2)) = k₂ := Fin.ext (by dsimp only; omega)
        exact h1.trans (simplex_hom_heq s ha hb (by dsimp only; omega) h)
      · have h1 := relToJoinHom_lr (joinToRelCell s) h hk₁ hk₂
        dsimp only [joinToRelCell] at h1
        let idx1 : Fin (m + n + 2) := ⟨m - (m - k₁.val), by omega⟩
        let idx2 : Fin (m + n + 2) := ⟨m, by omega⟩
        let idx3 : Fin (m + n + 2) := ⟨m + 1, by omega⟩
        let idx4 : Fin (m + n + 2) := ⟨m + 1 + (k₂.val - (m + 1)), by omega⟩
        have h12 : idx1.val ≤ idx2.val := Nat.sub_le m _
        have h23 : idx2.val ≤ idx3.val := Nat.le_succ m
        have h34 : idx3.val ≤ idx4.val := Nat.le_add_right (m + 1) _
        have h13 : idx1.val ≤ idx3.val := Nat.le_trans h12 h23
        have h14 : idx1.val ≤ idx4.val := Nat.le_trans h13 h34
        have hc1 := s.hom_comp idx1 idx2 idx3 h12 h23
        have hc2 := s.hom_comp idx1 idx3 idx4 h13 h34
        have hcomp : C.comp (s.hom ⟨m + 1 + 0, by omega⟩ idx4 (Nat.le_add_right (m + 1) _))
            (C.comp (s.hom idx2 idx3 h23) (s.hom idx1 ⟨m - 0, by omega⟩ (Nat.sub_le m _))) =
            s.hom idx1 idx4 h14 := by
          change C.comp (s.hom idx3 idx4 h34) (C.comp (s.hom idx2 idx3 h23) (s.hom idx1 idx2 h12)) = _
          rw [← hc1, ← hc2]
        have ha : idx1 = k₁ := Fin.ext (by dsimp only [idx1]; omega)
        have hb : idx4 = k₂ := Fin.ext (by dsimp only [idx4]; omega)
        exact (h1.trans (heq_of_eq hcomp)).trans (simplex_hom_heq s ha hb h14 h)
    · have h1 := relToJoinHom_rr (joinToRelCell s) h hk₁
      dsimp only [joinToRelCell] at h1
      have ha : (⟨m + 1 + (k₁.val - (m + 1)), by omega⟩ : Fin (m + n + 2)) = k₁ := Fin.ext (by dsimp only; omega)
      have hb : (⟨m + 1 + (k₂.val - (m + 1)), by omega⟩ : Fin (m + n + 2)) = k₂ := Fin.ext (by dsimp only; omega)
      exact h1.trans (simplex_hom_heq s ha hb (by dsimp only; omega) h)

def joinNerve_iso_relNerveId (C : SmallCat) :
    BisimplicialIso (joinNerve C) (relNerve (SmallFunctor.id C) (SmallFunctor.id C)) where
  level m n :=
    { toFun := joinToRelCell
      invFun := relCellToJoin
      left_inv := joinNerve_left_inv
      right_inv := joinNerve_right_inv }
  natural α β s := by
    rename_i m' m n' n
    apply relCell_ext
    · apply simplex_ext
      · intro i
        dsimp only [joinNerve, nerve, joinToRelCell, FinMono.join, FinMono.op]
        have hi : m' - i.val ≤ m' := Nat.sub_le m' i.val
        rw [dif_pos hi]
        have harg : (⟨m' - (m' - i.val), by omega⟩ : Fin (m' + 1)) = i := Fin.ext (by dsimp only; omega)
        exact congrArg s.obj (Fin.ext (by dsimp only; rw [harg]))
      · intro i₁ i₂ hi
        dsimp only [joinNerve, nerve, joinToRelCell, FinMono.join, FinMono.op]
        have hi₁ : m' - i₁.val ≤ m' := Nat.sub_le m' i₁.val
        have hi₂ : m' - i₂.val ≤ m' := Nat.sub_le m' i₂.val
        have ha : (FinMono.join α β).fn ⟨m' - i₂.val, by omega⟩ = ⟨m - (α.fn i₂).val, by omega⟩ := by
          dsimp only [FinMono.join, FinMono.op]
          rw [dif_pos hi₂]
          have harg : (⟨m' - (m' - i₂.val), by omega⟩ : Fin (m' + 1)) = i₂ := Fin.ext (by dsimp only; omega)
          exact Fin.ext (by dsimp only; rw [harg])
        have hb : (FinMono.join α β).fn ⟨m' - i₁.val, by omega⟩ = ⟨m - (α.fn i₁).val, by omega⟩ := by
          dsimp only [FinMono.join, FinMono.op]
          rw [dif_pos hi₁]
          have harg : (⟨m' - (m' - i₁.val), by omega⟩ : Fin (m' + 1)) = i₁ := Fin.ext (by dsimp only; omega)
          exact Fin.ext (by dsimp only; rw [harg])
        exact simplex_hom_heq s ha hb _ _
    · apply simplex_ext
      · intro j
        dsimp only [joinNerve, nerve, joinToRelCell, FinMono.join]
        have hj : ¬ (m' + 1 + j.val ≤ m') := by omega
        rw [dif_neg hj]
        have harg : (⟨m' + 1 + j.val - (m' + 1), by omega⟩ : Fin (n' + 1)) = j := Fin.ext (by dsimp only; omega)
        exact congrArg s.obj (Fin.ext (by dsimp only; rw [harg]))
      · intro j₁ j₂ hj
        dsimp only [joinNerve, nerve, joinToRelCell, FinMono.join]
        have hj₁ : ¬ (m' + 1 + j₁.val ≤ m') := by omega
        have hj₂ : ¬ (m' + 1 + j₂.val ≤ m') := by omega
        have ha : (FinMono.join α β).fn ⟨m' + 1 + j₁.val, by omega⟩ = ⟨m + 1 + (β.fn j₁).val, by omega⟩ := by
          dsimp only [FinMono.join]
          rw [dif_neg hj₁]
          have harg : (⟨m' + 1 + j₁.val - (m' + 1), by omega⟩ : Fin (n' + 1)) = j₁ := Fin.ext (by dsimp only; omega)
          exact Fin.ext (by dsimp only; rw [harg])
        have hb : (FinMono.join α β).fn ⟨m' + 1 + j₂.val, by omega⟩ = ⟨m + 1 + (β.fn j₂).val, by omega⟩ := by
          dsimp only [FinMono.join]
          rw [dif_neg hj₂]
          have harg : (⟨m' + 1 + j₂.val - (m' + 1), by omega⟩ : Fin (n' + 1)) = j₂ := Fin.ext (by dsimp only; omega)
          exact Fin.ext (by dsimp only; rw [harg])
        exact simplex_hom_heq s ha hb _ _
    · dsimp only [joinNerve, relNerve, nerve, joinToRelCell]
      have hm' : m' ≤ m' := Nat.le_refl m'
      have hm'1 : ¬ (m' + 1 ≤ m') := by omega
      have ha : (FinMono.join α β).fn ⟨m', by omega⟩ = ⟨m - (α.fn ⟨0, Nat.zero_lt_succ m'⟩).val, by omega⟩ := by
        dsimp only [FinMono.join, FinMono.op]
        rw [dif_pos hm']
        have harg : (⟨m' - m', by omega⟩ : Fin (m' + 1)) = ⟨0, Nat.zero_lt_succ m'⟩ := Fin.ext (by dsimp only; omega)
        exact Fin.ext (by dsimp only; rw [harg])
      have hb : (FinMono.join α β).fn ⟨m' + 1, by omega⟩ = ⟨m + 1 + (β.fn ⟨0, Nat.zero_lt_succ n'⟩).val, by omega⟩ := by
        dsimp only [FinMono.join]
        rw [dif_neg hm'1]
        have harg : (⟨m' + 1 - (m' + 1), by omega⟩ : Fin (n' + 1)) = ⟨0, Nat.zero_lt_succ n'⟩ := Fin.ext (by dsimp only; omega)
        exact Fin.ext (by dsimp only; rw [harg])
      have ha0 : (α.fn ⟨0, Nat.zero_lt_succ m'⟩).val ≤ m :=
        Nat.le_of_lt_succ (α.fn ⟨0, Nat.zero_lt_succ m'⟩).isLt
      have hb0 : (β.fn ⟨0, Nat.zero_lt_succ n'⟩).val ≤ n :=
        Nat.le_of_lt_succ (β.fn ⟨0, Nat.zero_lt_succ n'⟩).isLt
      let lhsIdx : Fin (m + n + 2) := ⟨m - (α.fn ⟨0, Nat.zero_lt_succ m'⟩).val, by omega⟩
      let mid1Idx : Fin (m + n + 2) := ⟨m, by omega⟩
      let mid2Idx : Fin (m + n + 2) := ⟨m + 1, by omega⟩
      let rhsIdx : Fin (m + n + 2) := ⟨m + 1 + (β.fn ⟨0, Nat.zero_lt_succ n'⟩).val, by omega⟩
      have h12 : lhsIdx.val ≤ mid1Idx.val := Nat.sub_le m _
      have h23 : mid1Idx.val ≤ mid2Idx.val := Nat.le_succ m
      have h34 : mid2Idx.val ≤ rhsIdx.val := Nat.le_add_right (m + 1) _
      have h13 : lhsIdx.val ≤ mid2Idx.val := Nat.le_trans h12 h23
      have h14 : lhsIdx.val ≤ rhsIdx.val := Nat.le_trans h13 h34
      have hc1 := s.hom_comp lhsIdx mid1Idx mid2Idx h12 h23
      have hc2 := s.hom_comp lhsIdx mid2Idx rhsIdx h13 h34
      have hheq := simplex_hom_heq s ha hb
        ((FinMono.join α β).mono (Nat.le_succ m' : (⟨m', by omega⟩ : Fin (m' + n' + 2)).val ≤
          (⟨m' + 1, by omega⟩ : Fin (m' + n' + 2)).val)) h14
      rw [hc2, hc1] at hheq
      exact hheq

lemma twHom_eq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x y : TwObj F G} {a b : TwHom F G x y}
    (hu : a.u = b.u) (hv : a.v = b.v) : a = b := by
  cases a; cases b; dsimp only at hu hv; cases hu; cases hv; rfl

lemma twHom_heq {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {x₁ x₂ y₁ y₂ : TwObj F G}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    (a : TwHom F G x₁ y₁) (b : TwHom F G x₂ y₂)
    (hu : a.u ≍ b.u) (hv : a.v ≍ b.v) : a ≍ b := by
  cases hx; cases hy; cases a; cases b
  dsimp only at hu hv
  cases eq_of_heq hu; cases eq_of_heq hv
  exact HEq.rfl

def relToTw {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {k : Nat} (c : RelCell F G k k) : Simplex (TwCat F G) k where
  obj i :=
    { d := c.left.obj i
      e := c.right.obj i
      hom := C.comp (G.map (c.right.hom ⟨0, Nat.zero_lt_succ k⟩ i (Nat.zero_le _)))
        (C.comp c.bridge (F.map (c.left.hom ⟨0, Nat.zero_lt_succ k⟩ i (Nat.zero_le _)))) }
  hom i j hij :=
    { u := c.left.hom i j hij
      v := c.right.hom i j hij
      comm := by
        dsimp only
        rw [C.assoc, C.assoc c.bridge]
        have hF := F.map_comp (c.left.hom ⟨0, Nat.zero_lt_succ k⟩ i (Nat.zero_le _)) (c.left.hom i j hij)
        rw [← hF, ← C.assoc (G.map _), ← G.map_comp]
        have hl := c.left.hom_comp ⟨0, Nat.zero_lt_succ k⟩ i j (Nat.zero_le _) hij
        have hr := c.right.hom_comp ⟨0, Nat.zero_lt_succ k⟩ i j (Nat.zero_le _) hij
        change c.left.hom ⟨0, _⟩ j _ = D.comp (c.left.hom ⟨0, _⟩ i _) (c.left.hom i j hij) at hl
        change c.right.hom ⟨0, _⟩ j _ = E.comp (c.right.hom i j hij) (c.right.hom ⟨0, _⟩ i _) at hr
        rw [← hl, ← hr] }
  hom_id i := twHom_eq (c.left.hom_id i) (c.right.hom_id i)
  hom_comp i₁ i₂ i₃ h₁₂ h₂₃ :=
    twHom_eq (c.left.hom_comp i₁ i₂ i₃ h₁₂ h₂₃) (c.right.hom_comp i₁ i₂ i₃ h₁₂ h₂₃)

def twToRel {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {k : Nat} (s : Simplex (TwCat F G) k) : RelCell F G k k where
  left :=
    { obj i := (s.obj i).d
      hom i j hij := (s.hom i j hij).u
      hom_id i := congrArg TwHom.u (s.hom_id i)
      hom_comp i₁ i₂ i₃ h₁₂ h₂₃ := congrArg TwHom.u (s.hom_comp i₁ i₂ i₃ h₁₂ h₂₃) }
  right :=
    { obj i := (s.obj i).e
      hom i j hij := (s.hom i j hij).v
      hom_id i := congrArg TwHom.v (s.hom_id i)
      hom_comp i₁ i₂ i₃ h₁₂ h₂₃ := congrArg TwHom.v (s.hom_comp i₁ i₂ i₃ h₁₂ h₂₃) }
  bridge := (s.obj ⟨0, Nat.zero_lt_succ k⟩).hom

lemma diagRelNerve_left_inv {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {k : Nat} (c : RelCell F G k k) : twToRel (relToTw c) = c := by
  apply relCell_ext
  · apply simplex_ext
    · intro i; rfl
    · intro i₁ i₂ hi; exact HEq.rfl
  · apply simplex_ext
    · intro i; rfl
    · intro i₁ i₂ hi; exact HEq.rfl
  · dsimp only [twToRel, relToTw]
    rw [c.left.hom_id, c.right.hom_id]
    have hF := F.map_id (c.left.obj ⟨0, Nat.zero_lt_succ k⟩)
    have hG := G.map_id (c.right.obj ⟨0, Nat.zero_lt_succ k⟩)
    change C.comp (G.map (E.id _)) (C.comp c.bridge (F.map (D.id _))) ≍ c.bridge
    rw [hF, hG, C.comp_id, C.id_comp]

lemma diagRelNerve_right_inv {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {k : Nat} (s : Simplex (TwCat F G) k) : relToTw (twToRel s) = s := by
  apply simplex_ext
  · intro i
    dsimp only [relToTw, twToRel]
    apply twObj_eq
    · rfl
    · rfl
    · exact heq_of_eq (s.hom ⟨0, Nat.zero_lt_succ k⟩ i (Nat.zero_le _)).comm
  · intro i j hij
    dsimp only [relToTw, twToRel]
    apply twHom_heq
    · apply twObj_eq; rfl; rfl; exact heq_of_eq (s.hom ⟨0, Nat.zero_lt_succ k⟩ i (Nat.zero_le _)).comm
    · apply twObj_eq; rfl; rfl; exact heq_of_eq (s.hom ⟨0, Nat.zero_lt_succ k⟩ j (Nat.zero_le _)).comm
    · exact HEq.rfl
    · exact HEq.rfl

lemma diagRelNerve_natural_obj {C D E : SmallCat} {F : SmallFunctor D C} {G : SmallFunctor E C}
    {m n : Nat} (α : FinMono m n) (c : RelCell F G n n) (i : Fin (m + 1)) :
    (relToTw ((diagBisimp (relNerve F G)).map α c)).obj i =
      ((nerve (TwCat F G)).map α (relToTw c)).obj i := by
  dsimp only [nerve, diagBisimp, relNerve, relToTw]
  apply twObj_eq
  · rfl
  · rfl
  · have hF := F.map_comp (c.left.hom ⟨0, Nat.zero_lt_succ n⟩ (α.fn ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _))
      (c.left.hom (α.fn ⟨0, Nat.zero_lt_succ m⟩) (α.fn i) (α.mono (Nat.zero_le _)))
    have hG := G.map_comp (c.right.hom (α.fn ⟨0, Nat.zero_lt_succ m⟩) (α.fn i) (α.mono (Nat.zero_le _)))
      (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ (α.fn ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _))
    have hl := c.left.hom_comp ⟨0, Nat.zero_lt_succ n⟩ (α.fn ⟨0, Nat.zero_lt_succ m⟩) (α.fn i)
      (Nat.zero_le _) (α.mono (Nat.zero_le _))
    have hr := c.right.hom_comp ⟨0, Nat.zero_lt_succ n⟩ (α.fn ⟨0, Nat.zero_lt_succ m⟩) (α.fn i)
      (Nat.zero_le _) (α.mono (Nat.zero_le _))
    change c.left.hom ⟨0, _⟩ (α.fn i) _ =
      D.comp (c.left.hom ⟨0, _⟩ (α.fn ⟨0, _⟩) _) (c.left.hom (α.fn ⟨0, _⟩) (α.fn i) _) at hl
    change c.right.hom ⟨0, _⟩ (α.fn i) _ =
      E.comp (c.right.hom (α.fn ⟨0, _⟩) (α.fn i) _) (c.right.hom ⟨0, _⟩ (α.fn ⟨0, _⟩) _) at hr
    dsimp only
    rw [C.assoc (G.map (c.right.hom ⟨0, Nat.zero_lt_succ n⟩ (α.fn ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _))),
        C.assoc c.bridge, ← hF, ← hl,
        ← C.assoc (G.map (c.right.hom (α.fn ⟨0, Nat.zero_lt_succ m⟩) (α.fn i) (α.mono (Nat.zero_le _)))),
        ← hG, ← hr]

def diagRelNerve_iso_nerveTw {C D E : SmallCat}
    (F : SmallFunctor D C) (G : SmallFunctor E C) :
    SimplicialIso (diagBisimp (relNerve F G)) (nerve (TwCat F G)) where
  level k :=
    { toFun := relToTw
      invFun := twToRel
      left_inv := diagRelNerve_left_inv
      right_inv := diagRelNerve_right_inv }
  natural α c := by
    apply simplex_ext
    · intro i
      exact diagRelNerve_natural_obj α c i
    · intro i j hij
      dsimp only [nerve, diagBisimp, relNerve, relToTw]
      apply twHom_heq
      · exact diagRelNerve_natural_obj α c i
      · exact diagRelNerve_natural_obj α c j
      · exact HEq.rfl
      · exact HEq.rfl

def countZeros {N : Nat} (f : Fin (N + 1) → Fin 2) : (t : Nat) → t ≤ N + 1 → Nat
  | 0, _ => 0
  | t + 1, ht => countZeros f t (Nat.le_of_succ_le ht) + if (f ⟨t, ht⟩).val = 0 then 1 else 0

lemma countZeros_le {N : Nat} (f : Fin (N + 1) → Fin 2) :
    ∀ t (ht : t ≤ N + 1), countZeros f t ht ≤ t
  | 0, _ => Nat.le_refl 0
  | t + 1, ht => by
    dsimp only [countZeros]
    have ih := countZeros_le f t (Nat.le_of_succ_le ht)
    split <;> omega

lemma countZeros_mono {N : Nat} (f : Fin (N + 1) → Fin 2) :
    ∀ {t₁ t₂ : Nat} (h₁₂ : t₁ ≤ t₂) (ht₁ : t₁ ≤ N + 1) (ht₂ : t₂ ≤ N + 1),
      countZeros f t₁ ht₁ ≤ countZeros f t₂ ht₂
  | t₁, 0, h₁₂, ht₁, ht₂ => by
    have hz : t₁ = 0 := by omega
    subst hz; exact Nat.le_refl 0
  | t₁, t₂ + 1, h₁₂, ht₁, ht₂ => by
    by_cases heq : t₁ = t₂ + 1
    · subst heq; exact Nat.le_refl _
    · have hlt : t₁ ≤ t₂ := by omega
      have ih := countZeros_mono f hlt ht₁ (Nat.le_of_succ_le ht₂)
      dsimp only [countZeros]
      omega

lemma countZeros_all_zero {N : Nat} (f : Fin (N + 1) → Fin 2) :
    ∀ t (ht : t ≤ N + 1),
      (∀ u (hu : u < t), (f ⟨u, by omega⟩).val = 0) →
      countZeros f t ht = t
  | 0, _, _ => rfl
  | t + 1, ht, hall => by
    dsimp only [countZeros]
    have ih := countZeros_all_zero f t (Nat.le_of_succ_le ht) (fun u hu => hall u (by omega))
    have ht0 := hall t (by omega)
    rw [ih, ht0]
    rfl

lemma countZeros_ge_one {N : Nat} (f : Fin (N + 1) → Fin 2)
    (hmono : ∀ {i j : Fin (N + 1)}, i.val ≤ j.val → (f i).val ≤ (f j).val)
    (j : Nat) (hj : j < N + 1) (hfj : (f ⟨j, hj⟩).val ≠ 0) :
    ∀ t (ht : t ≤ N + 1), j ≤ t → countZeros f t ht ≤ j
  | 0, ht, hjt => by dsimp only [countZeros]; exact Nat.zero_le j
  | t + 1, ht, hjt => by
    by_cases heq : t + 1 = j
    · subst heq; exact countZeros_le f (t + 1) ht
    · have hjt' : j ≤ t := by omega
      have ih := countZeros_ge_one f hmono j hj hfj t (Nat.le_of_succ_le ht) hjt'
      dsimp only [countZeros]
      have hge := hmono (i := ⟨j, hj⟩) (j := ⟨t, ht⟩) hjt'
      have hne : (f ⟨t, ht⟩).val ≠ 0 := by omega
      rw [if_neg hne]
      exact ih

def finToWalkObj (N : Nat) (k : Fin (N + 2)) (i : Fin (N + 1)) : Fin 2 :=
  if i.val < k.val then ⟨0, by omega⟩ else ⟨1, by omega⟩

lemma countZeros_finToWalk {N : Nat} (k : Fin (N + 2)) :
    ∀ t (ht : t ≤ N + 1),
      countZeros (finToWalkObj N k) t ht =
      if t ≤ k.val then t else k.val
  | 0, _ => by simp only [countZeros, Nat.zero_le, ite_true]
  | t + 1, ht => by
    dsimp only [countZeros]
    have ih := countZeros_finToWalk k t (Nat.le_of_succ_le ht)
    rw [ih]
    by_cases htk : t < k.val
    · have h1 : t ≤ k.val := by omega
      have h2 : t + 1 ≤ k.val := by omega
      simp only [finToWalkObj, if_pos h1, if_pos h2, if_pos htk]
      rfl
    · have h2 : ¬ (t + 1 ≤ k.val) := by omega
      simp only [finToWalkObj, if_neg h2, if_neg htk]
      by_cases hte : t ≤ k.val
      · simp only [if_pos hte]; change t + 0 = k.val; omega
      · simp only [if_neg hte]; rfl

def finToWalk (N : Nat) (k : Fin (N + 2)) : Simplex WalkingArrowCat N where
  obj := finToWalkObj N k
  hom i j hij := by
    refine ⟨?_⟩
    change (finToWalkObj N k i).val ≤ (finToWalkObj N k j).val
    dsimp only [finToWalkObj]
    by_cases hi : i.val < k.val <;> by_cases hj : j.val < k.val
    · rw [if_pos hi, if_pos hj]; exact Nat.le_refl 0
    · rw [if_pos hi, if_neg hj]; exact Nat.zero_le 1
    · exfalso; omega
    · rw [if_neg hi, if_neg hj]; exact Nat.le_refl 1
  hom_id _ := rfl
  hom_comp _ _ _ _ _ := rfl

def walkToFin (N : Nat) (s : Simplex WalkingArrowCat N) : Fin (N + 2) :=
  ⟨countZeros (s.obj : Fin (N + 1) → Fin 2) (N + 1) (Nat.le_refl _),
    Nat.lt_succ_of_le (countZeros_le (s.obj : Fin (N + 1) → Fin 2) (N + 1) (Nat.le_refl _))⟩

lemma plift_heq {P Q : Prop} (h : P = Q) (a : PLift P) (b : PLift Q) : a ≍ b := by
  cases h; cases a; cases b; exact HEq.rfl

def walkSimplex_equiv_fin (N : Nat) :
    TypeEquiv (Simplex WalkingArrowCat N) (Fin (N + 2)) where
  toFun := walkToFin N
  invFun := finToWalk N
  left_inv s := by
    have hobj : ∀ i : Fin (N + 1), (finToWalk N (walkToFin N s)).obj i = s.obj i := by
      intro i
      change finToWalkObj N (walkToFin N s) i = (s.obj i : Fin 2)
      dsimp only [finToWalkObj, walkToFin]
      let f : Fin (N + 1) → Fin 2 := s.obj
      have hmono : ∀ {a b : Fin (N + 1)}, a.val ≤ b.val → (f a).val ≤ (f b).val :=
        fun hab => (s.hom _ _ hab).down
      by_cases hi0 : (f i).val = 0
      · have hall : ∀ u (hu : u < i.val + 1), (f ⟨u, by omega⟩).val = 0 := by
          intro u hu
          have hle := hmono (a := ⟨u, by omega⟩) (b := i) (show u ≤ i.val by omega)
          omega
        have hcz := countZeros_all_zero f (i.val + 1) (by omega) hall
        have hm := countZeros_mono f (by omega : i.val + 1 ≤ N + 1) (by omega) (Nat.le_refl _)
        have hlt : i.val < countZeros f (N + 1) (Nat.le_refl _) := by omega
        change (if i.val < countZeros f (N + 1) (Nat.le_refl _) then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩) = f i
        rw [if_pos hlt]
        exact Fin.ext hi0.symm
      · have hcz := countZeros_ge_one f hmono i.val i.isLt hi0 (N + 1) (Nat.le_refl _) (by omega)
        have hnot : ¬ (i.val < countZeros f (N + 1) (Nat.le_refl _)) := by omega
        change (if i.val < countZeros f (N + 1) (Nat.le_refl _) then (⟨0, by omega⟩ : Fin 2) else ⟨1, by omega⟩) = f i
        rw [if_neg hnot]
        have hi1 : (f i).val = 1 := by
          have hlt := (f i).isLt
          omega
        exact Fin.ext hi1.symm
    apply simplex_ext hobj
    intro i j hij
    exact plift_heq (by
      have hi := hobj i
      have hj := hobj j
      change (((finToWalk N (walkToFin N s)).obj i).val ≤ ((finToWalk N (walkToFin N s)).obj j).val) =
        ((s.obj i).val ≤ (s.obj j).val)
      rw [hi, hj]) _ _
  right_inv k := by
    dsimp only [walkToFin, finToWalk]
    apply Fin.ext
    dsimp only
    change countZeros (finToWalkObj N k) (N + 1) (Nat.le_refl _) = k.val
    rw [countZeros_finToWalk k (N + 1) (Nat.le_refl _)]
    have hkle : k.val ≤ N + 1 := Nat.le_of_lt_succ k.isLt
    by_cases h : N + 1 ≤ k.val
    · rw [if_pos h]; omega
    · rw [if_neg h]

end OMA.P_mo_295318

theorem OMA.solution : type_of% @OMA.S_mo_295318.main := by
  refine ⟨OMA.P_mo_295318.part1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C
    exact ⟨OMA.P_mo_295318.bisimpIso_trans
      (OMA.P_mo_295318.doubleNerve_TTw_iso_relNerve (SmallFunctor.id C) (SmallFunctor.id C))
      (OMA.P_mo_295318.bisimpIso_symm (OMA.P_mo_295318.joinNerve_iso_relNerveId C))⟩
  · intro C D E F G
    exact ⟨OMA.P_mo_295318.doubleNerve_TTw_iso_relNerve F G⟩
  · intro C D E F G
    exact ⟨OMA.P_mo_295318.simpIso_trans
      (OMA.P_mo_295318.diagBisimp_iso (OMA.P_mo_295318.doubleNerve_TTw_iso_relNerve F G))
      (OMA.P_mo_295318.diagRelNerve_iso_nerveTw F G)⟩
  · intro C
    exact ⟨OMA.P_mo_295318.simpIso_trans
      (OMA.P_mo_295318.diagBisimp_iso (OMA.P_mo_295318.joinNerve_iso_relNerveId C))
      (OMA.P_mo_295318.diagRelNerve_iso_nerveTw (SmallFunctor.id C) (SmallFunctor.id C))⟩
  · intro m n
    have e1 := ((OMA.P_mo_295318.bisimpIso_trans
      (OMA.P_mo_295318.doubleNerve_TTw_iso_relNerve
        (SmallFunctor.id WalkingArrowCat) (SmallFunctor.id WalkingArrowCat))
      (OMA.P_mo_295318.bisimpIso_symm
        (OMA.P_mo_295318.joinNerve_iso_relNerveId WalkingArrowCat))).level m n)
    exact ⟨OMA.P_mo_295318.typeEquiv_trans e1 (OMA.P_mo_295318.walkSimplex_equiv_fin (m + n + 1))⟩
  · intro k
    have e1 := (OMA.P_mo_295318.simpIso_symm
      (OMA.P_mo_295318.simpIso_trans
        (OMA.P_mo_295318.diagBisimp_iso (OMA.P_mo_295318.joinNerve_iso_relNerveId WalkingArrowCat))
        (OMA.P_mo_295318.diagRelNerve_iso_nerveTw
          (SmallFunctor.id WalkingArrowCat) (SmallFunctor.id WalkingArrowCat)))).level k
    have e2 := OMA.P_mo_295318.walkSimplex_equiv_fin (k + k + 1)
    have e3 := OMA.P_mo_295318.fin_cast_equiv (by omega : k + k + 1 + 2 = 2 * k + 3)
    exact ⟨OMA.P_mo_295318.typeEquiv_trans (OMA.P_mo_295318.typeEquiv_trans e1 e2) e3⟩
