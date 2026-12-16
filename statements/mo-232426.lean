import Mathlib.Logic.Basic

/-!
# MathOverflow 232426: Base Change for Quotient Stacks

Let $X$ be an $S$-scheme with an action of a finite group $G$ over $S$, and denote by
$\mathcal{X} = [X/G]$ the quotient stack. Given a schematic (representable) morphism of
stacks $F : \mathcal{Y} \to \mathcal{X}$, the 2-fiber product
$Y = X \times_{\mathcal{X}} \mathcal{Y}$ is representable by a scheme (more generally,
a sheaf on the base site) equipped with a $G$-action making $\mathrm{pr}_1 : Y \to X$
$G$-equivariant.

MathOverflow 232426 asks under which conditions (if any) on $F : \mathcal{Y} \to [X/G]$
the second projection $\mathrm{pr}_2 : Y \to \mathcal{Y}$ induces an equivalence of
stacks $[Y/G] \simeq \mathcal{Y}$.

The answer is **no extra conditions are required**: for any site $(\mathcal{C}, J)$,
any sheaf of groups $G$ (in particular, the constant group scheme of a finite group),
any $G$-sheaf $X$, any stack $\mathcal{Y}$, and any morphism of stacks
$F : \mathcal{Y} \to [X/G]$ whose 2-fiber product $X \times_{[X/G]} \mathcal{Y}$ is
represented by a sheaf $Y$:
1. $Y$ inherits a canonical left $G$-action making $\mathrm{pr}_1 : Y \to X$
   $G$-equivariant and $\mathrm{pr}_2 : Y \to \mathcal{Y}$ $G$-invariant via canonical
   2-isomorphisms $\psi_{g, y_0} : \mathrm{pr}_2(g \cdot y_0) \xrightarrow{\sim} \mathrm{pr}_2(y_0)$
   satisfying the group cocycle law.
2. The presentation map $(g, y_0) \mapsto (g \cdot y_0, y_0, \psi_{g, y_0})$ induces a
   fiberwise bijection $G(T) \times Y(T) \xrightarrow{\sim} (Y \times_{\mathcal{Y}} Y)(T)$
   for every test object $T \in \mathcal{C}$.
3. There is a canonical equivalence of stacks $\Psi : \mathcal{Y} \xrightarrow{\sim} [Y/G]$
   (fiberwise fully faithful and essentially surjective over every $T \in \mathcal{C}$)
   commuting with $[\mathrm{pr}_1/G] : [Y/G] \to [X/G]$ and identifying
   $\Psi(\mathrm{pr}_2(y_0))$ with the canonical quotient image $q_Y(y_0)$ for every
   $y_0 \in Y(T)$.
4. Over the terminal site with the finite group $G = \mathbb{Z}/2\mathbb{Z}$ (`Bool`)
   acting non-trivially on $X = \mathrm{Bool}$, there exists a non-trivial stack
   $\mathcal{Y}$ with a representable morphism $F : \mathcal{Y} \to [X/G]$ whose
   induced $G$-action on $Y$ is non-trivial, confirming full non-vacuity.
-/

namespace OMA.S_mo_232426

/-! ## 1. Sites and Sheaves -/

/-- A site consisting of a category and a Grothendieck pretopology of covering families
equipped with identity covers, pairwise overlaps, triple overlaps, and pullbacks. -/
structure Site where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ T, Hom T T
  comp : ∀ {A B C}, Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B} (f : Hom A B), comp f (id A) = f
  comp_assoc : ∀ {A B C D} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)
  Cover : Obj → Type
  idCover : ∀ T, Cover T
  Idx : ∀ {T}, Cover T → Type
  dom : ∀ {T} (U : Cover T), Idx U → Obj
  mor : ∀ {T} (U : Cover T) (i : Idx U), Hom (dom U i) T
  overlap : ∀ {T} (U : Cover T), Idx U → Idx U → Obj
  p1 : ∀ {T} (U : Cover T) (i j : Idx U), Hom (overlap U i j) (dom U i)
  p2 : ∀ {T} (U : Cover T) (i j : Idx U), Hom (overlap U i j) (dom U j)
  overlap_comm : ∀ {T} (U : Cover T) (i j : Idx U),
    comp (mor U i) (p1 U i j) = comp (mor U j) (p2 U i j)
  overlapUniv : ∀ {T} (U : Cover T) (i j : Idx U) {A}
    (f₁ : Hom A (dom U i)) (f₂ : Hom A (dom U j)),
    comp (mor U i) f₁ = comp (mor U j) f₂ → Hom A (overlap U i j)
  overlapUniv_p1 : ∀ {T} (U : Cover T) (i j : Idx U) {A}
    (f₁ : Hom A (dom U i)) (f₂ : Hom A (dom U j))
    (h : comp (mor U i) f₁ = comp (mor U j) f₂),
    comp (p1 U i j) (overlapUniv U i j f₁ f₂ h) = f₁
  overlapUniv_p2 : ∀ {T} (U : Cover T) (i j : Idx U) {A}
    (f₁ : Hom A (dom U i)) (f₂ : Hom A (dom U j))
    (h : comp (mor U i) f₁ = comp (mor U j) f₂),
    comp (p2 U i j) (overlapUniv U i j f₁ f₂ h) = f₂
  triple : ∀ {T} (U : Cover T), Idx U → Idx U → Idx U → Obj
  p12 : ∀ {T} (U : Cover T) (i j k : Idx U), Hom (triple U i j k) (overlap U i j)
  p23 : ∀ {T} (U : Cover T) (i j k : Idx U), Hom (triple U i j k) (overlap U j k)
  p13 : ∀ {T} (U : Cover T) (i j k : Idx U), Hom (triple U i j k) (overlap U i k)
  triple_1 : ∀ {T} (U : Cover T) (i j k : Idx U),
    comp (p1 U i j) (p12 U i j k) = comp (p1 U i k) (p13 U i j k)
  triple_2 : ∀ {T} (U : Cover T) (i j k : Idx U),
    comp (p2 U i j) (p12 U i j k) = comp (p1 U j k) (p23 U i j k)
  triple_3 : ∀ {T} (U : Cover T) (i j k : Idx U),
    comp (p2 U j k) (p23 U i j k) = comp (p2 U i k) (p13 U i j k)
  pbCover : ∀ {T' T}, Hom T' T → Cover T → Cover T'
  pbIdx : ∀ {T' T} (f : Hom T' T) (U : Cover T), Idx (pbCover f U) → Idx U
  pbMor : ∀ {T' T} (f : Hom T' T) (U : Cover T) (a : Idx (pbCover f U)),
    Hom (dom (pbCover f U) a) (dom U (pbIdx f U a))
  pbComm : ∀ {T' T} (f : Hom T' T) (U : Cover T) (a : Idx (pbCover f U)),
    comp f (mor (pbCover f U) a) = comp (mor U (pbIdx f U a)) (pbMor f U a)

/-- A sheaf of sets on a site `C`. -/
structure Sheaf (C : Site) where
  val : C.Obj → Type
  res : ∀ {A B}, C.Hom A B → val B → val A
  res_id : ∀ {T} (x : val T), res (C.id T) x = x
  res_comp : ∀ {A B D} (g : C.Hom B D) (f : C.Hom A B) (x : val D),
    res (C.comp g f) x = res f (res g x)
  sep : ∀ {T} (U : C.Cover T) (x y : val T),
    (∀ i, res (C.mor U i) x = res (C.mor U i) y) → x = y
  glue : ∀ {T} (U : C.Cover T) (s : ∀ i, val (C.dom U i)),
    (∀ i j, res (C.p1 U i j) (s i) = res (C.p2 U i j) (s j)) →
    { x : val T // ∀ i, res (C.mor U i) x = s i }

/-- A morphism of sheaves on `C`. -/
structure SheafHom {C : Site} (X Y : Sheaf C) where
  app : ∀ {T}, X.val T → Y.val T
  natural : ∀ {A B} (f : C.Hom A B) (x : X.val B), app (X.res f x) = Y.res f (app x)

/-- A sheaf on the slice site `C / T`, assigning sections to every morphism `U → T`. -/
structure SliceSheaf (C : Site) (T : C.Obj) where
  val : ∀ {U}, C.Hom U T → Type
  res : ∀ {U' U} {v : C.Hom U T} (h : C.Hom U' U), val v → val (C.comp v h)
  res_id : ∀ {U} (v : C.Hom U T) (x : val v),
    Eq.ndrec (res (C.id U) x) (C.comp_id v) = x
  res_comp : ∀ {U'' U' U} {v : C.Hom U T} (h₁ : C.Hom U' U) (h₂ : C.Hom U'' U') (x : val v),
    Eq.ndrec (res (C.comp h₁ h₂) x) (C.comp_assoc v h₁ h₂).symm = res h₂ (res h₁ x)
  sep : ∀ {U} (v : C.Hom U T) (W : C.Cover U) (x y : val v),
    (∀ i, res (C.mor W i) x = res (C.mor W i) y) → x = y
  glue : ∀ {U} (v : C.Hom U T) (W : C.Cover U) (s : ∀ i, val (C.comp v (C.mor W i))),
    (∀ i j,
      Eq.ndrec (res (C.p1 W i j) (s i))
        ((C.comp_assoc v (C.mor W i) (C.p1 W i j)).trans
          ((congrArg (C.comp v) (C.overlap_comm W i j)).trans
            (C.comp_assoc v (C.mor W j) (C.p2 W i j)).symm)) =
      res (C.p2 W i j) (s j)) →
    { x : val v // ∀ i, res (C.mor W i) x = s i }

/-! ## 2. Group Sheaves, Actions, Torsors, and Quotient Stacks -/

/-- A sheaf of groups on `C` (e.g., the constant group scheme of a finite group). -/
structure GroupSheaf (C : Site) where
  sheaf : Sheaf C
  one : ∀ {T}, sheaf.val T
  mul : ∀ {T}, sheaf.val T → sheaf.val T → sheaf.val T
  inv : ∀ {T}, sheaf.val T → sheaf.val T
  mul_assoc : ∀ {T} (a b c : sheaf.val T), mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ {T} (a : sheaf.val T), mul one a = a
  mul_one : ∀ {T} (a : sheaf.val T), mul a one = a
  inv_mul : ∀ {T} (a : sheaf.val T), mul (inv a) a = one
  mul_inv : ∀ {T} (a : sheaf.val T), mul a (inv a) = one
  res_one : ∀ {A B} (f : C.Hom A B), sheaf.res f one = one
  res_mul : ∀ {A B} (f : C.Hom A B) (a b : sheaf.val B),
    sheaf.res f (mul a b) = mul (sheaf.res f a) (sheaf.res f b)

/-- A left action of a group sheaf `G` on a sheaf `X`. -/
structure GAction {C : Site} (G : GroupSheaf C) (X : Sheaf C) where
  smul : ∀ {T}, G.sheaf.val T → X.val T → X.val T
  one_smul : ∀ {T} (x : X.val T), smul G.one x = x
  mul_smul : ∀ {T} (g₁ g₂ : G.sheaf.val T) (x : X.val T),
    smul (G.mul g₁ g₂) x = smul g₁ (smul g₂ x)
  res_smul : ∀ {A B} (f : C.Hom A B) (g : G.sheaf.val B) (x : X.val B),
    X.res f (smul g x) = smul (G.sheaf.res f g) (X.res f x)

/-- A sheaf `X` equipped with a left `G`-action. -/
structure GSheaf {C : Site} (G : GroupSheaf C) where
  sheaf : Sheaf C
  act : GAction G sheaf

/-- A `G`-torsor over `T : C.Obj`: a slice sheaf `P` over `T` with a simply transitive
`G`-action that is locally nonempty on a cover of `T`. -/
structure GTorsor {C : Site} (G : GroupSheaf C) (T : C.Obj) where
  slice : SliceSheaf C T
  smul : ∀ {U} {v : C.Hom U T}, G.sheaf.val U → slice.val v → slice.val v
  one_smul : ∀ {U} {v : C.Hom U T} (p : slice.val v), smul G.one p = p
  mul_smul : ∀ {U} {v : C.Hom U T} (g₁ g₂ : G.sheaf.val U) (p : slice.val v),
    smul (G.mul g₁ g₂) p = smul g₁ (smul g₂ p)
  res_smul : ∀ {U' U} {v : C.Hom U T} (h : C.Hom U' U) (g : G.sheaf.val U) (p : slice.val v),
    slice.res h (smul g p) = smul (G.sheaf.res h g) (slice.res h p)
  trans : ∀ {U} {v : C.Hom U T} (p₁ p₂ : slice.val v),
    { g : G.sheaf.val U // smul g p₁ = p₂ }
  free : ∀ {U} {v : C.Hom U T} (g₁ g₂ : G.sheaf.val U) (p : slice.val v),
    smul g₁ p = smul g₂ p → g₁ = g₂
  loc_nonempty : ∃ (W : C.Cover T), ∀ i, Nonempty (slice.val (C.mor W i))

/-- A `G`-equivariant morphism from a `G`-torsor `P` over `T` to a `G`-sheaf `X`. -/
structure EquivMap {C : Site} {G : GroupSheaf C} {T : C.Obj}
    (P : GTorsor G T) (X : GSheaf G) where
  toFun : ∀ {U} (v : C.Hom U T), P.slice.val v → X.sheaf.val U
  natural : ∀ {U' U} (v : C.Hom U T) (h : C.Hom U' U) (p : P.slice.val v),
    toFun (C.comp v h) (P.slice.res h p) = X.sheaf.res h (toFun v p)
  equivariant : ∀ {U} (v : C.Hom U T) (g : G.sheaf.val U) (p : P.slice.val v),
    toFun v (P.smul g p) = X.act.smul g (toFun v p)

/-- An object of the quotient stack `[X/G]` over `T`: a `G`-torsor `P` over `T`
together with a `G`-equivariant morphism `P → X|_T`. -/
structure QuotientObj {C : Site} {G : GroupSheaf C} (X : GSheaf G) (T : C.Obj) where
  torsor : GTorsor G T
  map : EquivMap torsor X

/-- A morphism (necessarily an isomorphism) in `[X/G](T)`. -/
structure QuotientIso {C : Site} {G : GroupSheaf C} {X : GSheaf G} {T : C.Obj}
    (a b : QuotientObj X T) where
  toFun : ∀ {U} (v : C.Hom U T), a.torsor.slice.val v → b.torsor.slice.val v
  natural : ∀ {U' U} (v : C.Hom U T) (h : C.Hom U' U) (p : a.torsor.slice.val v),
    toFun (C.comp v h) (a.torsor.slice.res h p) = b.torsor.slice.res h (toFun v p)
  equivariant : ∀ {U} (v : C.Hom U T) (g : G.sheaf.val U) (p : a.torsor.slice.val v),
    toFun v (a.torsor.smul g p) = b.torsor.smul g (toFun v p)
  compat_map : ∀ {U} (v : C.Hom U T) (p : a.torsor.slice.val v),
    b.map.toFun v (toFun v p) = a.map.toFun v p

/-- Identity morphism in `[X/G](T)`. -/
def QuotientIso.id {C : Site} {G : GroupSheaf C} {X : GSheaf G} {T : C.Obj}
    (a : QuotientObj X T) : QuotientIso a a where
  toFun _ p := p
  natural _ _ _ := rfl
  equivariant _ _ _ := rfl
  compat_map _ _ := rfl

/-- Composition of morphisms in `[X/G](T)`. -/
def QuotientIso.comp {C : Site} {G : GroupSheaf C} {X : GSheaf G} {T : C.Obj}
    {a b c : QuotientObj X T} (ψ : QuotientIso b c) (φ : QuotientIso a b) :
    QuotientIso a c where
  toFun v p := ψ.toFun v (φ.toFun v p)
  natural v h p := by
    rw [φ.natural, ψ.natural]
  equivariant v g p := by
    rw [φ.equivariant, ψ.equivariant]
  compat_map v p := by
    rw [ψ.compat_map, φ.compat_map]

/-- Pullback of a slice sheaf along a morphism `f : T' → T`. -/
def pullSliceSheaf {C : Site} {T' T : C.Obj} (f : C.Hom T' T) (P : SliceSheaf C T) :
    SliceSheaf C T' where
  val v := P.val (C.comp f v)
  res {U' U v} h p := Eq.ndrec (P.res h p) (C.comp_assoc f v h)
  res_id {U} v p := by
    have ndrec_comp : ∀ {a b : C.Hom U T'} (x : P.val (C.comp f a)) (e : a = b),
        Eq.ndrec (motive := fun w => P.val (C.comp f w)) x e =
          Eq.ndrec (motive := fun w => P.val w) x (congrArg (C.comp f) e) := by
      intro _ _ _ e; cases e; rfl
    have ndrec_ndrec : ∀ {a b c : C.Hom U T} (x : P.val a) (e₁ : a = b) (e₂ : b = c),
        Eq.ndrec (Eq.ndrec x e₁) e₂ = Eq.ndrec x (e₁.trans e₂) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    calc Eq.ndrec (motive := fun w => P.val (C.comp f w))
            (Eq.ndrec (P.res (C.id U) p) (C.comp_assoc f v (C.id U))) (C.comp_id v)
        = Eq.ndrec (Eq.ndrec (P.res (C.id U) p) (C.comp_assoc f v (C.id U)))
            (congrArg (C.comp f) (C.comp_id v)) := ndrec_comp _ _
      _ = Eq.ndrec (P.res (C.id U) p) (C.comp_id (C.comp f v)) := ndrec_ndrec _ _ _
      _ = p := P.res_id (C.comp f v) p
  res_comp {U'' U' U v} h₁ h₂ p := by
    have ndrec_comp : ∀ {a b : C.Hom U'' T'} (x : P.val (C.comp f a)) (e : a = b),
        Eq.ndrec (motive := fun w => P.val (C.comp f w)) x e =
          Eq.ndrec (motive := fun w => P.val w) x (congrArg (C.comp f) e) := by
      intro _ _ _ e; cases e; rfl
    have ndrec_ndrec : ∀ {a b c : C.Hom U'' T} (x : P.val a) (e₁ : a = b) (e₂ : b = c),
        Eq.ndrec (Eq.ndrec x e₁) e₂ = Eq.ndrec x (e₁.trans e₂) := by
      intro _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    have res_ndrec : ∀ {A B : C.Obj} {v₁ v₂ : C.Hom B T} (e : v₁ = v₂) (k : C.Hom A B)
        (x : P.val v₁),
        P.res k (Eq.ndrec x e) = Eq.ndrec (P.res k x) (congrArg (fun w => C.comp w k) e) := by
      intro _ _ _ _ e _ _; cases e; rfl
    calc Eq.ndrec (motive := fun w => P.val (C.comp f w))
            (Eq.ndrec (P.res (C.comp h₁ h₂) p) (C.comp_assoc f v (C.comp h₁ h₂)))
            (C.comp_assoc v h₁ h₂).symm
        = Eq.ndrec (Eq.ndrec (P.res (C.comp h₁ h₂) p) (C.comp_assoc f v (C.comp h₁ h₂)))
            (congrArg (C.comp f) (C.comp_assoc v h₁ h₂).symm) := ndrec_comp _ _
      _ = Eq.ndrec (Eq.ndrec (P.res (C.comp h₁ h₂) p) (C.comp_assoc (C.comp f v) h₁ h₂).symm)
            ((congrArg (fun w => C.comp w h₂) (C.comp_assoc f v h₁)).trans
              (C.comp_assoc f (C.comp v h₁) h₂)) := by
            rw [ndrec_ndrec, ndrec_ndrec]
      _ = Eq.ndrec (P.res h₂ (P.res h₁ p))
            ((congrArg (fun w => C.comp w h₂) (C.comp_assoc f v h₁)).trans
              (C.comp_assoc f (C.comp v h₁) h₂)) := by
            rw [P.res_comp h₁ h₂ p]
      _ = Eq.ndrec (Eq.ndrec (P.res h₂ (P.res h₁ p))
            (congrArg (fun w => C.comp w h₂) (C.comp_assoc f v h₁)))
            (C.comp_assoc f (C.comp v h₁) h₂) := (ndrec_ndrec _ _ _).symm
      _ = Eq.ndrec (P.res h₂ (Eq.ndrec (P.res h₁ p) (C.comp_assoc f v h₁)))
            (C.comp_assoc f (C.comp v h₁) h₂) := by
            rw [res_ndrec]
  sep {U} v W x y hxy := by
    have ndrec_inj : ∀ {α : Type} {Q : α → Type} {a b : α} (u w : Q a) (e : a = b),
        Eq.ndrec u e = Eq.ndrec w e → u = w := by
      intro _ _ _ _ _ _ e h; cases e; exact h
    apply P.sep (C.comp f v) W x y
    intro i
    exact ndrec_inj _ _ (C.comp_assoc f v (C.mor W i)) (hxy i)
  glue {U} v W s hs := by
    have ndrec_comp : ∀ {A : C.Obj} {a b : C.Hom A T'} (x : P.val (C.comp f a)) (e : a = b),
        Eq.ndrec (motive := fun w => P.val (C.comp f w)) x e =
          Eq.ndrec (motive := fun w => P.val w) x (congrArg (C.comp f) e) := by
      intro _ _ _ _ e; cases e; rfl
    have ndrec_ndrec : ∀ {A : C.Obj} {a b c : C.Hom A T} (x : P.val a) (e₁ : a = b) (e₂ : b = c),
        Eq.ndrec (Eq.ndrec x e₁) e₂ = Eq.ndrec x (e₁.trans e₂) := by
      intro _ _ _ _ _ e₁ e₂; cases e₁; cases e₂; rfl
    have ndrec_inj : ∀ {α : Type} {Q : α → Type} {a b : α} (u w : Q a) (e : a = b),
        Eq.ndrec u e = Eq.ndrec w e → u = w := by
      intro _ _ _ _ _ _ e h; cases e; exact h
    have res_ndrec : ∀ {A B : C.Obj} {v₁ v₂ : C.Hom B T} (e : v₁ = v₂) (k : C.Hom A B)
        (x : P.val v₁),
        P.res k (Eq.ndrec x e) = Eq.ndrec (P.res k x) (congrArg (fun w => C.comp w k) e) := by
      intro _ _ _ _ e _ _; cases e; rfl
    let s' : ∀ i, P.val (C.comp (C.comp f v) (C.mor W i)) :=
      fun i => Eq.ndrec (s i) (C.comp_assoc f v (C.mor W i)).symm
    have hs' : ∀ i j,
        Eq.ndrec (P.res (C.p1 W i j) (s' i))
          ((C.comp_assoc (C.comp f v) (C.mor W i) (C.p1 W i j)).trans
            ((congrArg (C.comp (C.comp f v)) (C.overlap_comm W i j)).trans
              (C.comp_assoc (C.comp f v) (C.mor W j) (C.p2 W i j)).symm)) =
        P.res (C.p2 W i j) (s' j) := by
      intro i j
      have hij : Eq.ndrec (Eq.ndrec (P.res (C.p1 W i j) (s i))
            (C.comp_assoc f (C.comp v (C.mor W i)) (C.p1 W i j)))
          (congrArg (C.comp f)
            ((C.comp_assoc v (C.mor W i) (C.p1 W i j)).trans
              ((congrArg (C.comp v) (C.overlap_comm W i j)).trans
                (C.comp_assoc v (C.mor W j) (C.p2 W i j)).symm))) =
        Eq.ndrec (P.res (C.p2 W i j) (s j))
          (C.comp_assoc f (C.comp v (C.mor W j)) (C.p2 W i j)) :=
        (ndrec_comp _ _).symm.trans (hs i j)
      rw [ndrec_ndrec] at hij
      dsimp only [s']
      rw [res_ndrec, res_ndrec]
      apply ndrec_inj _ _
        ((congrArg (fun w => C.comp w (C.p2 W i j)) (C.comp_assoc f v (C.mor W j))).trans
          (C.comp_assoc f (C.comp v (C.mor W j)) (C.p2 W i j)))
      exact (ndrec_ndrec _ _ _).trans ((ndrec_ndrec _ _ _).trans (hij.trans (ndrec_ndrec _ _ _).symm))
    let g := P.glue (C.comp f v) W s' hs'
    refine ⟨g.1, ?_⟩
    intro i
    have hi := g.2 i
    dsimp only
    rw [hi]
    exact ndrec_ndrec (s i) (C.comp_assoc f v (C.mor W i)).symm (C.comp_assoc f v (C.mor W i))

/-- Pullback of a `G`-torsor along `f : T' → T`. -/
def pullGTorsor {C : Site} {G : GroupSheaf C} {T' T : C.Obj}
    (f : C.Hom T' T) (P : GTorsor G T) : GTorsor G T' where
  slice := pullSliceSheaf f P.slice
  smul g p := P.smul g p
  one_smul p := P.one_smul p
  mul_smul g₁ g₂ p := P.mul_smul g₁ g₂ p
  res_smul {U' U v} h g p := by
    have smul_ndrec : ∀ {A : C.Obj} {v₁ v₂ : C.Hom A T} (e : v₁ = v₂) (g' : G.sheaf.val A)
        (x : P.slice.val v₁), P.smul g' (Eq.ndrec x e) = Eq.ndrec (P.smul g' x) e := by
      intro _ _ _ e _ _; cases e; rfl
    change Eq.ndrec (P.slice.res h (P.smul g p)) (C.comp_assoc f v h) =
      P.smul (G.sheaf.res h g) (Eq.ndrec (P.slice.res h p) (C.comp_assoc f v h))
    rw [smul_ndrec]
    exact congrArg (fun z => Eq.ndrec z (C.comp_assoc f v h)) (P.res_smul h g p)
  trans p₁ p₂ := P.trans p₁ p₂
  free g₁ g₂ p h := P.free g₁ g₂ p h
  loc_nonempty := by
    obtain ⟨W, hW⟩ := P.loc_nonempty
    refine ⟨C.pbCover f W, ?_⟩
    intro a
    obtain ⟨p⟩ := hW (C.pbIdx f W a)
    exact ⟨Eq.ndrec (P.slice.res (C.pbMor f W a) p) (C.pbComm f W a).symm⟩

/-- Pullback of an object of `[X/G]` along `f : T' → T`. -/
def pullQuotientObj {C : Site} {G : GroupSheaf C} {X : GSheaf G} {T' T : C.Obj}
    (f : C.Hom T' T) (a : QuotientObj X T) : QuotientObj X T' where
  torsor := pullGTorsor f a.torsor
  map := {
    toFun := fun v p => a.map.toFun (C.comp f v) p
    natural := fun v h p => by
      have map_ndrec : ∀ {A : C.Obj} {v₁ v₂ : C.Hom A T} (e : v₁ = v₂)
          (x : a.torsor.slice.val v₁), a.map.toFun v₂ (Eq.ndrec x e) = a.map.toFun v₁ x := by
        intro _ _ _ e _; cases e; rfl
      change a.map.toFun (C.comp f (C.comp v h))
        (Eq.ndrec (a.torsor.slice.res h p) (C.comp_assoc f v h)) =
        X.sheaf.res h (a.map.toFun (C.comp f v) p)
      rw [map_ndrec]
      exact a.map.natural (C.comp f v) h p
    equivariant := fun v g p => a.map.equivariant (C.comp f v) g p
  }

/-- Pullback of a morphism in `[X/G]` along `f : T' → T`. -/
def pullQuotientIso {C : Site} {G : GroupSheaf C} {X : GSheaf G} {T' T : C.Obj}
    (f : C.Hom T' T) {a b : QuotientObj X T} (φ : QuotientIso a b) :
    QuotientIso (pullQuotientObj f a) (pullQuotientObj f b) where
  toFun v p := φ.toFun (C.comp f v) p
  natural v h p := by
    have iso_ndrec : ∀ {A : C.Obj} {v₁ v₂ : C.Hom A T} (e : v₁ = v₂)
        (x : a.torsor.slice.val v₁),
        φ.toFun v₂ (Eq.ndrec x e) = Eq.ndrec (φ.toFun v₁ x) e := by
      intro _ _ _ e _; cases e; rfl
    change φ.toFun (C.comp f (C.comp v h))
      (Eq.ndrec (a.torsor.slice.res h p) (C.comp_assoc f v h)) =
      Eq.ndrec (b.torsor.slice.res h (φ.toFun (C.comp f v) p)) (C.comp_assoc f v h)
    rw [iso_ndrec]
    exact congrArg (fun z => Eq.ndrec z (C.comp_assoc f v h)) (φ.natural (C.comp f v) h p)
  equivariant v g p := φ.equivariant (C.comp f v) g p
  compat_map v p := φ.compat_map (C.comp f v) p

/-- The trivial `G`-torsor over `T`, whose sections over `v : U → T` are `G(U)`. -/
def trivialTorsor {C : Site} (G : GroupSheaf C) (T : C.Obj) : GTorsor G T where
  slice := {
    val := fun {U} _ => G.sheaf.val U
    res := fun h g => G.sheaf.res h g
    res_id := fun v g => by
      have nc : ∀ {α β : Type} {a b : α} (x : β) (e : a = b),
          Eq.ndrec (motive := fun _ => β) x e = x := by
        intro _ _ _ _ _ e; cases e; rfl
      rw [nc]
      exact G.sheaf.res_id g
    res_comp := fun h₁ h₂ g => by
      have nc : ∀ {α β : Type} {a b : α} (x : β) (e : a = b),
          Eq.ndrec (motive := fun _ => β) x e = x := by
        intro _ _ _ _ _ e; cases e; rfl
      rw [nc]
      exact G.sheaf.res_comp h₁ h₂ g
    sep := fun _ W x y hxy => G.sheaf.sep W x y hxy
    glue := fun v W s hs => by
      have nc : ∀ {α β : Type} {a b : α} (x : β) (e : a = b),
          Eq.ndrec (motive := fun _ => β) x e = x := by
        intro _ _ _ _ _ e; cases e; rfl
      have hs' : ∀ i j, G.sheaf.res (C.p1 W i j) (s i) = G.sheaf.res (C.p2 W i j) (s j) := by
        intro i j
        have hij := hs i j
        rw [nc] at hij
        exact hij
      exact G.sheaf.glue W s hs'
  }
  smul := fun g₁ g₂ => G.mul g₁ g₂
  one_smul := fun p => G.one_mul p
  mul_smul := fun g₁ g₂ p => G.mul_assoc g₁ g₂ p
  res_smul := fun h g p => G.res_mul h g p
  trans := fun p₁ p₂ => ⟨G.mul p₂ (G.inv p₁), by
    rw [G.mul_assoc, G.inv_mul, G.mul_one]⟩
  free := fun g₁ g₂ p h => by
    have h1 := congrArg (fun z => G.mul z (G.inv p)) h
    rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
    exact h1
  loc_nonempty := ⟨C.idCover T, fun _ => ⟨G.one⟩⟩

/-- The canonical quotient morphism `q_X : X → [X/G]`, sending `x ∈ X(T)` to the trivial
`G`-torsor over `T` equipped with the `G`-equivariant map `g ↦ g • x`. -/
def quotientMap {C : Site} {G : GroupSheaf C} (X : GSheaf G) {T : C.Obj}
    (x : X.sheaf.val T) : QuotientObj X T where
  torsor := trivialTorsor G T
  map := {
    toFun := fun v g => X.act.smul g (X.sheaf.res v x)
    natural := fun v h (g : G.sheaf.val _) => by
      change X.act.smul (G.sheaf.res h g) (X.sheaf.res (C.comp v h) x) =
        X.sheaf.res h (X.act.smul g (X.sheaf.res v x))
      rw [X.act.res_smul, X.sheaf.res_comp]
    equivariant := fun v g₁ (g₂ : G.sheaf.val _) => by
      change X.act.smul (G.mul g₁ g₂) (X.sheaf.res v x) =
        X.act.smul g₁ (X.act.smul g₂ (X.sheaf.res v x))
      exact X.act.mul_smul g₁ g₂ (X.sheaf.res v x)
  }

/-! ## 3. Stacks (Categories Fibered in Groupoids with Descent) -/

/-- A stack in groupoids over a site `C`: a pseudofunctor into groupoids satisfying
descent for morphisms (sheaf property of `Isom`) and effectivity of descent data for
objects over covers. -/
structure Stack (C : Site) where
  Obj : C.Obj → Type
  Iso : ∀ {T}, Obj T → Obj T → Type
  isoId : ∀ {T} (x : Obj T), Iso x x
  isoComp : ∀ {T} {x y z : Obj T}, Iso y z → Iso x y → Iso x z
  isoInv : ∀ {T} {x y : Obj T}, Iso x y → Iso y x
  isoId_comp : ∀ {T} {x y : Obj T} (φ : Iso x y), isoComp (isoId y) φ = φ
  isoComp_id : ∀ {T} {x y : Obj T} (φ : Iso x y), isoComp φ (isoId x) = φ
  isoComp_assoc : ∀ {T} {w x y z : Obj T} (χ : Iso y z) (ψ : Iso x y) (φ : Iso w x),
    isoComp (isoComp χ ψ) φ = isoComp χ (isoComp ψ φ)
  isoInv_comp : ∀ {T} {x y : Obj T} (φ : Iso x y), isoComp (isoInv φ) φ = isoId x
  isoComp_inv : ∀ {T} {x y : Obj T} (φ : Iso x y), isoComp φ (isoInv φ) = isoId y
  pull : ∀ {T' T}, C.Hom T' T → Obj T → Obj T'
  pullMap : ∀ {T' T} (f : C.Hom T' T) {x y : Obj T}, Iso x y → Iso (pull f x) (pull f y)
  pullMap_id : ∀ {T' T} (f : C.Hom T' T) (x : Obj T), pullMap f (isoId x) = isoId (pull f x)
  pullMap_comp : ∀ {T' T} (f : C.Hom T' T) {x y z : Obj T} (ψ : Iso y z) (φ : Iso x y),
    pullMap f (isoComp ψ φ) = isoComp (pullMap f ψ) (pullMap f φ)
  pullComp : ∀ {A B D} (g : C.Hom B D) (f : C.Hom A B) (x : Obj D),
    Iso (pull (C.comp g f) x) (pull f (pull g x))
  iso_sep : ∀ {T} (U : C.Cover T) {x y : Obj T} (φ₁ φ₂ : Iso x y),
    (∀ i, pullMap (C.mor U i) φ₁ = pullMap (C.mor U i) φ₂) → φ₁ = φ₂
  iso_glue : ∀ {T} (U : C.Cover T) {x y : Obj T}
    (φ : ∀ i, Iso (pull (C.mor U i) x) (pull (C.mor U i) y)),
    (∀ i j,
      let ovx := isoComp (pullComp (C.mor U j) (C.p2 U i j) x)
        (isoComp (C.overlap_comm U i j ▸ isoId (pull (C.comp (C.mor U i) (C.p1 U i j)) x))
          (isoInv (pullComp (C.mor U i) (C.p1 U i j) x)))
      let ovy := isoComp (pullComp (C.mor U j) (C.p2 U i j) y)
        (isoComp (C.overlap_comm U i j ▸ isoId (pull (C.comp (C.mor U i) (C.p1 U i j)) y))
          (isoInv (pullComp (C.mor U i) (C.p1 U i j) y)))
      isoComp ovy (pullMap (C.p1 U i j) (φ i)) = isoComp (pullMap (C.p2 U i j) (φ j)) ovx) →
    ∃ (ψ : Iso x y), ∀ i, pullMap (C.mor U i) ψ = φ i
  obj_descent : ∀ {T} (U : C.Cover T)
    (y : ∀ i, Obj (C.dom U i))
    (φ : ∀ i j, Iso (pull (C.p1 U i j) (y i)) (pull (C.p2 U i j) (y j))),
    (∀ i j k,
      let t1 := isoComp (pullComp (C.p1 U i k) (C.p13 U i j k) (y i))
        (isoComp (C.triple_1 U i j k ▸ isoId (pull (C.comp (C.p1 U i j) (C.p12 U i j k)) (y i)))
          (isoInv (pullComp (C.p1 U i j) (C.p12 U i j k) (y i))))
      let t2 := isoComp (pullComp (C.p1 U j k) (C.p23 U i j k) (y j))
        (isoComp (C.triple_2 U i j k ▸ isoId (pull (C.comp (C.p2 U i j) (C.p12 U i j k)) (y j)))
          (isoInv (pullComp (C.p2 U i j) (C.p12 U i j k) (y j))))
      let t3 := isoComp (pullComp (C.p2 U i k) (C.p13 U i j k) (y k))
        (isoComp (C.triple_3 U i j k ▸ isoId (pull (C.comp (C.p2 U j k) (C.p23 U i j k)) (y k)))
          (isoInv (pullComp (C.p2 U j k) (C.p23 U i j k) (y k))))
      isoComp t3 (isoComp (pullMap (C.p23 U i j k) (φ j k))
        (isoComp t2 (pullMap (C.p12 U i j k) (φ i j)))) =
      isoComp (pullMap (C.p13 U i j k) (φ i k)) t1) →
    ∃ (x : Obj T) (α : ∀ i, Iso (pull (C.mor U i) x) (y i)),
      ∀ i j,
        let ovx := isoComp (pullComp (C.mor U j) (C.p2 U i j) x)
          (isoComp (C.overlap_comm U i j ▸ isoId (pull (C.comp (C.mor U i) (C.p1 U i j)) x))
            (isoInv (pullComp (C.mor U i) (C.p1 U i j) x)))
        isoComp (φ i j) (pullMap (C.p1 U i j) (α i)) =
          isoComp (pullMap (C.p2 U i j) (α j)) ovx

/-- A 1-morphism of stacks `F : Y_stack → [X/G]` over `C`. -/
structure StackMorphism {C : Site} {G : GroupSheaf C}
    (Y_stack : Stack C) (X : GSheaf G) where
  obj : ∀ {T}, Y_stack.Obj T → QuotientObj X T
  map : ∀ {T} {x y : Y_stack.Obj T}, Y_stack.Iso x y → QuotientIso (obj x) (obj y)
  map_id : ∀ {T} (x : Y_stack.Obj T), map (Y_stack.isoId x) = QuotientIso.id (obj x)
  map_comp : ∀ {T} {x y z : Y_stack.Obj T} (ψ : Y_stack.Iso y z) (φ : Y_stack.Iso x y),
    map (Y_stack.isoComp ψ φ) = QuotientIso.comp (map ψ) (map φ)
  pullCompat : ∀ {T' T} (f : C.Hom T' T) (x : Y_stack.Obj T),
    QuotientIso (pullQuotientObj f (obj x)) (obj (Y_stack.pull f x))
  pullCompat_nat : ∀ {T' T} (f : C.Hom T' T) {x y : Y_stack.Obj T} (φ : Y_stack.Iso x y),
    QuotientIso.comp (map (Y_stack.pullMap f φ)) (pullCompat f x) =
      QuotientIso.comp (pullCompat f y) (pullQuotientIso f (map φ))
  pullCompat_comp : ∀ {A B D} (g : C.Hom B D) (f : C.Hom A B) (x : Y_stack.Obj D)
    {U} (v : C.Hom U A) (p : (obj x).torsor.slice.val (C.comp (C.comp g f) v)),
    (map (Y_stack.pullComp g f x)).toFun v ((pullCompat (C.comp g f) x).toFun v p) =
      (pullCompat f (Y_stack.pull g x)).toFun v
        ((pullCompat g x).toFun (C.comp f v) (Eq.ndrec p (C.comp_assoc g f v)))

/-! ## 4. The 2-Fiber Product `X ×_{[X/G]} Y_stack` and Its Representability -/

/-- A `T`-valued point of the 2-fiber product `X ×_{[X/G]} Y_stack`. -/
structure FiberProdObj {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    (F : StackMorphism Y_stack X) (T : C.Obj) where
  x : X.sheaf.val T
  y : Y_stack.Obj T
  iso : QuotientIso (quotientMap X x) (F.obj y)

/-- A lift of a point `pt` of `X ×_{[X/G]} Y_stack` to a representing sheaf `Y`. -/
structure FiberLift {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    (F : StackMorphism Y_stack X)
    (Y : Sheaf C)
    (pr1 : SheafHom Y X.sheaf)
    (pr2 : ∀ {T}, Y.val T → Y_stack.Obj T)
    (eta : ∀ {T} (y₀ : Y.val T), QuotientIso (quotientMap X (pr1.app y₀)) (F.obj (pr2 y₀)))
    {T : C.Obj} (pt : FiberProdObj F T) where
  y0 : Y.val T
  phi : Y_stack.Iso (pr2 y0) pt.y
  pr1_eq : pr1.app y0 = pt.x
  compat : ∀ {U} (v : C.Hom U T) (g : G.sheaf.val U),
    (F.map phi).toFun v ((eta y0).toFun v g) = pt.iso.toFun v g

/-- A sheaf `Y` representing the 2-fiber product `X ×_{[X/G]} Y_stack` (as holds when
`F : Y_stack → [X/G]` is schematic / representable). -/
structure RepFiberProd {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    (F : StackMorphism Y_stack X) where
  Y : Sheaf C
  pr1 : SheafHom Y X.sheaf
  pr2 : ∀ {T}, Y.val T → Y_stack.Obj T
  pr2_res : ∀ {T' T} (f : C.Hom T' T) (y₀ : Y.val T),
    Y_stack.Iso (Y_stack.pull f (pr2 y₀)) (pr2 (Y.res f y₀))
  eta : ∀ {T} (y₀ : Y.val T), QuotientIso (quotientMap X (pr1.app y₀)) (F.obj (pr2 y₀))
  eta_res : ∀ {T' T} (f : C.Hom T' T) (y₀ : Y.val T) {U} (v : C.Hom U T') (g : G.sheaf.val U),
    (F.map (pr2_res f y₀)).toFun v
      ((F.pullCompat f (pr2 y₀)).toFun v ((eta y₀).toFun (C.comp f v) g)) =
    (eta (Y.res f y₀)).toFun v g
  lift : ∀ {T} (pt : FiberProdObj F T), FiberLift F Y pr1 pr2 eta pt
  lift_unique_obj : ∀ {T} {y₁ y₂ : Y.val T} (phi : Y_stack.Iso (pr2 y₁) (pr2 y₂)),
    pr1.app y₁ = pr1.app y₂ →
    (∀ {U} (v : C.Hom U T) (g : G.sheaf.val U),
      (F.map phi).toFun v ((eta y₁).toFun v g) = (eta y₂).toFun v g) →
    y₁ = y₂
  lift_unique_iso : ∀ {T} {y₀ : Y.val T} (phi : Y_stack.Iso (pr2 y₀) (pr2 y₀)),
    (∀ {U} (v : C.Hom U T) (g : G.sheaf.val U),
      (F.map phi).toFun v ((eta y₀).toFun v g) = (eta y₀).toFun v g) →
    phi = Y_stack.isoId (pr2 y₀)

/-- A `T`-valued point of the self 2-fiber product `Y ×_{Y_stack} Y`. -/
structure SelfFiberProd {C : Site} {G : GroupSheaf C} {Y_stack : Stack C} {X : GSheaf G}
    {F : StackMorphism Y_stack X} (R : RepFiberProd F) (T : C.Obj) where
  y1 : R.Y.val T
  y2 : R.Y.val T
  iso : Y_stack.Iso (R.pr2 y1) (R.pr2 y2)

/-! ## 5. Concrete Finite-Group Witness (`G = Z/2Z`) -/

/-- The terminal one-object site `Spec k` (with trivial singleton covers). -/
def ptSite : Site where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  Cover _ := Unit
  idCover _ := ()
  Idx _ := Unit
  dom _ _ := ()
  mor _ _ := ()
  overlap _ _ _ := ()
  p1 _ _ _ := ()
  p2 _ _ _ := ()
  overlap_comm _ _ _ := rfl
  overlapUniv := fun {_} _ _ _ {_} _ _ _ => ()
  overlapUniv_p1 := fun {_} _ _ _ {_} _ _ _ => rfl
  overlapUniv_p2 := fun {_} _ _ _ {_} _ _ _ => rfl
  triple _ _ _ _ := ()
  p12 _ _ _ _ := ()
  p23 _ _ _ _ := ()
  p13 _ _ _ _ := ()
  triple_1 _ _ _ _ := rfl
  triple_2 _ _ _ _ := rfl
  triple_3 _ _ _ _ := rfl
  pbCover _ _ := ()
  pbIdx _ _ _ := ()
  pbMor _ _ _ := ()
  pbComm _ _ _ := rfl

/-- The constant finite group sheaf `Z/2Z` (`Bool` under `xor`) on `ptSite`. -/
def z2GroupSheaf : GroupSheaf ptSite where
  sheaf := {
    val := fun _ => Bool
    res := fun _ b => b
    res_id := fun _ => rfl
    res_comp := fun _ _ _ => rfl
    sep := fun _ _ _ h => h ()
    glue := fun _ s _ => ⟨s (), fun _ => rfl⟩
  }
  one := false
  mul := xor
  inv := fun b => b
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl
  res_one := fun _ => rfl
  res_mul := fun _ _ _ => rfl

/-- The `Z/2Z`-sheaf `X = Bool` with the free left translation action of `Z/2Z`. -/
def z2BaseSheaf : GSheaf z2GroupSheaf where
  sheaf := z2GroupSheaf.sheaf
  act := {
    smul := xor
    one_smul := fun x => by cases x <;> rfl
    mul_smul := fun g₁ g₂ x => by cases g₁ <;> cases g₂ <;> cases x <;> rfl
    res_smul := fun _ _ _ => rfl
  }

/-! ## 6. Main Theorem -/

/-- **Base Change for Quotient Stacks (MathOverflow 232426)**:
No extra hypotheses on a representable morphism of stacks `F : Y_stack → [X/G]` are
required:
1. The representing sheaf `Y` of `X ×_{[X/G]} Y_stack` acquires a canonical left
   `G`-action making `pr1 : Y → X` `G`-equivariant and `pr2 : Y → Y_stack` canonically
   `G`-invariant (with cocycle 2-isomorphisms `psi`).
2. The presentation map `(g, y₀) ↦ (g • y₀, y₀, psi g y₀)` is a bijection
   `G(T) × Y(T) ≃ (Y ×_{Y_stack} Y)(T)` for every `T`.
3. There is a canonical equivalence of stacks `Ψ : Y_stack → [Y/G]` (fiberwise faithful,
   full, and essentially surjective over every `T`), commuting with `[pr1/G]` on the nose
   and identifying `Ψ(pr2 y₀)` with `quotientMap y₀` for every `y₀ ∈ Y(T)`.
4. Over `ptSite` with the finite group `G = Z/2Z` acting on `X = Bool`, there exists a
   non-trivial stack `Y_stack`, morphism `F : Y_stack → [X/G]`, and representing fiber
   product `R` whose induced `G`-action on `R.Y` is non-trivial. -/
theorem main :
    (∀ (C : Site) (G : GroupSheaf C) (X : GSheaf G)
       (Y_stack : Stack C) (F : StackMorphism Y_stack X) (R : RepFiberProd F),
      ∃ (act : GAction G R.Y)
        (psi : ∀ {T} (g : G.sheaf.val T) (y₀ : R.Y.val T),
          Y_stack.Iso (R.pr2 (act.smul g y₀)) (R.pr2 y₀))
        (Ψ : StackMorphism Y_stack ⟨R.Y, act⟩),
        -- (1) G-equivariance of pr1 and cocycle law for G-invariance of pr2
        (∀ {T} (g : G.sheaf.val T) (y₀ : R.Y.val T),
          R.pr1.app (act.smul g y₀) = X.act.smul g (R.pr1.app y₀)) ∧
        (∀ {T} (y₀ : R.Y.val T),
          psi G.one y₀ = (act.one_smul y₀).symm ▸ Y_stack.isoId (R.pr2 y₀)) ∧
        (∀ {T} (g₁ g₂ : G.sheaf.val T) (y₀ : R.Y.val T),
          psi (G.mul g₁ g₂) y₀ =
            (act.mul_smul g₁ g₂ y₀).symm ▸
              Y_stack.isoComp (psi g₂ y₀) (psi g₁ (act.smul g₂ y₀))) ∧
        -- (2) Presentation bijection G × Y ≃ Y ×_{Y_stack} Y
        (∀ (T : C.Obj),
          (∀ (g₁ g₂ : G.sheaf.val T) (y₁ y₂ : R.Y.val T),
            SelfFiberProd.mk (act.smul g₁ y₁) y₁ (psi g₁ y₁) =
              SelfFiberProd.mk (act.smul g₂ y₂) y₂ (psi g₂ y₂) →
            g₁ = g₂ ∧ y₁ = y₂) ∧
          (∀ (s : SelfFiberProd R T),
            ∃ (g : G.sheaf.val T),
              SelfFiberProd.mk (act.smul g s.y2) s.y2 (psi g s.y2) = s)) ∧
        -- (3) Compatibility of Ψ : Y_stack → [Y/G] with pr1 and pr2
        (∀ {T} (y : Y_stack.Obj T),
          ∃ (h : (Ψ.obj y).torsor = (F.obj y).torsor),
            ∀ {U} (v : C.Hom U T) (p : (Ψ.obj y).torsor.slice.val v),
              R.pr1.app ((Ψ.obj y).map.toFun v p) = (F.obj y).map.toFun v (h ▸ p)) ∧
        (∀ {T} (y₀ : R.Y.val T),
          Nonempty (QuotientIso (quotientMap ⟨R.Y, act⟩ y₀) (Ψ.obj (R.pr2 y₀)))) ∧
        -- (4) Ψ is a fiberwise equivalence of groupoids (faithful, full, essentially surjective)
        (∀ {T} {y₁ y₂ : Y_stack.Obj T} (φ₁ φ₂ : Y_stack.Iso y₁ y₂),
          Ψ.map φ₁ = Ψ.map φ₂ → φ₁ = φ₂) ∧
        (∀ {T} {y₁ y₂ : Y_stack.Obj T} (χ : QuotientIso (Ψ.obj y₁) (Ψ.obj y₂)),
          ∃ (φ : Y_stack.Iso y₁ y₂), Ψ.map φ = χ) ∧
        (∀ {T} (q : QuotientObj ⟨R.Y, act⟩ T),
          ∃ (y : Y_stack.Obj T), Nonempty (QuotientIso (Ψ.obj y) q))) ∧
    -- (5) Concrete non-trivial finite-group witness (G = Z/2Z)
    (∃ (Y_stack : Stack ptSite) (F : StackMorphism Y_stack z2BaseSheaf)
       (R : RepFiberProd F) (y₀ : R.Y.val ()),
      R.pr1.app y₀ = false ∧
      ∃ (y₁ : R.Y.val ()), R.pr1.app y₁ = true ∧ Nonempty (Y_stack.Iso (R.pr2 y₁) (R.pr2 y₀))) := by
  sorry

end OMA.S_mo_232426
