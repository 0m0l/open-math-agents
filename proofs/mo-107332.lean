import OMAStatements.S_mo_107332

namespace OMA.P_mo_107332

open OMA.S_mo_107332

/-! ### Part 1: Elementary Groupoid and `eqHom` Lemmas -/

private theorem gpd_inv_comp_cancel {B : SmallGpd} {a b c : B.Ob}
    (f : B.Hom b c) (g : B.Hom a b) :
    B.comp (B.inv f) (B.comp f g) = g := by
  rw [← B.comp_assoc, B.inv_comp, B.id_comp]

private theorem gpd_comp_inv_cancel {B : SmallGpd} {a b c : B.Ob}
    (f : B.Hom b c) (g : B.Hom a c) :
    B.comp f (B.comp (B.inv f) g) = g := by
  rw [← B.comp_assoc, B.comp_inv, B.id_comp]

private theorem gpd_comp_cancel_inv_right {B : SmallGpd} {a b c : B.Ob}
    (f : B.Hom b c) (g : B.Hom a b) :
    B.comp (B.comp f g) (B.inv g) = f := by
  rw [B.comp_assoc, B.comp_inv, B.comp_id]

private theorem gpd_inv_unique {B : SmallGpd} {a b : B.Ob}
    (f : B.Hom a b) (g : B.Hom b a) (h : B.comp g f = B.id a) : g = B.inv f := by
  have h1 : B.comp (B.comp g f) (B.inv f) = B.comp (B.id a) (B.inv f) := congrArg (fun u => B.comp u (B.inv f)) h
  rw [B.comp_assoc, B.comp_inv, B.comp_id, B.id_comp] at h1
  exact h1

private theorem gpd_inv_comp_eq {B : SmallGpd} {a b c : B.Ob}
    (g : B.Hom b c) (f : B.Hom a b) :
    B.inv (B.comp g f) = B.comp (B.inv f) (B.inv g) := by
  symm
  apply gpd_inv_unique
  rw [B.comp_assoc, ← B.comp_assoc (B.inv g), B.inv_comp, B.id_comp, B.inv_comp]

private theorem gpdFunctor_map_inv {A B : SmallGpd} (F : GpdFunctor A B)
    {a b : A.Ob} (f : A.Hom a b) : F.map (A.inv f) = B.inv (F.map f) := by
  apply gpd_inv_unique
  rw [← F.map_comp, A.inv_comp, F.map_id]

private theorem gpdNatIso_inv_nat {A B : SmallGpd} {F G : GpdFunctor A B}
    (η : GpdNatIso F G) {x y : A.Ob} (f : A.Hom x y) :
    B.comp (F.map f) (B.inv (η.app x)) = B.comp (B.inv (η.app y)) (G.map f) := by
  have h := congrArg (fun u => B.comp (B.inv (η.app y)) (B.comp u (B.inv (η.app x)))) (η.nat f)
  simp only [B.comp_assoc, B.comp_inv, B.comp_id] at h
  rw [← B.comp_assoc (B.inv (η.app y)), B.inv_comp, B.id_comp] at h
  exact h.symm

private theorem gpdFunctor_ext {A B : SmallGpd} {F G : GpdFunctor A B}
    (hobj : ∀ x, F.obj x = G.obj x)
    (hmap : ∀ {x y} (f : A.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with | mk Fo Fm _ _ =>
  cases G with | mk Go Gm _ _ =>
  dsimp at hobj hmap
  have ho : Fo = Go := funext hobj
  subst ho
  have hm : @Fm = @Gm := by
    funext x y f
    exact eq_of_heq (hmap f)
  subst hm
  rfl

private theorem eqHom_comp {B : SmallGpd} {a b c : B.Ob} (h1 : a = b) (h2 : b = c) :
    B.comp (eqHom h2) (eqHom h1) = eqHom (h1.trans h2) := by
  subst h1; subst h2; exact B.id_comp _

private theorem eqHom_inv {B : SmallGpd} {a b : B.Ob} (h : a = b) :
    B.inv (eqHom h) = eqHom h.symm := by
  subst h
  symm
  exact gpd_inv_unique (B.id a) (B.id a) (B.id_comp _)

private theorem eqHom_conj_heq {B : SmallGpd} {a a' b b' : B.Ob}
    (ha : a = a') (hb : b = b') (α : B.Hom a b) :
    HEq (B.comp (eqHom hb) (B.comp α (eqHom ha.symm))) α := by
  subst ha; subst hb
  simp [eqHom, B.id_comp, B.comp_id]

private theorem heq_of_eqHom_conj {B : SmallGpd} {a a' b b' : B.Ob}
    (ha : a = a') (hb : b = b') (α : B.Hom a b) (β : B.Hom a' b')
    (h : B.comp (eqHom hb) (B.comp α (eqHom ha.symm)) = β) : HEq β α := by
  subst h
  exact eqHom_conj_heq ha hb α

private theorem eqHom_map_eq {Γ : SmallGpd} (P : PseudoGpdFunctor Γ)
    {y z : Γ.Ob} {f1 f2 : Γ.Hom y z} (hf : f1 = f2) {a b : (P.obj y).Ob}
    (α : (P.obj y).Hom a b) :
    (P.obj z).comp (eqHom (congrArg (fun m => (P.map m).obj b) hf))
      ((P.obj z).comp ((P.map f1).map α) (eqHom (congrArg (fun m => (P.map m).obj a) hf).symm)) =
    (P.map f2).map α := by
  subst hf
  simp [eqHom, (P.obj z).id_comp, (P.obj z).comp_id]

/-! ### Part 2: Hofmann–Streicher Strictification `strictify P` -/

private structure StObj {Γ : SmallGpd} (P : PseudoGpdFunctor Γ) (x : Γ.Ob) where
  src : Γ.Ob
  mor : Γ.Hom src x
  val : (P.obj src).Ob

private def stGpd {Γ : SmallGpd} (P : PseudoGpdFunctor Γ) (x : Γ.Ob) : SmallGpd where
  Ob := StObj P x
  Hom := fun u v => (P.obj x).Hom ((P.map u.mor).obj u.val) ((P.map v.mor).obj v.val)
  id := fun u => (P.obj x).id ((P.map u.mor).obj u.val)
  comp := fun β α => (P.obj x).comp β α
  inv := fun α => (P.obj x).inv α
  id_comp := fun α => (P.obj x).id_comp α
  comp_id := fun α => (P.obj x).comp_id α
  comp_assoc := fun γ β α => (P.obj x).comp_assoc γ β α
  inv_comp := fun α => (P.obj x).inv_comp α
  comp_inv := fun α => (P.obj x).comp_inv α

private theorem gpd_conj_id {B : SmallGpd} {a b : B.Ob} (c : B.Hom a b) :
    B.comp c (B.comp (B.id a) (B.inv c)) = B.id b := by
  rw [B.id_comp, B.comp_inv]

private theorem gpd_conj_comp {B : SmallGpd} {a a' b b' c c' : B.Ob}
    (cu : B.Hom a a') (cv : B.Hom b b') (cw : B.Hom c c')
    (f : B.Hom b c) (g : B.Hom a b) :
    B.comp cw (B.comp (B.comp f g) (B.inv cu)) =
    B.comp (B.comp cw (B.comp f (B.inv cv))) (B.comp cv (B.comp g (B.inv cu))) := by
  simp only [B.comp_assoc]
  congr 1
  rw [← B.comp_assoc (B.inv cv), B.inv_comp, B.id_comp]

private def stMapFun {Γ : SmallGpd} (P : PseudoGpdFunctor Γ) {x z : Γ.Ob} (g : Γ.Hom x z) :
    GpdFunctor (stGpd P x) (stGpd P z) where
  obj := fun u => ⟨u.src, Γ.comp g u.mor, u.val⟩
  map := fun {u v} α =>
    (P.obj z).comp ((P.compIso g v.mor).app v.val)
      ((P.obj z).comp ((P.map g).map α) ((P.obj z).inv ((P.compIso g u.mor).app u.val)))
  map_id := fun (u : StObj P x) => by
    have h1 := congrArg (fun t => (P.obj z).comp ((P.compIso g u.mor).app u.val)
      ((P.obj z).comp t ((P.obj z).inv ((P.compIso g u.mor).app u.val))))
      ((P.map g).map_id ((P.map u.mor).obj u.val))
    exact h1.trans (gpd_conj_id (B := P.obj z) ((P.compIso g u.mor).app u.val))
  map_comp := fun {u v w : StObj P x} β α => by
    have h1 := congrArg (fun t => (P.obj z).comp ((P.compIso g w.mor).app w.val)
      ((P.obj z).comp t ((P.obj z).inv ((P.compIso g u.mor).app u.val))))
      ((P.map g).map_comp β α)
    exact h1.trans (gpd_conj_comp (B := P.obj z)
      ((P.compIso g u.mor).app u.val)
      ((P.compIso g v.mor).app v.val)
      ((P.compIso g w.mor).app w.val)
      ((P.map g).map β) ((P.map g).map α))

private theorem stObj_eq_of_mor {Γ : SmallGpd} {P : PseudoGpdFunctor Γ} {x : Γ.Ob}
    {src : Γ.Ob} {f1 f2 : Γ.Hom src x} (hf : f1 = f2) (val : (P.obj src).Ob) :
    (⟨src, f1, val⟩ : StObj P x) = ⟨src, f2, val⟩ := by
  subst hf; rfl

private theorem gpd_nat_solve {B : SmallGpd} {a b c d : B.Ob}
    (f : B.Hom c d) (g : B.Hom a c) (h : B.Hom b d) (k : B.Hom a b)
    (heq : B.comp f g = B.comp h k) :
    f = B.comp h (B.comp k (B.inv g)) := by
  have h1 := congrArg (fun t => B.comp t (B.inv g)) heq
  rw [gpd_comp_cancel_inv_right, B.comp_assoc] at h1
  exact h1

private theorem gpd_id_conj_transfer {B : SmallGpd}
    {u0 u1 u2 v0 v1 v2 : B.Ob}
    (ev : B.Hom v1 v2) (cv : B.Hom v0 v1) (uv : B.Hom v2 v0)
    (eu : B.Hom u1 u2) (cu : B.Hom u0 u1) (uu : B.Hom u2 u0)
    (f : B.Hom u0 v0) (α : B.Hom u2 v2)
    (hV : B.comp ev (B.comp cv uv) = B.id v2)
    (hU : B.comp eu (B.comp cu uu) = B.id u2)
    (hnat : B.comp f uu = B.comp uv α) :
    B.comp ev (B.comp (B.comp cv (B.comp f (B.inv cu))) (B.inv eu)) = α := by
  have hV' : B.comp ev cv = B.inv uv := by
    apply gpd_inv_unique; rw [B.comp_assoc]; exact hV
  have hU' : B.comp (B.inv cu) (B.inv eu) = uu := by
    rw [← gpd_inv_comp_eq]
    have h1 : B.comp eu cu = B.inv uu := by
      apply gpd_inv_unique; rw [B.comp_assoc]; exact hU
    rw [h1]; symm; exact gpd_inv_unique _ _ (B.comp_inv _)
  calc
    B.comp ev (B.comp (B.comp cv (B.comp f (B.inv cu))) (B.inv eu))
        = B.comp (B.comp ev cv) (B.comp f (B.comp (B.inv cu) (B.inv eu))) := by
          simp only [B.comp_assoc]
    _ = B.comp (B.inv uv) (B.comp f uu) := by rw [hV', hU']
    _ = B.comp (B.inv uv) (B.comp uv α) := by rw [hnat]
    _ = α := gpd_inv_comp_cancel _ _

private theorem gpd_conj_transfer {B : SmallGpd}
    {u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : B.Ob}
    (ev : B.Hom v3 v4) (c1v : B.Hom v2 v3) (c2v : B.Hom v1 v2)
    (d1v : B.Hom v0 v4) (d2v : B.Hom v1 v0)
    (eu : B.Hom u3 u4) (c1u : B.Hom u2 u3) (c2u : B.Hom u1 u2)
    (d1u : B.Hom u0 u4) (d2u : B.Hom u1 u0)
    (m : B.Hom u1 v1)
    (hV : B.comp ev (B.comp c1v c2v) = B.comp d1v d2v)
    (hU : B.comp eu (B.comp c1u c2u) = B.comp d1u d2u) :
    B.comp ev (B.comp (B.comp c1v (B.comp (B.comp c2v (B.comp m (B.inv c2u))) (B.inv c1u))) (B.inv eu)) =
    B.comp d1v (B.comp (B.comp d2v (B.comp m (B.inv d2u))) (B.inv d1u)) := by
  have hUinv : B.comp (B.inv c2u) (B.comp (B.inv c1u) (B.inv eu)) = B.comp (B.inv d2u) (B.inv d1u) := by
    rw [← gpd_inv_comp_eq, ← gpd_inv_comp_eq, B.comp_assoc, hU, gpd_inv_comp_eq]
  calc
    B.comp ev (B.comp (B.comp c1v (B.comp (B.comp c2v (B.comp m (B.inv c2u))) (B.inv c1u))) (B.inv eu))
        = B.comp (B.comp ev (B.comp c1v c2v)) (B.comp m (B.comp (B.inv c2u) (B.comp (B.inv c1u) (B.inv eu)))) := by
          simp only [B.comp_assoc]
    _ = B.comp (B.comp d1v d2v) (B.comp m (B.comp (B.inv d2u) (B.inv d1u))) := by
          rw [hV, hUinv]
    _ = B.comp d1v (B.comp (B.comp d2v (B.comp m (B.inv d2u))) (B.inv d1u)) := by
          simp only [B.comp_assoc]

private theorem stMapFun_id {Γ : SmallGpd} (P : PseudoGpdFunctor Γ) (x : Γ.Ob) :
    stMapFun P (Γ.id x) = gpdFunctorId (stGpd P x) := by
  apply gpdFunctor_ext
  · intro u
    exact stObj_eq_of_mor (Γ.id_comp u.mor) u.val
  · intro (u : StObj P x) (v : StObj P x) α
    have hconj :
        (P.obj x).comp (eqHom (congrArg (fun m => (P.map m).obj v.val) (Γ.id_comp v.mor)))
          ((P.obj x).comp ((stMapFun P (Γ.id x)).map α)
            (eqHom (congrArg (fun m => (P.map m).obj u.val) (Γ.id_comp u.mor)).symm)) = α := by
      dsimp only [stMapFun]
      rw [← eqHom_inv (B := P.obj x) (congrArg (fun m => (P.map m).obj u.val) (Γ.id_comp u.mor))]
      exact gpd_id_conj_transfer (B := P.obj x) _ _ _ _ _ _ _ _
        (P.lunit v.mor v.val) (P.lunit u.mor u.val) ((P.unitor x).nat α)
    exact (heq_of_eqHom_conj
      (congrArg (fun m => (P.map m).obj u.val) (Γ.id_comp u.mor))
      (congrArg (fun m => (P.map m).obj v.val) (Γ.id_comp v.mor))
      ((stMapFun P (Γ.id x)).map α) α hconj).symm

private theorem stMapFun_comp {Γ : SmallGpd} (P : PseudoGpdFunctor Γ)
    {x y z : Γ.Ob} (h : Γ.Hom y z) (g : Γ.Hom x y) :
    stMapFun P (Γ.comp h g) = gpdFunctorComp (stMapFun P h) (stMapFun P g) := by
  apply gpdFunctor_ext
  · intro u
    exact stObj_eq_of_mor (Γ.comp_assoc h g u.mor) u.val
  · intro (u : StObj P x) (v : StObj P x) α
    have hconj :
        (P.obj z).comp (eqHom (congrArg (fun m => (P.map m).obj v.val) (Γ.comp_assoc h g v.mor)))
          ((P.obj z).comp ((stMapFun P (Γ.comp h g)).map α)
            (eqHom (congrArg (fun m => (P.map m).obj u.val) (Γ.comp_assoc h g u.mor)).symm)) =
        (gpdFunctorComp (stMapFun P h) (stMapFun P g)).map α := by
      dsimp only [gpdFunctorComp, stMapFun]
      rw [(P.map h).map_comp, (P.map h).map_comp, gpdFunctor_map_inv]
      have hnat_inv :
          (P.map (Γ.comp h g)).map α =
          (P.obj z).comp ((P.compIso h g).app ((P.map v.mor).obj v.val))
            ((P.obj z).comp ((P.map h).map ((P.map g).map α))
              ((P.obj z).inv ((P.compIso h g).app ((P.map u.mor).obj u.val)))) :=
        gpd_nat_solve (B := P.obj z) _ _ _ _ ((P.compIso h g).nat α)
      rw [hnat_inv, ← eqHom_inv (B := P.obj z) (congrArg (fun m => (P.map m).obj u.val) (Γ.comp_assoc h g u.mor))]
      exact gpd_conj_transfer (B := P.obj z) _ _ _ _ _ _ _ _ _ _ _
        (P.assoc h g v.mor v.val) (P.assoc h g u.mor u.val)
    exact (heq_of_eqHom_conj
      (congrArg (fun m => (P.map m).obj u.val) (Γ.comp_assoc h g u.mor))
      (congrArg (fun m => (P.map m).obj v.val) (Γ.comp_assoc h g v.mor))
      ((stMapFun P (Γ.comp h g)).map α)
      ((gpdFunctorComp (stMapFun P h) (stMapFun P g)).map α) hconj).symm

private def strictify {Γ : SmallGpd} (P : PseudoGpdFunctor Γ) : StrictGpdFunctor Γ where
  obj := stGpd P
  map := fun g => stMapFun P g
  map_id := fun x => stMapFun_id P x
  map_comp := fun g f => stMapFun_comp P g f

/-! ### Part 3: Pseudonatural Equivalence `ofStrict (strictify P) ≃ P` -/

private def stToP {Γ : SmallGpd} (P : PseudoGpdFunctor Γ) (x : Γ.Ob) :
    GpdFunctor (stGpd P x) (P.obj x) where
  obj := fun u => (P.map u.mor).obj u.val
  map := fun α => α
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def pToSt {Γ : SmallGpd} (P : PseudoGpdFunctor Γ) (x : Γ.Ob) :
    GpdFunctor (P.obj x) (stGpd P x) where
  obj := fun a => ⟨x, Γ.id x, a⟩
  map := fun β => (P.map (Γ.id x)).map β
  map_id := fun a => (P.map (Γ.id x)).map_id a
  map_comp := fun β α => (P.map (Γ.id x)).map_comp β α

private def stEquivAt {Γ : SmallGpd} (P : PseudoGpdFunctor Γ) (x : Γ.Ob) :
    GpdEquiv (stGpd P x) (P.obj x) where
  toFun := stToP P x
  invFun := pToSt P x
  leftIso :=
    { app := fun u => (P.obj x).inv ((P.unitor x).app ((P.map u.mor).obj u.val))
      nat := fun α => gpdNatIso_inv_nat (P.unitor x) α }
  rightIso :=
    { app := fun a => (P.obj x).inv ((P.unitor x).app a)
      nat := fun β => gpdNatIso_inv_nat (P.unitor x) β }

private theorem stToP_eqFunctorNatIso_app {Γ : SmallGpd} (P : PseudoGpdFunctor Γ)
    {x y : Γ.Ob} {K L : GpdFunctor (stGpd P x) (stGpd P y)}
    (h : K = L) (u : (stGpd P x).Ob) :
    (stToP P y).map ((eqFunctorNatIso h).app u) =
    eqHom (B := P.obj y) (congrArg (fun M => (stToP P y).obj (M.obj u)) h) := by
  subst h; rfl

private def strictifyEquiv {Γ : SmallGpd} (P : PseudoGpdFunctor Γ) :
    PseudoNatEquiv (ofStrict (strictify P)) P where
  comp := fun x => stEquivAt P x
  natIso := fun f =>
    { app := fun u => (P.compIso f u.mor).app u.val
      nat := fun {u v} α => by
        dsimp only [gpdFunctorComp, stEquivAt, stToP, ofStrict, strictify, stMapFun]
        rw [(P.obj _).comp_assoc, (P.obj _).comp_assoc, (P.obj _).inv_comp, (P.obj _).comp_id] }
  natIso_id := fun x (u : StObj P x) => by
    have hl : (P.obj x).comp
        (eqHom (congrArg (fun m => (P.map m).obj u.val) (Γ.id_comp u.mor)))
        ((P.obj x).comp ((P.compIso (Γ.id x) u.mor).app u.val)
          ((P.unitor x).app ((P.map u.mor).obj u.val))) =
        (P.obj x).id ((P.map u.mor).obj u.val) := P.lunit u.mor u.val
    have h1 := congrArg
      (fun t => (P.obj x).comp (eqHom (congrArg (fun m => (P.map m).obj u.val) (Γ.id_comp u.mor)).symm) t) hl
    rw [← (P.obj x).comp_assoc, eqHom_comp] at h1
    change (P.obj x).comp ((P.obj x).id _) _ =
      (P.obj x).comp (eqHom _) ((P.obj x).id _) at h1
    rw [(P.obj x).id_comp, (P.obj x).comp_id] at h1
    have hrhs : (stToP P x).map ((eqFunctorNatIso (stMapFun_id P x).symm).app u) =
        eqHom (B := P.obj x) (congrArg (fun m => (P.map m).obj u.val) (Γ.id_comp u.mor)).symm :=
      stToP_eqFunctorNatIso_app P (stMapFun_id P x).symm u
    exact h1.trans hrhs.symm
  natIso_comp := fun {x y z} g f (u : StObj P x) => by
    have ha := P.assoc g f u.mor u.val
    have h1 := congrArg
      (fun t => (P.obj z).comp (eqHom (congrArg (fun m => (P.map m).obj u.val) (Γ.comp_assoc g f u.mor)).symm) t) ha
    rw [← (P.obj z).comp_assoc, eqHom_comp] at h1
    change (P.obj z).comp ((P.obj z).id _) _ = _ at h1
    rw [(P.obj z).id_comp] at h1
    have hrhs : (stToP P z).map ((eqFunctorNatIso (stMapFun_comp P g f).symm).app u) =
        eqHom (B := P.obj z) (congrArg (fun m => (P.map m).obj u.val) (Γ.comp_assoc g f u.mor)).symm :=
      stToP_eqFunctorNatIso_app P (stMapFun_comp P g f).symm u
    exact h1.trans (congrArg (fun t => (P.obj z).comp t _) hrhs.symm)

/-! ### Part 4: Non-Strict Pseudofunctor Contrast and Non-Vacuity Witnesses -/

private def unitGpd : SmallGpd where
  Ob := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  inv := fun _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

private def indiscreteBoolGpd : SmallGpd where
  Ob := Bool
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  inv := fun _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

private def notFunctor : GpdFunctor indiscreteBoolGpd indiscreteBoolGpd where
  obj := Bool.not
  map := fun _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def nonStrictPseudo : PseudoGpdFunctor unitGpd where
  obj := fun _ => indiscreteBoolGpd
  map := fun _ => notFunctor
  unitor := fun _ => { app := fun _ => (), nat := fun _ => rfl }
  compIso := fun _ _ => { app := fun _ => (), nat := fun _ => rfl }
  lunit := fun _ _ => rfl
  runit := fun _ _ => rfl
  assoc := fun _ _ _ _ => rfl

private theorem nonStrictPseudo_not_strict : ¬ IsStrictlyFunctorial nonStrictPseudo := by
  rintro ⟨hid, _⟩
  have h := congrArg (fun F => F.obj false) (hid ())
  cases h

private def groupZ2Gpd : SmallGpd where
  Ob := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun g f => Bool.xor g f
  inv := fun f => f
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl
  inv_comp := fun f => by cases f <;> rfl
  comp_inv := fun f => by cases f <;> rfl

private def constStrictBool : StrictGpdFunctor groupZ2Gpd where
  obj := fun _ => indiscreteBoolGpd
  map := fun _ => gpdFunctorId indiscreteBoolGpd
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

end OMA.P_mo_107332

open OMA.S_mo_107332 in
theorem OMA.solution : type_of% @OMA.S_mo_107332.main :=
  ⟨fun _ P => ⟨OMA.P_mo_107332.strictify P, ⟨OMA.P_mo_107332.strictifyEquiv P⟩⟩,
   fun _ F => ⟨F.map_id, fun g f => F.map_comp g f⟩,
   ⟨OMA.P_mo_107332.unitGpd, OMA.P_mo_107332.nonStrictPseudo,
    OMA.P_mo_107332.nonStrictPseudo_not_strict⟩,
   ⟨OMA.P_mo_107332.groupZ2Gpd, (), true, OMA.P_mo_107332.constStrictBool,
    false, true, fun h => Bool.noConfusion h, Bool.false_ne_true⟩⟩
