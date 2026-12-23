import OMAReductions.R_mo_425328_R1
import Mathlib

-- Step mo-425328.R1.H4: hypothesis H4 of reduction mo-425328.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_425328

namespace OMA.AuxStep
open OMA.S_mo_425328

inductive Edge : Bool → Bool → Type
  | refl (b : Bool) : Edge b b
  | step : Edge false true

def arrow : SmallCat where
  Obj := Bool
  Hom := Edge
  id := Edge.refl
  comp := fun f g => by
    cases f with
    | refl => exact g
    | step => cases g; exact Edge.step
  id_comp := by intros; rfl
  comp_id := by intro x y f; cases f <;> rfl
  comp_assoc := by
    intro w x y z f g h
    cases f with
    | refl => rfl
    | step => cases g; cases h; rfl

def walk {A : SmallCat} {x y : A.Obj} (f : A.Hom x y) : CatFunctor arrow A where
  obj := fun b => cond b y x
  map := fun {i j} e => by
    change Edge i j at e
    cases e with
    | refl b => exact A.id _
    | step => exact f
  map_id := by intro i; rfl
  map_comp := by
    intro i j k e d
    change Edge i j at e
    change Edge j k at d
    cases e with
    | refl => exact (A.id_comp _).symm
    | step => cases d; exact (A.comp_id f).symm

def constF (A B : SmallCat) (b : B.Obj) : CatFunctor A B where
  obj _ := b
  map _ := B.id b
  map_id _ := rfl
  map_comp _ _ := (B.id_comp _).symm

theorem fixed (T : ∀ A : SmallCat, CatFunctor A A)
    (nat : ∀ {A B} (F : CatFunctor A B), (T A).comp F = F.comp (T B))
    (A : SmallCat) : T A = CatFunctor.id A := by
  have obj (B : SmallCat) (b : B.Obj) : (T B).obj b = b :=
    congrArg (fun F => F.obj PUnit.unit) (nat (constF terminalCat B b)).symm
  have ha : T arrow = CatFunctor.id arrow := by
    have ho := funext (obj arrow)
    generalize T arrow = G at ho ⊢
    obtain ⟨o,m,i,c⟩ := G
    change o = _ at ho
    subst o
    have hm : @m = @(CatFunctor.id arrow).map := by
      funext x y e
      change Edge x y at e
      have u (a b : Edge x y) : a = b := by cases a <;> cases b <;> rfl
      exact u _ _
    cases hm
    rfl
  have hw {x y : A.Obj} (f : A.Hom x y) : (walk f).comp (T A) = walk f := by
    rw [← nat, ha]; rfl
  have ho := funext (obj A)
  generalize T A = G at ho hw ⊢
  obtain ⟨o,m,i,c⟩ := G
  change o = _ at ho
  subst o
  have hm : @m = @(CatFunctor.id A).map := by
    funext x y f
    have h := congrArg (fun F : CatFunctor arrow A =>
      (⟨F.obj false, F.obj true, F.map Edge.step⟩ : Σ a b, A.Hom a b)) (hw f)
    change (⟨x,y,m f⟩ : Σ a b, A.Hom a b) = ⟨x,y,f⟩ at h
    change m f = f
    simpa using h
  cases hm
  rfl

theorem assocF {A B C D : SmallCat} (f : CatFunctor A B) (g : CatFunctor B C)
    (h : CatFunctor C D) : (f.comp g).comp h = f.comp (g.comp h) := rfl

theorem cancel {A B C : SmallCat} (e : CatIso A B) {f g : CatFunctor B C}
    (h : e.toFun.comp f = e.toFun.comp g) : f = g := by
  have t := congrArg (fun k => e.invFun.comp k) h
  rw [← assocF, ← assocF, e.right_inv] at t
  exact t

theorem endo (M : MonoidalBiclosedCat) (s : CatFunctor M.unit M.unit) :
    s = CatFunctor.id M.unit := by
  let L := M.leftUnitor
  let S := fun A => M.tensorMap s (CatFunctor.id A)
  let T := fun A => (L A).invFun.comp ((S A).comp (L A).toFun)
  have rel (A) : (L A).toFun.comp (T A) = (S A).comp (L A).toFun := by
    unfold T
    rw [← assocF, (L A).left_inv]
    rfl
  have nat {A B} (F : CatFunctor A B) : (T A).comp F = F.comp (T B) := by
    have comm : (S A).comp (M.tensorMap (CatFunctor.id M.unit) F) =
        (M.tensorMap (CatFunctor.id M.unit) F).comp (S B) := by
      unfold S
      rw [← M.tensorMap_comp, ← M.tensorMap_comp]
      rfl
    have n : (M.tensorMap (CatFunctor.id M.unit) F).comp (L B).toFun =
        (L A).toFun.comp F := M.leftUnitor_nat F
    apply cancel (L A)
    rw [← assocF, rel, assocF, ← n, ← assocF, comm, assocF,
      ← rel, ← assocF, n, assocF]
  have h := rel M.unit
  rw [fixed T nat] at h
  have hs : S M.unit = CatFunctor.id (M.tensor M.unit M.unit) := by
    have t := congrArg (fun k => k.comp (L M.unit).invFun) h
    rw [assocF, assocF] at t
    change (L M.unit).toFun.comp (L M.unit).invFun =
      (S M.unit).comp ((L M.unit).toFun.comp (L M.unit).invFun) at t
    rw [(L M.unit).left_inv] at t
    exact t.symm
  apply cancel (M.rightUnitor M.unit)
  rw [← M.rightUnitor_nat]
  unfold S at hs
  rw [hs]
  rfl

variable {A B C D : SmallCat}

theorem uniqueUnit (M : MonoidalBiclosedCat) (F G : CatFunctor A M.unit) : F = G := by
  have h : ∀ x : M.unit.Obj, F = G := by
    intro x
    have e := endo M (constF M.unit M.unit x)
    change F.comp (CatFunctor.id _) = G.comp (CatFunctor.id _)
    rw [← e]
    rfl
  by_cases hn : Nonempty A.Obj
  · exact h (F.obj hn.some)
  cases F with | mk o m i c =>
  cases G with | mk p n j d =>
  have e : o = p := funext fun x => (hn ⟨x⟩).elim
  subst p
  have u : @m = @n := by funext x; exact (hn ⟨x⟩).elim
  cases u
  rfl

theorem funExt (F G : CatFunctor A B) (ho : ∀ x, F.obj x = G.obj x)
    (hm : ∀ {x y} (f : A.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with | mk o m i c =>
  cases G with | mk p n j d =>
  have e : o = p := funext ho
  subst p
  have u : @m = @n := by funext x y f; exact eq_of_heq (hm f)
  cases u
  rfl

theorem walk_map (F : CatFunctor A B) {x y} (f : A.Hom x y) :
    (walk f).comp F = walk (F.map f) := by
  apply funExt
  · intro b; change Bool at b; cases b <;> rfl
  · intro a b e
    change Edge a b at e
    cases e with
    | refl =>
      change Bool at a; cases a <;> exact heq_of_eq (F.map_id _)
    | step => rfl

theorem walk_ext (F G : CatFunctor A B)
    (h : ∀ f : CatFunctor arrow A, f.comp F = f.comp G) : F = G := by
  apply funExt
  · intro x
    exact congrArg (fun k => k.obj false) (h (constF arrow A x))
  · intro x y f
    have e := h (walk f)
    exact (show ∀ u v : CatFunctor arrow B, u = v → HEq (u.map Edge.step) (v.map Edge.step)
      from fun _ _ he => by cases he; rfl) _ _ e

theorem tensor_ext (M : MonoidalBiclosedCat) (F G : CatFunctor (M.tensor A B) C)
    (h : ∀ (f : CatFunctor arrow A) (g : CatFunctor arrow B),
      (M.tensorMap f g).comp F = (M.tensorMap f g).comp G) : F = G := by
  apply (M.rAdj A B C).injective
  apply walk_ext
  intro f
  rw [← M.rAdj_nat, ← M.rAdj_nat]
  apply congrArg
  apply (M.lAdj arrow B C).injective
  apply walk_ext
  intro g
  rw [← M.lAdj_nat, ← M.lAdj_nat, ← assocF, ← assocF, ← M.tensorMap_comp]
  exact congrArg (M.lAdj arrow arrow C) (h f g)

theorem walk_eta (F : CatFunctor arrow A) : walk (F.map Edge.step) = F := by
  have e : walk (A := arrow) Edge.step = CatFunctor.id arrow := by
    apply funExt
    · intro a; change Bool at a; cases a <;> rfl
    · intro a b f
      change Edge a b at f
      cases f with
      | refl => change Bool at a; cases a <;> rfl
      | step => rfl
  have t := walk_map F (x := false) (y := true) Edge.step
  rw [e] at t
  exact t.symm

def joinWalk (F G : CatFunctor arrow A) (e : F.obj true = G.obj false) :
    CatFunctor arrow A :=
  walk (A.comp (F.map Edge.step) (e.symm ▸ G.map Edge.step : A.Hom (F.obj true) (G.obj true)))

theorem join_map (F G : CatFunctor arrow A) (e : F.obj true = G.obj false)
    (K : CatFunctor A B) :
    (joinWalk F G e).comp K =
      joinWalk (F.comp K) (G.comp K) (congrArg K.obj e) := by
  unfold joinWalk
  rw [walk_map, K.map_comp]
  have aux {a b c : A.Obj} (h : a = b) (f : A.Hom b c) :
      K.map (h.symm ▸ f : A.Hom a c) =
        ((congrArg K.obj h).symm ▸ K.map f : B.Hom (K.obj a) (K.obj c)) := by
    cases h
    rfl
  rw [aux e]
  rfl

theorem join_right (F : CatFunctor arrow A) :
    joinWalk F (constF arrow A (F.obj true)) rfl = F := by
  change walk (A.comp (F.map Edge.step) (A.id _)) = F
  rw [A.comp_id, walk_eta]

theorem join_left (F : CatFunctor arrow A) :
    joinWalk (constF arrow A (F.obj false)) F rfl = F := by
  change walk (A.comp (A.id _) (F.map Edge.step)) = F
  rw [A.id_comp, walk_eta]

structure Action where
  T : SmallCat → SmallCat
  m : ∀ {X Y}, CatFunctor X Y → CatFunctor (T X) (T Y)
  mcomp : ∀ {X Y Z} (f : CatFunctor X Y) (g : CatFunctor Y Z), m (f.comp g) = (m f).comp (m g)
  mid : ∀ X, m (CatFunctor.id X) = CatFunctor.id (T X)
  R : SmallCat → SmallCat
  adj : ∀ X Y, CatFunctor (T X) Y ≃ CatFunctor X (R Y)
  nat : ∀ {X Y Z} (f : CatFunctor X Y) (g : CatFunctor (T Y) Z),
    adj X Z ((m f).comp g) = f.comp (adj Y Z g)

namespace Action
variable (L : Action)

def post (K : CatFunctor A B) : CatFunctor (L.R A) (L.R B) :=
  L.adj _ _ (((L.adj _ A).symm (CatFunctor.id (L.R A))).comp K)

theorem post_eq (F : CatFunctor (L.T C) A) (K : CatFunctor A B) :
    L.adj _ _ (F.comp K) = (L.adj _ _ F).comp (L.post K) := by
  unfold post
  rw [← L.nat, ← assocF]
  have e : (L.m (L.adj _ _ F)).comp ((L.adj _ A).symm (CatFunctor.id (L.R A))) = F := by
    apply (L.adj _ _).injective
    rw [L.nat, Equiv.apply_symm_apply]
    rfl
  rw [e]

def cut (b : Bool) := L.m (constF arrow arrow b)

theorem adj_cut (b : Bool) :
    L.adj arrow _ (L.cut b) =
      constF arrow _ ((L.adj arrow _ (CatFunctor.id (L.T arrow))).obj b) := by
  let F := L.adj arrow _ (CatFunctor.id (L.T arrow))
  have t := L.nat (constF arrow arrow b) (CatFunctor.id (L.T arrow))
  refine t.trans ?_
  change (constF arrow arrow b).comp F = constF arrow _ (F.obj b)
  apply funExt
  · intro; rfl
  · intros; exact heq_of_eq (F.map_id b)

theorem splice (F G : CatFunctor (L.T arrow) A)
    (e : (L.cut true).comp F = (L.cut false).comp G)
    (p q : CatFunctor A (L.T arrow))
    (fp : F.comp p = CatFunctor.id _) (gp : G.comp p = L.cut true)
    (fq : F.comp q = L.cut false) (gq : G.comp q = CatFunctor.id _) :
    ∃ H : CatFunctor (L.T arrow) A, H.comp p = CatFunctor.id _ ∧
      H.comp q = CatFunctor.id _ := by
  have t := congrArg (L.adj arrow A) e
  unfold cut at t
  rw [L.nat, L.nat] at t
  have mid : (L.adj arrow A F).obj true = (L.adj arrow A G).obj false :=
    congrArg (fun k => k.obj false) t
  refine ⟨(L.adj arrow A).symm (joinWalk _ _ mid), ?_, ?_⟩
  · apply (L.adj arrow _).injective
    rw [L.post_eq, Equiv.apply_symm_apply, join_map]
    generalize_proofs h
    revert h
    rw [← L.post_eq, ← L.post_eq, fp, gp, L.adj_cut]
    intro h
    exact join_right _
  · apply (L.adj arrow _).injective
    rw [L.post_eq, Equiv.apply_symm_apply, join_map]
    generalize_proofs h
    revert h
    rw [← L.post_eq, ← L.post_eq, fq, gq, L.adj_cut]
    intro h
    exact join_left _
end Action

def pairF (F : CatFunctor A B) (G : CatFunctor A C) : CatFunctor A (cartProd B C) where
  obj x := (F.obj x, G.obj x)
  map f := (F.map f, G.map f)
  map_id x := Prod.ext (F.map_id x) (G.map_id x)
  map_comp f g := Prod.ext (F.map_comp f g) (G.map_comp f g)

structure Closed (A : SmallCat) where
  P : ∀ {x y}, A.Hom x y → Prop
  refl : ∀ x, P (A.id x)
  trans : ∀ {x y z} (f : A.Hom x y) (g : A.Hom y z), P f → P g → P (A.comp f g)

namespace Closed
variable (S : Closed A)

def sub : SmallCat where
  Obj := A.Obj
  Hom x y := {f : A.Hom x y // S.P f}
  id x := ⟨_, S.refl x⟩
  comp f g := ⟨_, S.trans _ _ f.2 g.2⟩
  id_comp f := Subtype.ext (A.id_comp f.1)
  comp_id f := Subtype.ext (A.comp_id f.1)
  comp_assoc f g h := Subtype.ext (A.comp_assoc f.1 g.1 h.1)

def inc : CatFunctor S.sub A where
  obj x := x
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

def lift (F : CatFunctor B A) (h : ∀ {x y} (f : B.Hom x y), S.P (F.map f)) :
    CatFunctor B S.sub where
  obj := F.obj
  map f := ⟨_, h f⟩
  map_id x := Subtype.ext (F.map_id x)
  map_comp f g := Subtype.ext (F.map_comp f g)

theorem inj (F G : CatFunctor B S.sub) (e : F.comp S.inc = G.comp S.inc) : F = G := by
  apply funExt
  · intro x; exact congrArg (fun k => k.obj x) e
  · intro x y f
    have aux (a b c d : S.sub.Obj) (u : S.sub.Hom a b) (v : S.sub.Hom c d)
        (ha : a = c) (hb : b = d) (he : HEq (S.inc.map u) (S.inc.map v)) : HEq u v := by
      subst c d
      exact heq_of_eq (Subtype.ext (eq_of_heq he))
    exact aux _ _ _ _ _ _ (congrArg (fun k => k.obj x) e) (congrArg (fun k => k.obj y) e)
      ((show ∀ u v : CatFunctor B A, u = v → HEq (u.map f) (v.map f)
        from fun _ _ he => by cases he; rfl) _ _ e)
end Closed

def fstF (A B : SmallCat) : CatFunctor (cartProd A B) A where
  obj x := x.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

def sndF (A B : SmallCat) : CatFunctor (cartProd A B) B where
  obj x := x.2
  map f := f.2
  map_id _ := rfl
  map_comp _ _ := rfl

theorem pair_ext (F G : CatFunctor C (cartProd A B))
    (p : F.comp (fstF A B) = G.comp (fstF A B))
    (q : F.comp (sndF A B) = G.comp (sndF A B)) : F = G :=
  congrArg₂ pairF p q

namespace Action
variable (L : Action)

theorem diag (S : Closed (cartProd (L.T arrow) (L.T arrow)))
    (h : ∀ {x y} (f : (L.T arrow).Hom x y),
      S.P ((pairF (CatFunctor.id _) (L.cut false)).map f))
    (k : ∀ {x y} (f : (L.T arrow).Hom x y),
      S.P ((pairF (L.cut true) (CatFunctor.id _)).map f))
    {x y} (f : (L.T arrow).Hom x y) :
    S.P ((pairF (CatFunctor.id _) (CatFunctor.id _)).map f) := by
  let F := S.lift _ h
  let G := S.lift _ k
  have e : (L.cut true).comp F = (L.cut false).comp G := by
    apply S.inj
    apply pair_ext
    · change L.cut true = (L.cut false).comp (L.cut true)
      unfold cut
      rw [← L.mcomp]
      rfl
    · change (L.cut true).comp (L.cut false) = L.cut false
      unfold cut
      rw [← L.mcomp]
      rfl
  obtain ⟨H,p,q⟩ := L.splice F G e (S.inc.comp (fstF _ _)) (S.inc.comp (sndF _ _))
    rfl rfl rfl rfl
  have u : H.comp S.inc = pairF (CatFunctor.id _) (CatFunctor.id _) := pair_ext _ _ p q
  rw [← u]
  exact (H.map f).property

theorem diag_ext (F G : CatFunctor (cartProd (L.T arrow) (L.T arrow)) A)
    (h : (pairF (CatFunctor.id _) (L.cut false)).comp F =
      (pairF (CatFunctor.id _) (L.cut false)).comp G)
    (k : (pairF (L.cut true) (CatFunctor.id _)).comp F =
      (pairF (L.cut true) (CatFunctor.id _)).comp G) :
    (pairF (CatFunctor.id _) (CatFunctor.id _)).comp F =
      (pairF (CatFunctor.id _) (CatFunctor.id _)).comp G := by
  let U := pairF (CatFunctor.id _) (L.cut false)
  let V := pairF (L.cut true) (CatFunctor.id _)
  have e : (L.cut true).comp U = (L.cut false).comp V := by
    apply pair_ext
    · change L.cut true = (L.cut false).comp (L.cut true)
      unfold cut
      rw [← L.mcomp]
      rfl
    · change (L.cut true).comp (L.cut false) = L.cut false
      unfold cut
      rw [← L.mcomp]
      rfl
  have t := congrArg (L.adj arrow _) e
  unfold cut at t
  rw [L.nat, L.nat] at t
  have mid : (L.adj arrow _ U).obj true = (L.adj arrow _ V).obj false :=
    congrArg (fun z => z.obj false) t
  let J := joinWalk _ _ mid
  have proj (p : CatFunctor (cartProd (L.T arrow) (L.T arrow)) (L.T arrow))
      (s : U.comp p = CatFunctor.id _ ∧ V.comp p = L.cut true ∨
           U.comp p = L.cut false ∧ V.comp p = CatFunctor.id _) :
      ((L.adj arrow _).symm J).comp p = CatFunctor.id _ := by
    apply (L.adj arrow _).injective
    unfold J
    rw [L.post_eq, Equiv.apply_symm_apply, join_map]
    generalize_proofs z
    revert z
    rw [← L.post_eq, ← L.post_eq]
    rcases s with ⟨a,b⟩ | ⟨a,b⟩
    · rw [a,b,L.adj_cut]; intro; exact join_right _
    · rw [a,b,L.adj_cut]; intro; exact join_left _
  have u : (L.adj arrow _).symm J = pairF (CatFunctor.id _) (CatFunctor.id _) :=
    pair_ext _ _ (proj (fstF _ _) (.inl ⟨rfl,rfl⟩)) (proj (sndF _ _) (.inr ⟨rfl,rfl⟩))
  rw [← u]
  apply (L.adj arrow _).injective
  unfold J
  rw [L.post_eq, L.post_eq, Equiv.apply_symm_apply, join_map, join_map]
  generalize_proofs a b
  revert a b
  change U.comp F = U.comp G at h
  change V.comp F = V.comp G at k
  rw [← L.post_eq, ← L.post_eq, ← L.post_eq, ← L.post_eq, h, k]
  intros
  rfl

def truth : SmallCat where
  Obj := Prop
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def test (p : A.Obj → Prop) : CatFunctor A truth where
  obj := p
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

theorem cut_cut (a b : Bool) : (L.cut a).comp (L.cut b) = L.cut b := by
  unfold cut
  rw [← L.mcomp]
  rfl

theorem cut_obj (x : (L.T arrow).Obj) :
    (L.cut true).obj x = x ∨ (L.cut false).obj x = x := by
  let P : (cartProd (L.T arrow) (L.T arrow)).Obj → Prop :=
    fun z => (L.cut true).obj z.1 = z.1 ∨ (L.cut false).obj z.2 = z.2
  have t := L.diag_ext (test P) (constF _ truth True)
  have e : (pairF (CatFunctor.id _) (CatFunctor.id _)).comp (test P) =
      (pairF (CatFunctor.id _) (CatFunctor.id _)).comp (constF _ truth True) := by
    apply t
    · apply funExt
      · intro y
        exact propext (iff_true_intro (show P (y, (L.cut false).obj y) from
          Or.inr (congrArg (fun k => k.obj y) (L.cut_cut false false))))
      · intros; rfl
    · apply funExt
      · intro y
        exact propext (iff_true_intro (show P ((L.cut true).obj y, y) from
          Or.inl (congrArg (fun k => k.obj y) (L.cut_cut true true))))
      · intros; rfl
  exact Eq.mpr (congrArg (fun k => k.obj x) e : P (x,x) = True) trivial
end Action

def stable (K : CatFunctor A A) {x y} (f : A.Hom x y) : Prop :=
  (walk f).comp K = walk f

theorem stable_comp (K : CatFunctor A A) {x y z} (f : A.Hom x y) (g : A.Hom y z)
    (h : stable K f) (k : stable K g) : stable K (A.comp f g) := by
  change (joinWalk (walk f) (walk g) rfl).comp K = joinWalk (walk f) (walk g) rfl
  have aux (F G : CatFunctor arrow A) (e : F.obj true = G.obj false) (a : F.comp K = F) (b : G.comp K = G) :
      (joinWalk F G e).comp K = joinWalk F G e := by
    rw [join_map]
    generalize_proofs d
    revert d
    rw [a,b]
    intros
    rfl
  exact aux _ _ _ h k

theorem stable_id (K : CatFunctor A A) (x : A.Obj) (h : K.obj x = x) :
    stable K (A.id x) := by
  unfold stable
  rw [walk_map, K.map_id, h]

theorem stable_map (F : CatFunctor A B) (K : CatFunctor B B) (h : F.comp K = F)
    {x y} (f : A.Hom x y) : stable K (F.map f) := by
  unfold stable
  rw [← walk_map F, assocF, h]

namespace Action
variable (L : Action) (p : CatFunctor (L.T arrow) arrow)
    (pc : ∀ b, (L.cut b).comp p = constF _ arrow b)

include pc in
theorem endpoint (x : (L.T arrow).Obj) : (L.cut (p.obj x)).obj x = x := by
  rcases L.cut_obj x with h|h
  · have e : p.obj x = true := (congrArg p.obj h.symm).trans
      (congrArg (fun k => k.obj x) (pc true))
    rw [e]; exact h
  · have e : p.obj x = false := (congrArg p.obj h.symm).trans
      (congrArg (fun k => k.obj x) (pc false))
    rw [e]; exact h

theorem up (F : CatFunctor A arrow) {x y} (f : A.Hom x y) (h : F.obj x = true) :
    F.obj y = true := by
  have aux {a b : Bool} (e : Edge a b) : a = true → b = true := by
    cases e <;> simp
  exact aux (F.map f) h

theorem down (F : CatFunctor A arrow) {x y} (f : A.Hom x y) (h : F.obj y = false) :
    F.obj x = false := by
  have aux {a b : Bool} (e : Edge a b) : b = false → a = false := by
    cases e <;> simp
  exact aux (F.map f) h

include pc in
theorem side {x y} (f : (L.T arrow).Hom x y) :
    (p.obj x = true → stable (L.cut true) f) ∧
    (p.obj y = false → stable (L.cut false) f) := by
  let S : Closed (cartProd (L.T arrow) (L.T arrow)) :=
    { P := fun {a b} u =>
        (p.obj a.1 = true → p.obj a.2 = true → stable (L.cut true) u.1) ∧
        (p.obj b.1 = false → p.obj b.2 = false → stable (L.cut false) u.2)
      refl := by
        intro a
        constructor
        · intro h _
          apply stable_id
          rw [← h]
          exact L.endpoint p pc _
        · intro _ h
          apply stable_id
          rw [← h]
          exact L.endpoint p pc _
      trans := by
        intro a b c u v hu hv
        constructor
        · intro h k
          exact stable_comp _ _ _ (hu.1 h k) (hv.1 (up p u.1 h) (up p u.2 k))
        · intro h k
          exact stable_comp _ _ _ (hu.2 (down p v.1 h) (down p v.2 k)) (hv.2 h k) }
  have eq (b : Bool) (a : (L.T arrow).Obj) : p.obj ((L.cut b).obj a) = b :=
    congrArg (fun k => k.obj a) (pc b)
  suffices t : S.P ((pairF (CatFunctor.id _) (CatFunctor.id _)).map f) from
    ⟨fun h => t.1 h h, fun h => t.2 h h⟩
  apply L.diag
  · intro a b u
    constructor
    · intro _ h
      exact Bool.false_ne_true ((eq false a).symm.trans h) |>.elim
    · intro _ _
      exact stable_map _ _ (L.cut_cut false false) u
  · intro a b u
    constructor
    · intro _ _
      exact stable_map _ _ (L.cut_cut true true) u
    · intro h _
      exact Ne.symm Bool.false_ne_true ((eq true b).symm.trans h) |>.elim

theorem generate (S : Closed (L.T arrow))
    (cuts : ∀ (b : Bool) {x y} (f : (L.T arrow).Hom x y), S.P ((L.cut b).map f))
    (q : CatFunctor (L.T arrow) arrow)
    (qc : ∀ b, (L.cut b).comp q = q)
    (same : ∀ {x y} (f : (L.T arrow).Hom x y), q.obj x = q.obj y → S.P f)
    {x y} (f : (L.T arrow).Hom x y) : S.P f := by
  let R : Closed (cartProd (L.T arrow) (L.T arrow)) :=
    { P := fun {a b} u =>
        q.obj a.1 = q.obj a.2 → q.obj b.1 = q.obj b.2 ∧ (S.P u.1 ∨ S.P u.2)
      refl := fun a h => ⟨h, Or.inl (S.refl a.1)⟩
      trans := by
        intro a b c u v hu hv h
        obtain ⟨hb,hu'⟩ := hu h
        obtain ⟨hc,hv'⟩ := hv hb
        refine ⟨hc, ?_⟩
        cases e : (q.obj b.1 : Bool) with
        | false =>
          have l := same u.1 ((down q u.1 e).trans e.symm)
          have r := same u.2 ((down q u.2 (hb.symm.trans e)).trans (hb.symm.trans e).symm)
          exact hv'.imp (S.trans _ _ l) (S.trans _ _ r)
        | true =>
          have l := same v.1 (e.trans (up q v.1 e).symm)
          have r := same v.2 ((hb.symm.trans e).trans (up q v.2 (hb.symm.trans e)).symm)
          exact hu'.imp (fun t => S.trans _ _ t l) (fun t => S.trans _ _ t r) }
  have eq (b : Bool) (a : (L.T arrow).Obj) : q.obj ((L.cut b).obj a) = q.obj a :=
    congrArg (fun k => k.obj a) (qc b)
  have t := L.diag R (fun {_ b} u _ => ⟨(eq false b).symm, Or.inr (cuts false u)⟩)
    (fun {_ b} u _ => ⟨eq true b, Or.inl (cuts true u)⟩) f
  exact (t rfl).2.elim id id
end Action

variable (M : MonoidalBiclosedCat)

def act₁ (B : SmallCat) : Action where
  T A := M.tensor A B
  m f := M.tensorMap f (CatFunctor.id B)
  mid A := M.tensorMap_id A B
  mcomp f g := M.tensorMap_comp f g (CatFunctor.id B) (CatFunctor.id B)
  R := M.rHom B
  adj A C := M.rAdj A B C
  nat f g := M.rAdj_nat f g

def act₂ (A : SmallCat) : Action where
  T B := M.tensor A B
  m g := M.tensorMap (CatFunctor.id A) g
  mid B := M.tensorMap_id A B
  mcomp f g := M.tensorMap_comp (CatFunctor.id A) (CatFunctor.id A) f g
  R := M.lHom A
  adj B C := M.lAdj A B C
  nat f g := M.lAdj_nat f g

theorem unitExists : Nonempty M.unit.Obj := by
  by_contra h
  have empty (x : M.unit.Obj) : False := h ⟨x⟩
  let F : CatFunctor M.unit (M.lHom terminalCat M.unit) :=
    { obj := fun x => (empty x).elim
      map := fun {x _} _ => (empty x).elim
      map_id := fun x => (empty x).elim
      map_comp := fun {x _ _} _ _ => (empty x).elim }
  exact h ⟨((M.lAdj terminalCat M.unit M.unit).symm F).obj
    ((M.rightUnitor terminalCat).invFun.obj PUnit.unit)⟩

noncomputable def unitPoint := (unitExists M).some

noncomputable def bang (A : SmallCat) : CatFunctor A M.unit :=
  constF A M.unit (unitPoint M)

noncomputable def proj₁ (A B : SmallCat) : CatFunctor (M.tensor A B) A :=
  (M.tensorMap (CatFunctor.id A) (bang M B)).comp (M.rightUnitor A).toFun

noncomputable def proj₂ (A B : SmallCat) : CatFunctor (M.tensor A B) B :=
  (M.tensorMap (bang M A) (CatFunctor.id B)).comp (M.leftUnitor B).toFun

theorem proj₁_nat (f : CatFunctor A C) (g : CatFunctor B D) :
    (M.tensorMap f g).comp (proj₁ M C D) = (proj₁ M A B).comp f := by
  unfold proj₁
  rw [← assocF, ← M.tensorMap_comp, assocF, ← M.rightUnitor_nat, ← assocF,
    ← M.tensorMap_comp, uniqueUnit M (g.comp (bang M D)) ((bang M B).comp (CatFunctor.id _))]
  rfl

theorem proj₂_nat (f : CatFunctor A C) (g : CatFunctor B D) :
    (M.tensorMap f g).comp (proj₂ M C D) = (proj₂ M A B).comp g := by
  unfold proj₂
  rw [← assocF, ← M.tensorMap_comp, assocF, ← M.leftUnitor_nat, ← assocF,
    ← M.tensorMap_comp, uniqueUnit M (f.comp (bang M C)) ((bang M A).comp (CatFunctor.id _))]
  rfl

theorem square_gen (S : Closed (M.tensor arrow arrow))
    (h : ∀ (b : Bool) {x y} (f : (M.tensor arrow arrow).Hom x y),
      S.P (((act₁ M arrow).cut b).map f))
    (k : ∀ (b : Bool) {x y} (f : (M.tensor arrow arrow).Hom x y),
      S.P (((act₂ M arrow).cut b).map f))
    {x y} (f : (M.tensor arrow arrow).Hom x y) : S.P f := by
  let q := proj₂ M arrow arrow
  have pc (b : Bool) : ((act₂ M arrow).cut b).comp q = constF _ arrow b :=
    proj₂_nat M (CatFunctor.id _) (constF arrow arrow b)
  refine (act₁ M arrow).generate S h q
    (fun b => proj₂_nat M (constF arrow arrow b) (CatFunctor.id _)) ?_ f
  intro a d u e
  have t := (act₂ M arrow).side q pc u
  have st : stable ((act₂ M arrow).cut (q.obj a)) u := by
    cases z : (q.obj a : Bool) with
    | true => exact t.1 z
    | false => exact t.2 (e.symm.trans z)
  have aux (F : CatFunctor arrow (M.tensor arrow arrow)) :
      S.P ((((act₂ M arrow).cut (q.obj a))).map (F.map Edge.step)) :=
    k _ _
  have j : S.P (((walk u).comp ((act₂ M arrow).cut (q.obj a))).map Edge.step) :=
    aux (walk u)
  unfold stable at st
  exact (congrArg (fun F : CatFunctor arrow (M.tensor arrow arrow) => S.P (F.map Edge.step)) st).mp j

noncomputable def row (A : SmallCat) (b : B.Obj) : CatFunctor A (M.tensor A B) :=
  (M.rightUnitor A).invFun.comp (M.tensorMap (CatFunctor.id A) (constF M.unit B b))

noncomputable def col (a : A.Obj) (B : SmallCat) : CatFunctor B (M.tensor A B) :=
  (M.leftUnitor B).invFun.comp (M.tensorMap (constF M.unit A a) (CatFunctor.id B))

theorem row_cut (b : Bool) :
    (proj₁ M arrow arrow).comp (row M arrow (B := arrow) b) = (act₂ M arrow).cut b := by
  unfold proj₁ row
  rw [assocF, ← assocF (M.rightUnitor arrow).toFun, (M.rightUnitor arrow).left_inv]
  exact (M.tensorMap_comp (CatFunctor.id arrow) (CatFunctor.id arrow) (bang M arrow)
    (constF M.unit arrow b)).symm

theorem col_cut (b : Bool) :
    (proj₂ M arrow arrow).comp (col M (A := arrow) b arrow) = (act₁ M arrow).cut b := by
  unfold proj₂ col
  rw [assocF, ← assocF (M.leftUnitor arrow).toFun, (M.leftUnitor arrow).left_inv]
  exact (M.tensorMap_comp (bang M arrow) (constF M.unit arrow b)
    (CatFunctor.id arrow) (CatFunctor.id arrow)).symm

theorem square_ext (F G : CatFunctor (M.tensor arrow arrow) C)
    (r : ∀ b : arrow.Obj, (row M arrow (B := arrow) b).comp F = (row M arrow b).comp G)
    (c : ∀ a : arrow.Obj, (col M (A := arrow) a arrow).comp F = (col M a arrow).comp G) :
    F = G := by
  have hc (b : Bool) : ((act₁ M arrow).cut b).comp F = ((act₁ M arrow).cut b).comp G := by
    rw [← col_cut]
    exact congrArg (fun k => (proj₂ M arrow arrow).comp k) (c b)
  have hr (b : Bool) : ((act₂ M arrow).cut b).comp F = ((act₂ M arrow).cut b).comp G := by
    rw [← row_cut]
    exact congrArg (fun k => (proj₁ M arrow arrow).comp k) (r b)
  have obj (x : (M.tensor arrow arrow).Obj) : F.obj x = G.obj x := by
    have aux (b : Bool) (e : ((act₁ M arrow).cut b).obj x = x) : F.obj x = G.obj x :=
      (congrArg F.obj e.symm).trans ((congrArg (fun k => k.obj x) (hc b)).trans (congrArg G.obj e))
    exact ((act₁ M arrow).cut_obj x).elim (aux true) (aux false)
  let S : Closed (M.tensor arrow arrow) :=
    { P := fun u => (walk u).comp F = (walk u).comp G
      refl := by
        intro a
        rw [walk_map, walk_map, F.map_id, G.map_id, obj]
      trans := by
        intro a b d u v hu hv
        have aux (U V : CatFunctor arrow (M.tensor arrow arrow)) (e : U.obj true = V.obj false)
            (h : U.comp F = U.comp G) (k : V.comp F = V.comp G) :
            (joinWalk U V e).comp F = (joinWalk U V e).comp G := by
          rw [join_map, join_map]
          generalize_proofs z w
          revert z w
          rw [h,k]
          intros
          rfl
        exact aux (walk u) (walk v) rfl hu hv }
  have aux (K : CatFunctor (M.tensor arrow arrow) (M.tensor arrow arrow))
      (e : K.comp F = K.comp G) {x y} (f : (M.tensor arrow arrow).Hom x y) :
      S.P (K.map f) := by
    change (walk (K.map f)).comp F = (walk (K.map f)).comp G
    rw [← walk_map, assocF, e, ← assocF]
  apply walk_ext
  intro u
  have t := square_gen M S (fun b => aux _ (hc b)) (fun b => aux _ (hr b)) (u.map Edge.step)
  exact (congrArg (fun k : CatFunctor arrow (M.tensor arrow arrow) => k.comp F = k.comp G)
    (walk_eta u)).mp t

theorem inv_nat {X Y : SmallCat} (i : CatIso A X) (j : CatIso B Y)
    (F : CatFunctor A B) (G : CatFunctor X Y) (e : F.comp j.toFun = i.toFun.comp G) :
    i.invFun.comp F = G.comp j.invFun := by
  apply cancel i
  rw [← assocF, i.left_inv, ← assocF, ← e, assocF, j.left_inv]
  rfl

theorem const_post (a : A.Obj) (F : CatFunctor A B) :
    (constF C A a).comp F = constF C B (F.obj a) := by
  apply funExt
  · intro; rfl
  · intros; exact heq_of_eq (F.map_id a)

theorem row_nat (f : CatFunctor A C) (g : CatFunctor B D) (b : B.Obj) :
    (row M A b).comp (M.tensorMap f g) = f.comp (row M C (g.obj b)) := by
  unfold row
  rw [assocF, ← M.tensorMap_comp, const_post, ← assocF,
    ← inv_nat _ _ _ _ (M.rightUnitor_nat f), assocF, ← M.tensorMap_comp]
  rfl

theorem col_nat (f : CatFunctor A C) (g : CatFunctor B D) (a : A.Obj) :
    (col M a B).comp (M.tensorMap f g) = g.comp (col M (f.obj a) D) := by
  unfold col
  rw [assocF, ← M.tensorMap_comp, const_post, ← assocF,
    ← inv_nat _ _ _ _ (M.leftUnitor_nat g), assocF, ← M.tensorMap_comp]
  rfl

theorem grid_ext (F G : CatFunctor (M.tensor A B) C)
    (r : ∀ b : B.Obj, (row M A b).comp F = (row M A b).comp G)
    (c : ∀ a : A.Obj, (col M a B).comp F = (col M a B).comp G) : F = G := by
  apply tensor_ext M
  intro f g
  apply square_ext M
  · intro b
    rw [← assocF, ← assocF, row_nat, assocF, r, ← assocF]
  · intro a
    rw [← assocF, ← assocF, col_nat, assocF, c, ← assocF]

theorem fixedIso (X : SmallCat → SmallCat) (i : ∀ A, CatIso (X A) A)
    (T : ∀ A, CatFunctor (X A) (X A))
    (nat : ∀ {A B} (f : CatFunctor A B), ∃ g : CatFunctor (X A) (X B),
      g.comp (i B).toFun = (i A).toFun.comp f ∧ (T A).comp g = g.comp (T B))
    (A : SmallCat) : T A = CatFunctor.id _ := by
  let U := fun A => (i A).invFun.comp ((T A).comp (i A).toFun)
  have e : U A = CatFunctor.id _ := by
    apply fixed U
    intro B C f
    obtain ⟨g,h,k⟩ := nat f
    unfold U
    rw [assocF, assocF, ← h, ← assocF (T B), k, assocF, ← assocF, inv_nat _ _ _ _ h, assocF]
  have u := congrArg (fun z => ((i A).toFun.comp z).comp (i A).invFun) e
  unfold U at u
  rw [← assocF, (i A).left_inv] at u
  change ((T A).comp (i A).toFun).comp (i A).invFun =
    (i A).toFun.comp (i A).invFun at u
  rw [assocF, (i A).left_inv] at u
  exact u

theorem fixed₂ (T : ∀ A B, CatFunctor (M.tensor A B) (M.tensor A B))
    (nat : ∀ {A B C D} (f : CatFunctor A C) (g : CatFunctor B D),
      (T A B).comp (M.tensorMap f g) = (M.tensorMap f g).comp (T C D))
    (A B : SmallCat) : T A B = CatFunctor.id _ := by
  apply grid_ext M
  · intro b
    have e : T A M.unit = CatFunctor.id _ :=
      fixedIso (fun X => M.tensor X M.unit) M.rightUnitor (fun X => T X M.unit)
        (fun f => ⟨_, M.rightUnitor_nat f, nat _ _⟩) A
    unfold row
    rw [assocF, ← nat, e]
    rfl
  · intro a
    have e : T M.unit B = CatFunctor.id _ :=
      fixedIso (M.tensor M.unit) M.leftUnitor (T M.unit)
        (fun f => ⟨_, M.leftUnitor_nat f, nat _ _⟩) B
    unfold col
    rw [assocF, ← nat, e]
    rfl

def isoComp (i : CatIso A B) (j : CatIso B C) : CatIso A C where
  toFun := i.toFun.comp j.toFun
  invFun := j.invFun.comp i.invFun
  left_inv := by
    rw [assocF, ← assocF j.toFun, j.left_inv]
    exact i.left_inv
  right_inv := by
    rw [assocF, ← assocF i.invFun, i.right_inv]
    exact j.right_inv

def tensIso (i : CatIso A B) (j : CatIso C D) : CatIso (M.tensor A C) (M.tensor B D) where
  toFun := M.tensorMap i.toFun j.toFun
  invFun := M.tensorMap i.invFun j.invFun
  left_inv := by rw [← M.tensorMap_comp, i.left_inv, j.left_inv, M.tensorMap_id]
  right_inv := by rw [← M.tensorMap_comp, i.right_inv, j.right_inv, M.tensorMap_id]

def isoId (A : SmallCat) : CatIso A A :=
  ⟨CatFunctor.id _, CatFunctor.id _, rfl, rfl⟩

theorem tensorPoint (x : (M.tensor A B).Obj) :
    ∃ (f : CatFunctor M.unit A) (g : CatFunctor M.unit B) (t : (M.tensor M.unit M.unit).Obj),
      (M.tensorMap f g).obj t = x := by
  let P := fun y : (M.tensor A B).Obj =>
    ∃ (f : CatFunctor M.unit A) (g : CatFunctor M.unit B) (t : (M.tensor M.unit M.unit).Obj),
      (M.tensorMap f g).obj t = y
  let t := (M.leftUnitor M.unit).invFun.obj (unitPoint M)
  have e : Action.test P = constF _ Action.truth True := by
    apply grid_ext M
    · intro b
      apply funExt
      · intro a
        apply propext
        apply iff_true_intro
        refine ⟨constF _ _ a, constF _ _ b, (M.rightUnitor M.unit).invFun.obj (unitPoint M), ?_⟩
        have h := inv_nat _ _ _ _ (M.rightUnitor_nat (constF M.unit A a))
        have k := congrArg (fun z => z.comp (M.tensorMap (CatFunctor.id A) (constF M.unit B b))) h
        rw [assocF, ← M.tensorMap_comp] at k
        exact congrArg (fun z => z.obj (unitPoint M)) k
      · intros; rfl
    · intro a
      apply funExt
      · intro b
        apply propext
        apply iff_true_intro
        refine ⟨constF _ _ a, constF _ _ b, t, ?_⟩
        have h := inv_nat _ _ _ _ (M.leftUnitor_nat (constF M.unit B b))
        have k := congrArg (fun z => z.comp (M.tensorMap (constF M.unit A a) (CatFunctor.id B))) h
        rw [assocF, ← M.tensorMap_comp] at k
        exact congrArg (fun z => z.obj (unitPoint M)) k
      · intros; rfl
  exact Eq.mpr (congrArg (fun z => z.obj x) e : P x = True) trivial

theorem fixed₃ (T : ∀ A B C, CatFunctor (M.tensor (M.tensor A B) C) (M.tensor (M.tensor A B) C))
    (nat : ∀ {A B C D E F} (f : CatFunctor A D) (g : CatFunctor B E) (h : CatFunctor C F),
      (T A B C).comp (M.tensorMap (M.tensorMap f g) h) =
        (M.tensorMap (M.tensorMap f g) h).comp (T D E F))
    (A B C : SmallCat) : T A B C = CatFunctor.id _ := by
  apply grid_ext M
  · intro c
    let i := fun X Y => M.rightUnitor (M.tensor X Y)
    let U := fun X Y => (i X Y).invFun.comp ((T X Y M.unit).comp (i X Y).toFun)
    have e : U A B = CatFunctor.id _ := by
      apply fixed₂ M U
      intro X Y Z W f g
      have h : (M.tensorMap (M.tensorMap f g) (CatFunctor.id M.unit)).comp (i Z W).toFun =
          (i X Y).toFun.comp (M.tensorMap f g) := M.rightUnitor_nat _
      unfold U
      rw [assocF, assocF, ← h, ← assocF (T X Y M.unit), nat, assocF, ← assocF,
        inv_nat _ _ _ _ h, assocF]
    have t := congrArg (fun z => z.comp (i A B).invFun) e
    unfold U at t
    rw [assocF, assocF, (i A B).left_inv] at t
    have u : (i A B).invFun.comp (T A B M.unit) = (i A B).invFun := t
    unfold row
    rw [assocF, ← M.tensorMap_id A B, ← nat, ← assocF, M.tensorMap_id]
    exact congrArg (fun z => z.comp (M.tensorMap (CatFunctor.id _) (constF M.unit C c))) u
  · intro x
    let I := M.leftUnitor M.unit
    let j := fun X => isoComp (tensIso M I (isoId X)) (M.leftUnitor X)
    have e : T M.unit M.unit C = CatFunctor.id _ := by
      apply fixedIso (fun X => M.tensor (M.tensor M.unit M.unit) X) j (T M.unit M.unit)
      intro X Y f
      refine ⟨_, ?_, nat (CatFunctor.id M.unit) (CatFunctor.id M.unit) f⟩
      change (M.tensorMap _ f).comp ((M.tensorMap I.toFun (CatFunctor.id Y)).comp
        (M.leftUnitor Y).toFun) = ((M.tensorMap I.toFun (CatFunctor.id X)).comp
          (M.leftUnitor X).toFun).comp f
      rw [M.tensorMap_id, ← assocF, ← M.tensorMap_comp, assocF, ← M.leftUnitor_nat,
        ← assocF, ← M.tensorMap_comp]
      rfl
    obtain ⟨f,g,t,rfl⟩ := tensorPoint M x
    have h := col_nat M (M.tensorMap f g) (CatFunctor.id C) t
    change _ = col M ((M.tensorMap f g).obj t) C at h
    rw [← h, assocF, ← nat, e]
    rfl

theorem paste {X Y : SmallCat} {f : CatFunctor A B} {g : CatFunctor C D}
    {h : CatFunctor X Y} {a : CatFunctor A C} {b : CatFunctor B D}
    {c : CatFunctor C X} {d : CatFunctor D Y}
    (u : f.comp b = a.comp g) (v : g.comp d = c.comp h) :
    f.comp (b.comp d) = (a.comp c).comp h := by
  rw [← assocF, u, assocF, v, ← assocF]

theorem tensPaste {E F G H : SmallCat}
    {f : CatFunctor A B} {g : CatFunctor C D} {a : CatFunctor A C} {b : CatFunctor B D}
    {l : CatFunctor E F} {m : CatFunctor G H} {c : CatFunctor E G} {d : CatFunctor F H}
    (u : f.comp b = a.comp g) (v : l.comp d = c.comp m) :
    (M.tensorMap f l).comp (M.tensorMap b d) = (M.tensorMap a c).comp (M.tensorMap g m) := by
  rw [← M.tensorMap_comp, ← M.tensorMap_comp, u, v]

theorem idSq (f : CatFunctor A B) :
    f.comp (CatFunctor.id _) = (CatFunctor.id _).comp f := rfl

theorem constSq (f : CatFunctor A B) :
    (CatFunctor.id _).comp f = f.comp (CatFunctor.id _) := rfl

theorem unit_compare (X : SmallCat → SmallCat) (i : ∀ A, CatIso (X A) A)
    (F : ∀ A, CatFunctor (X A) A)
    (nat : ∀ {A B} (f : CatFunctor A B), ∃ g : CatFunctor (X A) (X B),
      g.comp (i B).toFun = (i A).toFun.comp f ∧ g.comp (F B) = (F A).comp f)
    (A : SmallCat) : F A = (i A).toFun := by
  apply cancel (isoComp (isoId A) (show CatIso A (X A) from
    ⟨(i A).invFun, (i A).toFun, (i A).right_inv, (i A).left_inv⟩))
  change (i A).invFun.comp (F A) = (i A).invFun.comp (i A).toFun
  rw [(i A).right_inv]
  apply fixed (fun B => (i B).invFun.comp (F B))
  intro B C f
  obtain ⟨g,u,v⟩ := nat f
  rw [assocF, ← v, ← assocF, inv_nat _ _ _ _ u, assocF]

variable (N : MonoidalBiclosedCat)

theorem strong (i : ∀ A B, CatIso (M.tensor A B) (N.tensor A B))
    (nat : ∀ {A B C D} (f : CatFunctor A C) (g : CatFunctor B D),
      (M.tensorMap f g).comp (i C D).toFun = (i A B).toFun.comp (N.tensorMap f g)) :
    Nonempty (StrongMonoidalIsoId M N) := by
  let j : CatIso M.unit N.unit := ⟨bang N _, bang M _, endo M _, endo N _⟩
  refine ⟨⟨j,i,nat,?_,?_,?_⟩⟩
  · let U := fun A B C => isoComp (M.assoc A B C)
      (isoComp (i A (M.tensor B C)) (tensIso N (isoId A) (i B C)))
    let V := fun A B C => isoComp (tensIso M (i A B) (isoId C))
      (isoComp (i (N.tensor A B) C) (N.assoc A B C))
    have e (A B C) : (U A B C).toFun.comp (V A B C).invFun = CatFunctor.id _ := by
      apply fixed₃ M (fun X Y Z => (U X Y Z).toFun.comp (V X Y Z).invFun)
      intro X Y Z D E F f g h
      have u := paste (M.assoc_nat f g h)
        (paste (nat f (M.tensorMap g h)) (tensPaste N (idSq f) (nat g h)))
      have v := paste (tensPaste M (nat f g) (idSq h))
        (paste (nat (N.tensorMap f g) h) (N.assoc_nat f g h))
      exact (paste u (inv_nat (V X Y Z) (V D E F) _ _ v).symm).symm
    intro A B C
    have t := congrArg (fun z => z.comp (V A B C).toFun) (e A B C)
    rw [assocF, (V A B C).right_inv] at t
    exact t
  · apply unit_compare _ M.leftUnitor
    intro A B f
    exact ⟨_, M.leftUnitor_nat f, paste (tensPaste M (constSq j.toFun) (idSq f))
      (paste (nat _ _) (N.leftUnitor_nat f))⟩
  · apply unit_compare _ M.rightUnitor
    intro A B f
    exact ⟨_, M.rightUnitor_nat f, paste (tensPaste M (idSq f) (constSq j.toFun))
      (paste (nat _ _) (N.rightUnitor_nat f))⟩

theorem fit (F : CatFunctor arrow B) {x y : B.Obj}
    (a : F.obj false = x) (b : F.obj true = y) :
    ∃ f : B.Hom x y, walk f = F := by
  subst x y
  exact ⟨_, walk_eta F⟩

theorem walk_inj {x y : B.Obj} {f g : B.Hom x y} (e : walk f = walk g) : f = g := by
  have t := congrArg (fun F : CatFunctor arrow B =>
    (⟨F.obj false, F.obj true, F.map Edge.step⟩ : Σ a b, B.Hom a b)) e
  change (⟨x,y,f⟩ : Σ a b, B.Hom a b) = ⟨x,y,g⟩ at t
  simpa using t

theorem liftTests {I : Type} (d : I → CatFunctor B C)
    (faith : ∀ {x y} (f g : B.Hom x y), (∀ i, (d i).map f = (d i).map g) → f = g)
    (r : I → CatFunctor A C) (o : A.Obj → B.Obj)
    (ho : ∀ x i, (d i).obj (o x) = (r i).obj x)
    (localLift : ∀ u : CatFunctor arrow A, ∃ v : CatFunctor arrow B,
      (∀ a, v.obj a = o (u.obj a)) ∧ ∀ i, v.comp (d i) = u.comp (r i)) :
    ∃ F : CatFunctor A B, F.obj = o ∧ ∀ i, F.comp (d i) = r i := by
  have ex (x y : A.Obj) (f : A.Hom x y) :
      ∃ g : B.Hom (o x) (o y), ∀ i, (walk g).comp (d i) = (walk f).comp (r i) := by
    obtain ⟨v,h,k⟩ := localLift (walk f)
    obtain ⟨g,e⟩ := fit v (x := o x) (y := o y) (h false) (h true)
    exact ⟨g, fun i => e.symm ▸ k i⟩
  choose m hm using ex
  have ident (x : A.Obj) : m x x (A.id x) = B.id (o x) := by
    apply faith
    intro i
    apply walk_inj
    have t := hm x x (A.id x) i
    rw [walk_map, walk_map, CatFunctor.map_id] at t
    rw [CatFunctor.map_id]
    exact t.trans (congrArg (fun z => walk (C.id z)) (ho x i).symm)
  have trans {x y z : A.Obj} (f : A.Hom x y) (g : A.Hom y z) :
      m x z (A.comp f g) = B.comp (m x y f) (m y z g) := by
    apply faith
    intro i
    apply walk_inj
    rw [← walk_map, ← walk_map, hm]
    have aux (U V : CatFunctor arrow A) (W Z : CatFunctor arrow B)
        (e : U.obj true = V.obj false) (l : W.obj true = Z.obj false)
        (a : W.comp (d i) = U.comp (r i)) (b : Z.comp (d i) = V.comp (r i)) :
        (joinWalk U V e).comp (r i) = (joinWalk W Z l).comp (d i) := by
      rw [join_map, join_map]
      generalize_proofs p q
      revert p q
      rw [a,b]
      intros
      rfl
    exact aux (walk f) (walk g) (walk (m x y f)) (walk (m y z g)) rfl rfl
      (hm _ _ _ i) (hm _ _ _ i)
  let F : CatFunctor A B := ⟨o, fun {x y} => m x y, ident, trans⟩
  refine ⟨F,rfl,fun i => ?_⟩
  apply walk_ext
  intro u
  have t : (walk (u.map Edge.step)).comp (F.comp (d i)) =
      (walk (u.map Edge.step)).comp (r i) := by
    rw [← assocF, walk_map]
    exact hm _ _ _ i
  exact (congrArg (fun v : CatFunctor arrow A => v.comp (F.comp (d i)) = v.comp (r i))
    (walk_eta u)).mp t

structure Frame (B : SmallCat) extends Action where
  line : ∀ X, B.Obj → CatFunctor X (T X)
  slice : ∀ X : SmallCat, X.Obj → CatFunctor B (T X)
  line_nat : ∀ {X Y} (f : CatFunctor X Y) (b : B.Obj),
    (line X b).comp (m f) = f.comp (line Y b)
  slice_nat : ∀ {X Y} (f : CatFunctor X Y) (x : X.Obj),
    (slice X x).comp (m f) = slice Y (f.obj x)
  cross : ∀ X x b, (line X b).obj x = (slice X x).obj b
  ext : ∀ {X Y} (F G : CatFunctor (T X) Y),
    (∀ b, (line X b).comp F = (line X b).comp G) →
    (∀ x, (slice X x).comp F = (slice X x).comp G) → F = G

namespace Frame
variable (L : Frame B)

def ev (C : SmallCat) : CatFunctor (L.T (L.R C)) C :=
  (L.adj _ C).symm (CatFunctor.id _)

def test (C : SmallCat) (b : B.Obj) := (L.line (L.R C) b).comp (L.ev C)

def value (C : SmallCat) (x : (L.R C).Obj) := (L.slice (L.R C) x).comp (L.ev C)

theorem back (F : CatFunctor A (L.R C)) :
    (L.adj A C).symm F = (L.m F).comp (L.ev C) := by
  apply (L.adj A C).injective
  unfold ev
  rw [L.nat, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

theorem ev_line (F : CatFunctor A (L.R C)) (b : B.Obj) :
    (L.line A b).comp ((L.adj A C).symm F) = F.comp (L.test C b) := by
  rw [L.back, ← assocF, L.line_nat]
  rfl

theorem ev_slice (F : CatFunctor A (L.R C)) (x : A.Obj) :
    (L.slice A x).comp ((L.adj A C).symm F) = L.value C (F.obj x) := by
  rw [L.back, ← assocF, L.slice_nat]
  rfl

theorem faithful {x y : (L.R C).Obj} (f g : (L.R C).Hom x y)
    (h : ∀ b, (L.test C b).map f = (L.test C b).map g) : f = g := by
  apply walk_inj
  apply (L.adj arrow C).symm.injective
  apply L.ext
  · intro b
    rw [L.ev_line, L.ev_line, walk_map, walk_map, h]
  · intro a
    rw [L.ev_slice, L.ev_slice]
    rfl

theorem val_inj {x y : (L.R C).Obj} (e : L.value C x = L.value C y) : x = y := by
  suffices t : constF terminalCat _ x = constF terminalCat _ y from
    congrArg (fun z => z.obj PUnit.unit) t
  apply (L.adj terminalCat C).symm.injective
  apply L.ext
  · intro b
    rw [L.ev_line, L.ev_line, const_post, const_post]
    have aux (z : (L.R C).Obj) : (L.test C b).obj z = (L.value C z).obj b :=
      congrArg (L.ev C).obj (L.cross _ z b)
    rw [aux, aux, e]
  · intro a
    rw [L.ev_slice, L.ev_slice]
    exact e

theorem assemble (r : B.Obj → CatFunctor A C) (c : A.Obj → CatFunctor B C)
    (loc : ∀ u : CatFunctor arrow A, ∃ F : CatFunctor (L.T arrow) C,
      (∀ b, (L.line arrow b).comp F = u.comp (r b)) ∧
      (∀ a, (L.slice arrow a).comp F = c (u.obj a))) :
    ∃ F : CatFunctor (L.T A) C, (∀ b, (L.line A b).comp F = r b) ∧
      (∀ a, (L.slice A a).comp F = c a) := by
  have localAdj (u : CatFunctor arrow A) : ∃ v : CatFunctor arrow (L.R C),
      (∀ b, v.comp (L.test C b) = u.comp (r b)) ∧ ∀ a, L.value C (v.obj a) = c (u.obj a) := by
    obtain ⟨F,h,k⟩ := loc u
    refine ⟨L.adj _ _ F, fun b => ?_, fun a => ?_⟩
    · rw [← L.ev_line, Equiv.symm_apply_apply, h]
    · rw [← L.ev_slice, Equiv.symm_apply_apply, k]
  have ex (x : A.Obj) : ∃ z : (L.R C).Obj, L.value C z = c x ∧
      ∀ b, (L.test C b).obj z = (r b).obj x := by
    obtain ⟨v,h,k⟩ := localAdj (constF arrow A x)
    exact ⟨v.obj false, k false, fun b => congrArg (fun z => z.obj false) (h b)⟩
  choose o ho using ex
  have t (u : CatFunctor arrow A) : ∃ v : CatFunctor arrow (L.R C),
      (∀ a, v.obj a = o (u.obj a)) ∧ ∀ b, v.comp (L.test C b) = u.comp (r b) := by
    obtain ⟨v,h,k⟩ := localAdj u
    exact ⟨v, fun a => L.val_inj ((k a).trans (ho _).1.symm), h⟩
  obtain ⟨F,p,q⟩ := liftTests (L.test C) L.faithful r o (fun x => (ho x).2) t
  refine ⟨(L.adj _ _).symm F, fun b => (L.ev_line F b).trans (q b), fun a => ?_⟩
  rw [L.ev_slice, p]
  exact (ho _).1
end Frame

theorem cross (a : A.Obj) (b : B.Obj) : (row M A b).obj a = (col M a B).obj b := by
  let t := unitPoint M
  let f := constF M.unit A a
  let g := constF M.unit B b
  have e : (row M M.unit t).obj t = (col M t M.unit).obj t := by
    have h := uniqueUnit M ((row M M.unit t).comp (M.rightUnitor M.unit).toFun)
      ((col M t M.unit).comp (M.rightUnitor M.unit).toFun)
    have k := congrArg (fun z => z.comp (M.rightUnitor M.unit).invFun) h
    rw [assocF, assocF, (M.rightUnitor M.unit).left_inv] at k
    exact congrArg (fun z => z.obj t) k
  exact (congrArg (fun z => z.obj t) (row_nat M f g t).symm).trans
    ((congrArg (M.tensorMap f g).obj e).trans (congrArg (fun z => z.obj t) (col_nat M f g t)))

noncomputable def horizontal (B : SmallCat) : Frame B where
  toAction := act₁ M B
  line X b := row M X b
  slice _ x := col M x B
  line_nat f b := row_nat M f (CatFunctor.id _) b
  slice_nat f a := col_nat M f (CatFunctor.id _) a
  cross _ a b := cross M a b
  ext := grid_ext M

noncomputable def vertical (A : SmallCat) : Frame A where
  toAction := act₂ M A
  line X a := col M a X
  slice _ b := row M A b
  line_nat g a := col_nat M (CatFunctor.id _) g a
  slice_nat g b := row_nat M (CatFunctor.id _) g b
  cross _ b a := (cross M a b).symm
  ext F G h k := grid_ext M F G k h

def Comparison (A B : SmallCat) (F : CatFunctor (M.tensor A B) (N.tensor A B)) : Prop :=
  (∀ b : B.Obj, (row M A b).comp F = row N A b) ∧
  (∀ a : A.Obj, (col M a B).comp F = col N a B)

theorem extendSquare (S : CatFunctor (M.tensor arrow arrow) (N.tensor arrow arrow))
    (h : Comparison M N arrow arrow S) (A B : SmallCat) :
    ∃ F, Comparison M N A B F := by
  apply (horizontal M B).assemble (C := N.tensor A B) (fun b => row N A b) (fun a => col N a B)
  intro u
  suffices t : ∃ F : CatFunctor (M.tensor arrow B) (N.tensor A B),
      (∀ a, (col M a B).comp F = col N (u.obj a) B) ∧
      (∀ b, (row M arrow b).comp F = u.comp (row N A b)) by
    obtain ⟨F,p,q⟩ := t
    exact ⟨F,q,p⟩
  apply (vertical M arrow).assemble (fun a => col N (u.obj a) B) (fun b => u.comp (row N A b))
  intro v
  refine ⟨S.comp (N.tensorMap u v), ?_, ?_⟩
  · intro a
    exact (congrArg (fun z => z.comp (N.tensorMap u v)) (h.2 a)).trans (col_nat N u v a)
  · intro b
    exact (congrArg (fun z => z.comp (N.tensorMap u v)) (h.1 b)).trans (row_nat N u v b)

theorem compare_inv (F : CatFunctor (M.tensor A B) (N.tensor A B))
    (G : CatFunctor (N.tensor A B) (M.tensor A B)) (h : Comparison M N A B F)
    (k : Comparison N M A B G) : F.comp G = CatFunctor.id _ := by
  apply grid_ext M
  · intro b; rw [← assocF, h.1, k.1]; rfl
  · intro a; rw [← assocF, h.2, k.2]; rfl

theorem fromSquare (S : CatFunctor (M.tensor arrow arrow) (N.tensor arrow arrow))
    (T : CatFunctor (N.tensor arrow arrow) (M.tensor arrow arrow))
    (h : Comparison M N arrow arrow S) (k : Comparison N M arrow arrow T) :
    Nonempty (StrongMonoidalIsoId M N) := by
  choose F hf using extendSquare M N S h
  choose G hg using extendSquare N M T k
  let i := fun A B => (⟨F A B, G A B, compare_inv M N _ _ (hf A B) (hg A B),
    compare_inv N M _ _ (hg A B) (hf A B)⟩ : CatIso (M.tensor A B) (N.tensor A B))
  apply strong M N i
  intro X Y Z W f g
  change (M.tensorMap f g).comp (F Z W) = (F X Y).comp (N.tensorMap f g)
  apply grid_ext M
  · intro b
    rw [← assocF, row_nat, assocF, (hf Z W).1, ← assocF (row M X b), (hf X Y).1, row_nat]
  · intro a
    rw [← assocF, col_nat, assocF, (hf Z W).2, ← assocF (col M a Y), (hf X Y).2, col_nat]

inductive Tile : Bool × Bool → Bool × Bool → Type
  | refl (a : Bool × Bool) : Tile a a
  | horiz (b : Bool) : Tile (false,b) (true,b)
  | vert (a : Bool) : Tile (a,false) (a,true)
  | hv : Tile (false,false) (true,true)
  | vh : Tile (false,false) (true,true)

def tileComp {p q r} (f : Tile p q) (g : Tile q r) : Tile p r := by
  cases f with
  | refl => exact g
  | horiz b =>
    cases g with
    | refl => exact .horiz b
    | vert => exact .hv
  | vert a =>
    cases g with
    | refl => exact .vert a
    | horiz => exact .vh
  | hv => cases g; exact .hv
  | vh => cases g; exact .vh

def box : SmallCat where
  Obj := Bool × Bool
  Hom := Tile
  id := .refl
  comp := tileComp
  id_comp := by intro x y f; rfl
  comp_id := by intro x y f; cases f <;> rfl
  comp_assoc := by
    intro w x y z f g h
    cases f with
    | refl => rfl
    | _ => cases g <;> cases h <;> rfl

def move {a b c d : A.Obj} (e : a = c) (h : b = d) (f : A.Hom a b) : A.Hom c d := by
  subst c d
  exact f

theorem walk_move {a b c d : A.Obj} (e : a = c) (h : b = d) (f : A.Hom a b) :
    walk (move e h f) = walk f := by
  subst c d
  rfl

noncomputable def corner (p : Bool × Bool) : (M.tensor arrow arrow).Obj :=
  (row M arrow (B := arrow) p.2).obj p.1

noncomputable def hor (b : Bool) :
    (M.tensor arrow arrow).Hom (corner M (false,b)) (corner M (true,b)) :=
  (row M arrow (B := arrow) b).map Edge.step

noncomputable def ver (a : Bool) :
    (M.tensor arrow arrow).Hom (corner M (a,false)) (corner M (a,true)) :=
  move (cross M (A := arrow) (B := arrow) a false).symm
    (cross M (A := arrow) (B := arrow) a true).symm
    ((col M (A := arrow) a arrow).map Edge.step)

noncomputable def realize {p q} (u : Tile p q) :
    (M.tensor arrow arrow).Hom (corner M p) (corner M q) := by
  cases u with
  | refl => exact (M.tensor arrow arrow).id _
  | horiz b => exact hor M b
  | vert a => exact ver M a
  | hv => exact (M.tensor arrow arrow).comp (hor M false) (ver M true)
  | vh => exact (M.tensor arrow arrow).comp (ver M false) (hor M true)

noncomputable def cover : CatFunctor box (M.tensor arrow arrow) where
  obj := corner M
  map := realize M
  map_id _ := rfl
  map_comp := by
    intro p q r f g
    change Tile p q at f
    change Tile q r at g
    cases f with
    | refl => exact ((M.tensor arrow arrow).id_comp _).symm
    | _ => cases g <;> first | rfl | exact ((M.tensor arrow arrow).comp_id _).symm

theorem proj_row (b : B.Obj) : (row M A b).comp (proj₁ M A B) = CatFunctor.id _ := by
  unfold row proj₁
  rw [assocF, ← assocF (M.tensorMap _ _), ← M.tensorMap_comp, endo M ((constF M.unit B b).comp (bang M B))]
  change (M.rightUnitor A).invFun.comp
    ((M.tensorMap (CatFunctor.id A) (CatFunctor.id M.unit)).comp (M.rightUnitor A).toFun) = _
  rw [M.tensorMap_id]
  exact (M.rightUnitor A).right_inv

theorem proj_col (a : A.Obj) : (col M a B).comp (proj₂ M A B) = CatFunctor.id _ := by
  unfold col proj₂
  rw [assocF, ← assocF (M.tensorMap _ _), ← M.tensorMap_comp, endo M ((constF M.unit A a).comp (bang M A))]
  change (M.leftUnitor B).invFun.comp
    ((M.tensorMap (CatFunctor.id M.unit) (CatFunctor.id B)).comp (M.leftUnitor B).toFun) = _
  rw [M.tensorMap_id]
  exact (M.leftUnitor B).right_inv

noncomputable def coords (x : (M.tensor arrow arrow).Obj) : Bool × Bool :=
  ((proj₁ M arrow arrow).obj x, (proj₂ M arrow arrow).obj x)

theorem coords_corner (p : Bool × Bool) : coords M (corner M p) = p := by
  apply Prod.ext
  · exact congrArg (fun z => z.obj p.1) (proj_row M (A := arrow) (B := arrow) p.2)
  · exact (congrArg (proj₂ M arrow arrow).obj (cross M (A := arrow) (B := arrow) p.1 p.2)).trans
      (congrArg (fun z => z.obj p.2) (proj_col M (A := arrow) (B := arrow) p.1))

theorem corner_coords (x : (M.tensor arrow arrow).Obj) : corner M (coords M x) = x := by
  have t := (act₂ M arrow).endpoint (proj₂ M arrow arrow)
    (fun b => proj₂_nat M (CatFunctor.id _) (constF arrow arrow b)) x
  exact (congrArg (fun z => z.obj x) (row_cut M ((proj₂ M arrow arrow).obj x))).trans t

theorem cov_h (b : Bool) : (walk (A := box) (Tile.horiz b)).comp (cover M) =
    row M arrow (B := arrow) b := by
  exact (walk_map (cover M) (x := (false,b)) (y := (true,b)) (Tile.horiz b)).trans
    (walk_eta (row M arrow (B := arrow) b))

theorem cov_v (a : Bool) : (walk (A := box) (Tile.vert a)).comp (cover M) =
    col M (A := arrow) a arrow := by
  refine (walk_map (cover M) (x := (a,false)) (y := (a,true)) (Tile.vert a)).trans ?_
  exact (walk_move (cross M (A := arrow) (B := arrow) a false).symm
    (cross M (A := arrow) (B := arrow) a true).symm
    ((col M (A := arrow) a arrow).map Edge.step)).trans (walk_eta _)

def Covered (K : CatFunctor A B) {x y} (f : B.Hom x y) : Prop :=
  ∃ u : CatFunctor arrow A, u.comp K = walk f

theorem coveredMap (K : CatFunctor A B) (H : CatFunctor C A) {x y} (f : C.Hom x y) :
    Covered K ((H.comp K).map f) := ⟨(walk f).comp H, walk_map (H.comp K) f⟩

def imageClosed (K : CatFunctor A B) (bij : Function.Bijective K.obj) : Closed B where
  P := Covered K
  refl := by
    intro x
    obtain ⟨a,rfl⟩ := bij.2 x
    exact ⟨walk (A.id a), (walk_map K _).trans (congrArg (fun u => walk u) (K.map_id a))⟩
  trans := by
    intro x y z f g h k
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := k
    have e : u.obj true = v.obj false := bij.1
      ((congrArg (fun a => a.obj true) hu).trans (congrArg (fun a => a.obj false) hv.symm))
    refine ⟨joinWalk u v e, ?_⟩
    rw [join_map]
    generalize_proofs p
    revert p
    rw [hu,hv]
    intro
    rfl

theorem cov_bij : Function.Bijective (cover M).obj :=
  ⟨Function.LeftInverse.injective (f := (cover M).obj) (g := coords M) (coords_corner M),
   Function.RightInverse.surjective (f := (cover M).obj) (g := coords M) (corner_coords M)⟩

theorem cov_full {x y} (f : (M.tensor arrow arrow).Hom x y) : Covered (cover M) f := by
  apply square_gen M (imageClosed (cover M) (cov_bij M))
  · intro b a d u
    have e : (act₁ M arrow).cut b =
        ((proj₂ M arrow arrow).comp (walk (A := box) (Tile.vert b))).comp (cover M) :=
      (col_cut M b).symm.trans (congrArg (fun k => (proj₂ M arrow arrow).comp k) (cov_v M b).symm)
    exact (congrArg (fun k => Covered (cover M) (k.map u)) e).mpr (coveredMap _ _ _)
  · intro b a d u
    have e : (act₂ M arrow).cut b =
        ((proj₁ M arrow arrow).comp (walk (A := box) (Tile.horiz b))).comp (cover M) :=
      (row_cut M b).symm.trans (congrArg (fun k => (proj₁ M arrow arrow).comp k) (cov_h M b).symm)
    exact (congrArg (fun k => Covered (cover M) (k.map u)) e).mpr (coveredMap _ _ _)

def Thin (A : SmallCat) := ∀ x y, Subsingleton (A.Hom x y)

def Faith (K : CatFunctor A B) := ∀ {x y} (f g : A.Hom x y), K.map f = K.map g → f = g

theorem cov_cases : Thin (M.tensor arrow arrow) ∨ Faith (cover M) := by
  by_cases e : (cover M).map Tile.hv = (cover M).map Tile.vh
  · left
    have eq {p q} (f g : box.Hom p q) : (cover M).map f = (cover M).map g := by
      change Tile p q at f g
      cases f <;> cases g <;> first | rfl | exact e | exact e.symm
    intro x y
    constructor
    intro f g
    obtain ⟨u,hu⟩ := cov_full M f
    obtain ⟨v,hv⟩ := cov_full M g
    have a : u.obj false = v.obj false := (cov_bij M).1
      ((congrArg (fun z => z.obj false) hu).trans (congrArg (fun z => z.obj false) hv.symm))
    have b : u.obj true = v.obj true := (cov_bij M).1
      ((congrArg (fun z => z.obj true) hu).trans (congrArg (fun z => z.obj true) hv.symm))
    obtain ⟨d,rfl⟩ := fit u a b
    apply walk_inj
    refine hu.symm.trans (Eq.trans ?_ hv)
    rw [walk_map, eq d (v.map Edge.step)]
    exact walk_eta (v.comp (cover M))
  · right
    intro p q f g h
    change Tile p q at f g
    cases f <;> cases g <;> first | rfl | exact (e h).elim | exact (e h.symm).elim

theorem cov_lift (u : CatFunctor arrow (M.tensor arrow arrow)) :
    ∃ v : CatFunctor arrow box, v.comp (cover M) = u ∧
      ∀ a, v.obj a = coords M (u.obj a) := by
  obtain ⟨v,h⟩ := cov_full M (u.map Edge.step)
  have e := h.trans (walk_eta u)
  exact ⟨v,e,fun a => (cov_bij M).1
    ((congrArg (fun z => z.obj a) e).trans (corner_coords M _).symm)⟩

theorem compare_cover (F : CatFunctor (M.tensor arrow arrow) (N.tensor arrow arrow))
    (h : (cover M).comp F = cover N) : Comparison M N arrow arrow F := by
  constructor
  · intro b
    exact (congrArg (fun z => z.comp F) (cov_h M b).symm).trans
      ((congrArg (fun z => (walk (A := box) (Tile.horiz b)).comp z) h).trans (cov_h N b))
  · intro a
    exact (congrArg (fun z => z.comp F) (cov_v M a).symm).trans
      ((congrArg (fun z => (walk (A := box) (Tile.vert a)).comp z) h).trans (cov_v N a))

theorem compare_faith (h : Faith (cover M)) :
    ∃ F, Comparison M N arrow arrow F := by
  obtain ⟨G,p,q⟩ := liftTests (fun _ : Unit => cover M) (fun f g t => h f g (t ()))
    (fun _ => CatFunctor.id (M.tensor arrow arrow)) (coords M) (fun x _ => corner_coords M x)
    (fun u => by obtain ⟨v,e,k⟩ := cov_lift M u; exact ⟨v,k,fun _ => e⟩)
  have t : (cover M).comp G = CatFunctor.id box := by
    apply funExt
    · intro x; change G.obj _ = _; rw [p]; exact coords_corner M _
    · intro x y f
      have aux (U V : CatFunctor box box) (e : U.comp (cover M) = V.comp (cover M)) :
          HEq (U.map f) (V.map f) := by
        have o : U.obj = V.obj := funext (fun z => (cov_bij M).1 (congrArg (fun k => k.obj z) e))
        cases U; cases V; simp only at o; cases o
        apply heq_of_eq
        apply h
        exact eq_of_heq ((show ∀ u v : CatFunctor box (M.tensor arrow arrow), u = v → HEq (u.map f) (v.map f) from fun _ _ he => by cases he; rfl) _ _ e)
      apply aux
      rw [assocF, q ()]
      rfl
  refine ⟨G.comp (cover N), compare_cover M N _ ?_⟩
  rw [← assocF, t]
  rfl

theorem thin_ext (h : Thin B) (F G : CatFunctor A B) (e : F.obj = G.obj) : F = G := by
  cases F with | mk o m i j =>
  cases G with | mk p n k l =>
  change o = p at e
  subst p
  have t : @m = @n := by funext x y f; exact (h _ _).elim _ _
  cases t
  rfl

theorem compare_thin (h : Thin (N.tensor arrow arrow)) :
    ∃ F, Comparison M N arrow arrow F := by
  let o := fun x => corner N (coords M x)
  obtain ⟨G,p,_⟩ := liftTests (C := terminalCat)
    (fun _ : Empty => constF (N.tensor arrow arrow) terminalCat PUnit.unit)
    (fun f g _ => (h _ _).elim f g) (fun _ => constF (M.tensor arrow arrow) terminalCat PUnit.unit)
    o (fun _ i => i.elim) (fun u => by
      obtain ⟨v,_,k⟩ := cov_lift M u
      exact ⟨v.comp (cover N), fun a => congrArg (corner N) (k a), fun i => i.elim⟩)
  refine ⟨G, compare_cover M N _ (thin_ext h _ _ ?_)⟩
  funext x
  change G.obj (corner M x) = corner N x
  rw [p]
  exact congrArg (corner N) (coords_corner M x)

theorem same_thin (e : Thin (M.tensor arrow arrow) ↔ Thin (N.tensor arrow arrow)) :
    Nonempty (StrongMonoidalIsoId M N) := by
  by_cases t : Thin (M.tensor arrow arrow)
  · obtain ⟨F,h⟩ := compare_thin M N (e.mp t)
    obtain ⟨G,k⟩ := compare_thin N M t
    exact fromSquare M N F G h k
  · obtain ⟨F,h⟩ := compare_faith M N ((cov_cases M).resolve_left t)
    obtain ⟨G,k⟩ := compare_faith N M ((cov_cases N).resolve_left (mt e.mpr t))
    exact fromSquare M N F G h k

theorem cartThin : Thin (cartProd arrow arrow) := by
  have u {x y : Bool} (f g : Edge x y) : f = g := by cases f <;> cases g <;> rfl
  intro x y
  exact ⟨fun f g => Prod.ext (u f.1 g.1) (u f.2 g.2)⟩

def stepTile {p q} (s : FunnyStep arrow arrow p q) : Tile p q := by
  cases s with
  | left f b =>
    change Edge _ _ at f
    cases f with
    | refl => exact .refl _
    | step => exact .horiz b
  | right a g =>
    change Edge _ _ at g
    cases g with
    | refl => exact .refl _
    | step => exact .vert a

def pathTile {p q} (u : FunnyPath arrow arrow p q) : Tile p q :=
  match u with
  | .nil => .refl _
  | .cons s xs => tileComp (stepTile s) (pathTile xs)

theorem path_append {p q r} (u : FunnyPath arrow arrow p q) (v : FunnyPath arrow arrow q r) :
    pathTile (u.append v) = tileComp (pathTile u) (pathTile v) := by
  induction u with
  | nil => rfl
  | cons s xs ih =>
    change tileComp (stepTile s) (pathTile (xs.append v)) = _
    rw [ih]
    exact (box.comp_assoc (stepTile s) (pathTile xs) (pathTile v)).symm

theorem path_rel {p q} (u v : FunnyPath arrow arrow p q) (h : FunnyRel arrow arrow u v) :
    pathTile u = pathTile v := by
  induction h with
  | id_left => rfl
  | id_right => rfl
  | comp_left f g b =>
    change Edge _ _ at f g
    cases f <;> cases g <;> rfl
  | comp_right a f g =>
    change Edge _ _ at f g
    cases f <;> cases g <;> rfl
  | append_left xs _ ih =>
    exact (path_append xs _).trans ((congrArg (tileComp (pathTile xs)) ih).trans
      (path_append xs _).symm)
  | append_right ys _ ih =>
    exact (path_append _ ys).trans ((congrArg (fun z => tileComp z (pathTile ys)) ih).trans
      (path_append _ ys).symm)

theorem funnyThick : ¬ Thin (funnyProd arrow arrow) := by
  intro h
  let f : FunnyPath arrow arrow (false,false) (true,true) :=
    .cons (@FunnyStep.left arrow arrow false true Edge.step false) (.cons (@FunnyStep.right arrow arrow true false true Edge.step) .nil)
  let g : FunnyPath arrow arrow (false,false) (true,true) :=
    .cons (@FunnyStep.right arrow arrow false false true Edge.step) (.cons (@FunnyStep.left arrow arrow false true Edge.step true) .nil)
  let evalTile : (funnyProd arrow arrow).Hom (false,false) (true,true) →
      Tile (false,false) (true,true) := Quot.lift pathTile path_rel
  have t : Tile.hv = Tile.vh := congrArg evalTile ((h _ _).elim (Quot.mk _ f) (Quot.mk _ g))
  cases t

end OMA.AuxStep

open OMA.AuxStep in
theorem OMA.solution : OMA.R_mo_425328_R1.H4 := by
  intro P Q hp hq M _
  by_cases t : Thin (M.tensor arrow arrow)
  · left
    apply same_thin
    rw [hp]
    exact iff_of_true t cartThin
  · right
    apply same_thin
    rw [hq]
    exact iff_of_false t funnyThick
