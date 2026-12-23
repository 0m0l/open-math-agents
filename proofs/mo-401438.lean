import OMAStatements.S_mo_401438
import Mathlib.Tactic

open OMA.S_mo_401438

namespace OMA.P_mo_401438

variable {G H K : PointedGrpd}

lemma inv_unique {J : Grpd} {a b : J.Obj} (f : J.Hom a b) (g : J.Hom b a)
    (h : J.comp f g = J.id a) : J.inv f = g := by
  calc
    J.inv f = J.comp (J.inv f) (J.id a) := (J.comp_id _).symm
    _ = J.comp (J.inv f) (J.comp f g) := by rw [h]
    _ = g := by rw [← J.assoc, J.inv_comp, J.id_comp]

lemma inv_inv {J : Grpd} {a b : J.Obj} (f : J.Hom a b) : J.inv (J.inv f) = f :=
  inv_unique _ _ (J.inv_comp f)

def laxOp (G H : PointedGrpd) : LaxPointedHom G H ≃ OplaxPointedHom G H where
  toFun F := ⟨F.toGrpdFunctor, H.inv F.ptHom⟩
  invFun F := ⟨F.toGrpdFunctor, H.inv F.ptHom⟩
  left_inv F := by cases F; dsimp; congr 1; exact inv_inv _
  right_inv F := by cases F; dsimp; congr 1; exact inv_inv _

def laxStrong (G H : PointedGrpd) : LaxPointedHom G H ≃ StrongPointedHom G H where
  toFun F := ⟨F.toGrpdFunctor, F.ptHom, H.inv F.ptHom, H.comp_inv _, H.inv_comp _⟩
  invFun F := ⟨F.toGrpdFunctor, F.ptHom⟩
  left_inv F := by cases F; rfl
  right_inv F := by cases F; dsimp; congr 1; apply inv_unique; assumption

lemma strict_ext (F F' : StrictPointedHom G H)
    (ho : F.obj = F'.obj) (hm : HEq (@F.map) (@F'.map)) : F = F' := by
  cases F with
  | mk f hp =>
    cases F' with
    | mk f' hp' =>
      cases f
      cases f'
      cases ho
      cases hm
      rfl

lemma nat_ext {F F' : StrictPointedHom G H} (α β : StrictPointedNatIso F F')
    (h : α.app = β.app) : α = β := by
  cases α
  cases β
  cases h
  rfl

lemma bi_ext (F F' : BipointedFunctor G H K)
    (ho : F.obj = F'.obj) (hm : HEq (@F.map) (@F'.map)) : F = F' := by
  cases F
  cases F'
  cases ho
  cases hm
  rfl

lemma base_self {J : PointedGrpd} {a : J.Obj} (h : a = J.pt) :
    J.baseIso h h = J.id a := by cases h; rfl

lemma base_comp {J : PointedGrpd} {a b c : J.Obj}
    (ha : a = J.pt) (hb : b = J.pt) (hc : c = J.pt) :
    J.comp (J.baseIso ha hb) (J.baseIso hb hc) = J.baseIso ha hc := by
  cases ha; cases hb; cases hc
  exact J.id_comp _

def swapBi (F : BipointedFunctor G H K) : BipointedFunctor H G K where
  obj b a := F.obj a b
  map g f := F.map f g
  map_id b a := F.map_id a b
  map_comp g g' f f' := F.map_comp f f' g g'
  pt_left := F.pt_right
  pt_right := F.pt_left
  map_pt_left := F.map_pt_right
  map_pt_right := F.map_pt_left

def swapEquiv (G H K : PointedGrpd) : BipointedFunctor G H K ≃ BipointedFunctor H G K where
  toFun := swapBi
  invFun := swapBi
  left_inv F := by cases F; rfl
  right_inv F := by cases F; rfl

def slice (F : BipointedFunctor G H K) (a : G.Obj) : StrictPointedHom H K where
  obj := F.obj a
  map g := F.map (G.id a) g
  map_id := F.map_id a
  map_comp g g' := by rw [← F.map_comp, G.id_comp]
  map_pt := F.pt_right a

def sliceNat (F : BipointedFunctor G H K) {a a' : G.Obj} (f : G.Hom a a') :
    StrictPointedNatIso (slice F a) (slice F a') where
  app b := F.map f (H.id b)
  nat g := by
    change K.comp (F.map (G.id a) g) (F.map f _) = K.comp (F.map f _) (F.map (G.id a') g)
    rw [← F.map_comp, ← F.map_comp, G.id_comp, G.comp_id, H.id_comp, H.comp_id]
  app_pt := F.map_pt_right f

lemma map_heq {J L : Grpd} {o o' : J.Obj → L.Obj}
    {m : ∀ {a b}, J.Hom a b → L.Hom (o a) (o b)}
    {n : ∀ {a b}, J.Hom a b → L.Hom (o' a) (o' b)}
    (ho : o = o') (hm : ∀ a b (f : J.Hom a b), HEq (m f) (n f)) :
    HEq (@m) (@n) := by
  subst o'
  apply heq_of_eq
  funext a b f
  exact eq_of_heq (hm a b f)

lemma base_heq {J : PointedGrpd} {a b : J.Obj} (ha : a = J.pt) (hb : b = J.pt) :
    HEq (J.baseIso ha hb) (J.id J.pt) := by
  cases ha; cases hb; rfl

lemma slice_pt (F : BipointedFunctor G H K) :
    slice F G.pt = constPointedHom H K := by
  have ho : (slice F G.pt).obj = (constPointedHom H K).obj := funext F.pt_left
  apply strict_ext _ _ ho
  apply map_heq ho
  intro a b g
  change HEq (F.map (G.id G.pt) g) (K.id K.pt)
  rw [F.map_pt_left]
  exact base_heq _ _

def curryBi (F : BipointedFunctor G H K) : StrictPointedHom G (pointedHomGrpd H K) where
  obj := slice F
  map := sliceNat F
  map_id a := by
    apply nat_ext
    funext b
    exact F.map_id a b
  map_comp f f' := by
    apply nat_ext
    funext b
    change F.map (G.comp f f') (H.id b) = K.comp (F.map f _) (F.map f' _)
    rw [← F.map_comp, H.id_comp]
  map_pt := slice_pt F

lemma const_map (Q : StrictPointedHom H K) (h : Q = constPointedHom H K)
    {b b' : H.Obj} (g : H.Hom b b') :
    Q.map g = K.baseIso (congrArg (fun T : StrictPointedHom H K => T.obj b) h)
      (congrArg (fun T : StrictPointedHom H K => T.obj b') h) := by
  subst Q
  rfl

def uncurryBi (F : StrictPointedHom G (pointedHomGrpd H K)) : BipointedFunctor G H K where
  obj a b := (F.obj a).obj b
  map {a a' b b'} f g := K.comp ((F.map f).app b) ((F.obj a').map g)
  map_id a b := by
    rw [F.map_id]
    change K.comp (K.id _) ((F.obj a).map (H.id b)) = K.id _
    rw [(F.obj a).map_id, K.id_comp]
  map_comp f f' g g' := by
    rw [F.map_comp, (F.obj _).map_comp]
    change K.comp (K.comp ((F.map f).app _) ((F.map f').app _)) (K.comp _ _) = _
    simp only [K.assoc]
    rw [← K.assoc ((F.map f').app _) _, ← (F.map f').nat, K.assoc, ← K.assoc ((F.obj _).map g), ← K.assoc]
  pt_left b := congrArg (fun Q : StrictPointedHom H K => Q.obj b) F.map_pt
  pt_right a := (F.obj a).map_pt
  map_pt_left g := by
    rw [F.map_id]
    change K.comp (K.id _) ((F.obj G.pt).map g) = _
    rw [K.id_comp]
    exact const_map _ F.map_pt g
  map_pt_right f := by
    rw [(F.obj _).map_id, K.comp_id]
    exact (F.map f).app_pt

lemma nat_heq {S T S' T' : StrictPointedHom H K}
    {α : StrictPointedNatIso S T} {β : StrictPointedNatIso S' T'}
    (hs : S = S') (ht : T = T') (h : ∀ b, HEq (α.app b) (β.app b)) : HEq α β := by
  subst S'
  subst T'
  apply heq_of_eq
  apply nat_ext
  funext b
  exact eq_of_heq (h b)

lemma curry_uncurry_obj (F : StrictPointedHom G (pointedHomGrpd H K)) (a : G.Obj) :
    (curryBi (uncurryBi F)).obj a = F.obj a := by
  apply strict_ext
  · rfl
  · apply heq_of_eq
    funext b b' g
    change K.comp ((F.map (G.id a)).app b) ((F.obj a).map g) = (F.obj a).map g
    rw [F.map_id]
    exact K.id_comp _

def curryEquiv (G H K : PointedGrpd) :
    BipointedFunctor G H K ≃ StrictPointedHom G (pointedHomGrpd H K) where
  toFun := curryBi
  invFun := uncurryBi
  left_inv F := by
    apply bi_ext
    · rfl
    · apply heq_of_eq
      funext a a' b b' f g
      change K.comp (F.map f (H.id b)) (F.map (G.id a') g) = F.map f g
      rw [← F.map_comp, G.comp_id, H.id_comp]
  right_inv F := by
    have ho := funext (curry_uncurry_obj F)
    apply strict_ext _ _ ho
    apply map_heq ho
    intro a a' f
    apply nat_heq (curry_uncurry_obj F a) (curry_uncurry_obj F a')
    intro b
    apply heq_of_eq
    change K.comp ((F.map f).app b) ((F.obj a').map (H.id b)) = (F.map f).app b
    rw [(F.obj a').map_id, K.comp_id]

def s0Obj (G : PointedGrpd) (x : G.Obj) : s0Grpd.Obj → G.Obj
  | false => G.pt
  | true => x

def s0Fun (G : PointedGrpd) (x : G.Obj) : StrictPointedHom s0Grpd G where
  obj := s0Obj G x
  map {a b} f := by
    have h : a = b := f.down
    subst b
    exact G.id _
  map_id a := rfl
  map_comp {a b c} f g := by
    have hf : a = b := f.down
    have hg : b = c := g.down
    subst b
    subst c
    cases f
    cases g
    exact (G.id_comp _).symm
  map_pt := rfl

def s0Equiv (G : PointedGrpd) : StrictPointedHom s0Grpd G ≃ G.Obj where
  toFun F := F.obj true
  invFun := s0Fun G
  right_inv x := rfl
  left_inv F := by
    have ho : (s0Fun G (F.obj true)).obj = F.obj := by
      funext b
      cases b
      · exact F.map_pt.symm
      · rfl
    apply strict_ext _ _ ho
    apply map_heq ho
    intro a b f
    have h : a = b := f.down
    subst b
    have hf : f = s0Grpd.id a := by cases f; rfl
    rw [hf, F.map_id]
    change HEq (G.id (s0Obj G (F.obj true) a)) (G.id (F.obj a))
    rw [show s0Obj G (F.obj true) a = F.obj a from congrFun ho a]

end OMA.P_mo_401438

open OMA.P_mo_401438

theorem OMA.solution : type_of% @OMA.S_mo_401438.main := by
  refine ⟨fun G H => ⟨⟨laxOp G H⟩, ⟨laxStrong G H⟩⟩, fun G H K => ⟨⟨curryEquiv G H K⟩, ⟨swapEquiv G H K⟩⟩, ?_, ?_⟩
  · intro G K
    let e := (curryEquiv s0Grpd G K).trans (s0Equiv (pointedHomGrpd G K))
    exact ⟨⟨e⟩, ⟨(swapEquiv G s0Grpd K).trans e⟩, ⟨s0Equiv G⟩⟩
  · intro G H d F
    letI := d
    let obj (x : G.Obj) := if x = G.pt then H.pt else F.obj x
    let α (x : G.Obj) : H.Hom (F.obj x) (obj x) := by
      unfold obj
      split
      · rename_i h
        subst x
        exact F.ptInv
      · exact H.id _
    refine ⟨{ obj := obj, map := fun {a b} f => H.comp (H.inv (α a)) (H.comp (F.map f) (α b))
              map_id := ?_, map_comp := ?_, map_pt := by simp [obj] }, ⟨⟨α, ?_⟩⟩⟩
    · intro a
      rw [F.map_id, H.id_comp, H.inv_comp]
    · intro a b c f g
      rw [F.map_comp]
      simp only [H.assoc]
      rw [← H.assoc (α b), H.comp_inv, H.id_comp]
    · intro a b f
      dsimp
      rw [← H.assoc, H.comp_inv, H.id_comp]
