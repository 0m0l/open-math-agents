import OMAStatements.S_mo_468629
import Mathlib

-- Problem: mo-468629
-- Upstream: https://mathoverflow.net/questions/468629
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_468629
open OMA.S_mo_468629

variable {C D : SmallCat}

lemma adjCompact (a : Adjunction C D) (p : PreservesFilteredColimits a.R)
    (X : C.Obj) (h : IsCompact C X) : IsCompact D (a.L.obj X) := by
  intro F c hc
  obtain ⟨lift, eq⟩ := h _ _ (p F c hc)
  have inj {Y} {f g : D.Hom (a.L.obj X) Y} (e : a.toRight f = a.toRight g) : f = g := by
    rw [← a.left_inv f, ← a.left_inv g, e]
  constructor
  · intro f
    obtain ⟨i,g,hg⟩ := lift (a.toRight f)
    refine ⟨i,a.toLeft g,inj ?_⟩
    rw [a.nat_right]
    exact (congrArg (C.comp (a.R.map (c.ι i))) (a.right_inv (Y := F.obj i) g)).trans hg
  · intro i j f g e
    have t := congrArg a.toRight e
    rw [a.nat_right,a.nat_right] at t
    obtain ⟨k,u,v,w⟩ := eq i j _ _ t
    refine ⟨k,u,v,inj ?_⟩
    rw [a.nat_right,a.nat_right]
    exact w

lemma initial (X : C.Obj) (h : IsInitial C X) : IsCompact C X := by
  intro F c _
  have un {Y} (f g : C.Hom X Y) : f = g := by
    obtain ⟨_,u⟩ := h Y
    exact (u f).trans (u g).symm
  constructor
  · intro f
    exact ⟨F.I.base,(h _).choose,un _ _⟩
  · intro i j _ _ _
    obtain ⟨k,u,v⟩ := F.I.directed i j
    exact ⟨k,u,v,un _ _⟩

lemma retract (X Y : C.Obj) (h : IsCompact C Y) (r : IsRetract C X Y) :
    IsCompact C X := by
  obtain ⟨s,t,e⟩ := r
  intro F c hc
  obtain ⟨l,u⟩ := h F c hc
  constructor
  · intro f
    obtain ⟨i,g,w⟩ := l (C.comp f t)
    exact ⟨i,C.comp g s,by rw [C.comp_assoc,w,← C.comp_assoc,e,C.comp_id]⟩
  · intro i j f g w
    obtain ⟨k,a,b,q⟩ := u i j (C.comp f t) (C.comp g t) (by rw [C.comp_assoc,w,C.comp_assoc])
    refine ⟨k,a,b,?_⟩
    simpa only [← C.comp_assoc,e,C.comp_id] using congrArg (fun z => C.comp z s) q

lemma later {F : DirDiag C} {c : Cocone C F} (hc : IsColimit C F c)
    {X} (h : IsCompact C X) {i} (f g : C.Hom X (F.obj i))
    (e : C.comp (c.ι i) f = C.comp (c.ι i) g) :
    ∃ k, ∃ a : F.I.le i k, C.comp (F.map a) f = C.comp (F.map a) g := by
  obtain ⟨k,a,_,q⟩ := (h F c hc).2 i i f g e
  exact ⟨k,a,q⟩

lemma coeq (A B Q : C.Obj) (u v : C.Hom A B) (ha : IsCompact C A)
    (hb : IsCompact C B) (h : IsCoequalizer C A B Q u v) : IsCompact C Q := by
  obtain ⟨p,e,d⟩ := h
  have ext {Y} (f g : C.Hom Q Y) (w : C.comp f p = C.comp g p) : f = g := by
    obtain ⟨_,_,un⟩ := d Y (C.comp g p) (by rw [← C.comp_assoc,e,C.comp_assoc])
    exact (un f w).trans (un g rfl).symm
  intro F c hc
  constructor
  · intro f
    obtain ⟨i,g,q⟩ := (hb F c hc).1 (C.comp f p)
    obtain ⟨k,a,t⟩ := later hc ha (C.comp g u) (C.comp g v)
      (by rw [C.comp_assoc,C.comp_assoc,q,← C.comp_assoc,e,C.comp_assoc])
    obtain ⟨z,w,_⟩ := d _ (C.comp (F.map a) g) (by rw [← C.comp_assoc,← C.comp_assoc,t])
    exact ⟨k,z,ext _ _ (by rw [← C.comp_assoc,w,C.comp_assoc,c.comm,q])⟩
  · intro i j f g w
    obtain ⟨k,a,b,q⟩ := (hb F c hc).2 i j (C.comp f p) (C.comp g p)
      (by rw [C.comp_assoc,C.comp_assoc,w])
    exact ⟨k,a,b,ext _ _ (by rw [← C.comp_assoc,← C.comp_assoc,q])⟩

lemma pairCompact {A B P : C.Obj} (ha : IsCompact C A) (hb : IsCompact C B)
    (l : C.Hom A P) (r : C.Hom B P)
    (ext : ∀ {Y} (f g : C.Hom P Y), C.comp f l = C.comp g l →
      C.comp f r = C.comp g r → f = g)
    (desc : ∀ (F : DirDiag C) (c : Cocone C F), IsColimit C F c →
      ∀ (f : C.Hom P c.apex) (i) (x : C.Hom A (F.obj i)) (y : C.Hom B (F.obj i)),
      C.comp (c.ι i) x = C.comp f l → C.comp (c.ι i) y = C.comp f r →
      ∃ k, ∃ z : C.Hom P (F.obj k), C.comp (c.ι k) z = f) : IsCompact C P := by
  intro F c hc
  constructor
  · intro f
    obtain ⟨i,x,hx⟩ := (ha F c hc).1 (C.comp f l)
    obtain ⟨j,y,hy⟩ := (hb F c hc).1 (C.comp f r)
    obtain ⟨k,a,b⟩ := F.I.directed i j
    exact desc F c hc f k (C.comp (F.map a) x) (C.comp (F.map b) y)
      (by rw [C.comp_assoc,c.comm,hx]) (by rw [C.comp_assoc,c.comm,hy])
  · intro i j f g e
    obtain ⟨k,a,b,q⟩ := (ha F c hc).2 i j (C.comp f l) (C.comp g l)
      (by rw [C.comp_assoc,C.comp_assoc,e])
    obtain ⟨m,u,t⟩ := later hc hb (C.comp (F.map a) (C.comp f r))
      (C.comp (F.map b) (C.comp g r))
      (by simp only [C.comp_assoc,c.comm,e])
    refine ⟨m,F.I.le_trans a u,F.I.le_trans b u,ext _ _ ?_ ?_⟩
    · rw [F.map_comp a u,F.map_comp b u]
      simp only [← C.comp_assoc,q]
    · rw [F.map_comp a u,F.map_comp b u]
      simpa only [← C.comp_assoc] using t

lemma coprod (A B P : C.Obj) (ha : IsCompact C A) (hb : IsCompact C B)
    (h : IsBinaryCoproduct C A B P) : IsCompact C P := by
  obtain ⟨l,r,d⟩ := h
  apply pairCompact ha hb l r
  · intro Y f g a b
    obtain ⟨_,_,un⟩ := d Y (C.comp g l) (C.comp g r)
    exact (un f a b).trans (un g rfl rfl).symm
  · intro F c _ f i x y a b
    obtain ⟨z,⟨u,v⟩,_⟩ := d _ x y
    obtain ⟨_,_,un⟩ := d _ (C.comp f l) (C.comp f r)
    exact ⟨i,z,(un _ (by rw [← C.comp_assoc,u,a]) (by rw [← C.comp_assoc,v,b])).trans
      (un f rfl rfl).symm⟩

lemma pushout (A B K P : C.Obj) (u : C.Hom K A) (v : C.Hom K B)
    (ha : IsCompact C A) (hb : IsCompact C B) (hk : IsCompact C K)
    (h : IsPushout C A B K P u v) : IsCompact C P := by
  obtain ⟨l,r,e,d⟩ := h
  have ext {Y} (f g : C.Hom P Y) (a : C.comp f l = C.comp g l)
      (b : C.comp f r = C.comp g r) : f = g := by
    obtain ⟨_,_,un⟩ := d Y (C.comp g l) (C.comp g r) (by rw [← C.comp_assoc,e,C.comp_assoc])
    exact (un f a b).trans (un g rfl rfl).symm
  apply pairCompact ha hb l r ext
  intro F c hc f i x y a b
  obtain ⟨k,w,t⟩ := later hc hk (C.comp x u) (C.comp y v)
    (by rw [C.comp_assoc,C.comp_assoc,a,b,← C.comp_assoc,e,C.comp_assoc])
  obtain ⟨z,⟨s,p⟩,_⟩ := d _ (C.comp (F.map w) x) (C.comp (F.map w) y)
    (by rw [← C.comp_assoc,← C.comp_assoc,t])
  exact ⟨k,z,ext _ _ (by rw [← C.comp_assoc,s,C.comp_assoc,c.comm,a])
    (by rw [← C.comp_assoc,p,C.comp_assoc,c.comm,b])⟩

lemma characterization (a : Adjunction C D) (S : C.Obj → Prop)
    (p : PreservesFilteredColimits a.R) (h : ∀ G, S G → IsCompact C G)
    (gen : GeneratedByFilteredColimits D (FinColimClosure D (ImagePred a.L S)))
    (X : D.Obj) :
    IsCompact D X ↔ IsRetractOfClass D (FinColimClosure D (ImagePred a.L S)) X := by
  constructor
  · intro hx
    obtain ⟨F,c,t,rfl,hc⟩ := gen X
    obtain ⟨i,g,e⟩ := (hx F c hc).1 (D.id _)
    exact ⟨_,t i,g,c.ι i,e⟩
  · rintro ⟨Y,hy,r⟩
    apply retract X Y _ r
    clear r
    induction hy with
    | of_gen s =>
      obtain ⟨G,hg,rfl⟩ := s
      exact adjCompact a p _ (h G hg)
    | initial t => exact initial _ t
    | coprod _ _ t x y => exact coprod _ _ _ x y t
    | coeq _ _ t x y => exact coeq _ _ _ _ _ x y t
    | pushout _ _ _ t x y z => exact pushout _ _ _ _ _ _ x y z t

lemma unitCompact : IsCompact setCat PUnit := by
  intro F c hc
  have unique (f g : c.apex → Prop) (e : ∀ i x, f (c.ι i x) = g (c.ι i x)) : f = g := by
    let d : Cocone setCat F := ⟨Prop,fun i x => f (c.ι i x),by
      intro i j h
      exact congrArg (setCat.comp f) (c.comm h)⟩
    obtain ⟨_,_,u⟩ := hc d
    exact (u f (fun _ => rfl)).trans (u g (fun i => funext (fun x => (e i x).symm))).symm
  constructor
  · intro f
    have e := unique (fun z => ∃ i x, c.ι i x = z) (fun _ => True)
      (fun i x => propext (iff_true_intro ⟨i,x,rfl⟩))
    obtain ⟨i,x,h⟩ := (congrFun e (f PUnit.unit)).mpr trivial
    exact ⟨i,fun _ => x,funext (fun | PUnit.unit => h)⟩
  · intro i j f g e
    let p (l : F.I.Idx) (y : F.obj l) : Prop :=
      ∃ k, ∃ a : F.I.le i k, ∃ b : F.I.le l k, F.map a (f PUnit.unit) = F.map b y
    have comm {l m} (h : F.I.le l m) (y : F.obj l) : p m (F.map h y) = p l y := by
      apply propext
      constructor
      · rintro ⟨k,a,b,t⟩
        exact ⟨k,a,F.I.le_trans h b,t.trans (congrFun (F.map_comp h b) y).symm⟩
      · rintro ⟨k,a,b,t⟩
        obtain ⟨n,u,v⟩ := F.I.directed k m
        refine ⟨n,F.I.le_trans a u,v,?_⟩
        exact (congrFun (F.map_comp a u) _).trans ((congrArg (F.map u) t).trans
          ((congrFun (F.map_comp b u) y).symm.trans (congrFun (F.map_comp h v) y)))
    let d : Cocone setCat F := ⟨Prop,p,fun h => funext (comm h)⟩
    obtain ⟨z,hz,_⟩ := hc d
    have q : p j (g PUnit.unit) := by
      have w : z (c.ι j (g PUnit.unit)) = z (c.ι i (f PUnit.unit)) :=
        congrArg z (congrFun e PUnit.unit).symm
      exact (congrFun (hz j) (g PUnit.unit)).mp (w.mpr
        ((congrFun (hz i) (f PUnit.unit)).mpr ⟨i,F.I.le_refl i,F.I.le_refl i,rfl⟩))
    obtain ⟨k,a,b,t⟩ := q
    exact ⟨k,a,b,funext (fun | PUnit.unit => t)⟩

def chain : DirDiag setCat where
  I := ⟨Nat,(· ≤ ·),le_refl,fun a b => le_trans a b,0,
    fun i j => ⟨max i j,le_max_left _ _,le_max_right _ _⟩⟩
  obj := fun n => Fin (n+1)
  map := fun h x => ⟨x.val,Nat.lt_of_lt_of_le x.isLt (Nat.succ_le_succ h)⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def cone : Cocone setCat chain := ⟨Nat,fun _ x => x.val,fun _ => rfl⟩

lemma coneColim : IsColimit setCat chain cone := by
  intro d
  let m : Nat → d.apex := fun n => d.ι n (Fin.last n)
  refine ⟨m,?_,?_⟩
  · intro i
    funext x
    change Fin ((_ : Nat)+1) at x
    exact (congrFun (d.comm (i := x.val) (j := i) (Nat.le_of_lt_succ x.isLt))
      (Fin.last x.val)).symm
  · intro g h
    funext n
    exact congrFun (h n) (Fin.last n)

lemma natLarge : ¬ IsCompact setCat Nat := by
  intro h
  obtain ⟨i,g,e⟩ := (h chain cone coneColim).1 (fun n => n)
  let n : Nat := i
  let x : Fin (n+1) := g (n+1)
  have w : x.val = n+1 := congrFun e (n+1)
  exact (Nat.ne_of_lt x.isLt) w

lemma freeExt {X : Type} {Y : MonoidData} {f g : MonHom (freeMonObj X) Y}
    (h : ∀ x, f.toFun [x] = g.toFun [x]) : f = g := by
  have t : freeMonAdj.toRight (X := X) (Y := Y) f = freeMonAdj.toRight g := funext h
  exact (freeMonAdj.left_inv (X := X) (Y := Y) f).symm.trans
    ((congrArg freeMonAdj.toLeft t).trans (freeMonAdj.left_inv g))

lemma freeColim : IsColimit monCat (mapDirDiag freeMonAdj.L chain)
    (mapCocone freeMonAdj.L chain cone) := by
  intro d
  let s : Cocone setCat chain := {
    apex := MonoidData.Carrier d.apex
    ι := fun i x => (d.ι i).toFun [x]
    comm := by
      intro i j h
      funext x
      exact congrArg (fun z : MonHom _ _ => z.toFun [x]) (d.comm (i := i) (j := j) h) }
  obtain ⟨m,hm,un⟩ := coneColim s
  let z := freeMonAdj.toLeft (X := Nat) (Y := d.apex) m
  have ez (x : Nat) : z.toFun [x] = m x :=
    congrFun (freeMonAdj.right_inv (X := Nat) (Y := d.apex) m) x
  refine ⟨z,?_,?_⟩
  · intro i
    apply freeExt (X := chain.obj i) (Y := d.apex)
    intro x
    exact (ez (cone.ι i x)).trans (congrFun (hm i) x)
  · intro g hg
    apply freeExt (X := Nat) (Y := d.apex)
    have w : (fun x : Nat => g.toFun [x]) = m := by
      apply un
      intro i
      funext x
      exact congrArg (fun z : MonHom _ _ => z.toFun [x]) (hg i)
    intro x
    exact (congrFun w x).trans (ez x).symm

lemma freeLarge : ¬ IsCompact monCat (freeMonAdj.L.obj Nat) := by
  intro h
  obtain ⟨i,g,e⟩ := (h _ _ freeColim).1 (monCat.id _)
  let n : Nat := i
  let xs : List (Fin (n+1)) := g.toFun [n+1]
  have w : xs.map Fin.val = [n+1] :=
    congrArg (fun z : MonHom (freeMonObj Nat) (freeMonObj Nat) => z.toFun [n+1]) e
  obtain ⟨x,_,hx⟩ := List.mem_map.mp (show n+1 ∈ xs.map Fin.val by rw [w]; simp)
  exact (Nat.ne_of_lt x.isLt) hx

open CategoryTheory
namespace Bridge

def Index (I : DirectedPoset) := I.Idx

instance (I : DirectedPoset) : Preorder (Index I) where
  le := I.le
  le_refl := I.le_refl
  le_trans := fun _ _ _ a b => I.le_trans a b

instance (I : DirectedPoset) : IsFiltered (Index I) where
  nonempty := ⟨I.base⟩
  cocone_objs := by
    intro i j
    obtain ⟨k,a,b⟩ := I.directed i j
    exact ⟨k,homOfLE a,homOfLE b,trivial⟩
  cocone_maps := fun _ j _ _ => ⟨j,𝟙 j,Subsingleton.elim _ _⟩

def bundle (M : MonoidData) : MonCat.{0} :=
  letI : Monoid M.Carrier := {
    one := M.one
    mul := M.mul
    one_mul := M.one_mul
    mul_one := M.mul_one
    mul_assoc := M.mul_assoc }
  MonCat.of M.Carrier

def unpack (M : MonCat.{0}) : MonoidData :=
  ⟨M,1,(· * ·),one_mul,mul_one,mul_assoc⟩

def arrow {M N : MonoidData} (f : MonHom M N) : bundle M ⟶ bundle N :=
  MonCat.ofHom (X := bundle M) (Y := bundle N) (show bundle M →* bundle N from
    { toFun := f.toFun, map_one' := f.map_one, map_mul' := f.map_mul })

lemma ext {M N : MonoidData} {f g : MonHom M N} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f
  cases g
  congr
  exact funext h

variable (F : DirDiag monCat)

def diagram : Index F.I ⥤ MonCat.{0} where
  obj i := bundle (F.obj i)
  map h := arrow (F.map (leOfHom h))
  map_id i := congrArg (fun z : MonHom (F.obj i) (F.obj i) => arrow z) (F.map_id i)
  map_comp {i _j k} f g := congrArg (fun z : MonHom (F.obj i) (F.obj k) => arrow z)
    (F.map_comp (leOfHom f) (leOfHom g))

def bundledCone (c : Cocone monCat F) : Limits.Cocone (diagram F) where
  pt := bundle c.apex
  ι := {
    app := fun i => arrow (c.ι i)
    naturality := by
      intro i j h
      exact congrArg (fun z : MonHom (F.obj i) c.apex => arrow z) (c.comm (leOfHom h)) }

def pull (s : Limits.Cocone (diagram F)) : Cocone monCat F where
  apex := unpack s.pt
  ι i := ⟨fun x => s.ι.app i x, map_one (s.ι.app i).hom, map_mul (s.ι.app i).hom⟩
  comm := by
    intro i j h
    apply ext
    intro x
    exact ConcreteCategory.congr_hom (s.w (homOfLE (X := Index F.I) h)) x

def send {M : MonoidData} {N : MonCat.{0}} (f : MonHom M (unpack N)) : bundle M ⟶ N :=
  MonCat.ofHom (X := bundle M) (Y := N) (show bundle M →* N from
    { toFun := f.toFun, map_one' := f.map_one, map_mul' := f.map_mul })

noncomputable def universal (c : Cocone monCat F) (hc : IsColimit monCat F c) :
    Limits.IsColimit (bundledCone F c) where
  desc s := send (N := s.pt) (hc (pull F s)).choose
  fac s i := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg (fun z : MonHom (F.obj i) (unpack s.pt) => z.toFun x)
      ((hc (pull F s)).choose_spec.1 i)
  uniq s m hm := by
    let f : MonHom c.apex (unpack s.pt) := ⟨fun x => m x,map_one m.hom,map_mul m.hom⟩
    have e := (hc (pull F s)).choose_spec.2 f (fun i =>
      ext (fun x => ConcreteCategory.congr_hom (hm i) x))
    exact congrArg (fun z => send (N := s.pt) z) e

def sets (d : Cocone setCat (mapDirDiag freeMonAdj.R F)) :
    Limits.Cocone (diagram F ⋙ forget MonCat) where
  pt := d.apex
  ι := {
    app := fun i => TypeCat.ofHom (d.ι i)
    naturality := by
      intro i j h
      apply ConcreteCategory.hom_ext
      intro x
      exact congrFun (d.comm (i := i) (j := j) (leOfHom h)) x }

lemma preserves : PreservesFilteredColimits freeMonAdj.R := by
  intro G c hc d
  let t := Limits.isColimitOfPreserves (forget MonCat) (universal G c hc)
  let s := sets G d
  refine ⟨fun x => t.desc s x,?_,?_⟩
  · intro i
    funext x
    exact congrArg (fun z : (diagram G ⋙ forget MonCat).obj i ⟶ s.pt => z x) (t.fac s i)
  · intro g hg
    have e := t.uniq s (TypeCat.ofHom g) (by
      intro i
      apply ConcreteCategory.hom_ext
      intro x
      exact congrFun (hg i) x)
    funext x
    exact congrArg (fun z : ((forget MonCat).mapCocone (bundledCone G c)).pt ⟶ s.pt => z x) e

end Bridge
end OMA.Aux_mo_468629

open OMA.Aux_mo_468629

theorem OMA.solution : type_of% @OMA.S_mo_468629.main := by
  exact ⟨fun _ _ => adjCompact, fun _ => ⟨initial, coprod, coeq, pushout, retract⟩,
    fun _ _ => characterization, Bridge.preserves, unitCompact,
    adjCompact _ Bridge.preserves _ unitCompact, natLarge, freeLarge⟩
