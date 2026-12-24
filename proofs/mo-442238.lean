import OMAStatements.S_mo_442238
import Mathlib

-- Problem: mo-442238
-- Upstream: https://mathoverflow.net/questions/442238
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_442238
open OMA.S_mo_442238
variable {A B : SmallCat} {u : OMA.S_mo_442238.Functor A B} {b : B.Obj} {X Y Z : PSh A}

def Join (x y : CoendElem u X b) : Prop :=
  ∃ (c : A.Obj) (t : B.Hom b (u.obj c)) (f : A.Hom c x.obj) (g : A.Hom c y.obj),
    B.comp t (u.map f) = x.mor ∧ B.comp t (u.map g) = y.mor ∧
    X.map f x.val = X.map g y.val

lemma refinePair (H : CofilteredComma u b) {c d a : A.Obj}
    {s : B.Hom b (u.obj c)} {t : B.Hom b (u.obj d)}
    (f : A.Hom c a) (g : A.Hom d a)
    (e : B.comp s (u.map f) = B.comp t (u.map g)) :
    ∃ (w : A.Obj) (r : B.Hom b (u.obj w)) (i : A.Hom w c) (j : A.Hom w d),
      B.comp r (u.map i) = s ∧ B.comp r (u.map j) = t ∧ A.comp i f = A.comp j g := by
  obtain ⟨v,q,k,l,hk,hl⟩ := H.2.1 c d s t
  obtain ⟨w,r,h,eq,fac⟩ := H.2.2 v a q (A.comp k f) (A.comp l g) (by
    rw [u.map_comp, u.map_comp, ← B.assoc, ← B.assoc, hk, hl, e])
  exact ⟨w,r,A.comp h k,A.comp h l,by rw [u.map_comp, ← B.assoc, fac, hk],
    by rw [u.map_comp, ← B.assoc, fac, hl], by rw [A.assoc,A.assoc,eq]⟩

lemma swap {x y : CoendElem u X b} (h : Join x y) : Join y x := by
  obtain ⟨c,t,f,g,i,j,e⟩ := h
  exact ⟨c,t,g,f,j,i,e.symm⟩

lemma chain (H : CofilteredComma u b) {x y z : CoendElem u X b}
    (p : Join x y) (q : Join y z) : Join x z := by
  obtain ⟨c,s,f,g,hf,hg,e⟩ := p
  obtain ⟨d,t,k,l,hk,hl,a⟩ := q
  obtain ⟨w,r,i,j,hi,hj,eq⟩ := refinePair H g k (hg.trans hk.symm)
  refine ⟨w,r,A.comp i f,A.comp j l,by rw [u.map_comp, ← B.assoc, hi,hf],
    by rw [u.map_comp, ← B.assoc,hj,hl],?_⟩
  rw [X.map_comp,X.map_comp,e,← a,← X.map_comp,← X.map_comp,eq]

lemma joined (H : CofilteredComma u b) {x y : CoendElem u X b}
    (e : Quot.mk (CoendRel u X b) x = Quot.mk _ y) : Join x y := by
  let P : lanObj u X b → Prop := Quot.lift (Join x) (by
    intro v w h
    have j : Join v w := by
      cases h with
      | step g a t =>
        exact ⟨_,t,g,A.id _,rfl,by rw [u.map_id,B.comp_id],
          by exact (X.map_id _ _).symm⟩
    exact propext ⟨fun p => chain H p j, fun p => chain H p (swap j)⟩)
  change P (Quot.mk _ y)
  rw [← e]
  exact ⟨_,x.mor,A.id _,A.id _,by rw [u.map_id,B.comp_id],
    by rw [u.map_id,B.comp_id],rfl⟩

lemma sound {x y : CoendElem u X b} (h : Join x y) :
    Quot.mk (CoendRel u X b) x = Quot.mk _ y := by
  obtain ⟨c,t,f,g,i,j,e⟩ := h
  have p := Quot.sound (CoendRel.step (u := u) (X := X) f x.val t)
  have q := Quot.sound (CoendRel.step (u := u) (X := X) g y.val t)
  rw [i,e] at p
  rw [j] at q
  exact p.trans q.symm

lemma terminal (H : ∀ b, CofilteredComma u b) : PreservesTerminal u := by
  intro b
  obtain ⟨a,⟨t⟩⟩ := (H b).1
  refine ⟨⟨Quot.mk (CoendRel u (termPSh A) b) ⟨a,⟨⟩,t⟩⟩,?_⟩
  intro x y
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y =>
  obtain ⟨c,r,f,g,i,j⟩ := (H b).2.1 _ _ x.mor y.mor
  exact sound ⟨c,r,f,g,i,j,rfl⟩

lemma monos (H : ∀ b, CofilteredComma u b) : PreservesMonos u := by
  intro X Y m hm b x y
  induction x using Quot.ind with | _ x =>
  induction y using Quot.ind with | _ y =>
  intro e
  change Quot.mk (CoendRel u Y b) ⟨_,m.app _ x.val,x.mor⟩ =
    Quot.mk _ ⟨_,m.app _ y.val,y.mor⟩ at e
  obtain ⟨c,r,f,g,i,j,p⟩ := joined (H b) e
  refine sound ⟨c,r,f,g,i,j,hm c _ _ ?_⟩
  rw [m.naturality,m.naturality]
  exact p

lemma pulls (H : ∀ b, CofilteredComma u b) : PreservesPullbacks u := by
  intro X Y Z m n b
  constructor
  · intro x y
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    intro e
    have ex : Quot.mk (CoendRel u X b) ⟨_,x.val.val.1,x.mor⟩ =
        Quot.mk _ ⟨_,y.val.val.1,y.mor⟩ := congrArg (fun z => z.val.1) e
    have ey : Quot.mk (CoendRel u Y b) ⟨_,x.val.val.2,x.mor⟩ =
        Quot.mk _ ⟨_,y.val.val.2,y.mor⟩ := congrArg (fun z => z.val.2) e
    obtain ⟨c,s,f,g,hf,hg,p⟩ := joined (H b) ex
    obtain ⟨d,t,k,l,hk,hl,q⟩ := joined (H b) ey
    change X.map f x.val.val.1 = X.map g y.val.val.1 at p
    change Y.map k x.val.val.2 = Y.map l y.val.val.2 at q
    obtain ⟨w,r,i,j,hi,hj,eq⟩ := refinePair (H b) f k (hf.trans hk.symm)
    obtain ⟨v,a,h,eq',fac⟩ := (H b).2.2 w y.obj r (A.comp i g) (A.comp j l) (by
      rw [u.map_comp,u.map_comp,← B.assoc,← B.assoc,hi,hj,hg,hl])
    refine sound ⟨v,a,A.comp h (A.comp i f),A.comp h (A.comp i g),?_,?_,
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · rw [u.map_comp,← B.assoc,fac,u.map_comp,← B.assoc,hi,hf]
    · rw [u.map_comp,← B.assoc,fac,u.map_comp,← B.assoc,hi,hg]
    · change X.map (A.comp h (A.comp i f)) x.val.val.1 = X.map (A.comp h (A.comp i g)) y.val.val.1
      simp only [X.map_comp,p]
    · change Y.map (A.comp h (A.comp i f)) x.val.val.2 =
        Y.map (A.comp h (A.comp i g)) y.val.val.2
      rw [eq,eq',Y.map_comp,Y.map_comp,Y.map_comp,Y.map_comp,q]
  · rintro ⟨⟨x,y⟩,e⟩
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    change Quot.mk (CoendRel u Z b) ⟨_,m.app _ x.val,x.mor⟩ =
      Quot.mk _ ⟨_,n.app _ y.val,y.mor⟩ at e
    obtain ⟨c,r,f,g,i,j,p⟩ := joined (H b) e
    let z : (pullbackPSh m n).obj c := ⟨(X.map f x.val,Y.map g y.val),by
      change m.app c (X.map f x.val) = n.app c (Y.map g y.val)
      rw [m.naturality,n.naturality]
      exact p⟩
    refine ⟨Quot.mk (CoendRel u (pullbackPSh m n) b) ⟨c,z,r⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
    · have h := Quot.sound (CoendRel.step (u := u) (X := X) f x.val r)
      rw [i] at h
      exact h.symm
    · have h := Quot.sound (CoendRel.step (u := u) (X := Y) g y.val r)
      rw [j] at h
      exact h.symm

def rep (a : A.Obj) : PSh A where
  obj c := A.Hom c a
  map f g := A.comp f g
  map_id _ := A.id_comp
  map_comp := A.assoc

def forget (X : PSh A) : PShHom X (termPSh A) where
  app _ _ := ⟨⟩
  naturality _ _ := rfl

def readRep (u : OMA.S_mo_442238.Functor A B) (b : B.Obj) (a : A.Obj) :
    lanObj u (rep a) b → B.Hom b (u.obj a) :=
  Quot.lift (fun x => B.comp x.mor (u.map x.val)) (by
    intro x y e
    cases e with
    | step g v t =>
      change B.comp (B.comp t (u.map g)) (u.map v) = B.comp t (u.map (A.comp g v))
      exact (B.assoc t (u.map g) (u.map v)).trans (congrArg (B.comp t) (u.map_comp g v).symm))

lemma liftRep (P : PreservesPullbacks u) {a d : A.Obj}
    (m : PShHom (rep a) Z) (n : PShHom (rep d) Z)
    (s : B.Hom b (u.obj a)) (t : B.Hom b (u.obj d))
    (e : Quot.mk (CoendRel u Z b) ⟨a,m.app a (A.id a),s⟩ =
      Quot.mk _ ⟨d,n.app d (A.id d),t⟩) :
    ∃ (c : A.Obj) (r : B.Hom b (u.obj c)) (f : A.Hom c a) (g : A.Hom c d),
      B.comp r (u.map f) = s ∧ B.comp r (u.map g) = t ∧ m.app c f = n.app c g := by
  obtain ⟨q,h⟩ := (P _ _ _ m n b).2
    ⟨(Quot.mk (CoendRel u (rep a) b) ⟨a,A.id a,s⟩,
      Quot.mk (CoendRel u (rep d) b) ⟨d,A.id d,t⟩),e⟩
  induction q using Quot.ind with | _ q =>
  refine ⟨q.obj,q.mor,q.val.val.1,q.val.val.2,?_,?_,q.val.property⟩
  · have eq := congrArg (fun z => readRep u b a z.val.1) h
    change B.comp q.mor (u.map q.val.val.1) = B.comp s (u.map (A.id a)) at eq
    rwa [u.map_id,B.comp_id] at eq
  · have eq := congrArg (fun z => readRep u b d z.val.2) h
    change B.comp q.mor (u.map q.val.val.2) = B.comp t (u.map (A.id d)) at eq
    rwa [u.map_id,B.comp_id] at eq

def pairRep {a d : A.Obj} (f g : A.Hom a d) :
    PShHom (rep a) (pullbackPSh (forget (rep d)) (forget (rep d))) where
  app _ h := ⟨(A.comp h f,A.comp h g),rfl⟩
  naturality i h := Subtype.ext (Prod.ext (A.assoc i h f) (A.assoc i h g))

lemma repEq {a d : A.Obj} (s : B.Hom b (u.obj a)) (f : A.Hom a d) :
    Quot.mk (CoendRel u (rep d) b) ⟨a,A.comp (A.id a) f,s⟩ =
      Quot.mk _ ⟨d,A.id d,B.comp s (u.map f)⟩ := by
  rw [A.id_comp]
  have h := Quot.sound (CoendRel.step (u := u) (X := rep d) f (A.id d) s)
  change _ = Quot.mk (CoendRel u (rep d) b) ⟨a,A.comp f (A.id d),s⟩ at h
  rw [A.comp_id] at h
  exact h.symm

lemma converse (T : PreservesTerminal u) (P : PreservesPullbacks u) (b : B.Obj) :
    CofilteredComma u b := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨q⟩ := (T b).1
    induction q using Quot.ind with | _ q => exact ⟨q.obj,⟨q.mor⟩⟩
  · intro a d s t
    obtain ⟨c,r,f,g,i,j,_⟩ := liftRep P (forget (rep a)) (forget (rep d)) s t ((T b).2 _ _)
    exact ⟨c,r,f,g,i,j⟩
  · intro a d s f g e
    have eq : Quot.mk (CoendRel u (rep d) b) ⟨a,A.comp (A.id a) g,s⟩ =
        Quot.mk _ ⟨a,A.comp (A.id a) f,s⟩ := by
      rw [repEq,repEq,e]
    obtain ⟨c,r,h,k,i,_,p⟩ := liftRep P (pairRep f g) (pairRep f f) s s
      ((P _ _ _ (forget (rep d)) (forget (rep d)) b).1 _ _
        (Subtype.ext (Prod.ext rfl eq)))
    have p₁ : A.comp h f = A.comp k f := congrArg (fun z => z.val.1) p
    have p₂ : A.comp h g = A.comp k f := congrArg (fun z => z.val.2) p
    exact ⟨c,r,h,p₁.trans p₂.symm,i⟩

lemma finite (L : HasFiniteLimits A) (H : PreservesFiniteLimits L u) (b : B.Obj) :
    CofilteredComma u b := by
  refine ⟨⟨L.term,(H.1 b).1⟩,?_,?_⟩
  · intro a d s t
    obtain ⟨r,i,j⟩ := H.2.1 b a d s t
    exact ⟨_,r,L.fst a d,L.snd a d,i,j⟩
  · intro a d s f g e
    obtain ⟨r,i⟩ := H.2.2 b a d f g s e
    exact ⟨_,r,L.eqMor f g,L.eqCond f g,i⟩

def constS (X : PSh A) : SimpPSh A where
  level _ := X
  smap _ := pshId X
  smap_id _ _ _ := rfl
  smap_comp _ _ _ _ := rfl

def constM (m : PShHom X Y) : SimpPShHom (constS X) (constS Y) where
  lvl _ := m
  comm _ _ _ := rfl

lemma simpPull (H : ∀ b, CofilteredComma u b) : PreservesSimpPullbacks u :=
  fun _ _ _ m n i => pulls H _ _ _ (m.lvl i) (n.lvl i)

lemma simpMono (H : ∀ b, CofilteredComma u b) : PreservesSimpMonos u :=
  fun _ _ m h i => monos H _ _ (m.lvl i) (h i)

lemma catMono (H : PreservesCatPullbacks u) : PreservesCatMonos u := by
  intro x y m hm w f g e
  have p : IsCatPullback (A.id x) (A.id x) m m := by
    refine ⟨rfl,?_⟩
    intro v i j a
    obtain rfl := hm i j a
    refine ⟨i,A.comp_id i,A.comp_id i,?_⟩
    intro k h _
    exact (A.comp_id k).symm.trans h
  obtain ⟨_,i,j,_⟩ := (H _ _ _ _ p).2 f g e
  exact i.symm.trans j

lemma transfer (M : BousfieldAdjunctionData) {x y : M.C.Obj} (f : M.C.Hom x y) (z : M.D.Obj) :
    IsBijective (fun h : M.D.Hom (M.L.obj y) z => M.D.comp (M.L.map f) h) ↔
    IsBijective (fun h : M.C.Hom y (M.R.obj z) => M.C.comp f h) := by
  have inj {a : M.C.Obj} {i j : M.D.Hom (M.L.obj a) z} (e : M.adjTo i = M.adjTo j) :
      i = j := (M.left_inv i).symm.trans ((congrArg M.adjFrom e).trans (M.left_inv j))
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · intro i j e
      have h := hi (M.adjFrom i) (M.adjFrom j) (inj (by
        rw [M.nat_left,M.nat_left,M.right_inv,M.right_inv]
        exact e))
      exact (M.right_inv i).symm.trans ((congrArg M.adjTo h).trans (M.right_inv j))
    · intro i
      obtain ⟨j,h⟩ := hs (M.adjFrom i)
      exact ⟨M.adjTo j,(M.nat_left f j).symm.trans
        ((congrArg M.adjTo h).trans (M.right_inv i))⟩
  · rintro ⟨hi,hs⟩
    constructor
    · intro i j e
      exact inj (hi _ _ ((M.nat_left f i).symm.trans
        ((congrArg M.adjTo e).trans (M.nat_left f j))))
    · intro i
      obtain ⟨j,h⟩ := hs (M.adjTo i)
      exact ⟨M.adjFrom j,inj (by rw [M.nat_left,M.right_inv]; exact h)⟩

lemma localRight (M : BousfieldAdjunctionData)
    (H : ∀ {x y : M.C.Obj} (s : M.C.Hom x y),
      M.S₁ s → IsLocalEquiv (@M.S₂) (M.L.map s))
    (z : M.D.Obj) (hz : IsLocalObj (@M.S₂) z) : IsLocalObj (@M.S₁) (M.R.obj z) := by
  intro x y s hs
  exact (transfer M s z).mp (H s hs z hz)

def walkLimits : HasFiniteLimits walkArrowCat where
  term := true
  toTerm _ := ⟨Or.inr rfl⟩
  toTerm_uniq _ _ := rfl
  prod x y := x && y
  fst x y := ⟨by cases x <;> cases y <;> simp⟩
  snd x y := ⟨by cases x <;> cases y <;> simp⟩
  pair f g := ⟨by
    rcases f.down with a | a
    · exact Or.inl a
    rcases g.down with b | b
    · exact Or.inl b
    exact Or.inr (by rw [a,b]; rfl)⟩
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  pair_uniq _ := rfl
  eqObj {x _} _ _ := x
  eqMor {x _} _ _ := walkArrowCat.id x
  eqCond _ _ := rfl
  eqLift h _ := h
  eqLift_fac _ _ := rfl
  eqLift_uniq _ _ _ h := h

lemma walkPres : PreservesFiniteLimits walkLimits walkArrowToTerm := by
  exact ⟨fun _ => ⟨⟨⟨⟩⟩,fun _ _ => rfl⟩,fun _ _ _ _ _ => ⟨⟨⟩,rfl,rfl⟩,
    fun _ _ _ _ _ _ _ => ⟨⟨⟩,rfl⟩⟩

lemma discFail : ¬ PreservesTerminal discTwoToTerm := by
  let tag : lanObj discTwoToTerm (termPSh discTwoCat) PUnit.unit → Bool :=
    Quot.lift (fun x => x.obj) (by
      intro x y h
      cases h with
      | step f _ _ => exact f.down.symm)
  intro h
  have e := (h PUnit.unit).2
    (Quot.mk (CoendRel discTwoToTerm (termPSh discTwoCat) PUnit.unit) ⟨false,⟨⟩,⟨⟩⟩)
    (Quot.mk (CoendRel discTwoToTerm (termPSh discTwoCat) PUnit.unit) ⟨true,⟨⟩,⟨⟩⟩)
  have bad : false = true := congrArg tag e
  cases bad

end OMA.Aux_mo_442238

open OMA.S_mo_442238 OMA.Aux_mo_442238

theorem OMA.solution : type_of% @OMA.S_mo_442238.main := by
  refine ⟨?_,?_,⟨?_,?_,?_⟩,?_,?_,discFail,fun h => discFail (h 0)⟩
  · intro A B u
    exact ⟨⟨fun h => converse h.1 h.2,fun H => ⟨terminal H,pulls H⟩⟩,monos⟩
  · intro A B L u h
    have H := finite L h
    exact ⟨H,terminal H,pulls H,monos H⟩
  · intro A B u
    refine ⟨⟨?_,fun H => ⟨fun _ => terminal H,simpPull H⟩⟩,simpMono⟩
    rintro ⟨T,P⟩
    apply converse (u := u) (T 0)
    intro X Y Z m n
    exact P _ _ _ (constM m) (constM n) 0
  · intro C D F
    exact catMono
  · intro M
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro H x y s hs
      exact H s (fun _ hz => hz s hs)
    · intro H x y f hf z hz
      exact (transfer M f z).mpr (hf _ (localRight M H z hz))
    · intro H z hz
      exact localRight M H z hz
    · intro H x y s hs z hz
      exact (transfer M s z).mpr (H z hz s hs)
  · have H := finite walkLimits walkPres
    exact ⟨walkLimits,walkPres,fun _ => terminal H,simpPull H,simpMono H⟩
  · intro H
    obtain ⟨c,_,f,g,_,_⟩ := H.2.1 false true ⟨⟩ ⟨⟩
    have bad : false = true := f.down.symm.trans g.down
    cases bad
