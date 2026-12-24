import OMAStatements.S_mo_366783
namespace OMA.S_mo_366783.D185
open OMA.S_mo_366783
universe u
theorem eK (C:TwoCat.{u}) {x y:C.Obj} {f g h:C.Hom x y} (e1:f=g) (e2:g=h) :
  C.vcomp (eqToTwoCell C e2) (eqToTwoCell C e1)=eqToTwoCell C (e1.trans e2):=by
 subst e1;subst e2;exact C.id2_vcomp _
theorem eF (C:TwoCat.{u}) {x y:C.Obj} {f:C.Hom x y} (e:f=f) :
  eqToTwoCell C e=C.id2 f:=rfl
theorem hE (C:TwoCat.{u}) {x y z:C.Obj} (k:C.Hom y z) {f g:C.Hom x y} (e:f=g) :
  C.hcomp (C.id2 k) (eqToTwoCell C e)=eqToTwoCell C (congrArg (C.comp1 k) e):=by
 subst e;exact C.hcomp_id2 k f
theorem iH (C:TwoCat.{u}) {x y:C.Obj} {f g:C.Hom x y} (e:f=g) :
  (eqToTwoIso C e).hom=eqToTwoCell C e:=by
 subst e;rfl
theorem eC (C:TwoCat.{u}) {x y:C.Obj} {f g h k:C.Hom x y} (e1:f=g) (e2:g=h)
  (r:C.TwoCell k f) :
  C.vcomp (eqToTwoCell C e2) (C.vcomp (eqToTwoCell C e1) r)=C.vcomp (eqToTwoCell C (e1.trans e2)) r:=by
 rw [← C.vassoc,eK]
theorem rA (C:TwoCat.{u}) {x y:C.Obj} {f0 f1 f2 f3 f4 f5 f6 f7:C.Hom x y}
  (b:C.TwoCell f6 f7) (c:C.TwoCell f5 f6) (d:C.TwoCell f4 f5) (e:C.TwoCell f3 f4)
  (z:C.TwoCell f2 f3) (w:C.TwoCell f1 f2) (r:C.TwoCell f0 f1) :
  C.vcomp b (C.vcomp c (C.vcomp d (C.vcomp e (C.vcomp z (C.vcomp w r))))) =
   C.vcomp (C.vcomp b (C.vcomp c (C.vcomp d (C.vcomp e (C.vcomp z w))))) r:=by
 simp only [C.vassoc]
def cv {x y:GpdC2.Obj} {f g:GpdC2.Hom x y} (c:GpdC2.TwoCell f g) (k:Fin x):Bool :=
 GpdC2Cell.val c k
theorem gv {m n:GpdC2.Obj} {u v:GpdC2.Hom m n} (c1 c2:GpdC2.TwoCell u v)
  (h:∀ k,cv c1 k=cv c2 k):c1=c2:=by
 revert c1 c2;intro c1 c2 h
 cases c1;cases c2;congr 1;funext k;exact h k
theorem fa2 (p:Fin 2→Prop) (h:∀ i (h:i < 2),p ⟨i,h⟩):∀ k,p k :=
 fun k=>h k.1 k.2
theorem fa8 (p:Fin 8→Prop) (h:∀ i (h:i < 8),p ⟨i,h⟩):∀ k,p k :=
 fun k=>h k.1 k.2
theorem ev {x y:GpdC2.Obj} {u v:GpdC2.Hom x y} (e:u=v) (k:Fin x) :
  cv (eqToTwoCell GpdC2 e) k=false:=by
 subst e;rfl
theorem vv {x y:GpdC2.Obj} {f g h:GpdC2.Hom x y} (β:GpdC2.TwoCell g h) (α:GpdC2.TwoCell f g) (k:Fin x) :
  cv (GpdC2.vcomp β α) k=xor (cv β k) (cv α k):=rfl
theorem hv {a b c:GpdC2.Obj} {g1 g2:GpdC2.Hom b c} {f1 f2:GpdC2.Hom a b}
  (β:GpdC2.TwoCell g1 g2) (α:GpdC2.TwoCell f1 f2) (k:Fin a) :
  cv (GpdC2.hcomp β α) k=xor (cv β (f1.fn k)) (if g1.act (f1.fn k) then cv α k else false):=rfl
theorem iv {x y:GpdC2.Obj} (f:GpdC2.Hom x y) (k:Fin x):cv (GpdC2.id2 f) k=false:=rfl
theorem mv {x y:GpdC2.Obj} {f g:GpdC2.Hom x y} (α:GpdC2.TwoCell f g) (k:Fin (C2GpdMonad.T.obj x)) :
  cv (C2GpdMonad.T.map2 α) k=cv α (finToIdx k):=rfl
def one:GpdC2.Obj:=(1:Nat)
def a1:GpdC2.Hom (C2GpdMonad.T.obj one) one:=(⟨fun _=>0,fun _=>true⟩:GpdC2Hom 2 1)
theorem a1u:GpdC2.id1 one=GpdC2.comp1 a1 (C2GpdMonad.η one):=by
 show GpdC2Hom.mk _ _=GpdC2Hom.mk _ _
 congr 1;funext i;apply Fin.ext
 have hi:i.val < 1:=i.isLt
 show i.val=0
 omega
theorem a1m:GpdC2.comp1 a1 (C2GpdMonad.T.map1 a1)=GpdC2.comp1 a1 (C2GpdMonad.μ one):=rfl
def gam:Fin 4→Bool:=fun k=>decide (k.val=3)
def ιc:TwoIso GpdC2 (GpdC2.id1 one) (GpdC2.comp1 a1 (C2GpdMonad.η one)) :=
  ⟨⟨a1u,fun _=>false⟩,⟨a1u.symm,fun _=>false⟩,
   gv _ _ (fun _=>rfl),gv _ _ (fun _=>rfl)⟩
def γc:TwoIso GpdC2 (GpdC2.comp1 a1 (C2GpdMonad.T.map1 a1)) (GpdC2.comp1 a1 (C2GpdMonad.μ one)) :=
  ⟨⟨a1m,gam⟩,⟨a1m.symm,gam⟩,
   gv _ _ (fun k=>Bool.xor_self _),gv _ _ (fun k=>Bool.xor_self _)⟩
def Pc:PseudoAlg C2GpdMonad where
 carrier:=one
 act:=a1
 ι:=ιc
 γ:=γc
 unit_coh:=by
  intro h1 h2
  apply gv;intro k
  revert k;apply fa2;decide
 assoc_coh:=by
  intro a Ta TTa μA TμA μTA pTop pBot
  apply gv;intro k
  simp only [pTop,pBot,vv,hv,ev,iv,mv]
  revert k;apply fa8;decide
theorem evi {x y:GpdC2.Obj} {u v:GpdC2.Hom x y} (e:u=v) (k:Fin x) :
  cv (eqToTwoIso GpdC2 e).hom k=false:=by
 subst e;rfl
theorem sγ (A:StrictAlg C2GpdMonad) (k:Fin (C2GpdMonad.T.obj (C2GpdMonad.T.obj A.toPseudoAlg.carrier))) :
  cv A.toPseudoAlg.γ.hom k=false:=evi A.mul_eq k
theorem hfa (A:StrictAlg C2GpdMonad) (E:PseudoAlgEquiv Pc (A.toPseudoAlg))
    (i:Fin one):E.toMor.mor.act i=true:=by
  have h:=congrArg (fun g=>GpdC2Hom.act g i) E.unit.hom.eq
  change true=(E.invMor.mor.act (E.toMor.mor.fn i) && E.toMor.mor.act i) at h
  revert h
  cases E.toMor.mor.act i
  · intro h;rw [Bool.and_false] at h;exact h.symm
  · intro _;rfl
theorem a3 {x y z:Bool} (h:(x && y)=(z && true)) (hy:y=true) (hz:z=true):x=true:=by
 subst hy hz;cases x<;>simp_all
def k0:Fin (C2GpdMonad.T.obj (C2GpdMonad.T.obj Pc.carrier)):=⟨0,by show (0:Nat) < 4;decide⟩
def k3:Fin (C2GpdMonad.T.obj (C2GpdMonad.T.obj Pc.carrier)):=⟨3,by show (3:Nat) < 4;decide⟩
def z0:Fin (C2GpdMonad.T.obj Pc.carrier):=⟨0,by show (0:Nat) < 2;decide⟩
def z1:Fin (C2GpdMonad.T.obj Pc.carrier):=⟨1,by show (1:Nat) < 2;decide⟩
theorem fC (t:Fin (C2GpdMonad.T.obj Pc.carrier)→Bool)
  (h0:t ((C2GpdMonad.μ Pc.carrier).fn k0)=xor (cv Pc.γ.hom k0)
   (xor (t ((C2GpdMonad.T.map1 Pc.act).fn k0)) (t (finToIdx k0))))
  (h3:t ((C2GpdMonad.μ Pc.carrier).fn k3)=xor (cv Pc.γ.hom k3)
   (xor (t ((C2GpdMonad.T.map1 Pc.act).fn k3)) (t (finToIdx k3)))):False:=by
 change t z0=xor false (xor (t z0) (t z0)) at h0
 change t z0=xor true (xor (t z1) (t z1)) at h3
 revert h0 h3
 cases t z0<;>cases t z1<;>decide
theorem nQ (A:StrictAlg C2GpdMonad) (E:PseudoAlgEquiv Pc (A.toPseudoAlg)):False:=by
  have hm:=E.toMor.mul_coh
  have h0:=congrArg (fun c=>cv c k0) hm
  have h3:=congrArg (fun c=>cv c k3) hm
  simp only [vv,hv,ev,iv,mv,sγ,ite_self,Bool.false_xor,Bool.xor_false] at h0 h3
  have hs:=E.toMor.structIso.hom.eq
  have ha:∀ k,A.act.act ((C2GpdMonad.T.map1 E.toMor.mor).fn k)=true:=fun k=>
    a3 (congrArg (fun g=>GpdC2Hom.act g k) hs) (hfa A E _) (hfa A E _)
  have g0:A.act.act (pairToFin false (A.act.fn ((C2GpdMonad.T.map1 E.toMor.mor).fn (finToIdx k0))))=true :=
    (congrArg (fun y=>A.act.act (pairToFin false y)) (congrArg (fun g=>GpdC2Hom.fn g (finToIdx k0)) hs)).trans (ha z0)
  have g3:A.act.act (pairToFin true (A.act.fn ((C2GpdMonad.T.map1 E.toMor.mor).fn (finToIdx k3))))=true :=
    (congrArg (fun y=>A.act.act (pairToFin true y)) (congrArg (fun g=>GpdC2Hom.fn g (finToIdx k3)) hs)).trans (ha z1)
  split at h0
  · split at h0
    · split at h3
      · split at h3
        · exact fC _ h0 h3
        · exact absurd g3 ‹_›
      · exact absurd (hfa A E _) ‹_›
    · exact absurd g0 ‹_›
  · exact absurd (hfa A E _) ‹_›
theorem nE {X Y:SmallCat} {F G:CatTwoCat.Hom X Y} (α β:CatTwoCat.TwoCell F G)
 (h:∀ a,α.down.app a=β.down.app a):α=β:=by
 rcases α with ⟨⟨a1,n1⟩⟩;rcases β with ⟨⟨a2,n2⟩⟩;cases funext h;rfl
def Pa:CatTwoCat.Hom (C2CatMonad.T.obj BZ2Cat) BZ2Cat:=⟨fun _=>(),fun f=>f.2,fun _=>rfl,fun _ _=>rfl⟩
def cs {X:SmallCat} {F G:CatTwoCat.Hom X BZ2Cat} (b:Bool) (h:∀ {x y} (f:X.Hom x y),G.down.map f=F.down.map f) :
 TwoIso CatTwoCat F G :=
 ⟨⟨fun _=>b,fun f=>by show xor _ b=xor b _;rw [h];cases b<;>cases F.down.map f<;>rfl⟩,
  ⟨fun _=>b,fun f=>by show xor _ b=xor b _;rw [h];cases b<;>cases F.down.map f<;>rfl⟩,
  nE _ _ fun _=>Bool.xor_self b,nE _ _ fun _=>Bool.xor_self b⟩
def PB:PseudoAlg C2CatMonad where
 carrier:=BZ2Cat
 act:=Pa
 ι:=cs true fun _=>rfl
 γ:=cs true fun _=>rfl
 unit_coh:=by intro _ _;exact nE _ _ fun _=>rfl
 assoc_coh:=by intro _ _ _ _ _ _ _ _;exact nE _ _ fun _=>rfl
def AS:StrictAlg C2CatMonad:=⟨BZ2Cat,Pa,rfl,rfl⟩
def tM:PseudoAlgMor PB (AS.toPseudoAlg) :=
 ⟨CatTwoCat.id1 _,cs true fun _=>rfl,nE _ _ fun _=>rfl,nE _ _ fun _=>rfl⟩
def iM:PseudoAlgMor (AS.toPseudoAlg) PB :=
 ⟨CatTwoCat.id1 _,cs true fun _=>rfl,nE _ _ fun _=>rfl,nE _ _ fun _=>rfl⟩
theorem mE {C D:TwoCat.{u}} (K:TwoFunctor C D) {x y:C.Obj} {f g:C.Hom x y} (e:f=g) :
 K.map2 (eqToTwoCell C e)=eqToTwoCell D (congrArg K.map1 e):=by subst e;exact K.map2_id f
theorem eM (C:TwoCat.{u}) {x y:C.Obj} {f g h k:C.Hom x y} (e1:f=g) (e2:h=k) (a:C.TwoCell g k)
 (b:C.TwoCell f h) (H:C.vcomp (eqToTwoCell C e2) b=C.vcomp a (eqToTwoCell C e1)) :
 b=C.vcomp (eqToTwoCell C e2.symm) (C.vcomp a (eqToTwoCell C e1)):=by
 subst e1 e2;rw [← H];exact ((C.id2_vcomp _).trans (C.id2_vcomp b)).symm
@[simp] theorem gl {C D:TwoCat.{u}} (e:StrictTwoIso C D) (a:C.Obj):e.2.obj (e.1.obj a)=a:=e.3 a
@[simp] theorem gr {C D:TwoCat.{u}} (e:StrictTwoIso C D) (a:D.Obj):e.1.obj (e.2.obj a)=a:=e.4 a
def cF {C D E:TwoCat.{u}} (K:TwoFunctor C D) (L:TwoFunctor D E):TwoFunctor C E where
 obj a:=L.obj (K.obj a)
 map1 f:=L.map1 (K.map1 f)
 map1_id a:=by rw [K.map1_id,L.map1_id]
 map1_comp g f:=by rw [K.map1_comp,L.map1_comp]
 map2 α:=L.map2 (K.map2 α)
 map2_id f:=by rw [K.map2_id,L.map2_id]
 map2_vcomp β α:=by rw [K.map2_vcomp,L.map2_vcomp]
 map2_hcomp β α:=by
  show E.vcomp _ (L.map2 _)=_
  rw [eM D _ _ _ _ (K.map2_hcomp β α),L.map2_vcomp,L.map2_vcomp,mE,mE,← E.vassoc,eK,← E.vassoc,
   eM E _ _ _ _ (L.map2_hcomp _ _),← E.vassoc,← E.vassoc,eK,E.vassoc,E.vassoc,eK]
  exact E.id2_vcomp _
section
variable (C:TwoCat.{u}) {a b c a' b' c':C.Obj}
theorem c1 {g:C.Hom b c} {g':C.Hom b' c'} {f:C.Hom a b}
 {f':C.Hom a' b'} (hg:HEq g g') (hf:HEq f f') (ha:a=a':=by simp) (hb:b=b':=by simp) (hc:c=c':=by simp) :
 HEq (C.comp1 g f) (C.comp1 g' f'):=by subst ha hb hc;cases hg;cases hf;rfl
theorem v1 {f g h:C.Hom a b} {f' g' h':C.Hom a' b'} (hf:HEq f f')
 (hg:HEq g g') (hh:HEq h h') {β:C.TwoCell g h} {β':C.TwoCell g' h'} {α:C.TwoCell f g}
 {α':C.TwoCell f' g'} (hβ:HEq β β') (hα:HEq α α') (ha:a=a':=by simp) (hb:b=b':=by simp) :
 HEq (C.vcomp β α) (C.vcomp β' α'):=by subst ha hb;cases hf;cases hg;cases hh;cases hβ;cases hα;rfl
theorem h1 {g1 g2:C.Hom b c} {g1' g2':C.Hom b' c'}
 {f1 f2:C.Hom a b} {f1' f2':C.Hom a' b'} (p1:HEq g1 g1') (p2:HEq g2 g2') (p3:HEq f1 f1')
 (p4:HEq f2 f2') {β:C.TwoCell g1 g2} {β':C.TwoCell g1' g2'} {α:C.TwoCell f1 f2}
 {α':C.TwoCell f1' f2'} (hβ:HEq β β') (hα:HEq α α') (ha:a=a':=by simp) (hb:b=b':=by simp) (hc:c=c':=by simp) :
 HEq (C.hcomp β α) (C.hcomp β' α'):=by
 subst ha hb hc;cases p1;cases p2;cases p3;cases p4;cases hβ;cases hα;rfl
theorem i1 {f:C.Hom a b} {f':C.Hom a' b'} (hf:HEq f f')
 (ha:a=a':=by simp) (hb:b=b':=by simp) :
 HEq (C.id2 f) (C.id2 f'):=by subst ha hb;cases hf;rfl
end
theorem eL (C:TwoCat.{u}) {a b:C.Obj} {f g h:C.Hom a b} (e:g=h) (β:C.TwoCell f g) :
 HEq (C.vcomp (eqToTwoCell C e) β) β:=by subst e;exact heq_of_eq (C.id2_vcomp β)
theorem eR (C:TwoCat.{u}) {a b:C.Obj} {f g h:C.Hom a b} (e:f=g) (β:C.TwoCell g h) :
 HEq (C.vcomp β (eqToTwoCell C e)) β:=by subst e;exact heq_of_eq (C.vcomp_id2 β)
theorem kh {C D:TwoCat.{u}} (K:TwoFunctor C D) {a b c:C.Obj} {g1 g2:C.Hom b c} {f1 f2:C.Hom a b}
 (β:C.TwoCell g1 g2) (α:C.TwoCell f1 f2):HEq (K.map2 (C.hcomp β α)) (D.hcomp (K.map2 β) (K.map2 α)):=by
 have h:=eL D (K.map1_comp g2 f2) (K.map2 (C.hcomp β α))
 rw [K.map2_hcomp β α] at h;exact h.symm.trans (eR D _ _)
def cD (D:TwoCat.{u}) {a a' b:D.Obj} (h:a'=a) (x:D.Hom a' b):D.Hom a b:=h▸x
theorem cH (D:TwoCat.{u}) {a a' b:D.Obj} (h:a'=a) (x:D.Hom a' b):HEq (cD D h x) x:=by subst h;rfl
section
variable {C D:TwoCat.{u}} (K:TwoFunctor C D) {a b a' b':C.Obj}
theorem k1 {f:C.Hom a b} {f':C.Hom a' b'}
 (h:HEq f f') (ha:a=a':=by simp) (hb:b=b':=by simp) :
 HEq (K.map1 f) (K.map1 f'):=by subst ha hb;cases h;rfl
theorem k2 {f g:C.Hom a b} {f' g':C.Hom a' b'}
 (hf:HEq f f') (hg:HEq g g') {α:C.TwoCell f g} {α':C.TwoCell f' g'} (h:HEq α α')
 (ha:a=a':=by simp) (hb:b=b':=by simp) :
 HEq (K.map2 α) (K.map2 α'):=by subst ha hb;cases hf;cases hg;cases h;rfl
end
theorem hη {C:TwoCat.{u}} (S:TwoMonad C) {x y:C.Obj} (h:x=y):HEq (S.η x) (S.η y):=by subst h;rfl
theorem hμ {C:TwoCat.{u}} (S:TwoMonad C) {x y:C.Obj} (h:x=y):HEq (S.μ x) (S.μ y):=by subst h;rfl
theorem st {C:TwoCat.{u}} {a b:C.Obj} {f f' g g':C.Hom a b} {e1:f=f'} {e2:g=g'} {X:C.TwoCell f g}
 {Y:C.TwoCell f' g'} (H:C.vcomp (eqToTwoCell C e2) X=C.vcomp Y (eqToTwoCell C e1)):HEq X Y :=
 (eL C e2 X).symm.trans ((heq_of_eq H).trans (eR C e1 Y))
theorem br {C D:TwoCat.{u}} (K:TwoFunctor C D) {a b c:C.Obj} {g1 g2:C.Hom b c} (k:C.Hom a b)
 (β:C.TwoCell g1 g2):HEq (D.hcomp (K.map2 β) (D.id2 (K.map1 k))) (K.map2 (C.hcomp β (C.id2 k))):=by
 rw [← K.map2_id];exact (kh K β _).symm
theorem bL {C D:TwoCat.{u}} (K:TwoFunctor C D) {a b c:C.Obj} {f1 f2:C.Hom a b} (k:C.Hom b c)
 (α:C.TwoCell f1 f2):HEq (K.map2 (C.hcomp (C.id2 k) α)) (D.hcomp (D.id2 (K.map1 k)) (K.map2 α)):=by
 rw [← K.map2_id];exact kh K _ α
section
variable {C D:TwoCat.{u}} (e:StrictTwoIso C D) (S:TwoMonad C)
def Tp:TwoFunctor D D:=cF e.2 (cF S.T e.1)
@[simp] theorem to (d:D.Obj):(Tp e S).obj d=e.1.obj (S.T.obj (e.2.obj d)):=rfl
def ηp (d:D.Obj):D.Hom d ((Tp e S).obj d):=cD D (e.4 d) (e.1.map1 (S.η (e.2.obj d)))
def μp (d:D.Obj):D.Hom ((Tp e S).obj ((Tp e S).obj d)) ((Tp e S).obj d) :=
 cD D (congrArg (fun z=>e.1.obj (S.T.obj z)) (e.3 _).symm) (e.1.map1 (S.μ (e.2.obj d)))
theorem ηh (d:D.Obj):HEq (ηp e S d) (e.1.map1 (S.η (e.2.obj d))):=cH _ _ _
theorem μh (d:D.Obj):HEq (μp e S d) (e.1.map1 (S.μ (e.2.obj d))):=cH _ _ _
theorem n1 {a b:D.Obj} (f:D.Hom a b):D.comp1 ((Tp e S).map1 f) (ηp e S a)=D.comp1 (ηp e S b) f :=
 eq_of_heq ((c1 D HEq.rfl (ηh e S a)).trans ((heq_of_eq ((e.1.map1_comp _ _).symm.trans
  ((congrArg e.1.map1 (S.η_nat1 _)).trans (e.1.map1_comp _ _)))).trans (c1 D (ηh e S b).symm (e.6 f))))
theorem n2 {a b:D.Obj} (f:D.Hom a b) :
 D.comp1 ((Tp e S).map1 f) (μp e S a)=D.comp1 (μp e S b) ((Tp e S).map1 ((Tp e S).map1 f)) :=
 eq_of_heq ((c1 D HEq.rfl (μh e S a)).trans ((heq_of_eq ((e.1.map1_comp _ _).symm.trans
  ((congrArg e.1.map1 (S.μ_nat1 _)).trans (e.1.map1_comp _ _)))).trans
  (c1 D (μh e S b).symm (k1 e.1 (k1 S.T (e.5 _).symm)))))
theorem lu (d:D.Obj):D.comp1 (μp e S d) (ηp e S ((Tp e S).obj d))=D.id1 ((Tp e S).obj d) :=
 eq_of_heq ((c1 D (μh e S d) ((ηh e S _).trans (k1 e.1 (hη S (e.3 _))))).trans (heq_of_eq
  ((e.1.map1_comp _ _).symm.trans ((congrArg e.1.map1 (S.left_unit _)).trans (e.1.map1_id _)))))
theorem ru (d:D.Obj):D.comp1 (μp e S d) ((Tp e S).map1 (ηp e S d))=D.id1 ((Tp e S).obj d) :=
 eq_of_heq ((c1 D (μh e S d) (k1 e.1 (k1 S.T ((k1 e.2 (ηh e S d)).trans (e.5 _))))).trans (heq_of_eq
  ((e.1.map1_comp _ _).symm.trans ((congrArg e.1.map1 (S.right_unit _)).trans (e.1.map1_id _)))))
theorem as (d:D.Obj):D.comp1 (μp e S d) ((Tp e S).map1 (μp e S d)) =
 D.comp1 (μp e S d) (μp e S ((Tp e S).obj d)) :=
 eq_of_heq ((c1 D (μh e S d) (k1 e.1 (k1 S.T ((k1 e.2 (μh e S d)).trans (e.5 _))))).trans ((heq_of_eq
  ((e.1.map1_comp _ _).symm.trans ((congrArg e.1.map1 (S.assoc _)).trans (e.1.map1_comp _ _)))).trans
  (c1 D (μh e S d).symm ((μh e S _).trans (k1 e.1 (hμ S (e.3 _)))).symm)))
theorem m1 {a b:D.Obj} {f g:D.Hom a b} (α:D.TwoCell f g) :
 D.vcomp (eqToTwoCell D (n1 e S g)) (D.hcomp ((Tp e S).map2 α) (D.id2 (ηp e S a))) =
 D.vcomp (D.hcomp (D.id2 (ηp e S b)) α) (eqToTwoCell D (n1 e S f)) :=
 eq_of_heq ((eL D _ _).trans ((h1 D HEq.rfl HEq.rfl (ηh e S a) (ηh e S a) HEq.rfl (i1 D (ηh e S a))).trans
  ((br e.1 _ _).trans ((k2 e.1 (heq_of_eq (S.η_nat1 _)) (heq_of_eq (S.η_nat1 _)) (st (S.η_nat2 (e.2.map2 α)))).trans
  ((bL e.1 _ _).trans ((h1 D (ηh e S b).symm (ηh e S b).symm (e.6 f) (e.6 g) (i1 D (ηh e S b).symm)
  (e.8 α)).trans (eR D _ _).symm))))))
theorem m2 {a b:D.Obj} {f g:D.Hom a b} (α:D.TwoCell f g) :
 D.vcomp (eqToTwoCell D (n2 e S g)) (D.hcomp ((Tp e S).map2 α) (D.id2 (μp e S a))) =
 D.vcomp (D.hcomp (D.id2 (μp e S b)) ((Tp e S).map2 ((Tp e S).map2 α))) (eqToTwoCell D (n2 e S f)):=by
 have hf:=k1 S.T (e.5 (S.T.map1 (e.2.map1 f))).symm
 have hg:=k1 S.T (e.5 (S.T.map1 (e.2.map1 g))).symm
 exact eq_of_heq ((eL D _ _).trans ((h1 D HEq.rfl HEq.rfl (μh e S a) (μh e S a) HEq.rfl (i1 D (μh e S a))).trans
  ((br e.1 _ _).trans ((k2 e.1 (heq_of_eq (S.μ_nat1 _)) (heq_of_eq (S.μ_nat1 _)) (st (S.μ_nat2 (e.2.map2 α)))).trans
  ((bL e.1 _ _).trans ((h1 D (μh e S b).symm (μh e S b).symm (k1 e.1 hf) (k1 e.1 hg) (i1 D (μh e S b).symm)
  (k2 e.1 hf hg (k2 S.T (e.5 _).symm (e.5 _).symm (e.7 _).symm))).trans (eR D _ _).symm))))))
def Sp:TwoMonad D:=⟨Tp e S,ηp e S,n1 e S,m1 e S,μp e S,n2 e S,m2 e S,as e S,lu e S,ru e S⟩
@[simp] theorem so:(Sp e S).T=Tp e S:=rfl
end
section
variable {C D:TwoCat.{u}} (K:TwoFunctor C D) {a b c:C.Obj} {a' b' c':D.Obj}
theorem cf {X:D.Hom b' c'}
 {Y:D.Hom a' b'} {x:C.Hom b c} {y:C.Hom a b} (hX:HEq X (K.map1 x)) (hY:HEq Y (K.map1 y))
 (ha:a'=K.obj a:=by simp) (hb:b'=K.obj b:=by simp) (hc:c'=K.obj c:=by simp) :
 HEq (D.comp1 X Y) (K.map1 (C.comp1 x y)):=by rw [K.map1_comp];exact c1 D hX hY ha hb hc
theorem vf {f g h:C.Hom a b}
 {f' g' h':D.Hom a' b'} (hf:HEq f' (K.map1 f)) (hg:HEq g' (K.map1 g)) (hh:HEq h' (K.map1 h))
 {β:C.TwoCell g h} {β':D.TwoCell g' h'} {α:C.TwoCell f g} {α':D.TwoCell f' g'}
 (hβ:HEq β' (K.map2 β)) (hα:HEq α' (K.map2 α))
 (ha:a'=K.obj a:=by simp) (hb:b'=K.obj b:=by simp) :
 HEq (D.vcomp β' α') (K.map2 (C.vcomp β α)):=by rw [K.map2_vcomp];exact v1 D hf hg hh hβ hα ha hb
theorem hf {g1 g2:C.Hom b c}
 {g1' g2':D.Hom b' c'} {f1 f2:C.Hom a b} {f1' f2':D.Hom a' b'} (p1:HEq g1' (K.map1 g1))
 (p2:HEq g2' (K.map1 g2)) (p3:HEq f1' (K.map1 f1)) (p4:HEq f2' (K.map1 f2)) {β:C.TwoCell g1 g2}
 {β':D.TwoCell g1' g2'} {α:C.TwoCell f1 f2} {α':D.TwoCell f1' f2'} (hβ:HEq β' (K.map2 β))
 (hα:HEq α' (K.map2 α))
 (ha:a'=K.obj a:=by simp) (hb:b'=K.obj b:=by simp) (hc:c'=K.obj c:=by simp) :
 HEq (D.hcomp β' α') (K.map2 (C.hcomp β α)):=(h1 D p1 p2 p3 p4 hβ hα ha hb hc).trans (kh K β α).symm
theorem ef {f g:C.Hom a b}
 {f' g':D.Hom a' b'} (hf:HEq f' (K.map1 f)) (hg:HEq g' (K.map1 g)) {e1:f=g} {e2:f'=g'}
 (ha:a'=K.obj a:=by simp) (hb:b'=K.obj b:=by simp) :
 HEq (eqToTwoCell D e2) (K.map2 (eqToTwoCell C e1)):=by rw [mE];subst ha hb;cases hf;cases hg;rfl
theorem if' {f:C.Hom a b}
 {f':D.Hom a' b'} (hf:HEq f' (K.map1 f))
 (ha:a'=K.obj a:=by simp) (hb:b'=K.obj b:=by simp) :
 HEq (D.id2 f') (K.map2 (C.id2 f)):=by rw [K.map2_id];exact i1 D hf ha hb
end
def mI {C D:TwoCat.{u}} (K:TwoFunctor C D) {a b:C.Obj} {f g:C.Hom a b} (i:TwoIso C f g) :
 TwoIso D (K.map1 f) (K.map1 g) :=
 ⟨K.map2 i.hom,K.map2 i.inv,by rw [← K.map2_vcomp,i.hom_inv,K.map2_id],by rw [← K.map2_vcomp,i.inv_hom,K.map2_id]⟩
def iC {D:TwoCat.{u}} {a b a' b':D.Obj} (ha:a=a') (hb:b=b') {f g:D.Hom a b} {f' g':D.Hom a' b'}
 (hf:HEq f f') (hg:HEq g g') (i:TwoIso D f g):TwoIso D f' g':=by
 subst ha hb;rw [← eq_of_heq hf,← eq_of_heq hg];exact i
theorem iCh {D:TwoCat.{u}} {a b a' b':D.Obj} (ha:a=a') (hb:b=b') {f g:D.Hom a b} {f' g':D.Hom a' b'}
 (hf:HEq f f') (hg:HEq g g') (i:TwoIso D f g):HEq (iC ha hb hf hg i).hom i.hom∧HEq (iC ha hb hf hg i).inv i.inv:=by
 subst ha hb;cases hf;cases hg;exact ⟨HEq.rfl,HEq.rfl⟩
section
variable {C D:TwoCat.{u}} (e:StrictTwoIso C D) (S:TwoMonad C)
def ac (c:C.Obj) (a:C.Hom (S.T.obj c) c):D.Hom ((Tp e S).obj (e.1.obj c)) (e.1.obj c) :=
 cD D (congrArg (fun z=>e.1.obj (S.T.obj z)) (e.3 c).symm) (e.1.map1 a)
theorem TF {a b:C.Obj} {a' b':D.Obj} {X:D.Hom a' b'} {x:C.Hom a b} (h:HEq X (e.1.map1 x))
 (ha:a'=e.1.obj a:=by simp) (hb:b'=e.1.obj b:=by simp) :
 HEq ((Tp e S).map1 X) (e.1.map1 (S.T.map1 x)):=by
 subst ha hb;exact k1 e.1 (k1 S.T ((k1 e.2 h).trans (e.5 x)))
theorem T2 {a b:C.Obj} {a' b':D.Obj} {X Y:D.Hom a' b'} {x y:C.Hom a b} (hX:HEq X (e.1.map1 x))
 (hY:HEq Y (e.1.map1 y)) {β:D.TwoCell X Y} {b0:C.TwoCell x y} (h:HEq β (e.1.map2 b0))
 (ha:a'=e.1.obj a:=by simp) (hb:b'=e.1.obj b:=by simp) :
 HEq ((Tp e S).map2 β) (e.1.map2 (S.T.map2 b0)):=by
 subst ha hb
 have h1:=(k1 e.2 hX).trans (e.5 x)
 have h2:=(k1 e.2 hY).trans (e.5 y)
 exact k2 e.1 (k1 S.T h1) (k1 S.T h2) (k2 S.T h1 h2 ((k2 e.2 hX hY h).trans (e.7 b0)))
variable (c:C.Obj) (a:C.Hom (S.T.obj c) c)
theorem aH:HEq (ac e S c a) (e.1.map1 a):=cH _ _ _
theorem ηF:HEq (ηp e S (e.1.obj c)) (e.1.map1 (S.η c)):=(ηh e S _).trans (k1 e.1 (hη S (e.3 c)))
theorem μF:HEq (μp e S (e.1.obj c)) (e.1.map1 (S.μ c)):=(μh e S _).trans (k1 e.1 (hμ S (e.3 c)))
theorem η2:HEq (ηp e S ((Tp e S).obj (e.1.obj c))) (e.1.map1 (S.η (S.T.obj c))) :=
 (ηh e S _).trans (k1 e.1 (hη S (by simp)))
theorem μ2:HEq (μp e S ((Tp e S).obj (e.1.obj c))) (e.1.map1 (S.μ (S.T.obj c))) :=
 (μh e S _).trans (k1 e.1 (hμ S (by simp)))
theorem aU:HEq (D.comp1 (ac e S c a) (ηp e S (e.1.obj c))) (e.1.map1 (C.comp1 a (S.η c))) :=
 cf e.1 (aH e S c a) (ηF e S c)
theorem aM:HEq (D.comp1 (ac e S c a) ((Tp e S).map1 (ac e S c a))) (e.1.map1 (C.comp1 a (S.T.map1 a))) :=
 cf e.1 (aH e S c a) (TF e S (aH e S c a))
theorem aμ:HEq (D.comp1 (ac e S c a) (μp e S (e.1.obj c))) (e.1.map1 (C.comp1 a (S.μ c))) :=
 cf e.1 (aH e S c a) (μF e S c)
end
section
variable {C D:TwoCat.{u}} (e:StrictTwoIso C D) (S:TwoMonad C)
def Ap (A:StrictAlg S):StrictAlg (Sp e S) :=
 ⟨e.1.obj A.carrier,ac e S _ A.act,eq_of_heq ((aU e S _ _).trans (heq_of_eq ((congrArg e.1.map1 A.unit_eq).trans
  (e.1.map1_id _)))),eq_of_heq ((aM e S _ _).trans ((heq_of_eq (congrArg e.1.map1 A.mul_eq)).trans (aμ e S _ _).symm))⟩
end
section
variable {C D:TwoCat.{u}} (e:StrictTwoIso C D) (S:TwoMonad C) (P:PseudoAlg S)
def Pp:PseudoAlg (Sp e S) where
 carrier:=e.1.obj P.carrier
 act:=ac e S _ P.act
 ι:=iC rfl rfl (heq_of_eq (e.1.map1_id _)) (aU e S _ _).symm (mI e.1 P.ι)
 γ:=iC (by simp) rfl (aM e S _ _).symm (aμ e S _ _).symm (mI e.1 P.γ)
 unit_coh:=by
  intro _ _
  have hC:=P.unit_coh
  apply eq_of_heq
  have hA:=aH e S P.carrier P.act
  have hI:HEq (D.id1 (e.1.obj P.carrier)) (e.1.map1 (C.id1 P.carrier)):=(heq_of_eq (e.1.map1_id _)).symm
  have hU:=aU e S P.carrier P.act
  have hE:=η2 e S P.carrier
  have b1:=cf e.1 hI hA
  have b2:=cf e.1 hU hA
  have b3:=cf e.1 (aM e S P.carrier P.act) hE
  have b4:=cf e.1 (aμ e S P.carrier P.act) hE
  have b5:=cf e.1 hA (cf e.1 (μF e S P.carrier) hE)
  refine HEq.trans ?_ ((heq_of_eq (congrArg e.1.map2 hC)).trans (if' e.1 hA).symm)
  exact vf e.1 hA b1 hA (ef e.1 b1 hA) (vf e.1 hA b2 b1 (hf e.1 hU hI hA hA (iCh _ _ _ _ _).2 (if' e.1 hA))
   (vf e.1 hA b3 b2 (ef e.1 b3 b2) (vf e.1 hA b4 b3 (hf e.1 (aμ e S _ _) (aM e S _ _) hE hE (iCh _ _ _ _ _).2
   (if' e.1 hE)) (vf e.1 hA b5 b4 (ef e.1 b5 b4) (ef e.1 hA b5)))))
 assoc_coh:=by
  intro _ _ _ _ _ _ pTop pBot
  have hC:=P.assoc_coh
  dsimp only [pTop,pBot]
  apply eq_of_heq
  have hA:=aH e S P.carrier P.act
  have hTa:=TF e S hA
  have hTTa:=TF e S hTa
  have hμ:=μF e S P.carrier
  have hTμ:=TF e S hμ
  have hμT:=μ2 e S P.carrier
  have hAT:=cf e.1 hA hTa
  have hAμ:=cf e.1 hA hμ
  have hγ:=(iCh (by simp) rfl (aM e S _ _).symm (aμ e S _ _).symm (mI e.1 P.γ)).1
  have s0:=cf e.1 hA (cf e.1 hTa hTTa)
  have i1:=TF e S hAT
  have i2:=TF e S hAμ
  have s1:=cf e.1 hA i1
  have s2:=cf e.1 hA i2
  have i3:=cf e.1 hTa hTμ
  have s3:=cf e.1 hA i3
  have s4:=cf e.1 hAT hTμ
  have s5:=cf e.1 hAμ hTμ
  have s6:=cf e.1 hA (cf e.1 hμ hTμ)
  have sT:=cf e.1 hA (cf e.1 hμ hμT)
  have u1:=cf e.1 hAT hTTa
  have u2:=cf e.1 hAμ hTTa
  have u3:=cf e.1 hAT hμT
  have u4:=cf e.1 hAμ hμT
  have i0:=cf e.1 hTa hTTa
  refine HEq.trans ?_ ((heq_of_eq (congrArg e.1.map2 hC)).trans ?_)
  · exact vf e.1 s0 s6 sT (ef e.1 s6 sT) (vf e.1 s0 s5 s6 (ef e.1 s5 s6) (vf e.1 s0 s4 s5
     (hf e.1 hAT hAμ hTμ hTμ hγ (if' e.1 hTμ)) (vf e.1 s0 s3 s4 (ef e.1 s3 s4) (vf e.1 s0 s2 s3
     (hf e.1 hA hA i2 i3 (if' e.1 hA) (ef e.1 i2 i3)) (vf e.1 s0 s1 s2
     (hf e.1 hA hA i1 i2 (if' e.1 hA) (T2 e S hAT hAμ hγ)) (hf e.1 hA hA i0 i1 (if' e.1 hA) (ef e.1 i0 i1)))))))
  · exact (vf e.1 s0 u4 sT (ef e.1 u4 sT) (vf e.1 s0 u3 u4 (hf e.1 hAT hAμ hμT hμT hγ (if' e.1 hμT))
     (vf e.1 s0 u2 u3 (ef e.1 u2 u3) (vf e.1 s0 u1 u2 (hf e.1 hAT hAμ hTTa hTTa hγ (if' e.1 hTTa))
     (ef e.1 s0 u1))))).symm
end
end OMA.S_mo_366783.D185
open OMA.S_mo_366783 OMA.S_mo_366783.D185 in
theorem OMA.solution:type_of% @OMA.S_mo_366783.main :=
 ⟨(fun C S P=>⟨⟨P.act,P.γ,by
  intro _;have hP:=P.unit_coh
  have h:C.comp1 P.act (C.comp1 (S.μ P.carrier) (S.η (S.T.obj P.carrier)))=P.act:=by
   rw [S.left_unit,C.comp1_id1]
  have hX:C.hcomp (C.id2 P.act) (eqToTwoIso C (S.left_unit P.carrier).symm).hom =
   C.vcomp (eqToTwoCell C h.symm) (eqToTwoCell C (C.comp1_id1 P.act)):=by rw [iH,hE,eK]
  refine (congrArg (fun x=>C.vcomp _ (C.vcomp _ (C.vcomp _ (C.vcomp _ (C.vcomp _ (C.vcomp _ x)))))) hX).trans
   ((congrArg (fun x=>C.vcomp _ x) (rA C _ _ _ _ _ _ _)).trans ((congrArg (fun x=>C.vcomp _ (C.vcomp x _)) hP).trans
   ((congrArg (fun x=>C.vcomp _ x) (C.id2_vcomp _)).trans ((eK C _ _).trans (eF C _))))),by
  intro f _ _ _ _;have hP:=P.assoc_coh
  refine Eq.trans rfl (Eq.trans (Eq.symm hP) ?_)
  show _=C.vcomp (C.hcomp (C.id2 f) (eqToTwoIso C (S.assoc P.carrier)).hom) _
  rw [iH];simp only [hE,eC]
  exact (eC C _ _ _).symm.trans (congrArg (fun c=>C.vcomp c _) (hE C P.act (S.assoc P.carrier)).symm)⟩,rfl,⟨P.ι⟩⟩),fun _ _ e S=>⟨Sp e S,fun _=>rfl,fun P=>⟨Pp e S P,rfl⟩,fun A=>⟨Ap e S A,rfl⟩⟩,⟨Pc,rfl,fun A ⟨E⟩=>nQ A E⟩,
  ⟨PB,AS,rfl,fun _ he=>Bool.noConfusion (congrArg (fun c=>c.down.app (true,true,())) he:true=false),
  ⟨⟨tM,iM,cs false fun _=>rfl,cs false fun _=>rfl,nE _ _ fun _=>rfl,nE _ _ fun _=>rfl⟩⟩⟩⟩
